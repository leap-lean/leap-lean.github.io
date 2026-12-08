import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part83
import Submission.ConwayDiagram.SharedPL.Part84

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem torus_shell_edge_cocycle_and_walk_nullhomotopy : ∀ (S : List AnnTri3) (Φ : R3 → R3),
      S ≠ [] →
      IsOrientedTriSurf2 S →
      ContinuousOn Φ (annSurfCarrier S) →
      Set.MapsTo Φ (annSurfCarrier S) (plTorusShell (1 / 4) (1 / 2)) →
      ∃ (δθ : R3 × R3 → ℝ × ℝ) (ψ_ang : R3 → Torus2),
        (∀ u w : R3, IsSurfUndirEdge S (u, w) → δθ (w, u) = -δθ (u, w)) ∧
        (∀ t ∈ S, δθ (t.1, t.2.1) + δθ (t.2.1, t.2.2) + δθ (t.2.2, t.1) = (0, 0)) ∧
        (∀ u w : R3, IsSurfUndirEdge S (u, w) →
          (QuotientAddGroup.mk (δθ (u, w)).1, QuotientAddGroup.mk (δθ (u, w)).2) =
            ψ_ang w - ψ_ang u) ∧
        (∀ W : List (R3 × R3),
          IsSurfClosedWalk S W →
          (W.map δθ).sum = (0, 0) →
          ContinuousOn (walkLoop W) (Set.Icc (0 : ℝ) 1) ∧
          walkLoop W 0 = walkLoop W 1 ∧
          Set.MapsTo (walkLoop W) (Set.Icc (0 : ℝ) 1) (annSurfCarrier S) ∧
          IsNullhomotopicLoopIn (plTorusShell (1 / 4) (1 / 2)) (Φ ∘ walkLoop W)) :=
by
  classical
  intro S Φ _hS_ne _hSurf hCont_Φ hMaps_Φ
  letI : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩

  
  let S_sq : Set (ℝ × ℝ) := {w | max (|w.1|) (|w.2|) = 1}
  let φ_sq : ℝ → ℝ × ℝ := fun s => sqPerimParam 1 (8 * s)

  have hφ_sq0 : φ_sq 0 = (1, -1) := by
    simp [φ_sq, sqPerimParam]
  have hφ_sq1 : φ_sq 1 = (1, -1) := by
    simp [φ_sq, sqPerimParam]
  have hφ_sq_Ico : ∀ s ∈ Set.Ico (0 : ℝ) 1,
      φ_sq s =
        if 8 * s < 2 then (1, -1 + 8 * s)
        else if 8 * s < 4 then (3 - 8 * s, 1)
        else if 8 * s < 6 then (-1, 5 - 8 * s)
        else (-7 + 8 * s, -1) := by
    intro s hs
    have hn : ¬ ((1 : ℝ) ≤ 0) := by norm_num
    have hdiv : 8 * s / 8 = s := by ring
    have hfl : Int.floor s = 0 :=
      Int.floor_eq_iff.mpr ⟨by simpa using hs.1, by simpa using hs.2⟩
    dsimp only [φ_sq, sqPerimParam]
    rw [if_neg hn]
    simp only [mul_one, hdiv, hfl, Int.cast_zero, mul_zero, sub_zero]

  have hCont_sq : Continuous sqCircleMap := by
    let I₁ : Set ℝ := Set.Icc 0 (1 / 4)
    let I₂ : Set ℝ := Set.Icc (1 / 4) (1 / 2)
    let I₃ : Set ℝ := Set.Icc (1 / 2) (3 / 4)
    let I₄ : Set ℝ := Set.Icc (3 / 4) 1
    have hEq₁ : Set.EqOn φ_sq (fun s : ℝ => (1, -1 + 8 * s)) I₁ := by
      intro s hs
      rcases lt_or_eq_of_le hs.2 with hlt | rfl
      · rw [hφ_sq_Ico s ⟨hs.1, by linarith⟩, if_pos (by linarith)]
      · rw [hφ_sq_Ico (1 / 4) ⟨by norm_num, by norm_num⟩]; norm_num
    have hEq₂ : Set.EqOn φ_sq (fun s : ℝ => (3 - 8 * s, 1)) I₂ := by
      intro s hs
      rcases lt_or_eq_of_le hs.2 with hlt | rfl
      · rw [hφ_sq_Ico s ⟨by linarith [hs.1], by linarith⟩,
            if_neg (by linarith [hs.1]), if_pos (by linarith)]
      · rw [hφ_sq_Ico (1 / 2) ⟨by norm_num, by norm_num⟩]; norm_num
    have hEq₃ : Set.EqOn φ_sq (fun s : ℝ => (-1, 5 - 8 * s)) I₃ := by
      intro s hs
      rcases lt_or_eq_of_le hs.2 with hlt | rfl
      · rw [hφ_sq_Ico s ⟨by linarith [hs.1], by linarith⟩,
            if_neg (by linarith [hs.1]), if_neg (by linarith [hs.1]), if_pos (by linarith)]
      · rw [hφ_sq_Ico (3 / 4) ⟨by norm_num, by norm_num⟩]; norm_num
    have hEq₄ : Set.EqOn φ_sq (fun s : ℝ => (-7 + 8 * s, -1)) I₄ := by
      intro s hs
      rcases lt_or_eq_of_le hs.2 with hlt | rfl
      · rw [hφ_sq_Ico s ⟨by linarith [hs.1], hlt⟩,
            if_neg (by linarith [hs.1]), if_neg (by linarith [hs.1]), if_neg (by linarith [hs.1])]
      · rw [hφ_sq1]; norm_num
    have hC₁ : ContinuousOn φ_sq I₁ :=
      (continuous_const.prodMk
        (continuous_const.add (continuous_const.mul continuous_id))).continuousOn.congr hEq₁
    have hC₂ : ContinuousOn φ_sq I₂ :=
      ((continuous_const.sub (continuous_const.mul continuous_id)).prodMk
        continuous_const).continuousOn.congr hEq₂
    have hC₃ : ContinuousOn φ_sq I₃ :=
      (continuous_const.prodMk
        (continuous_const.sub (continuous_const.mul continuous_id))).continuousOn.congr hEq₃
    have hC₄ : ContinuousOn φ_sq I₄ :=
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
    have hContOn_φ : ContinuousOn φ_sq (Set.Icc (0 : ℝ) 1) := by
      rw [hUnion]
      exact ((hC₁.union_of_isClosed hC₂ isClosed_Icc isClosed_Icc).union_of_isClosed
        hC₃ (isClosed_Icc.union isClosed_Icc) isClosed_Icc).union_of_isClosed
        hC₄ ((isClosed_Icc.union isClosed_Icc).union isClosed_Icc) isClosed_Icc
    change Continuous (AddCircle.liftIco (1 : ℝ) 0 φ_sq)
    exact AddCircle.liftIco_zero_continuous (hφ_sq0.trans hφ_sq1.symm) hContOn_φ

  have hφ_sq_props : ∀ s ∈ Set.Ico (0 : ℝ) 1,
      φ_sq s ∈ S_sq ∧ (sqPerimCoord (φ_sq s).1 (φ_sq s).2).2 = 8 * s := by
    intro s hs
    rw [hφ_sq_Ico s hs]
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
    have hmap : sqCircleMap (QuotientAddGroup.mk x) = φ_sq s := by
      rw [hmk]
      exact AddCircle.liftIco_zero_coe_apply hs
    obtain ⟨hmem, hcoord⟩ := hφ_sq_props s hs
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
      change AddCircle.liftIco (1 : ℝ) 0 φ_sq (QuotientAddGroup.mk s) = (w₁, w₂)
      rw [hcoe s, AddCircle.liftIco_zero_coe_apply hs, hφ_sq_Ico s hs,
          if_pos (by dsimp [s]; linarith)]
      ext <;> dsimp [s] <;> linarith [hB₁.1]
    · rw [if_neg hB₁]
      by_cases hB₂ : w₂ = 1 ∧ -1 < w₁
      · rw [if_pos hB₂]
        dsimp only
        let s : ℝ := (3 * 1 - w₁) / 8
        have hs : s ∈ Set.Ico (0 : ℝ) 1 := ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩
        change AddCircle.liftIco (1 : ℝ) 0 φ_sq (QuotientAddGroup.mk s) = (w₁, w₂)
        rw [hcoe s, AddCircle.liftIco_zero_coe_apply hs, hφ_sq_Ico s hs,
            if_neg (by dsimp [s]; linarith), if_pos (by dsimp [s]; linarith [hB₂.2])]
        ext <;> dsimp [s] <;> linarith [hB₂.1]
      · rw [if_neg hB₂]
        by_cases hB₃ : w₁ = -1 ∧ -1 < w₂
        · rw [if_pos hB₃]
          dsimp only
          let s : ℝ := (5 * 1 - w₂) / 8
          have hs : s ∈ Set.Ico (0 : ℝ) 1 := ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩
          change AddCircle.liftIco (1 : ℝ) 0 φ_sq (QuotientAddGroup.mk s) = (w₁, w₂)
          rw [hcoe s, AddCircle.liftIco_zero_coe_apply hs, hφ_sq_Ico s hs,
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
          change AddCircle.liftIco (1 : ℝ) 0 φ_sq (QuotientAddGroup.mk s) = (w₁, w₂)
          rw [hcoe s, AddCircle.liftIco_zero_coe_apply hs, hφ_sq_Ico s hs,
              if_neg (by dsimp [s]; linarith), if_neg (by dsimp [s]; linarith),
              if_neg (by dsimp [s]; linarith)]
          ext <;> dsimp [s] <;> linarith [hw₂_eq]

  let e_sq : AddCircle (1 : ℝ) ≃ S_sq := {
    toFun := fun z => ⟨sqCircleMap z, hSq_mem z⟩
    invFun := fun w => sqCircleInv w.1
    left_inv := hSq_left
    right_inv := fun w => Subtype.ext (hSq_right w.1 w.2)
  }
  haveI : CompactSpace (AddCircle (1 : ℝ)) := AddCircle.compactSpace (1 : ℝ)
  have hCont_inv : ContinuousOn sqCircleInv S_sq :=
    continuousOn_iff_continuous_domRestrict.mpr
      ((Continuous.subtype_mk hCont_sq hSq_mem).continuous_symm_of_equiv_compact_to_t2
        (f := e_sq))

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_M : Continuous (fun u : R3 => max (|u 0|) (|u 1|)) :=
    (hCont_coord 0).abs.max (hCont_coord 1).abs
  have hCont_dist : Continuous plTorusDist := by
    unfold plTorusDist
    exact (hCont_M.sub continuous_const).abs.max (hCont_coord 2).abs

  have hMax_scale : ∀ {c : ℝ} (hc : 0 ≤ c) (a b : ℝ),
      max (|c * a|) (|c * b|) = c * max (|a|) (|b|) := by
    intro c hc a b
    rw [abs_mul, abs_mul, abs_of_nonneg hc, ← mul_max_of_nonneg _ _ hc]

  have hMax_div : ∀ {c : ℝ} (hc : 0 < c) (a b : ℝ),
      max (|a / c|) (|b / c|) = max (|a|) (|b|) / c := by
    intro c hc a b
    have hinv : 0 ≤ c⁻¹ := inv_nonneg.mpr (le_of_lt hc)
    rw [div_eq_inv_mul a c, div_eq_inv_mul b c, hMax_scale hinv a b, ← div_eq_inv_mul]

  have hCont_param : Continuous (Function.uncurry modelTorusParam) := by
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

  have hDist_param : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ z : Torus2,
      plTorusDist (modelTorusParam r z) = r := by
    intro r ⟨hr0, hr1⟩ z
    let p := sqCircleMap z.1
    let q := sqCircleMap z.2
    have hp_max : max (|p.1|) (|p.2|) = 1 := hSq_mem z.1
    have hq_max : max (|q.1|) (|q.2|) = 1 := hSq_mem z.2
    have hq1_lo : -1 ≤ q.1 := (abs_le.mp (le_trans (le_max_left _ _) (le_of_eq hq_max))).1
    let c : ℝ := 2 + r * q.1
    have hc_pos : 0 < c := by dsimp [c]; nlinarith
    let u : R3 := modelTorusParam r z
    have hu0 : u 0 = c * p.1 := rfl
    have hu1 : u 1 = c * p.2 := rfl
    have hu2 : u 2 = r * q.2 := rfl
    have hMu : max (|u 0|) (|u 1|) = c := by
      rw [hu0, hu1, hMax_scale (le_of_lt hc_pos), hp_max, mul_one]
    change plTorusDist u = r
    unfold plTorusDist
    rw [hMu, hu2, show c - 2 = r * q.1 by dsimp [c]; ring, hMax_scale hr0, hq_max, mul_one]

  have hM_pos_shell : ∀ u ∈ plTorusShell (1 / 4) (1 / 2), 0 < max (|u 0|) (|u 1|) := by
    intro u hu
    have h1 : |max (|u 0|) (|u 1|) - 2| ≤ 1 / 2 := le_trans (le_max_left _ _) hu.2
    linarith [(abs_le.mp h1).1]

  have hDist_pos_shell : ∀ u ∈ plTorusShell (1 / 4) (1 / 2), 0 < plTorusDist u := by
    intro u hu
    have hlo : (1 / 4 : ℝ) ≤ plTorusDist u := hu.1
    linarith

  have hLon_mem_shell : Set.MapsTo
      (fun u : R3 => (u 0 / max (|u 0|) (|u 1|), u 1 / max (|u 0|) (|u 1|)))
      (plTorusShell (1 / 4) (1 / 2)) S_sq := by
    intro u hu
    change max (|u 0 / max (|u 0|) (|u 1|)|) (|u 1 / max (|u 0|) (|u 1|)|) = 1
    have hpos := hM_pos_shell u hu
    rw [hMax_div hpos, div_self (ne_of_gt hpos)]

  have hMer_mem_shell : Set.MapsTo
      (fun u : R3 => ((max (|u 0|) (|u 1|) - 2) / plTorusDist u, u 2 / plTorusDist u))
      (plTorusShell (1 / 4) (1 / 2)) S_sq := by
    intro u hu
    change max (|(max (|u 0|) (|u 1|) - 2) / plTorusDist u|) (|u 2 / plTorusDist u|) = 1
    have hpos := hDist_pos_shell u hu
    rw [hMax_div hpos]
    exact div_self (ne_of_gt hpos)

  have hCont_proj_shell : ContinuousOn modelTorusProj (plTorusShell (1 / 4) (1 / 2)) := by
    have hLon_cont : ContinuousOn modelLonProj (plTorusShell (1 / 4) (1 / 2)) :=
      hCont_inv.comp
        (((hCont_coord 0).continuousOn.div hCont_M.continuousOn
          (fun u hu => ne_of_gt (hM_pos_shell u hu))).prodMk
         ((hCont_coord 1).continuousOn.div hCont_M.continuousOn
          (fun u hu => ne_of_gt (hM_pos_shell u hu))))
        hLon_mem_shell
    have hMer_cont : ContinuousOn
        (fun u : R3 => sqCircleInv ((max (|u 0|) (|u 1|) - 2) / plTorusDist u,
          u 2 / plTorusDist u))
        (plTorusShell (1 / 4) (1 / 2)) :=
      hCont_inv.comp
        (((hCont_M.sub continuous_const).continuousOn.div hCont_dist.continuousOn
          (fun u hu => ne_of_gt (hDist_pos_shell u hu))).prodMk
         ((hCont_coord 2).continuousOn.div hCont_dist.continuousOn
          (fun u hu => ne_of_gt (hDist_pos_shell u hu))))
        hMer_mem_shell
    exact hLon_cont.prodMk hMer_cont

  have hParam_proj_shell : ∀ u ∈ plTorusShell (1 / 4) (1 / 2),
      modelTorusParam (plTorusDist u) (modelTorusProj u) = u := by
    intro u hu
    have hr_ne : plTorusDist u ≠ 0 := ne_of_gt (hDist_pos_shell u hu)
    have hM_ne : max (|u 0|) (|u 1|) ≠ 0 := ne_of_gt (hM_pos_shell u hu)
    have hp_eq : sqCircleMap (modelTorusProj u).1 =
        (u 0 / max (|u 0|) (|u 1|), u 1 / max (|u 0|) (|u 1|)) :=
      hSq_right _ (hLon_mem_shell hu)
    have hq_eq : sqCircleMap (modelTorusProj u).2 =
        ((max (|u 0|) (|u 1|) - 2) / plTorusDist u, u 2 / plTorusDist u) :=
      hSq_right _ (hMer_mem_shell hu)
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

  
  let q₁ : ℝ → AddCircle (1 : ℝ) := QuotientAddGroup.mk
  have cov : IsCoveringMap q₁ := AddCircle.isCoveringMap_coe (1 : ℝ)
  have hCont_q₁ : Continuous q₁ := AddCircle.continuous_mk' (1 : ℝ)
  have hMk_sub : ∀ a b : ℝ, q₁ (a - b) = q₁ a - q₁ b := by
    intro a b
    exact QuotientAddGroup.mk_sub (AddSubgroup.zmultiples (1 : ℝ)) a b
  let sec₁ : AddCircle (1 : ℝ) → ℝ := Function.surjInv QuotientAddGroup.mk_surjective
  have hSec₁ : ∀ z : AddCircle (1 : ℝ), q₁ (sec₁ z) = z :=
    Function.surjInv_eq QuotientAddGroup.mk_surjective

  have hConstDiff : ∀ {A : Type} [TopologicalSpace A] [PreconnectedSpace A]
      (ψ φ : A → ℝ), Continuous ψ → Continuous φ →
      (∀ a : A, q₁ (ψ a) = q₁ (φ a)) → ∀ a a' : A, ψ a - φ a = ψ a' - φ a' := by
    intro A _ _ ψ φ hψ hφ hEq a a'
    have h0 : ∀ x : A, q₁ (ψ x - φ x) = 0 := by
      intro x
      rw [hMk_sub, hEq x, sub_self]
    exact cov.const_of_comp (hψ.sub hφ)
      (fun x y => by rw [Pi.sub_apply, Pi.sub_apply, h0 x, h0 y]) a a'

  let pathLift₀ : C(↑unitInterval, AddCircle (1 : ℝ)) → C(↑unitInterval, ℝ) :=
    fun α => cov.liftPath α (sec₁ (α 0)) (hSec₁ (α 0)).symm
  have hPathLift₀_lifts : ∀ (α : C(↑unitInterval, AddCircle (1 : ℝ))) (s : ↑unitInterval),
      q₁ (pathLift₀ α s) = α s :=
    fun α s => congr_fun (cov.liftPath_lifts α (sec₁ (α 0)) (hSec₁ (α 0)).symm) s
  let pathDisp : C(↑unitInterval, AddCircle (1 : ℝ)) → ℝ :=
    fun α => pathLift₀ α 1 - pathLift₀ α 0
  let revCM : C(↑unitInterval, ↑unitInterval) :=
    ⟨unitInterval.symm, unitInterval.continuous_symm⟩

  have hDisp_eq : ∀ (α : C(↑unitInterval, AddCircle (1 : ℝ))) (α_tilde : ↑unitInterval → ℝ),
      Continuous α_tilde →
      (∀ s : ↑unitInterval, q₁ (α_tilde s) = α s) →
      α_tilde 1 - α_tilde 0 = pathDisp α := by
    intro α α_tilde hCont hLifts
    have hDiff := hConstDiff α_tilde (pathLift₀ α) hCont (pathLift₀ α).continuous
      (fun s => (hLifts s).trans (hPathLift₀_lifts α s).symm) 1 0
    dsimp only [pathDisp]
    linarith

  have hDisp_mod1 : ∀ α : C(↑unitInterval, AddCircle (1 : ℝ)),
      q₁ (pathDisp α) = α 1 - α 0 := by
    intro α
    dsimp only [pathDisp]
    rw [hMk_sub, hPathLift₀_lifts α 1, hPathLift₀_lifts α 0]

  have hDisp_rev : ∀ α : C(↑unitInterval, AddCircle (1 : ℝ)),
      pathDisp (α.comp revCM) = -pathDisp α := by
    intro α
    let β_tilde : ↑unitInterval → ℝ := fun s => pathLift₀ α (unitInterval.symm s)
    have hCont_β : Continuous β_tilde :=
      (pathLift₀ α).continuous.comp unitInterval.continuous_symm
    have hLifts_β : ∀ s : ↑unitInterval, q₁ (β_tilde s) = (α.comp revCM) s :=
      fun s => hPathLift₀_lifts α (unitInterval.symm s)
    have hEq := hDisp_eq (α.comp revCM) β_tilde hCont_β hLifts_β
    dsimp only [β_tilde, pathDisp] at hEq ⊢
    rw [unitInterval.symm_one, unitInterval.symm_zero] at hEq
    linarith

  let ψ_ang : R3 → Torus2 := fun x => modelTorusProj (Φ x)
  have hCont_ψ : ContinuousOn ψ_ang (annSurfCarrier S) :=
    hCont_proj_shell.comp hCont_Φ hMaps_Φ

  have hTriSeg_mem : ∀ {t : AnnTri3}, t ∈ S →
      ∀ {p q : R3}, p ∈ ({t.1, t.2.1, t.2.2} : Set R3) →
        q ∈ ({t.1, t.2.1, t.2.2} : Set R3) →
        ∀ σ ∈ Set.Icc (0 : ℝ) 1, (1 - σ) • p + σ • q ∈ annSurfCarrier S := by
    intro t ht p q hp hq σ hσ
    refine ⟨t, ht, ?_⟩
    exact convex_convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3)
      (subset_convexHull ℝ _ hp) (subset_convexHull ℝ _ hq)
      (by linarith [hσ.2]) hσ.1 (by ring)

  have hUndir_mem : ∀ {u w : R3}, IsSurfUndirEdge S (u, w) →
      ∀ σ ∈ Set.Icc (0 : ℝ) 1, (1 - σ) • u + σ • w ∈ annSurfCarrier S := by
    intro u w h σ hσ
    rcases h with hdir | hrev
    · rcases List.mem_flatMap.mp hdir with ⟨⟨p₁, p₂, p₃⟩, ht, hmem⟩
      simp only [List.mem_cons, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hnil
      · exact hTriSeg_mem ht (by simp) (by simp) σ hσ
      · exact hTriSeg_mem ht (by simp) (by simp) σ hσ
      · exact hTriSeg_mem ht (by simp) (by simp) σ hσ
      · exact False.elim (by simp at hnil)
    · rcases List.mem_flatMap.mp hrev with ⟨⟨p₁, p₂, p₃⟩, ht, hmem⟩
      simp only [List.mem_cons, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hnil
      · exact hTriSeg_mem ht (by simp) (by simp) σ hσ
      · exact hTriSeg_mem ht (by simp) (by simp) σ hσ
      · exact hTriSeg_mem ht (by simp) (by simp) σ hσ
      · exact False.elim (by simp at hnil)

  let edgeMap : R3 → R3 → ↑unitInterval → R3 :=
    fun u w s => (1 - (s : ℝ)) • u + (s : ℝ) • w
  have hCont_edge : ∀ u w : R3, Continuous (edgeMap u w) :=
    fun u w => ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
      (continuous_subtype_val.smul continuous_const)

  let ψ_edge₁ : ∀ (u w : R3), IsSurfUndirEdge S (u, w) → C(↑unitInterval, AddCircle (1 : ℝ)) :=
    fun u w h => ⟨fun s => (ψ_ang (edgeMap u w s)).1,
      continuous_fst.comp (hCont_ψ.comp_continuous (hCont_edge u w)
        (fun s => hUndir_mem h (s : ℝ) s.2))⟩
  let ψ_edge₂ : ∀ (u w : R3), IsSurfUndirEdge S (u, w) → C(↑unitInterval, AddCircle (1 : ℝ)) :=
    fun u w h => ⟨fun s => (ψ_ang (edgeMap u w s)).2,
      continuous_snd.comp (hCont_ψ.comp_continuous (hCont_edge u w)
        (fun s => hUndir_mem h (s : ℝ) s.2))⟩

  let δθ : R3 × R3 → ℝ × ℝ := fun e =>
    if h : IsSurfUndirEdge S e then
      (pathDisp (ψ_edge₁ e.1 e.2 h), pathDisp (ψ_edge₂ e.1 e.2 h))
    else
      (0, 0)

  have hEdge_symm : ∀ (u w : R3) (s : ↑unitInterval),
      edgeMap u w (unitInterval.symm s) = edgeMap w u s := by
    intro u w s
    dsimp only [edgeMap]
    rw [unitInterval.coe_symm_eq, sub_sub_cancel, add_comm]

  have hAnti : ∀ u w : R3, IsSurfUndirEdge S (u, w) → δθ (w, u) = -δθ (u, w) := by
    intro u w h
    have h_rev : IsSurfUndirEdge S (w, u) := h.symm
    have hEq₁ : ψ_edge₁ w u h_rev = (ψ_edge₁ u w h).comp revCM := by
      ext s
      dsimp only [ψ_edge₁, revCM, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
      rw [hEdge_symm u w s]
    have hEq₂ : ψ_edge₂ w u h_rev = (ψ_edge₂ u w h).comp revCM := by
      ext s
      dsimp only [ψ_edge₂, revCM, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
      rw [hEdge_symm u w s]
    dsimp only [δθ]
    rw [dif_pos h_rev, dif_pos h, hEq₁, hEq₂, hDisp_rev, hDisp_rev]
    rfl

  have hEdge_zero : ∀ u w : R3, edgeMap u w 0 = u := by
    intro u w
    dsimp only [edgeMap]
    rw [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]

  have hEdge_one : ∀ u w : R3, edgeMap u w 1 = w := by
    intro u w
    dsimp only [edgeMap]
    rw [Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add]

  have hMod1 : ∀ u w : R3, IsSurfUndirEdge S (u, w) →
      (QuotientAddGroup.mk (δθ (u, w)).1, QuotientAddGroup.mk (δθ (u, w)).2) =
        ψ_ang w - ψ_ang u := by
    intro u w h
    change (q₁ (δθ (u, w)).1, q₁ (δθ (u, w)).2) = ψ_ang w - ψ_ang u
    dsimp only [δθ]
    rw [dif_pos h]
    dsimp only
    rw [hDisp_mod1, hDisp_mod1]
    ext <;> dsimp only [ψ_edge₁, ψ_edge₂, ContinuousMap.coe_mk, Prod.fst_sub, Prod.snd_sub] <;>
      rw [hEdge_one, hEdge_zero]

  have hTri : ∀ t ∈ S, δθ (t.1, t.2.1) + δθ (t.2.1, t.2.2) + δθ (t.2.2, t.1) = (0, 0) := by
    intro t ht
    let a : R3 := t.1
    let b : R3 := t.2.1
    let c : R3 := t.2.2
    have hab : IsSurfUndirEdge S (a, b) :=
      Or.inl (List.mem_flatMap.mpr ⟨t, ht, by simp [a, b]⟩)
    have hbc : IsSurfUndirEdge S (b, c) :=
      Or.inl (List.mem_flatMap.mpr ⟨t, ht, by simp [b, c]⟩)
    have hca : IsSurfUndirEdge S (c, a) :=
      Or.inl (List.mem_flatMap.mpr ⟨t, ht, by simp [c, a]⟩)
    let G_tri : ↑unitInterval × ↑unitInterval → R3 :=
      fun p => (1 - (p.1 : ℝ)) • c + (p.1 : ℝ) • ((1 - (p.2 : ℝ)) • a + (p.2 : ℝ) • b)
    have hCont_G : Continuous G_tri := by
      have hτ : Continuous (fun p : ↑unitInterval × ↑unitInterval => (p.1 : ℝ)) :=
        continuous_subtype_val.comp continuous_fst
      have hσ : Continuous (fun p : ↑unitInterval × ↑unitInterval => (p.2 : ℝ)) :=
        continuous_subtype_val.comp continuous_snd
      exact ((continuous_const.sub hτ).smul continuous_const).add
        (hτ.smul (((continuous_const.sub hσ).smul continuous_const).add
          (hσ.smul continuous_const)))
    have hMem_G : ∀ p : ↑unitInterval × ↑unitInterval, G_tri p ∈ annSurfCarrier S := by
      intro p
      refine ⟨t, ht, ?_⟩
      have hConv := convex_convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3)
      have ha_mem : a ∈ annTriSet t := subset_convexHull ℝ _ (by simp [a])
      have hb_mem : b ∈ annTriSet t := subset_convexHull ℝ _ (by simp [b])
      have hc_mem : c ∈ annTriSet t := subset_convexHull ℝ _ (by simp [c])
      have hab_mem : (1 - (p.2 : ℝ)) • a + (p.2 : ℝ) • b ∈ annTriSet t :=
        hConv ha_mem hb_mem (by linarith [p.2.2.2]) p.2.2.1 (by ring)
      exact hConv hc_mem hab_mem (by linarith [p.1.2.2]) p.1.2.1 (by ring)
    have hCont_ψG : Continuous (fun p : ↑unitInterval × ↑unitInterval => ψ_ang (G_tri p)) :=
      hCont_ψ.comp_continuous hCont_G hMem_G
    let H₁ : C(↑unitInterval × ↑unitInterval, AddCircle (1 : ℝ)) :=
      ⟨fun p => (ψ_ang (G_tri p)).1, continuous_fst.comp hCont_ψG⟩
    let H₂ : C(↑unitInterval × ↑unitInterval, AddCircle (1 : ℝ)) :=
      ⟨fun p => (ψ_ang (G_tri p)).2, continuous_snd.comp hCont_ψG⟩
    let f₁₀ : C(↑unitInterval, ℝ) := ContinuousMap.const (↑unitInterval) (sec₁ (ψ_ang c).1)
    let f₂₀ : C(↑unitInterval, ℝ) := ContinuousMap.const (↑unitInterval) (sec₁ (ψ_ang c).2)
    have hG0 : ∀ s : ↑unitInterval, G_tri (0, s) = c := by
      intro s
      dsimp only [G_tri]
      rw [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
    have hH₁_zero : ∀ s : ↑unitInterval, H₁ (0, s) = q₁ (f₁₀ s) := by
      intro s
      dsimp only [H₁, f₁₀, ContinuousMap.coe_mk, ContinuousMap.const_apply]
      rw [hG0 s, hSec₁]
    have hH₂_zero : ∀ s : ↑unitInterval, H₂ (0, s) = q₁ (f₂₀ s) := by
      intro s
      dsimp only [H₂, f₂₀, ContinuousMap.coe_mk, ContinuousMap.const_apply]
      rw [hG0 s, hSec₁]
    let G_tilde₁ := cov.liftHomotopy H₁ f₁₀ hH₁_zero
    let G_tilde₂ := cov.liftHomotopy H₂ f₂₀ hH₂_zero
    have hLifts₁ : ∀ p : ↑unitInterval × ↑unitInterval, q₁ (G_tilde₁ p) = H₁ p :=
      fun p => congr_fun (cov.liftHomotopy_lifts H₁ f₁₀ hH₁_zero) p
    have hLifts₂ : ∀ p : ↑unitInterval × ↑unitInterval, q₁ (G_tilde₂ p) = H₂ p :=
      fun p => congr_fun (cov.liftHomotopy_lifts H₂ f₂₀ hH₂_zero) p
    have hZero₁ : ∀ s : ↑unitInterval, G_tilde₁ (0, s) = sec₁ (ψ_ang c).1 :=
      cov.liftHomotopy_zero H₁ f₁₀ hH₁_zero
    have hZero₂ : ∀ s : ↑unitInterval, G_tilde₂ (0, s) = sec₁ (ψ_ang c).2 :=
      cov.liftHomotopy_zero H₂ f₂₀ hH₂_zero
    have hG_left : ∀ τ : ↑unitInterval, G_tri (τ, 0) = edgeMap c a τ := by
      intro τ
      dsimp only [G_tri, edgeMap]
      rw [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
    have hG_top : ∀ σ : ↑unitInterval, G_tri (1, σ) = edgeMap a b σ := by
      intro σ
      dsimp only [G_tri, edgeMap]
      rw [Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add]
    have hG_right : ∀ τ : ↑unitInterval, G_tri (unitInterval.symm τ, 1) = edgeMap b c τ := by
      intro τ
      dsimp only [G_tri, edgeMap]
      rw [unitInterval.coe_symm_eq, Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add,
        sub_sub_cancel, add_comm]
    have hSide_ca₁ : G_tilde₁ (1, 0) - G_tilde₁ (0, 0) = (δθ (c, a)).1 := by
      have h := hDisp_eq (ψ_edge₁ c a hca) (fun τ => G_tilde₁ (τ, 0))
        (G_tilde₁.continuous.comp (continuous_id.prodMk continuous_const))
        (fun τ => by
          rw [hLifts₁ (τ, 0)]
          dsimp only [H₁, ψ_edge₁, ContinuousMap.coe_mk]
          rw [hG_left τ])
      dsimp only [δθ]
      rw [dif_pos hca]
      exact h
    have hSide_ca₂ : G_tilde₂ (1, 0) - G_tilde₂ (0, 0) = (δθ (c, a)).2 := by
      have h := hDisp_eq (ψ_edge₂ c a hca) (fun τ => G_tilde₂ (τ, 0))
        (G_tilde₂.continuous.comp (continuous_id.prodMk continuous_const))
        (fun τ => by
          rw [hLifts₂ (τ, 0)]
          dsimp only [H₂, ψ_edge₂, ContinuousMap.coe_mk]
          rw [hG_left τ])
      dsimp only [δθ]
      rw [dif_pos hca]
      exact h
    have hSide_ab₁ : G_tilde₁ (1, 1) - G_tilde₁ (1, 0) = (δθ (a, b)).1 := by
      have h := hDisp_eq (ψ_edge₁ a b hab) (fun σ => G_tilde₁ (1, σ))
        (G_tilde₁.continuous.comp (continuous_const.prodMk continuous_id))
        (fun σ => by
          rw [hLifts₁ (1, σ)]
          dsimp only [H₁, ψ_edge₁, ContinuousMap.coe_mk]
          rw [hG_top σ])
      dsimp only [δθ]
      rw [dif_pos hab]
      exact h
    have hSide_ab₂ : G_tilde₂ (1, 1) - G_tilde₂ (1, 0) = (δθ (a, b)).2 := by
      have h := hDisp_eq (ψ_edge₂ a b hab) (fun σ => G_tilde₂ (1, σ))
        (G_tilde₂.continuous.comp (continuous_const.prodMk continuous_id))
        (fun σ => by
          rw [hLifts₂ (1, σ)]
          dsimp only [H₂, ψ_edge₂, ContinuousMap.coe_mk]
          rw [hG_top σ])
      dsimp only [δθ]
      rw [dif_pos hab]
      exact h
    have hSide_bc₁ : G_tilde₁ (0, 1) - G_tilde₁ (1, 1) = (δθ (b, c)).1 := by
      have h := hDisp_eq (ψ_edge₁ b c hbc) (fun τ => G_tilde₁ (unitInterval.symm τ, 1))
        (G_tilde₁.continuous.comp (unitInterval.continuous_symm.prodMk continuous_const))
        (fun τ => by
          rw [hLifts₁ (unitInterval.symm τ, 1)]
          dsimp only [H₁, ψ_edge₁, ContinuousMap.coe_mk]
          rw [hG_right τ])
      rw [unitInterval.symm_one, unitInterval.symm_zero] at h
      dsimp only [δθ]
      rw [dif_pos hbc]
      exact h
    have hSide_bc₂ : G_tilde₂ (0, 1) - G_tilde₂ (1, 1) = (δθ (b, c)).2 := by
      have h := hDisp_eq (ψ_edge₂ b c hbc) (fun τ => G_tilde₂ (unitInterval.symm τ, 1))
        (G_tilde₂.continuous.comp (unitInterval.continuous_symm.prodMk continuous_const))
        (fun τ => by
          rw [hLifts₂ (unitInterval.symm τ, 1)]
          dsimp only [H₂, ψ_edge₂, ContinuousMap.coe_mk]
          rw [hG_right τ])
      rw [unitInterval.symm_one, unitInterval.symm_zero] at h
      dsimp only [δθ]
      rw [dif_pos hbc]
      exact h
    have hBot₁ : G_tilde₁ (0, 0) = G_tilde₁ (0, 1) := (hZero₁ 0).trans (hZero₁ 1).symm
    have hBot₂ : G_tilde₂ (0, 0) = G_tilde₂ (0, 1) := (hZero₂ 0).trans (hZero₂ 1).symm
    change δθ (a, b) + δθ (b, c) + δθ (c, a) = (0, 0)
    ext
    · dsimp only [Prod.fst_add]
      linarith
    · dsimp only [Prod.snd_add]
      linarith

  refine ⟨δθ, ψ_ang, hAnti, hTri, hMod1, ?_⟩
  intro W hWalk hSum0
  obtain ⟨hW_ne, hW_edges, hW_chain, hW_close⟩ := hWalk
  let L : ℕ := W.length
  have hL_pos : 0 < L := List.length_pos_of_ne_nil hW_ne
  have hL_rpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
  have hL_rne : (L : ℝ) ≠ 0 := ne_of_gt hL_rpos

  have hGet_eq : ∀ {k₁ k₂ : ℕ} (h₁ : k₁ < W.length) (h₂ : k₂ < W.length),
      k₁ = k₂ → W[k₁]'h₁ = W[k₂]'h₂ := by
    rintro k₁ _ h₁ _ rfl
    rfl

  have hWalkSub : ∀ (r : ℕ) (hr : r < L) (σ : ℝ),
      σ ∈ Set.Icc (0 : ℝ) 1 →
      walkLoop W (((r : ℝ) + σ) / (L : ℝ)) =
        (1 - σ) • (W[r]'hr).1 + σ • (W[r]'hr).2 := by
    intro r hr σ hσ
    let t : ℝ := ((r : ℝ) + σ) / (L : ℝ)
    have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    have hr1_le : (r : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hr
    have ht0 : 0 ≤ t := div_nonneg (by linarith [hσ.1]) (le_of_lt hL_rpos)
    have ht1 : t ≤ 1 := (div_le_one hL_rpos).mpr (by linarith [hσ.2])
    let s : ℝ := max 0 (min 1 t) * (L : ℝ)
    let k : ℕ := min (L - 1) (Int.floor s).toNat
    have hk : k < W.length := Nat.lt_of_le_of_lt (min_le_left _ _)
      (Nat.sub_lt (List.length_pos_of_ne_nil hW_ne) Nat.zero_lt_one)
    have hLoop_def : walkLoop W t =
        (1 - (s - (k : ℝ))) • (W[k]'hk).1 + (s - (k : ℝ)) • (W[k]'hk).2 := by
      simp only [walkLoop, hW_ne, ↓reduceDIte]
      rfl
    have hs_eq : s = (r : ℝ) + σ := by
      dsimp only [s]
      rw [min_eq_right ht1, max_eq_right ht0]
      exact div_mul_cancel₀ _ hL_rne
    change walkLoop W t = (1 - σ) • (W[r]'hr).1 + σ • (W[r]'hr).2
    rw [hLoop_def]
    rcases lt_or_eq_of_le hσ.2 with hσ_lt | rfl
    · have hfl : Int.floor s = (r : ℤ) := by
        rw [hs_eq, Int.floor_eq_iff]
        push_cast
        exact ⟨by linarith [hσ.1], by linarith⟩
      have hk_eq : k = r := by
        dsimp only [k]
        rw [hfl, Int.toNat_natCast]
        exact Nat.min_eq_right (by omega)
      rw [hGet_eq hk hr hk_eq, hk_eq, hs_eq, add_sub_cancel_left]
    · have hs_nat : s = ((r + 1 : ℕ) : ℝ) := by
        rw [hs_eq]
        push_cast
        ring
      have hfl : (Int.floor s).toNat = r + 1 := by
        rw [hs_nat, Int.floor_natCast, Int.toNat_natCast]
      by_cases hr1 : r + 1 < L
      · have hk_eq : k = r + 1 := by
          dsimp only [k]
          rw [hfl]
          exact Nat.min_eq_right (by omega)
        rw [hGet_eq hk hr1 hk_eq, hk_eq, hs_nat, sub_self, sub_zero, one_smul, zero_smul,
          add_zero, sub_self, zero_smul, one_smul, zero_add]
        exact (hW_chain r hr1).symm
      · have hr_eq : r = L - 1 := by omega
        have hk_eq : k = r := by
          dsimp only [k]
          rw [hfl, hr_eq]
          exact Nat.min_eq_left (by omega)
        rw [hGet_eq hk hr hk_eq, hk_eq, hs_eq, add_sub_cancel_left]

  have h0_eq : (((0 : ℕ) : ℝ) + 0) / (L : ℝ) = 0 := by simp
  have hLoop0 : walkLoop W 0 = (W[0]'hL_pos).1 := by
    rw [← h0_eq, hWalkSub 0 hL_pos 0 ⟨le_rfl, zero_le_one⟩]
    simp
  have hL1_lt : L - 1 < L := Nat.sub_lt hL_pos Nat.zero_lt_one
  have h1_eq : (((L - 1 : ℕ) : ℝ) + 1) / (L : ℝ) = 1 := by
    have hnum : ((L - 1 : ℕ) : ℝ) + 1 = (L : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hL_pos
    rw [hnum, div_self hL_rne]
  have hLoop1 : walkLoop W 1 = (W[L - 1]'hL1_lt).2 := by
    rw [← h1_eq, hWalkSub (L - 1) hL1_lt 1 ⟨zero_le_one, le_rfl⟩]
    simp
  have hClosed_loop : walkLoop W 0 = walkLoop W 1 := by
    rw [hLoop0, hLoop1]
    exact hW_close.symm

  have hMaps_loop : Set.MapsTo (walkLoop W) (Set.Icc (0 : ℝ) 1) (annSurfCarrier S) := by
    intro t ht
    rcases lt_or_eq_of_le ht.2 with ht_lt | rfl
    · let s : ℝ := t * (L : ℝ)
      have hs0 : 0 ≤ s := mul_nonneg ht.1 (le_of_lt hL_rpos)
      have hsL : s < (L : ℝ) := by
        dsimp only [s]
        calc t * (L : ℝ) < 1 * (L : ℝ) := mul_lt_mul_of_pos_right ht_lt hL_rpos
          _ = (L : ℝ) := one_mul _
      let r : ℕ := (Int.floor s).toNat
      have hfl0 : 0 ≤ Int.floor s := Int.floor_nonneg.mpr hs0
      have hr_int : (r : ℤ) = Int.floor s := Int.toNat_of_nonneg hfl0
      have hr_real : (r : ℝ) = (Int.floor s : ℝ) := by exact_mod_cast hr_int
      have hr_lt_real : (r : ℝ) < (L : ℝ) :=
        lt_of_le_of_lt (by rw [hr_real]; exact Int.floor_le s) hsL
      have hr : r < L := Nat.cast_lt.mp hr_lt_real
      let σ : ℝ := s - (r : ℝ)
      have hσ0 : 0 ≤ σ := by
        dsimp only [σ]
        rw [hr_real]
        linarith [Int.floor_le s]
      have hσ1 : σ ≤ 1 := by
        dsimp only [σ]
        rw [hr_real]
        linarith [Int.lt_floor_add_one s]
      have ht_eq : ((r : ℝ) + σ) / (L : ℝ) = t := by
        dsimp only [σ, s]
        rw [add_sub_cancel]
        exact mul_div_cancel_right₀ t hL_rne
      rw [← ht_eq, hWalkSub r hr σ ⟨hσ0, hσ1⟩]
      exact hUndir_mem (hW_edges _ (List.getElem_mem hr)) σ ⟨hσ0, hσ1⟩
    · rw [← hClosed_loop, hLoop0]
      have h0_mem := hUndir_mem (hW_edges _ (List.getElem_mem hL_pos)) 0 ⟨le_rfl, zero_le_one⟩
      simpa using h0_mem

  have hCont_prefix : ∀ k : ℕ, k ≤ L →
      ContinuousOn (walkLoop W) (Set.Icc (0 : ℝ) ((k : ℝ) / (L : ℝ))) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Nat.cast_zero, zero_div, Set.Icc_self]
      exact continuousOn_singleton (walkLoop W) 0
    | succ k ih =>
      intro hk1
      have hk : k < L := hk1
      let a : ℝ := (k : ℝ) / (L : ℝ)
      let b : ℝ := ((k + 1 : ℕ) : ℝ) / (L : ℝ)
      have ha0 : 0 ≤ a := div_nonneg (Nat.cast_nonneg k) (le_of_lt hL_rpos)
      have hab_le : a ≤ b :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (le_of_lt hL_rpos)
      have hIcc_union : Set.Icc (0 : ℝ) b = Set.Icc (0 : ℝ) a ∪ Set.Icc a b := by
        ext x
        simp only [Set.mem_Icc, Set.mem_union]
        constructor
        · rintro ⟨hx0, hxb⟩
          rcases le_total x a with hxa | hax
          · exact Or.inl ⟨hx0, hxa⟩
          · exact Or.inr ⟨hax, hxb⟩
        · rintro (⟨hx0, hxa⟩ | ⟨hax, hxb⟩)
          · exact ⟨hx0, le_trans hxa hab_le⟩
          · exact ⟨le_trans ha0 hax, hxb⟩
      let segFn : ℝ → R3 := fun x =>
        (1 - (x * (L : ℝ) - (k : ℝ))) • (W[k]'hk).1 +
          (x * (L : ℝ) - (k : ℝ)) • (W[k]'hk).2
      have hCont_seg : Continuous segFn :=
        (((continuous_const.sub ((continuous_id.mul continuous_const).sub continuous_const)).smul
          continuous_const).add
          (((continuous_id.mul continuous_const).sub continuous_const).smul continuous_const))
      have hEqOn_seg : Set.EqOn (walkLoop W) segFn (Set.Icc a b) := by
        intro x hx
        have h1 : (k : ℝ) ≤ x * (L : ℝ) := (div_le_iff₀ hL_rpos).mp hx.1
        have h2 : x * (L : ℝ) ≤ (k : ℝ) + 1 := by
          have h2' : x * (L : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := (le_div_iff₀ hL_rpos).mp hx.2
          simpa [Nat.cast_add, Nat.cast_one] using h2'
        let σ : ℝ := x * (L : ℝ) - (k : ℝ)
        have hσ : σ ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨by dsimp only [σ]; linarith, by dsimp only [σ]; linarith⟩
        have hx_eq : ((k : ℝ) + σ) / (L : ℝ) = x := by
          dsimp only [σ]
          rw [add_sub_cancel]
          exact mul_div_cancel_right₀ x hL_rne
        calc walkLoop W x
            = walkLoop W (((k : ℝ) + σ) / (L : ℝ)) := by rw [hx_eq]
          _ = (1 - σ) • (W[k]'hk).1 + σ • (W[k]'hk).2 := hWalkSub k hk σ hσ
          _ = segFn x := rfl
      change ContinuousOn (walkLoop W) (Set.Icc (0 : ℝ) b)
      rw [hIcc_union]
      exact (ih (Nat.le_of_succ_le hk1)).union_of_isClosed
        (hCont_seg.continuousOn.congr hEqOn_seg) isClosed_Icc isClosed_Icc

  have hCont_loop : ContinuousOn (walkLoop W) (Set.Icc (0 : ℝ) 1) := by
    have h := hCont_prefix L le_rfl
    rwa [div_self hL_rne] at h

  have hCont_γtor : Continuous (fun τ : ↑unitInterval => ψ_ang (walkLoop W (τ : ℝ))) :=
    hCont_ψ.comp_continuous
      (hCont_loop.comp_continuous continuous_subtype_val (fun τ => τ.2))
      (fun τ => hMaps_loop τ.2)
  let γ₁ : C(↑unitInterval, AddCircle (1 : ℝ)) :=
    ⟨fun τ => (ψ_ang (walkLoop W (τ : ℝ))).1, continuous_fst.comp hCont_γtor⟩
  let γ₂ : C(↑unitInterval, AddCircle (1 : ℝ)) :=
    ⟨fun τ => (ψ_ang (walkLoop W (τ : ℝ))).2, continuous_snd.comp hCont_γtor⟩
  let θ_tilde₁ : C(↑unitInterval, ℝ) := pathLift₀ γ₁
  let θ_tilde₂ : C(↑unitInterval, ℝ) := pathLift₀ γ₂
  let clamp01 : ℝ → ↑unitInterval := Set.projIcc (0 : ℝ) 1 zero_le_one
  let knotPt : ℕ → ↑unitInterval := fun k => clamp01 ((k : ℝ) / (L : ℝ))

  have hKnot0 : knotPt 0 = 0 := by
    apply Subtype.ext
    dsimp only [knotPt, clamp01]
    rw [Nat.cast_zero, zero_div,
      Set.projIcc_of_mem zero_le_one ⟨le_rfl, zero_le_one⟩, Set.Icc.coe_zero]

  have hKnotL : knotPt L = 1 := by
    apply Subtype.ext
    dsimp only [knotPt, clamp01]
    rw [div_self hL_rne,
      Set.projIcc_of_mem zero_le_one ⟨zero_le_one, le_rfl⟩, Set.Icc.coe_one]

  have hStepDisp : ∀ (r : ℕ) (hr : r < L),
      (δθ (W[r]'hr)).1 = θ_tilde₁ (knotPt (r + 1)) - θ_tilde₁ (knotPt r) ∧
      (δθ (W[r]'hr)).2 = θ_tilde₂ (knotPt (r + 1)) - θ_tilde₂ (knotPt r) := by
    intro r hr
    have he : IsSurfUndirEdge S (W[r]'hr) := hW_edges _ (List.getElem_mem hr)
    have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    have hr1_le : (r : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hr
    let ι_r : ↑unitInterval → ↑unitInterval := fun σ =>
      ⟨((r : ℝ) + (σ : ℝ)) / (L : ℝ),
        ⟨div_nonneg (add_nonneg hr0 σ.2.1) (le_of_lt hL_rpos),
         (div_le_one hL_rpos).mpr (by linarith [σ.2.2])⟩⟩
    have hCont_ι : Continuous ι_r :=
      Continuous.subtype_mk ((continuous_const.add continuous_subtype_val).div_const (L : ℝ)) _
    have hι0 : ι_r 0 = knotPt r := by
      apply Subtype.ext
      have hmem : (r : ℝ) / (L : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hr0 (le_of_lt hL_rpos),
         (div_le_one hL_rpos).mpr (by exact_mod_cast le_of_lt hr)⟩
      have hval : (knotPt r : ℝ) = (r : ℝ) / (L : ℝ) :=
        congr_arg Subtype.val (Set.projIcc_of_mem zero_le_one hmem)
      dsimp only [ι_r]
      rw [Set.Icc.coe_zero, add_zero, hval]
    have hι1 : ι_r 1 = knotPt (r + 1) := by
      apply Subtype.ext
      have hmem : ((r + 1 : ℕ) : ℝ) / (L : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hL_rpos),
         (div_le_one hL_rpos).mpr (by exact_mod_cast Nat.succ_le_of_lt hr)⟩
      have hval : (knotPt (r + 1) : ℝ) = ((r + 1 : ℕ) : ℝ) / (L : ℝ) :=
        congr_arg Subtype.val (Set.projIcc_of_mem zero_le_one hmem)
      dsimp only [ι_r]
      rw [Set.Icc.coe_one, hval, Nat.cast_add, Nat.cast_one]
    have hWalk_ι : ∀ σ : ↑unitInterval,
        walkLoop W (ι_r σ : ℝ) = edgeMap (W[r]'hr).1 (W[r]'hr).2 σ :=
      fun σ => hWalkSub r hr (σ : ℝ) σ.2
    have h₁ := hDisp_eq (ψ_edge₁ (W[r]'hr).1 (W[r]'hr).2 he) (fun σ => θ_tilde₁ (ι_r σ))
      (θ_tilde₁.continuous.comp hCont_ι)
      (fun σ => by
        dsimp only [θ_tilde₁]
        rw [hPathLift₀_lifts γ₁ (ι_r σ)]
        dsimp only [γ₁, ψ_edge₁, ContinuousMap.coe_mk]
        rw [hWalk_ι σ])
    have h₂ := hDisp_eq (ψ_edge₂ (W[r]'hr).1 (W[r]'hr).2 he) (fun σ => θ_tilde₂ (ι_r σ))
      (θ_tilde₂.continuous.comp hCont_ι)
      (fun σ => by
        dsimp only [θ_tilde₂]
        rw [hPathLift₀_lifts γ₂ (ι_r σ)]
        dsimp only [γ₂, ψ_edge₂, ContinuousMap.coe_mk]
        rw [hWalk_ι σ])
    rw [hι1, hι0] at h₁ h₂
    dsimp only [δθ]
    rw [dif_pos he]
    exact ⟨h₁.symm, h₂.symm⟩

  have hTel₁ : ((W.map δθ).sum).1 = θ_tilde₁ 1 - θ_tilde₁ 0 := by
    conv_lhs => rw [← List.ofFn_getElem (xs := W)]
    rw [List.map_ofFn, List.sum_ofFn, Prod.fst_sum]
    have hcongr : (∑ i : Fin W.length, ((δθ ∘ fun i : Fin W.length => W[i.val]'i.isLt) i).1) =
        ∑ i : Fin W.length, (θ_tilde₁ (knotPt (i.val + 1)) - θ_tilde₁ (knotPt i.val)) :=
      Finset.sum_congr rfl (fun i _ => (hStepDisp i.val i.isLt).1)
    rw [hcongr,
      Fin.sum_univ_eq_sum_range (fun r => θ_tilde₁ (knotPt (r + 1)) - θ_tilde₁ (knotPt r)) L,
      Finset.sum_range_sub (fun k => θ_tilde₁ (knotPt k)) L, hKnotL, hKnot0]

  have hTel₂ : ((W.map δθ).sum).2 = θ_tilde₂ 1 - θ_tilde₂ 0 := by
    conv_lhs => rw [← List.ofFn_getElem (xs := W)]
    rw [List.map_ofFn, List.sum_ofFn, Prod.snd_sum]
    have hcongr : (∑ i : Fin W.length, ((δθ ∘ fun i : Fin W.length => W[i.val]'i.isLt) i).2) =
        ∑ i : Fin W.length, (θ_tilde₂ (knotPt (i.val + 1)) - θ_tilde₂ (knotPt i.val)) :=
      Finset.sum_congr rfl (fun i _ => (hStepDisp i.val i.isLt).2)
    rw [hcongr,
      Fin.sum_univ_eq_sum_range (fun r => θ_tilde₂ (knotPt (r + 1)) - θ_tilde₂ (knotPt r)) L,
      Finset.sum_range_sub (fun k => θ_tilde₂ (knotPt k)) L, hKnotL, hKnot0]

  have hθ₁_closed : θ_tilde₁ 1 = θ_tilde₁ 0 := by
    have h0 : ((W.map δθ).sum).1 = 0 := by rw [hSum0]
    linarith [hTel₁]

  have hθ₂_closed : θ_tilde₂ 1 = θ_tilde₂ 0 := by
    have h0 : ((W.map δθ).sum).2 = 0 := by rw [hSum0]
    linarith [hTel₂]

  let r_loop : ℝ → ℝ := fun t => plTorusDist (Φ (walkLoop W t))
  have hCont_rloop : ContinuousOn r_loop (Set.Icc (0 : ℝ) 1) :=
    hCont_dist.comp_continuousOn (hCont_Φ.comp hCont_loop hMaps_loop)

  let r_arg : ℝ × ℝ → ℝ := fun p => (1 - p.1) * r_loop p.2 + p.1 * r_loop 0
  let z_arg : ℝ × ℝ → Torus2 := fun p =>
    (q₁ ((1 - p.1) * θ_tilde₁ (clamp01 p.2) + p.1 * θ_tilde₁ 0),
     q₁ ((1 - p.1) * θ_tilde₂ (clamp01 p.2) + p.1 * θ_tilde₂ 0))
  let H_shell : ℝ × ℝ → R3 := fun p => modelTorusParam (r_arg p) (z_arg p)

  have hCont_rarg : ContinuousOn r_arg (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
    have hCont_rt : ContinuousOn (fun p : ℝ × ℝ => r_loop p.2)
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
      hCont_rloop.comp continuousOn_snd (fun p hp => hp.2)
    exact (((continuousOn_const.sub continuousOn_fst).mul hCont_rt).add
      (continuousOn_fst.mul continuousOn_const))

  have hCont_zarg : Continuous z_arg := by
    have h₁ : Continuous (fun p : ℝ × ℝ =>
        q₁ ((1 - p.1) * θ_tilde₁ (clamp01 p.2) + p.1 * θ_tilde₁ 0)) :=
      hCont_q₁.comp ((((continuous_const.sub continuous_fst).mul
        (θ_tilde₁.continuous.comp (continuous_projIcc.comp continuous_snd)))).add
        (continuous_fst.mul continuous_const))
    have h₂ : Continuous (fun p : ℝ × ℝ =>
        q₁ ((1 - p.1) * θ_tilde₂ (clamp01 p.2) + p.1 * θ_tilde₂ 0)) :=
      hCont_q₁.comp ((((continuous_const.sub continuous_fst).mul
        (θ_tilde₂.continuous.comp (continuous_projIcc.comp continuous_snd)))).add
        (continuous_fst.mul continuous_const))
    exact h₁.prodMk h₂

  refine ⟨hCont_loop, hClosed_loop, hMaps_loop, H_shell, ?_, ?_, ?_, ?_⟩
  · change ContinuousOn ((Function.uncurry modelTorusParam) ∘ fun p : ℝ × ℝ => (r_arg p, z_arg p))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
    exact hCont_param.comp_continuousOn (hCont_rarg.prodMk hCont_zarg.continuousOn)
  · intro s hs t ht
    have ht_sh : Φ (walkLoop W t) ∈ plTorusShell (1 / 4) (1 / 2) :=
      hMaps_Φ (hMaps_loop ht)
    have h0_sh : Φ (walkLoop W 0) ∈ plTorusShell (1 / 4) (1 / 2) :=
      hMaps_Φ (hMaps_loop ⟨le_rfl, zero_le_one⟩)
    have hrt_lo : (1 / 4 : ℝ) ≤ r_loop t := ht_sh.1
    have hrt_hi : r_loop t ≤ 1 / 2 := ht_sh.2
    have hr0_lo : (1 / 4 : ℝ) ≤ r_loop 0 := h0_sh.1
    have hr0_hi : r_loop 0 ≤ 1 / 2 := h0_sh.2
    have hr_lo : (1 / 4 : ℝ) ≤ r_arg (s, t) := by
      dsimp only [r_arg]
      nlinarith [hs.1, hs.2]
    have hr_hi : r_arg (s, t) ≤ 1 / 2 := by
      dsimp only [r_arg]
      nlinarith [hs.1, hs.2]
    have hd : plTorusDist (H_shell (s, t)) = r_arg (s, t) :=
      hDist_param (r_arg (s, t)) ⟨by linarith, by linarith⟩ (z_arg (s, t))
    exact ⟨by linarith, by linarith⟩
  · intro t ht
    have ht_sh : Φ (walkLoop W t) ∈ plTorusShell (1 / 4) (1 / 2) :=
      hMaps_Φ (hMaps_loop ht)
    have h0_sh : Φ (walkLoop W 0) ∈ plTorusShell (1 / 4) (1 / 2) :=
      hMaps_Φ (hMaps_loop ⟨le_rfl, zero_le_one⟩)
    have hclamp_t : clamp01 t = ⟨t, ht⟩ := Set.projIcc_of_mem zero_le_one ht
    refine ⟨?_, ?_⟩
    · dsimp only [H_shell, r_arg, z_arg, Function.comp_apply]
      simp only [sub_zero, one_mul, zero_mul, add_zero, hclamp_t]
      have hz_t : (q₁ (θ_tilde₁ ⟨t, ht⟩), q₁ (θ_tilde₂ ⟨t, ht⟩)) =
          modelTorusProj (Φ (walkLoop W t)) := by
        dsimp only [θ_tilde₁, θ_tilde₂]
        rw [hPathLift₀_lifts γ₁ ⟨t, ht⟩, hPathLift₀_lifts γ₂ ⟨t, ht⟩]
        rfl
      rw [hz_t]
      exact hParam_proj_shell (Φ (walkLoop W t)) ht_sh
    · dsimp only [H_shell, r_arg, z_arg, Function.comp_apply]
      simp only [sub_self, zero_mul, one_mul, zero_add]
      have hz_0 : (q₁ (θ_tilde₁ 0), q₁ (θ_tilde₂ 0)) =
          modelTorusProj (Φ (walkLoop W 0)) := by
        dsimp only [θ_tilde₁, θ_tilde₂]
        rw [hPathLift₀_lifts γ₁ 0, hPathLift₀_lifts γ₂ 0]
        rfl
      rw [hz_0]
      exact hParam_proj_shell (Φ (walkLoop W 0)) h0_sh
  · intro s _hs
    have hr_closed : r_loop 0 = r_loop 1 := by
      dsimp only [r_loop]
      rw [hClosed_loop]
    have hclamp0 : clamp01 0 = 0 := by
      apply Subtype.ext
      dsimp only [clamp01]
      rw [Set.projIcc_of_mem zero_le_one ⟨le_rfl, zero_le_one⟩, Set.Icc.coe_zero]
    have hclamp1 : clamp01 1 = 1 := by
      apply Subtype.ext
      dsimp only [clamp01]
      rw [Set.projIcc_of_mem zero_le_one ⟨zero_le_one, le_rfl⟩, Set.Icc.coe_one]
    dsimp only [H_shell, r_arg, z_arg]
    rw [hr_closed, hclamp0, hclamp1, hθ₁_closed, hθ₂_closed]


theorem high_genus_cocycle_kernel_closed_walk : ∀ (S : List AnnTri3) (δθ : R3 × R3 → ℝ × ℝ) (ψ_ang : R3 → Torus2),
      S ≠ [] →
      IsOrientedTriSurf2 S →
      annBdryEdges S ≠ [] →
      IsPreconnected (annSurfCarrier S) →
      4 ≤ annNegTwoChi S →
      (∀ u w : R3, IsSurfUndirEdge S (u, w) → δθ (w, u) = -δθ (u, w)) →
      (∀ t ∈ S, δθ (t.1, t.2.1) + δθ (t.2.1, t.2.2) + δθ (t.2.2, t.1) = (0, 0)) →
      (∀ u w : R3, IsSurfUndirEdge S (u, w) →
        (QuotientAddGroup.mk (δθ (u, w)).1, QuotientAddGroup.mk (δθ (u, w)).2) =
          ψ_ang w - ψ_ang u) →
      ∃ W : List (R3 × R3),
        IsSurfClosedWalk S W ∧
        (W.map δθ).sum = (0, 0) ∧
        ¬ IsSurfBoundary1 S (walkChain1 W) :=
by
  classical
  intro S δθ ψ_ang hS_ne hSurf _hBdry_ne hConn hChi hAnti _hTri hMod1
  
  
  
  let V : List R3 := annSurfVerts S
  let n : ℕ := V.length
  have hNodupV : V.Nodup := by
    dsimp only [V, annSurfVerts]
    exact @List.nodup_dedup R3 (Classical.decEq R3) _
  let vOf : Fin n → R3 := fun i => V[i.val]'i.isLt
  have hvOf_inj : Function.Injective vOf := by
    intro i j hij
    exact Fin.ext ((hNodupV.getElem_inj_iff (hi := i.isLt) (hj := j.isLt)).mp hij)
  have hMemV_iff : ∀ x : R3, x ∈ V ↔ ∃ i : Fin n, vOf i = x := by
    intro x
    constructor
    · intro hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      exact ⟨⟨i, hi⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact List.getElem_mem i.isLt
  have hTriMemV : ∀ t ∈ S, t.1 ∈ V ∧ t.2.1 ∈ V ∧ t.2.2 ∈ V := by
    intro t ht
    dsimp only [V, annSurfVerts]
    refine ⟨(@List.mem_dedup R3 (Classical.decEq R3) _ _).mpr (List.mem_flatMap.mpr ⟨t, ht, by simp⟩),
      (@List.mem_dedup R3 (Classical.decEq R3) _ _).mpr (List.mem_flatMap.mpr ⟨t, ht, by simp⟩),
      (@List.mem_dedup R3 (Classical.decEq R3) _ _).mpr (List.mem_flatMap.mpr ⟨t, ht, by simp⟩)⟩
  have hTriNe : ∀ t ∈ S, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 := by
    intro t ht
    have hncol : ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) := hSurf.2.2.1 t ht
    refine ⟨?_, ?_, ?_⟩
    · intro heq
      apply hncol
      have hset : ({t.1, t.2.1, t.2.2} : Set R3) = {t.2.1, t.2.2} := by
        rw [heq]; ext x; simp
      rw [hset]
      exact collinear_pair ℝ t.2.1 t.2.2
    · intro heq
      apply hncol
      have hset : ({t.1, t.2.1, t.2.2} : Set R3) = {t.1, t.2.2} := by
        rw [heq]; ext x; simp
      rw [hset]
      exact collinear_pair ℝ t.1 t.2.2
    · intro heq
      apply hncol
      have hset : ({t.1, t.2.1, t.2.2} : Set R3) = {t.1, t.2.1} := by
        rw [heq]; ext x; simp; tauto
      rw [hset]
      exact collinear_pair ℝ t.1 t.2.1
  have hn3 : 3 ≤ n := by
    obtain ⟨t₀, ht₀⟩ := List.exists_mem_of_ne_nil S hS_ne
    obtain ⟨hm1, hm2, hm3⟩ := hTriMemV t₀ ht₀
    obtain ⟨hne12, hne23, hne31⟩ := hTriNe t₀ ht₀
    obtain ⟨i₀, hi₀⟩ := (hMemV_iff t₀.1).mp hm1
    obtain ⟨i₁, hi₁⟩ := (hMemV_iff t₀.2.1).mp hm2
    obtain ⟨i₂, hi₂⟩ := (hMemV_iff t₀.2.2).mp hm3
    have hij01 : i₀ ≠ i₁ := fun h => hne12 (by rw [← hi₀, ← hi₁, h])
    have hij12 : i₁ ≠ i₂ := fun h => hne23 (by rw [← hi₁, ← hi₂, h])
    have hij02 : i₀ ≠ i₂ := fun h => hne31.symm (by rw [← hi₀, ← hi₂, h])
    have hcard3 : ({i₀, i₁, i₂} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hij01, hij02]),
          Finset.card_insert_of_notMem (by simp [hij12]),
          Finset.card_singleton]
    have hle : ({i₀, i₁, i₂} : Finset (Fin n)).card ≤ (Finset.univ : Finset (Fin n)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    simpa [hcard3, n] using hle
  have hDirProps : ∀ d ∈ annDirEdges S, d.1 ∈ V ∧ d.2 ∈ V ∧ d.1 ≠ d.2 := by
    intro d hd
    dsimp only [annDirEdges] at hd
    rcases List.mem_flatMap.mp hd with ⟨t, ht, hmem⟩
    obtain ⟨hm1, hm2, hm3⟩ := hTriMemV t ht
    obtain ⟨hne12, hne23, hne31⟩ := hTriNe t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact ⟨hm1, hm2, hne12⟩
    · exact ⟨hm2, hm3, hne23⟩
    · exact ⟨hm3, hm1, hne31⟩
  let A : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun p => p.1 < p.2 ∧ (vOf p.1, vOf p.2) ∈ annDirEdges S)
  let B : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun p => p.1 < p.2 ∧ (vOf p.2, vOf p.1) ∈ annDirEdges S)
  let E : Finset (Fin n × Fin n) := A ∪ B
  have hMemE_iff : ∀ p : Fin n × Fin n,
      p ∈ E ↔ p.1 < p.2 ∧ IsSurfUndirEdge S (vOf p.1, vOf p.2) := by
    intro p
    simp only [E, A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      IsSurfUndirEdge]
    tauto
  let F : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun p => (vOf p.1, vOf p.2) ∈ annDirEdges S)
  let FB : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun p => (vOf p.1, vOf p.2) ∈ annBdryEdges S)
  let pairMap : Fin n × Fin n → R3 × R3 := fun p => (vOf p.1, vOf p.2)
  have hPairInj : Function.Injective pairMap := by
    intro p q hpq
    rcases Prod.mk.inj hpq with ⟨h1, h2⟩
    exact Prod.ext (hvOf_inj h1) (hvOf_inj h2)
  have hDirLen : (annDirEdges S).length = 3 * S.length := by
    dsimp only [annDirEdges]
    induction S with
    | nil => simp
    | cons t ts ih => simp [List.flatMap_cons]; omega
  have hCardF : F.card = 3 * S.length := by
    have himg : F.image pairMap = (annDirEdges S).toFinset := by
      ext d
      simp only [F, pairMap, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_toFinset]
      constructor
      · rintro ⟨p, hp, rfl⟩; exact hp
      · intro hd
        obtain ⟨hd1, hd2, _⟩ := hDirProps d hd
        obtain ⟨i, hi⟩ := (hMemV_iff d.1).mp hd1
        obtain ⟨j, hj⟩ := (hMemV_iff d.2).mp hd2
        refine ⟨(i, j), ?_, Prod.ext hi hj⟩
        simpa [hi, hj] using hd
    have h1 : (F.image pairMap).card = F.card := Finset.card_image_of_injective F hPairInj
    rw [← h1, himg, List.toFinset_card_of_nodup hSurf.2.1, hDirLen]
  have hMemBdry_iff : ∀ d : R3 × R3,
      d ∈ annBdryEdges S ↔ d ∈ annDirEdges S ∧ (d.2, d.1) ∉ annDirEdges S := by
    intro d
    simp [annBdryEdges]
  have hCardFB : FB.card = (annBdryEdges S).length := by
    have hNodupB : (annBdryEdges S).Nodup := by
      dsimp only [annBdryEdges]
      exact hSurf.2.1.filter _
    have himg : FB.image pairMap = (annBdryEdges S).toFinset := by
      ext d
      simp only [FB, pairMap, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_toFinset]
      constructor
      · rintro ⟨p, hp, rfl⟩; exact hp
      · intro hd
        have hd_dir : d ∈ annDirEdges S := ((hMemBdry_iff d).mp hd).1
        obtain ⟨hd1, hd2, _⟩ := hDirProps d hd_dir
        obtain ⟨i, hi⟩ := (hMemV_iff d.1).mp hd1
        obtain ⟨j, hj⟩ := (hMemV_iff d.2).mp hd2
        refine ⟨(i, j), ?_, Prod.ext hi hj⟩
        simpa [hi, hj] using hd
    have h1 : (FB.image pairMap).card = FB.card := Finset.card_image_of_injective FB hPairInj
    rw [← h1, himg, List.toFinset_card_of_nodup hNodupB]
  have hF_split : F.card = A.card + B.card := by
    have hEq : F = A ∪ B.image Prod.swap := by
      ext ⟨i, j⟩
      simp only [F, A, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
      constructor
      · intro hdir
        have hne_v : vOf i ≠ vOf j := (hDirProps (vOf i, vOf j) hdir).2.2
        have hij : i ≠ j := fun h => hne_v (by rw [h])
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact Or.inl ⟨hlt, hdir⟩
        · exact Or.inr ⟨j, i, ⟨hgt, hdir⟩, rfl, rfl⟩
      · rintro (⟨_, hdir⟩ | ⟨a, b, ⟨_, hdir⟩, rfl, rfl⟩) <;> exact hdir
    have hDisj : Disjoint A (B.image Prod.swap) := by
      rw [Finset.disjoint_left]
      intro p hpA hpB
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hpA
      simp only [B, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Prod.exists, Prod.swap_prod_mk] at hpB
      rcases hpB with ⟨a, b, ⟨hab, _⟩, rfl⟩
      exact lt_asymm hpA.1 hab
    rw [hEq, Finset.card_union_of_disjoint hDisj,
        Finset.card_image_of_injective B Prod.swap_injective]
  have hFB_split : FB.card = (A \ B).card + (B \ A).card := by
    have hEq : FB = (A \ B) ∪ (B \ A).image Prod.swap := by
      ext ⟨i, j⟩
      simp only [FB, A, B, hMemBdry_iff, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union, Finset.mem_sdiff, Finset.mem_image, Prod.exists, Prod.swap_prod_mk,
        Prod.mk.injEq, not_and]
      constructor
      · rintro ⟨hdir, hnrev⟩
        have hne_v : vOf i ≠ vOf j := (hDirProps (vOf i, vOf j) hdir).2.2
        have hij : i ≠ j := fun h => hne_v (by rw [h])
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact Or.inl ⟨⟨hlt, hdir⟩, fun _ => hnrev⟩
        · exact Or.inr ⟨j, i, ⟨⟨hgt, hdir⟩, fun _ => hnrev⟩, rfl, rfl⟩
      · rintro (⟨⟨hlt, hdir⟩, hnB⟩ | ⟨a, b, ⟨⟨hlt, hdir⟩, hnA⟩, rfl, rfl⟩)
        · exact ⟨hdir, hnB hlt⟩
        · exact ⟨hdir, hnA hlt⟩
    have hDisj : Disjoint (A \ B) ((B \ A).image Prod.swap) := by
      rw [Finset.disjoint_left]
      intro p hpA hpB
      have hpA' : p ∈ A := Finset.sdiff_subset hpA
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hpA'
      simp only [Finset.mem_image, Finset.mem_sdiff, B, Finset.mem_filter, Finset.mem_univ,
        true_and, Prod.exists, Prod.swap_prod_mk] at hpB
      rcases hpB with ⟨a, b, ⟨⟨hab, _⟩, _⟩, rfl⟩
      exact lt_asymm hpA'.1 hab
    rw [hEq, Finset.card_union_of_disjoint hDisj,
        Finset.card_image_of_injective (B \ A) Prod.swap_injective]
  have hTwoE : 2 * E.card = 3 * S.length + (annBdryEdges S).length := by
    have hc1 := Finset.card_union_add_card_inter A B
    have hc2 := Finset.card_sdiff_add_card_inter A B
    have hc3 := Finset.card_sdiff_add_card_inter B A
    have hcomm : (B ∩ A).card = (A ∩ B).card := by rw [Finset.inter_comm]
    dsimp only [E]
    omega
  have hCardE_bound : S.length + n + 2 ≤ E.card := by
    have hChi_eq : annNegTwoChi S =
        (S.length : ℤ) + ((annBdryEdges S).length : ℤ) - 2 * (n : ℤ) := rfl
    omega
  
  let UndirIdx : Fin n → Fin n → Prop := fun a b => (a, b) ∈ E ∨ (b, a) ∈ E
  have hUndir_symm : ∀ {a b : Fin n}, UndirIdx a b → UndirIdx b a := fun h => h.symm
  have hUndir_of_dir : ∀ {a b : Fin n}, (vOf a, vOf b) ∈ annDirEdges S → UndirIdx a b := by
    intro a b hdir
    have hne_v : vOf a ≠ vOf b := (hDirProps (vOf a, vOf b) hdir).2.2
    have hab : a ≠ b := fun h => hne_v (by rw [h])
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact Or.inl ((hMemE_iff (a, b)).mpr ⟨hlt, Or.inl hdir⟩)
    · exact Or.inr ((hMemE_iff (b, a)).mpr ⟨hgt, Or.inr hdir⟩)
  let ConnIdx : Fin n → Fin n → Prop := Relation.ReflTransGen UndirIdx
  have hConn_symm : ∀ {a b : Fin n}, ConnIdx a b → ConnIdx b a := by
    intro a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
        exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single (hUndir_symm hstep)) ih
  let v₀ : Fin n := ⟨0, by omega⟩
  let inR : R3 → Prop := fun x => ∃ u : Fin n, ConnIdx v₀ u ∧ vOf u = x
  have hinR_vOf : ∀ u : Fin n, inR (vOf u) ↔ ConnIdx v₀ u := by
    intro u
    constructor
    · rintro ⟨w, hw, heq⟩
      rwa [hvOf_inj heq] at hw
    · intro hu
      exact ⟨u, hu, rfl⟩
  have hTriInR : ∀ t ∈ S, (inR t.1 ↔ inR t.2.1) ∧ (inR t.1 ↔ inR t.2.2) := by
    intro t ht
    obtain ⟨hm1, hm2, hm3⟩ := hTriMemV t ht
    obtain ⟨i₀, hi₀⟩ := (hMemV_iff t.1).mp hm1
    obtain ⟨i₁, hi₁⟩ := (hMemV_iff t.2.1).mp hm2
    obtain ⟨i₂, hi₂⟩ := (hMemV_iff t.2.2).mp hm3
    have hd01 : (vOf i₀, vOf i₁) ∈ annDirEdges S := by
      rw [hi₀, hi₁]
      exact List.mem_flatMap.mpr ⟨t, ht, by simp⟩
    have hd12 : (vOf i₁, vOf i₂) ∈ annDirEdges S := by
      rw [hi₁, hi₂]
      exact List.mem_flatMap.mpr ⟨t, ht, by simp⟩
    have hu01 : UndirIdx i₀ i₁ := hUndir_of_dir hd01
    have hu12 : UndirIdx i₁ i₂ := hUndir_of_dir hd12
    rw [← hi₀, ← hi₁, ← hi₂, hinR_vOf, hinR_vOf, hinR_vOf]
    refine ⟨⟨fun h => Relation.ReflTransGen.tail h hu01,
             fun h => Relation.ReflTransGen.tail h (hUndir_symm hu01)⟩,
            ⟨fun h => Relation.ReflTransGen.tail (Relation.ReflTransGen.tail h hu01) hu12,
             fun h => Relation.ReflTransGen.tail
               (Relation.ReflTransGen.tail h (hUndir_symm hu12)) (hUndir_symm hu01)⟩⟩
  have hClosedCarrier : ∀ L : List AnnTri3, IsClosed (annSurfCarrier L) := by
    intro L
    induction L with
    | nil =>
        have hempty : annSurfCarrier [] = ∅ := by ext y; simp [annSurfCarrier]
        rw [hempty]
        exact isClosed_empty
    | cons t ts ih =>
        have hcons : annSurfCarrier (t :: ts) = annTriSet t ∪ annSurfCarrier ts := by
          ext y; simp [annSurfCarrier]
        rw [hcons]
        dsimp only [annTriSet]
        have hfin : ({t.1, t.2.1, t.2.2} : Set R3).Finite :=
          ((Set.finite_singleton t.2.2).insert t.2.1).insert t.1
        exact (Set.Finite.isCompact_convexHull ℝ hfin).isClosed.union ih
  let S₁ : List AnnTri3 := S.filter (fun t => decide (inR t.1))
  let S₂ : List AnnTri3 := S.filter (fun t => decide (¬ inR t.1))
  have hCarrierUnion : annSurfCarrier S = annSurfCarrier S₁ ∪ annSurfCarrier S₂ := by
    ext y
    simp only [annSurfCarrier, S₁, S₂, Set.mem_ofPred_eq, Set.mem_union, List.mem_filter,
      decide_eq_true_eq]
    constructor
    · rintro ⟨t, ht, hy⟩
      by_cases hr : inR t.1
      · exact Or.inl ⟨t, ⟨ht, hr⟩, hy⟩
      · exact Or.inr ⟨t, ⟨ht, hr⟩, hy⟩
    · rintro (⟨t, ⟨ht, _⟩, hy⟩ | ⟨t, ⟨ht, _⟩, hy⟩) <;> exact ⟨t, ht, hy⟩
  have hCarrierDisj : Disjoint (annSurfCarrier S₁) (annSurfCarrier S₂) := by
    rw [Set.disjoint_left]
    rintro y ⟨t₁, ht₁_f, hy₁⟩ ⟨t₂, ht₂_f, hy₂⟩
    simp only [S₁, List.mem_filter, decide_eq_true_eq] at ht₁_f
    simp only [S₂, List.mem_filter, decide_eq_true_eq] at ht₂_f
    rcases ht₁_f with ⟨ht₁, hr₁⟩
    rcases ht₂_f with ⟨ht₂, hnr₂⟩
    have hinter_empty :
        (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ {t₂.1, t₂.2.1, t₂.2.2}) = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, not_and]
      rintro (rfl | rfl | rfl) (h2a | h2b | h2c)
      · exact hnr₂ (h2a ▸ hr₁)
      · exact hnr₂ ((hTriInR t₂ ht₂).1.mpr (h2b ▸ hr₁))
      · exact hnr₂ ((hTriInR t₂ ht₂).2.mpr (h2c ▸ hr₁))
      · exact hnr₂ (h2a ▸ (hTriInR t₁ ht₁).1.mp hr₁)
      · exact hnr₂ ((hTriInR t₂ ht₂).1.mpr (h2b ▸ (hTriInR t₁ ht₁).1.mp hr₁))
      · exact hnr₂ ((hTriInR t₂ ht₂).2.mpr (h2c ▸ (hTriInR t₁ ht₁).1.mp hr₁))
      · exact hnr₂ (h2a ▸ (hTriInR t₁ ht₁).2.mp hr₁)
      · exact hnr₂ ((hTriInR t₂ ht₂).1.mpr (h2b ▸ (hTriInR t₁ ht₁).2.mp hr₁))
      · exact hnr₂ ((hTriInR t₂ ht₂).2.mpr (h2c ▸ (hTriInR t₁ ht₁).2.mp hr₁))
    have hy_both : y ∈ annTriSet t₁ ∩ annTriSet t₂ := ⟨hy₁, hy₂⟩
    rw [hSurf.2.2.2.1 t₁ ht₁ t₂ ht₂, hinter_empty, convexHull_empty] at hy_both
    exact hy_both
  have hNonemptyF1 : (annSurfCarrier S ∩ annSurfCarrier S₁).Nonempty := by
    have hv₀_mem : vOf v₀ ∈ V := List.getElem_mem v₀.isLt
    dsimp only [V, annSurfVerts] at hv₀_mem
    rcases List.mem_flatMap.mp ((@List.mem_dedup R3 (Classical.decEq R3) _ _).mp hv₀_mem) with
      ⟨t₀, ht₀, hvt₀⟩
    have hr_v0 : inR (vOf v₀) := ⟨v₀, Relation.ReflTransGen.refl, rfl⟩
    have hr_t0 : inR t₀.1 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hvt₀
      rcases hvt₀ with h1 | h2 | h3
      · exact h1 ▸ hr_v0
      · exact (hTriInR t₀ ht₀).1.mpr (h2 ▸ hr_v0)
      · exact (hTriInR t₀ ht₀).2.mpr (h3 ▸ hr_v0)
    have hv₀_tri : vOf v₀ ∈ annTriSet t₀ := by
      apply subset_convexHull ℝ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hvt₀
      simpa using hvt₀
    refine ⟨vOf v₀, ⟨t₀, ht₀, hv₀_tri⟩, ⟨t₀, ?_, hv₀_tri⟩⟩
    simp only [S₁, List.mem_filter, decide_eq_true_eq]
    exact ⟨ht₀, hr_t0⟩
  have hEmptyF2 : ¬ (annSurfCarrier S ∩ annSurfCarrier S₂).Nonempty := by
    intro hne2
    have hSubCompl : annSurfCarrier S ⊆ (annSurfCarrier S₁)ᶜ ∪ (annSurfCarrier S₂)ᶜ := by
      intro x _
      by_cases hx1 : x ∈ annSurfCarrier S₁
      · exact Or.inr (Set.disjoint_left.mp hCarrierDisj hx1)
      · exact Or.inl hx1
    have hMeet1 : (annSurfCarrier S ∩ (annSurfCarrier S₁)ᶜ).Nonempty := by
      rcases hne2 with ⟨x, hxS, hx2⟩
      exact ⟨x, hxS, Set.disjoint_right.mp hCarrierDisj hx2⟩
    have hMeet2 : (annSurfCarrier S ∩ (annSurfCarrier S₂)ᶜ).Nonempty := by
      rcases hNonemptyF1 with ⟨x, hxS, hx1⟩
      exact ⟨x, hxS, Set.disjoint_left.mp hCarrierDisj hx1⟩
    obtain ⟨z, hzS, hz1c, hz2c⟩ :=
      hConn (annSurfCarrier S₁)ᶜ (annSurfCarrier S₂)ᶜ
        (hClosedCarrier S₁).isOpen_compl (hClosedCarrier S₂).isOpen_compl
        hSubCompl hMeet1 hMeet2
    rw [hCarrierUnion] at hzS
    rcases hzS with hz1 | hz2
    · exact hz1c hz1
    · exact hz2c hz2
  have hConnAll : ∀ u w : Fin n, ConnIdx u w := by
    have hv0_all : ∀ u : Fin n, ConnIdx v₀ u := by
      intro u
      rw [← hinR_vOf]
      have hu_mem : vOf u ∈ V := List.getElem_mem u.isLt
      dsimp only [V, annSurfVerts] at hu_mem
      rcases List.mem_flatMap.mp ((@List.mem_dedup R3 (Classical.decEq R3) _ _).mp hu_mem) with
        ⟨t, ht, hut⟩
      have hu_tri : vOf u ∈ annTriSet t := by
        apply subset_convexHull ℝ
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hut
        simpa using hut
      have hr_t1 : inR t.1 := by
        by_contra hnr
        apply hEmptyF2
        refine ⟨vOf u, ⟨t, ht, hu_tri⟩, ⟨t, ?_, hu_tri⟩⟩
        simp only [S₂, List.mem_filter, decide_eq_true_eq]
        exact ⟨ht, hnr⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hut
      rcases hut with h1 | h2 | h3
      · exact h1.symm ▸ hr_t1
      · exact h2.symm ▸ (hTriInR t ht).1.mp hr_t1
      · exact h3.symm ▸ (hTriInR t ht).2.mp hr_t1
    intro u w
    exact Relation.ReflTransGen.trans (hConn_symm (hv0_all u)) (hv0_all w)

  
  
  
  let partial1 : (↥E → ℚ) →ₗ[ℚ] (Fin n → ℚ) := {
    toFun := fun c v =>
      (∑ e : ↥E, if e.1.2 = v then c e else 0) -
      (∑ e : ↥E, if e.1.1 = v then c e else 0)
    map_add' := fun c₁ c₂ => by
      ext v
      simp only [Pi.add_apply]
      have h1 : (∑ e : ↥E, if e.1.2 = v then c₁ e + c₂ e else 0) =
          (∑ e : ↥E, if e.1.2 = v then c₁ e else 0) +
          (∑ e : ↥E, if e.1.2 = v then c₂ e else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs <;> ring
      have h2 : (∑ e : ↥E, if e.1.1 = v then c₁ e + c₂ e else 0) =
          (∑ e : ↥E, if e.1.1 = v then c₁ e else 0) +
          (∑ e : ↥E, if e.1.1 = v then c₂ e else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs <;> ring
      rw [h1, h2]
      ring
    map_smul' := fun r c => by
      ext v
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      have h1 : (∑ e : ↥E, if e.1.2 = v then r * c e else 0) =
          r * (∑ e : ↥E, if e.1.2 = v then c e else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs <;> ring
      have h2 : (∑ e : ↥E, if e.1.1 = v then r * c e else 0) =
          r * (∑ e : ↥E, if e.1.1 = v then c e else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs <;> ring
      rw [h1, h2]
      ring
  }
  let sumV : (Fin n → ℚ) →ₗ[ℚ] ℚ := {
    toFun := fun f => ∑ v : Fin n, f v
    map_add' := fun f g => Finset.sum_add_distrib
    map_smul' := fun r f => by
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
  }
  have hRangeSumV : LinearMap.range sumV = ⊤ := by
    rw [eq_top_iff]
    intro q _
    refine ⟨Pi.single v₀ q, ?_⟩
    change ∑ v : Fin n, (Pi.single v₀ q : Fin n → ℚ) v = q
    rw [Finset.sum_eq_single v₀]
    · simp
    · intro v _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ v₀) h
  have hKerSumV_dim : Module.finrank ℚ ↥(LinearMap.ker sumV) = n - 1 := by
    have htop : Module.finrank ℚ ↥(⊤ : Submodule ℚ ℚ) = 1 := by
      rw [finrank_top, Module.finrank_self]
    have hrk := LinearMap.finrank_range_add_finrank_ker sumV
    rw [Module.finrank_fin_fun ℚ, hRangeSumV, htop] at hrk
    omega
  have hRangeLeKer : LinearMap.range partial1 ≤ LinearMap.ker sumV := by
    rintro _ ⟨c, rfl⟩
    rw [LinearMap.mem_ker]
    change ∑ v : Fin n,
      ((∑ e : ↥E, if e.1.2 = v then c e else 0) -
       (∑ e : ↥E, if e.1.1 = v then c e else 0)) = 0
    rw [Finset.sum_sub_distrib, Finset.sum_comm,
        Finset.sum_comm (f := fun v (e : ↥E) => if e.1.1 = v then c e else 0)]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sub_self]
  have hKerPartial1_dim : S.length + 3 ≤ Module.finrank ℚ ↥(LinearMap.ker partial1) := by
    have hle_range : Module.finrank ℚ ↥(LinearMap.range partial1) ≤ n - 1 := by
      rw [← hKerSumV_dim]
      exact Submodule.finrank_mono hRangeLeKer
    have hrk := LinearMap.finrank_range_add_finrank_ker partial1
    rw [Module.finrank_fintype_fun_eq_card ℚ, Fintype.card_coe] at hrk
    omega
  
  let IsBalInt : (↥E → ℤ) → Prop := fun z =>
    ∀ v : Fin n,
      (∑ e : ↥E, if e.1.2 = v then z e else 0) -
      (∑ e : ↥E, if e.1.1 = v then z e else 0) = 0
  have hIntPeriod : ∀ (δ : ↥E → ℝ) (ψ : Fin n → AddCircle (1 : ℝ)),
      (∀ e : ↥E, (QuotientAddGroup.mk (δ e) : AddCircle (1 : ℝ)) = ψ e.1.2 - ψ e.1.1) →
      ∀ z : ↥E → ℤ, IsBalInt z → ∃ m : ℤ, ∑ e : ↥E, (z e : ℝ) * δ e = (m : ℝ) := by
    intro δ ψ hδ z hz
    let π₁ : ℝ →+ AddCircle (1 : ℝ) := QuotientAddGroup.mk' _
    have hzero : (QuotientAddGroup.mk (∑ e : ↥E, (z e : ℝ) * δ e) : AddCircle (1 : ℝ)) = 0 := by
      change π₁ (∑ e : ↥E, (z e : ℝ) * δ e) = 0
      rw [map_sum]
      have hterm : ∀ e : ↥E, π₁ ((z e : ℝ) * δ e) = z e • (ψ e.1.2 - ψ e.1.1) := by
        intro e
        rw [← zsmul_eq_mul, map_zsmul]
        change z e • (QuotientAddGroup.mk (δ e) : AddCircle (1 : ℝ)) = _
        rw [hδ e]
      simp_rw [hterm, zsmul_sub]
      rw [Finset.sum_sub_distrib]
      have hsum2 : (∑ e : ↥E, z e • ψ e.1.2) =
          ∑ v : Fin n, (∑ e : ↥E, if e.1.2 = v then z e else 0) • ψ v := by
        have hexp : ∀ e : ↥E,
            z e • ψ e.1.2 = ∑ v : Fin n, (if e.1.2 = v then z e else 0) • ψ v := by
          intro e
          rw [Finset.sum_eq_single e.1.2]
          · simp
          · intro v _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hexp]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_smul]
      have hsum1 : (∑ e : ↥E, z e • ψ e.1.1) =
          ∑ v : Fin n, (∑ e : ↥E, if e.1.1 = v then z e else 0) • ψ v := by
        have hexp : ∀ e : ↥E,
            z e • ψ e.1.1 = ∑ v : Fin n, (if e.1.1 = v then z e else 0) • ψ v := by
          intro e
          rw [Finset.sum_eq_single e.1.1]
          · simp
          · intro v _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hexp]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_smul]
      rw [hsum2, hsum1]
      refine sub_eq_zero.mpr (Finset.sum_congr rfl fun v _ => ?_)
      rw [sub_eq_zero.mp (hz v)]
    rw [AddCircle.coe_eq_zero_iff] at hzero
    obtain ⟨m, hm⟩ := hzero
    exact ⟨m, by simpa using hm.symm⟩
  
  have hClearDenom : ∀ c : ↥E → ℚ,
      ∃ (D : ℕ) (z : ↥E → ℤ), 0 < D ∧ ∀ e : ↥E, (z e : ℚ) = (D : ℚ) * c e := by
    intro c
    let D : ℕ := ∏ e : ↥E, (c e).den
    have hD_pos : 0 < D := Finset.prod_pos fun e _ => Rat.den_pos (c e)
    let P_fn : ↥E → ℕ := fun e => ∏ e' ∈ Finset.univ.erase e, (c e').den
    let z : ↥E → ℤ := fun e => (c e).num * (P_fn e : ℤ)
    refine ⟨D, z, hD_pos, fun e => ?_⟩
    have hprod : (c e).den * P_fn e = D :=
      Finset.mul_prod_erase Finset.univ (fun e' => (c e').den) (Finset.mem_univ e)
    have hprod_q : ((c e).den : ℚ) * (P_fn e : ℚ) = (D : ℚ) := by exact_mod_cast hprod
    dsimp only [z]
    push_cast
    calc ((c e).num : ℚ) * (P_fn e : ℚ)
        = (↑(c e).den * c e) * (P_fn e : ℚ) := by rw [Rat.den_mul_eq_num]
      _ = (((c e).den : ℚ) * (P_fn e : ℚ)) * c e := by ring
      _ = (D : ℚ) * c e := by rw [hprod_q]
  let Δ : ↥E → ℝ × ℝ := fun e => δθ (vOf e.1.1, vOf e.1.2)
  have hMod1_E : ∀ e : ↥E,
      (QuotientAddGroup.mk (Δ e).1 : AddCircle (1 : ℝ)) =
        (ψ_ang (vOf e.1.2)).1 - (ψ_ang (vOf e.1.1)).1 ∧
      (QuotientAddGroup.mk (Δ e).2 : AddCircle (1 : ℝ)) =
        (ψ_ang (vOf e.1.2)).2 - (ψ_ang (vOf e.1.1)).2 := by
    intro e
    have he_undir : IsSurfUndirEdge S (vOf e.1.1, vOf e.1.2) :=
      ((hMemE_iff e.1).mp e.2).2
    have hEq := hMod1 (vOf e.1.1) (vOf e.1.2) he_undir
    exact ⟨congrArg Prod.fst hEq, congrArg Prod.snd hEq⟩
  have hBalOfKer : ∀ (c : ↥E → ℚ) (D : ℕ) (z : ↥E → ℤ),
      c ∈ LinearMap.ker partial1 →
      (∀ e : ↥E, (z e : ℚ) = (D : ℚ) * c e) →
      IsBalInt z := by
    intro c D z hc hzc v
    apply Int.cast_injective (α := ℚ)
    push_cast
    have h1 : (∑ e : ↥E, (if e.1.2 = v then z e else 0 : ℤ) : ℚ) =
        (D : ℚ) * (∑ e : ↥E, if e.1.2 = v then c e else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs with hv
      · exact hzc e
      · simp
    have h2 : (∑ e : ↥E, (if e.1.1 = v then z e else 0 : ℤ) : ℚ) =
        (D : ℚ) * (∑ e : ↥E, if e.1.1 = v then c e else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs with hv
      · exact hzc e
      · simp
    have hc_v : (∑ e : ↥E, if e.1.2 = v then c e else 0) -
        (∑ e : ↥E, if e.1.1 = v then c e else 0) = 0 := by
      have hker := LinearMap.mem_ker.mp hc
      exact congrFun hker v
    calc (∑ x : ↥E, if x.1.2 = v then (z x : ℚ) else 0) -
         (∑ x : ↥E, if x.1.1 = v then (z x : ℚ) else 0)
        = (∑ e : ↥E, ((if e.1.2 = v then z e else 0 : ℤ) : ℚ)) -
          (∑ e : ↥E, ((if e.1.1 = v then z e else 0 : ℤ) : ℚ)) := by
            congr 1 <;> (refine Finset.sum_congr rfl fun e _ => ?_; split_ifs <;> simp)
      _ = (D : ℚ) * ((∑ e : ↥E, if e.1.2 = v then c e else 0) -
                     (∑ e : ↥E, if e.1.1 = v then c e else 0)) := by
            rw [h1, h2]; ring
      _ = 0 := by rw [hc_v, mul_zero]
  have hRatWinding : ∀ c : ↥(LinearMap.ker partial1),
      ∃ q : ℚ × ℚ,
        (q.1 : ℝ) = ∑ e : ↥E, (c.1 e : ℝ) * (Δ e).1 ∧
        (q.2 : ℝ) = ∑ e : ↥E, (c.1 e : ℝ) * (Δ e).2 := by
    intro c
    obtain ⟨D, z, hD_pos, hzc⟩ := hClearDenom c.1
    have hz_bal : IsBalInt z := hBalOfKer c.1 D z c.2 hzc
    obtain ⟨m₁, hm₁⟩ := hIntPeriod (fun e => (Δ e).1) (fun v => (ψ_ang (vOf v)).1)
      (fun e => (hMod1_E e).1) z hz_bal
    obtain ⟨m₂, hm₂⟩ := hIntPeriod (fun e => (Δ e).2) (fun v => (ψ_ang (vOf v)).2)
      (fun e => (hMod1_E e).2) z hz_bal
    have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hD_pos)
    have hz_real : ∀ e : ↥E, (z e : ℝ) = (D : ℝ) * (c.1 e : ℝ) := by
      intro e
      have hq : ((z e : ℚ) : ℝ) = (((D : ℚ) * c.1 e : ℚ) : ℝ) := congrArg Rat.cast (hzc e)
      simpa using hq
    refine ⟨((m₁ : ℚ) / (D : ℚ), (m₂ : ℚ) / (D : ℚ)), ?_, ?_⟩
    · simp only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
      rw [div_eq_iff hD_ne, ← hm₁, Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [hz_real e]
      ring
    · simp only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
      rw [div_eq_iff hD_ne, ← hm₂, Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [hz_real e]
      ring
  let wFun : ↥(LinearMap.ker partial1) → ℚ × ℚ := fun c => Classical.choose (hRatWinding c)
  have hwSpec : ∀ c : ↥(LinearMap.ker partial1),
      ((wFun c).1 : ℝ) = ∑ e : ↥E, (c.1 e : ℝ) * (Δ e).1 ∧
      ((wFun c).2 : ℝ) = ∑ e : ↥E, (c.1 e : ℝ) * (Δ e).2 :=
    fun c => Classical.choose_spec (hRatWinding c)
  let wMap : ↥(LinearMap.ker partial1) →ₗ[ℚ] (ℚ × ℚ) := {
    toFun := wFun
    map_add' := fun c₁ c₂ => by
      ext
      · apply Rat.cast_injective (α := ℝ)
        simp only [Prod.fst_add, Rat.cast_add, (hwSpec _).1, Submodule.coe_add, Pi.add_apply,
          Rat.cast_add, add_mul, Finset.sum_add_distrib]
      · apply Rat.cast_injective (α := ℝ)
        simp only [Prod.snd_add, Rat.cast_add, (hwSpec _).2, Submodule.coe_add, Pi.add_apply,
          Rat.cast_add, add_mul, Finset.sum_add_distrib]
    map_smul' := fun r c => by
      ext
      · apply Rat.cast_injective (α := ℝ)
        simp only [Prod.smul_fst, smul_eq_mul, RingHom.id_apply, Rat.cast_mul, (hwSpec _).1,
          Submodule.coe_smul, Pi.smul_apply, mul_assoc, Finset.mul_sum]
      · apply Rat.cast_injective (α := ℝ)
        simp only [Prod.smul_snd, smul_eq_mul, RingHom.id_apply, Rat.cast_mul, (hwSpec _).2,
          Submodule.coe_smul, Pi.smul_apply, mul_assoc, Finset.mul_sum]
  }
  have hKerW_dim : S.length + 1 ≤ Module.finrank ℚ ↥(LinearMap.ker wMap) := by
    have hrk := LinearMap.finrank_range_add_finrank_ker wMap
    have hle : Module.finrank ℚ ↥(LinearMap.range wMap) ≤ 2 := by
      calc Module.finrank ℚ ↥(LinearMap.range wMap)
          ≤ Module.finrank ℚ (ℚ × ℚ) := Submodule.finrank_le (LinearMap.range wMap)
        _ = 2 := by rw [Module.finrank_prod, Module.finrank_self]
    omega
  let K₀ : Submodule ℚ (↥E → ℚ) :=
    Submodule.map (LinearMap.ker partial1).subtype (LinearMap.ker wMap)
  have hK₀_dim : S.length + 1 ≤ Module.finrank ℚ ↥K₀ := by
    rw [Submodule.finrank_map_subtype_eq]
    exact hKerW_dim
  let B_gen : Fin S.length → (↥E → ℚ) :=
    fun k e => triBdry1 (S[k.val]'k.isLt) (vOf e.1.1, vOf e.1.2)
  let B_span : Submodule ℚ (↥E → ℚ) := Submodule.span ℚ (Set.range B_gen)
  let partial2 : (Fin S.length → ℚ) →ₗ[ℚ] (↥E → ℚ) := {
    toFun := fun g => ∑ k : Fin S.length, g k • B_gen k
    map_add' := fun g₁ g₂ => by
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    map_smul' := fun r g => by
      simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]
  }
  have hBspan_dim : Module.finrank ℚ ↥B_span ≤ S.length := by
    have hSubRange : B_span ≤ LinearMap.range partial2 := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      refine ⟨Pi.single k 1, ?_⟩
      change ∑ j : Fin S.length, (Pi.single k (1 : ℚ) : Fin S.length → ℚ) j • B_gen j = B_gen k
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ k) h
    calc Module.finrank ℚ ↥B_span
        ≤ Module.finrank ℚ ↥(LinearMap.range partial2) := Submodule.finrank_mono hSubRange
      _ ≤ Module.finrank ℚ (Fin S.length → ℚ) := LinearMap.finrank_range_le partial2
      _ = S.length := Module.finrank_fin_fun ℚ
  have hNotLe : ¬ (K₀ ≤ B_span) := by
    intro hle
    have hdim := Submodule.finrank_mono hle
    omega
  obtain ⟨c₀, hc₀_K₀, hc₀_not_B⟩ := IsConcreteLE.not_le_iff_exists.mp hNotLe
  rcases hc₀_K₀ with ⟨c₀_sub, hc₀_kerW, rfl⟩
  obtain ⟨D₀, z, hD₀_pos, hzc₀⟩ := hClearDenom c₀_sub.1
  have hz_bal : IsBalInt z := hBalOfKer c₀_sub.1 D₀ z c₀_sub.2 hzc₀
  have hz_not_span : (fun e : ↥E => (z e : ℚ)) ∉ B_span := by
    intro hmem
    have hD₀_qne : (D₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hD₀_pos)
    have hsmul : (D₀ : ℚ)⁻¹ • (fun e : ↥E => (z e : ℚ)) ∈ B_span :=
      B_span.smul_mem (D₀ : ℚ)⁻¹ hmem
    have heq : (D₀ : ℚ)⁻¹ • (fun e : ↥E => (z e : ℚ)) = c₀_sub.1 := by
      ext e
      simp only [Pi.smul_apply, smul_eq_mul, hzc₀ e]
      exact inv_mul_cancel_left₀ hD₀_qne (c₀_sub.1 e)
    rw [heq] at hsmul
    exact hc₀_not_B hsmul
  have hz_ne : z ≠ 0 := by
    intro hz0
    apply hz_not_span
    have h0 : (fun e : ↥E => (z e : ℚ)) = 0 := by ext e; simp [hz0]
    rw [h0]
    exact B_span.zero_mem
  have hw0 : wFun c₀_sub = (0, 0) := LinearMap.mem_ker.mp hc₀_kerW
  have hz_real : ∀ e : ↥E, (z e : ℝ) = (D₀ : ℝ) * (c₀_sub.1 e : ℝ) := by
    intro e
    have hq : ((z e : ℚ) : ℝ) = (((D₀ : ℚ) * c₀_sub.1 e : ℚ) : ℝ) := congrArg Rat.cast (hzc₀ e)
    simpa using hq
  have hz_sum1 : ∑ e : ↥E, (z e : ℝ) * (Δ e).1 = 0 := by
    have hs0 : ∑ e : ↥E, (c₀_sub.1 e : ℝ) * (Δ e).1 = 0 := by
      have h := (hwSpec c₀_sub).1
      rw [hw0] at h
      simpa using h.symm
    calc ∑ e : ↥E, (z e : ℝ) * (Δ e).1
        = ∑ e : ↥E, (D₀ : ℝ) * ((c₀_sub.1 e : ℝ) * (Δ e).1) := by
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [hz_real e, mul_assoc]
      _ = (D₀ : ℝ) * (∑ e : ↥E, (c₀_sub.1 e : ℝ) * (Δ e).1) := (Finset.mul_sum _ _ _).symm
      _ = 0 := by rw [hs0, mul_zero]
  have hz_sum2 : ∑ e : ↥E, (z e : ℝ) * (Δ e).2 = 0 := by
    have hs0 : ∑ e : ↥E, (c₀_sub.1 e : ℝ) * (Δ e).2 = 0 := by
      have h := (hwSpec c₀_sub).2
      rw [hw0] at h
      simpa using h.symm
    calc ∑ e : ↥E, (z e : ℝ) * (Δ e).2
        = ∑ e : ↥E, (D₀ : ℝ) * ((c₀_sub.1 e : ℝ) * (Δ e).2) := by
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [hz_real e, mul_assoc]
      _ = (D₀ : ℝ) * (∑ e : ↥E, (c₀_sub.1 e : ℝ) * (Δ e).2) := (Finset.mul_sum _ _ _).symm
      _ = 0 := by rw [hs0, mul_zero]

  
  
  
  let stepSign : Fin n × Fin n → ↥E → ℤ := fun p e =>
    (if p = e.1 then (1 : ℤ) else 0) - (if p = (e.1.2, e.1.1) then (1 : ℤ) else 0)
  let walkCoeff : List (Fin n × Fin n) → ↥E → ℤ := fun W e =>
    (W.map fun p => stepSign p e).sum
  let flowZ : (↥E → ℤ) → Fin n → Fin n → ℤ := fun z' a b =>
    ∑ e : ↥E, stepSign (a, b) e * z' e
  have hStepSign_swap : ∀ (p : Fin n × Fin n) (e : ↥E),
      stepSign p.swap e = -stepSign p e := by
    rintro ⟨a, b⟩ ⟨⟨i, j⟩, _⟩
    dsimp only [stepSign, Prod.swap]
    have hs1 : ((b, a) = (i, j)) ↔ ((a, b) = (j, i)) := by
      simp only [Prod.mk.injEq]; exact and_comm
    have hs2 : ((b, a) = (j, i)) ↔ ((a, b) = (i, j)) := by
      simp only [Prod.mk.injEq]; exact and_comm
    have ht1 : (if (b, a) = (i, j) then (1 : ℤ) else 0) = if (a, b) = (j, i) then 1 else 0 := by
      split_ifs with c1 c2 c2
      · rfl
      · exact absurd (hs1.mp c1) c2
      · exact absurd (hs1.mpr c2) c1
      · rfl
    have ht2 : (if (b, a) = (j, i) then (1 : ℤ) else 0) = if (a, b) = (i, j) then 1 else 0 := by
      split_ifs with c1 c2 c2
      · rfl
      · exact absurd (hs2.mp c1) c2
      · exact absurd (hs2.mpr c2) c1
      · rfl
    rw [ht1, ht2]
    omega
  have hFlow_swap : ∀ (z' : ↥E → ℤ) (a b : Fin n), flowZ z' b a = -flowZ z' a b := by
    intro z' a b
    dsimp only [flowZ]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hs := hStepSign_swap (a, b) e
    dsimp only [Prod.swap] at hs
    rw [hs, neg_mul]
  have hStepSign_self : ∀ e : ↥E, stepSign e.1 e = 1 := by
    intro e
    have hlt : e.1.1 < e.1.2 := ((hMemE_iff e.1).mp e.2).1
    have hne : e.1 ≠ (e.1.2, e.1.1) := by
      intro h
      have heq : e.1.1 = e.1.2 := congrArg Prod.fst h
      exact ne_of_lt hlt heq
    dsimp only [stepSign]
    simp [hne]
  have hStepSign_eq_zero_of_lt : ∀ (p : Fin n × Fin n) (e : ↥E),
      p.1 < p.2 → p ≠ e.1 → stepSign p e = 0 := by
    intro p e hlt hpne
    have hne_rev : p ≠ (e.1.2, e.1.1) := by
      intro h
      have he_lt : e.1.1 < e.1.2 := ((hMemE_iff e.1).mp e.2).1
      rw [h] at hlt
      exact lt_asymm hlt he_lt
    dsimp only [stepSign]
    simp [hpne, hne_rev]
  have hFlow_edge : ∀ (z' : ↥E → ℤ) (e : ↥E), flowZ z' e.1.1 e.1.2 = z' e := by
    intro z' e
    dsimp only [flowZ]
    rw [Finset.sum_eq_single e]
    · rw [Prod.mk.eta, hStepSign_self e, one_mul]
    · intro e' _ hne
      rw [Prod.mk.eta,
          hStepSign_eq_zero_of_lt e.1 e' ((hMemE_iff e.1).mp e.2).1 (Subtype.coe_ne_coe.mpr hne.symm),
          zero_mul]
    · intro h; exact absurd (Finset.mem_univ e) h
  have hUndir_of_stepSign_ne : ∀ (p : Fin n × Fin n) (e : ↥E),
      stepSign p e ≠ 0 → UndirIdx p.1 p.2 := by
    intro p e hne
    dsimp only [stepSign] at hne
    by_cases h1 : p = e.1
    · exact Or.inl (by simpa [← h1] using e.2)
    · by_cases h2 : p = (e.1.2, e.1.1)
      · refine Or.inr ?_
        have hswap : (p.2, p.1) = e.1 := by rw [h2]
        rw [hswap]
        exact e.2
      · exfalso; simp [h1, h2] at hne
  have hUndir_of_flow_ne : ∀ (z' : ↥E → ℤ) (a b : Fin n),
      flowZ z' a b ≠ 0 → UndirIdx a b := by
    intro z' a b hne
    have hex : ∃ e : ↥E, stepSign (a, b) e ≠ 0 := by
      by_contra! hall
      apply hne
      dsimp only [flowZ]
      simp [hall]
    obtain ⟨e, he⟩ := hex
    exact hUndir_of_stepSign_ne (a, b) e he
  have hFlow_sum : ∀ (z' : ↥E → ℤ) (v : Fin n),
      ∑ u : Fin n, flowZ z' u v =
        (∑ e : ↥E, if e.1.2 = v then z' e else 0) -
        (∑ e : ↥E, if e.1.1 = v then z' e else 0) := by
    intro z' v
    dsimp only [flowZ, stepSign]
    simp_rw [sub_mul]
    have hcomm :
        (∑ u : Fin n, ∑ e : ↥E,
          ((if (u, v) = e.1 then (1 : ℤ) else 0) * z' e -
           (if (u, v) = (e.1.2, e.1.1) then (1 : ℤ) else 0) * z' e)) =
        (∑ e : ↥E, ∑ u : Fin n, (if (u, v) = e.1 then (1 : ℤ) else 0) * z' e) -
        (∑ e : ↥E, ∑ u : Fin n, (if (u, v) = (e.1.2, e.1.1) then (1 : ℤ) else 0) * z' e) := by
      simp_rw [Finset.sum_sub_distrib]
      rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))]
    rw [hcomm]
    congr 1
    · refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs with hv
      · rw [Finset.sum_eq_single e.1.1]
        · have heq : (e.1.1, v) = e.1 := Prod.ext rfl hv.symm
          simp [heq]
        · intro u _ hne
          have hne_p : (u, v) ≠ e.1 := fun h => hne (congrArg Prod.fst h)
          simp [hne_p]
        · intro h; exact absurd (Finset.mem_univ _) h
      · refine Finset.sum_eq_zero fun u _ => ?_
        have hne_p : (u, v) ≠ e.1 := fun h => hv (congrArg Prod.snd h).symm
        simp [hne_p]
    · refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs with hv
      · rw [Finset.sum_eq_single e.1.2]
        · simp [hv]
        · intro u _ hne
          have hne_p : (u, v) ≠ (e.1.2, e.1.1) := fun h => hne (congrArg Prod.fst h)
          simp [hne_p]
        · intro h; exact absurd (Finset.mem_univ _) h
      · refine Finset.sum_eq_zero fun u _ => ?_
        have hne_p : (u, v) ≠ (e.1.2, e.1.1) := fun h => hv (congrArg Prod.snd h).symm
        simp [hne_p]
  
  let isIdxWalk : List (Fin n × Fin n) → Fin n → Fin n → Prop :=
    fun W => List.rec (motive := fun _ => Fin n → Fin n → Prop)
      (fun u w => u = w)
      (fun p _ ih u w => UndirIdx p.1 p.2 ∧ p.1 = u ∧ ih p.2 w)
      W
  have hWalk_append : ∀ (W₁ W₂ : List (Fin n × Fin n)) (a b c : Fin n),
      isIdxWalk W₁ a b → isIdxWalk W₂ b c → isIdxWalk (W₁ ++ W₂) a c := by
    intro W₁
    induction W₁ with
    | nil =>
        intro W₂ a b c h1 h2
        change a = b at h1
        rwa [List.nil_append, h1]
    | cons p rest ih =>
        intro W₂ a b c h1 h2
        rcases h1 with ⟨hp, rfl, hrest⟩
        exact ⟨hp, rfl, ih W₂ p.2 b c hrest h2⟩
  have hWalk_reverseSwap : ∀ (P : List (Fin n × Fin n)) (a b : Fin n),
      isIdxWalk P a b → isIdxWalk (P.reverse.map Prod.swap) b a := by
    intro P
    induction P with
    | nil =>
        intro a b h
        change a = b at h
        exact h.symm
    | cons p rest ih =>
        intro a b h
        rcases h with ⟨hp, rfl, hrest⟩
        simp only [List.reverse_cons, List.map_append, List.map_singleton]
        refine hWalk_append _ _ b p.2 p.1 (ih p.2 b hrest) ?_
        exact ⟨hUndir_symm hp, rfl, rfl⟩
  have hExistsWalk : ∀ u w : Fin n, ∃ P : List (Fin n × Fin n), isIdxWalk P u w := by
    intro u w
    have hc := hConnAll u w
    induction hc with
    | refl => exact ⟨[], rfl⟩
    | @tail b c _ hbc ih =>
        obtain ⟨P, hP⟩ := ih
        exact ⟨P ++ [(b, c)], hWalk_append P [(b, c)] u b c hP ⟨hbc, rfl, rfl⟩⟩
  have hCoeff_append : ∀ (W₁ W₂ : List (Fin n × Fin n)) (e : ↥E),
      walkCoeff (W₁ ++ W₂) e = walkCoeff W₁ e + walkCoeff W₂ e := by
    intro W₁ W₂ e
    simp [walkCoeff, List.map_append, List.sum_append]
  have hCoeff_reverseSwap : ∀ (P : List (Fin n × Fin n)) (e : ↥E),
      walkCoeff (P.reverse.map Prod.swap) e = -walkCoeff P e := by
    intro P e
    induction P with
    | nil => simp [walkCoeff]
    | cons p rest ih =>
        simp only [List.reverse_cons, List.map_append, List.map_singleton, hCoeff_append, ih]
        dsimp only [walkCoeff, List.map, List.sum_cons, List.sum_nil]
        rw [hStepSign_swap p e]
        omega
  have hStep_bdry : ∀ (p : Fin n × Fin n), UndirIdx p.1 p.2 → ∀ v : Fin n,
      (∑ e : ↥E, if e.1.2 = v then stepSign p e else 0) -
      (∑ e : ↥E, if e.1.1 = v then stepSign p e else 0) =
      (if p.2 = v then (1 : ℤ) else 0) - (if p.1 = v then (1 : ℤ) else 0) := by
    intro p hp v
    rcases hp with hpE | hpE'
    · let e₀ : ↥E := ⟨p, hpE⟩
      have h1 : (∑ e : ↥E, if e.1.2 = v then stepSign p e else 0) =
          if p.2 = v then (1 : ℤ) else 0 := by
        rw [Finset.sum_eq_single e₀]
        · have hs : stepSign p e₀ = 1 := hStepSign_self e₀
          rw [hs]
        · intro e _ hne
          rw [hStepSign_eq_zero_of_lt p e ((hMemE_iff p).mp hpE).1
              (fun h => hne (Subtype.ext h.symm))]
          simp
        · intro h; exact absurd (Finset.mem_univ e₀) h
      have h2 : (∑ e : ↥E, if e.1.1 = v then stepSign p e else 0) =
          if p.1 = v then (1 : ℤ) else 0 := by
        rw [Finset.sum_eq_single e₀]
        · have hs : stepSign p e₀ = 1 := hStepSign_self e₀
          rw [hs]
        · intro e _ hne
          rw [hStepSign_eq_zero_of_lt p e ((hMemE_iff p).mp hpE).1
              (fun h => hne (Subtype.ext h.symm))]
          simp
        · intro h; exact absurd (Finset.mem_univ e₀) h
      rw [h1, h2]
    · let e₀ : ↥E := ⟨(p.2, p.1), hpE'⟩
      have hs_p : ∀ e : ↥E, stepSign p e = -stepSign (p.2, p.1) e := by
        intro e
        have hs := hStepSign_swap (p.2, p.1) e
        simpa [Prod.swap] using hs
      have h1 : (∑ e : ↥E, if e.1.2 = v then stepSign p e else 0) =
          if p.1 = v then (-1 : ℤ) else 0 := by
        rw [Finset.sum_eq_single e₀]
        · rw [hs_p e₀, hStepSign_self e₀]
        · intro e _ hne
          rw [hs_p e, hStepSign_eq_zero_of_lt (p.2, p.1) e ((hMemE_iff _).mp hpE').1
              (fun h => hne (Subtype.ext h.symm))]
          simp
        · intro h; exact absurd (Finset.mem_univ e₀) h
      have h2 : (∑ e : ↥E, if e.1.1 = v then stepSign p e else 0) =
          if p.2 = v then (-1 : ℤ) else 0 := by
        rw [Finset.sum_eq_single e₀]
        · rw [hs_p e₀, hStepSign_self e₀]
        · intro e _ hne
          rw [hs_p e, hStepSign_eq_zero_of_lt (p.2, p.1) e ((hMemE_iff _).mp hpE').1
              (fun h => hne (Subtype.ext h.symm))]
          simp
        · intro h; exact absurd (Finset.mem_univ e₀) h
      rw [h1, h2]
      split_ifs <;> omega
  have hWalk_bdry : ∀ (W : List (Fin n × Fin n)) (a b v : Fin n),
      isIdxWalk W a b →
      (∑ e : ↥E, if e.1.2 = v then walkCoeff W e else 0) -
      (∑ e : ↥E, if e.1.1 = v then walkCoeff W e else 0) =
      (if b = v then (1 : ℤ) else 0) - (if a = v then (1 : ℤ) else 0) := by
    intro W
    induction W with
    | nil =>
        intro a b v h
        change a = b at h
        subst h
        simp [walkCoeff]
    | cons p rest ih =>
        intro a b v h
        rcases h with ⟨hp, rfl, hrest⟩
        have hcons : ∀ e : ↥E, walkCoeff (p :: rest) e = stepSign p e + walkCoeff rest e :=
          fun _ => rfl
        have hs1 : (∑ e : ↥E, if e.1.2 = v then walkCoeff (p :: rest) e else 0) =
            (∑ e : ↥E, if e.1.2 = v then stepSign p e else 0) +
            (∑ e : ↥E, if e.1.2 = v then walkCoeff rest e else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [hcons e]; split_ifs <;> omega
        have hs2 : (∑ e : ↥E, if e.1.1 = v then walkCoeff (p :: rest) e else 0) =
            (∑ e : ↥E, if e.1.1 = v then stepSign p e else 0) +
            (∑ e : ↥E, if e.1.1 = v then walkCoeff rest e else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [hcons e]; split_ifs <;> omega
        have hstep := hStep_bdry p hp v
        have hih := ih p.2 b v hrest
        omega
  
  have hPeelCycle : ∀ z' : ↥E → ℤ, IsBalInt z' → z' ≠ 0 →
      ∃ (x : Fin n) (C : List (Fin n × Fin n)),
        isIdxWalk C x x ∧
        IsBalInt (fun e => z' e - walkCoeff C e) ∧
        (∑ e : ↥E, (z' e - walkCoeff C e).natAbs) < ∑ e : ↥E, (z' e).natAbs := by
    intro z' hz'_bal hz'_ne
    have hNext : ∀ v : Fin n, (∃ u : Fin n, 0 < flowZ z' u v) → ∃ w : Fin n, 0 < flowZ z' v w := by
      intro v ⟨u₀, hu₀⟩
      by_contra! hle
      have hnonneg : ∀ u ∈ (Finset.univ : Finset (Fin n)), 0 ≤ flowZ z' u v := by
        intro u _
        have h := hle u
        rw [hFlow_swap z' u v] at h
        omega
      have hle_sum : flowZ z' u₀ v ≤ ∑ u : Fin n, flowZ z' u v :=
        Finset.single_le_sum hnonneg (Finset.mem_univ u₀)
      rw [hFlow_sum z' v, hz'_bal v] at hle_sum
      omega
    have hStart : ∃ p₀ : Fin n × Fin n, 0 < flowZ z' p₀.1 p₀.2 := by
      have hex_e : ∃ e₀ : ↥E, z' e₀ ≠ 0 := by
        by_contra! hall
        exact hz'_ne (funext hall)
      obtain ⟨e₀, he₀⟩ := hex_e
      rcases lt_or_gt_of_ne he₀ with hneg | hpos
      · refine ⟨(e₀.1.2, e₀.1.1), ?_⟩
        rw [hFlow_swap, hFlow_edge]
        omega
      · refine ⟨(e₀.1.1, e₀.1.2), ?_⟩
        rw [hFlow_edge]
        exact hpos
    obtain ⟨⟨a₀, b₀⟩, hab₀⟩ := hStart
    let stepSeq : ℕ → {p : Fin n × Fin n // 0 < flowZ z' p.1 p.2} :=
      Nat.rec ⟨(a₀, b₀), hab₀⟩ (fun _ cur =>
        ⟨(cur.1.2, Classical.choose (hNext cur.1.2 ⟨cur.1.1, cur.2⟩)),
         Classical.choose_spec (hNext cur.1.2 ⟨cur.1.1, cur.2⟩)⟩)
    let uSeq : ℕ → Fin n := fun k => (stepSeq k).1.1
    have hStepSeq_eq : ∀ k : ℕ, (stepSeq k).1 = (uSeq k, uSeq (k + 1)) := fun _ => rfl
    have hFlowPos : ∀ k : ℕ, 0 < flowZ z' (uSeq k) (uSeq (k + 1)) := by
      intro k
      have h := (stepSeq k).2
      rwa [hStepSeq_eq k] at h
    have hRepExists : ∃ q : ℕ, ∃ p < q, uSeq p = uSeq q := by
      have hcard : Fintype.card (Fin n) < Fintype.card (Fin (n + 1)) := by simp
      obtain ⟨i, j, hij, heq⟩ :=
        Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (n + 1) => uSeq i.val) hcard
      have hij_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
      rcases lt_or_gt_of_ne hij_val with hlt | hgt
      · exact ⟨j.val, i.val, hlt, heq⟩
      · exact ⟨i.val, j.val, hgt, heq.symm⟩
    let q : ℕ := Nat.find hRepExists
    obtain ⟨p, hpq, hp_eq⟩ := Nat.find_spec hRepExists
    have hDistinct : ∀ {i j : ℕ}, i < j → j < q → uSeq i ≠ uSeq j := by
      intro i j hij hjq heq
      exact Nat.find_min hRepExists hjq ⟨i, hij, heq⟩
    let segWalk : ℕ → List (Fin n × Fin n) := fun m =>
      (List.range m).map (fun r => (uSeq (p + r), uSeq (p + r + 1)))
    have hSegWalk : ∀ m : ℕ, isIdxWalk (segWalk m) (uSeq p) (uSeq (p + m)) := by
      intro m
      induction m with
      | zero => simp [segWalk, isIdxWalk]
      | succ m ih =>
          have hsucc : segWalk (m + 1) = segWalk m ++ [(uSeq (p + m), uSeq (p + m + 1))] := by
            simp [segWalk, List.range_succ, Nat.add_assoc]
          rw [hsucc]
          refine hWalk_append _ _ (uSeq p) (uSeq (p + m)) (uSeq (p + (m + 1))) ih ?_
          have hundir : UndirIdx (uSeq (p + m)) (uSeq (p + m + 1)) :=
            hUndir_of_flow_ne z' _ _ (ne_of_gt (hFlowPos (p + m)))
          exact ⟨hundir, rfl, by rw [Nat.add_assoc]⟩
    let C : List (Fin n × Fin n) := segWalk (q - p)
    have hWalkC : isIdxWalk C (uSeq p) (uSeq p) := by
      have hw := hSegWalk (q - p)
      have hpq_add : p + (q - p) = q := Nat.add_sub_of_le (le_of_lt hpq)
      rwa [hpq_add, ← hp_eq] at hw
    have hBalDiff : IsBalInt (fun e => z' e - walkCoeff C e) := by
      intro v
      have hbdryC := hWalk_bdry C (uSeq p) (uSeq p) v hWalkC
      rw [sub_self] at hbdryC
      have hs1 : (∑ e : ↥E, if e.1.2 = v then z' e - walkCoeff C e else 0) =
          (∑ e : ↥E, if e.1.2 = v then z' e else 0) -
          (∑ e : ↥E, if e.1.2 = v then walkCoeff C e else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs <;> omega
      have hs2 : (∑ e : ↥E, if e.1.1 = v then z' e - walkCoeff C e else 0) =
          (∑ e : ↥E, if e.1.1 = v then z' e else 0) -
          (∑ e : ↥E, if e.1.1 = v then walkCoeff C e else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs <;> omega
      have hzb := hz'_bal v
      dsimp only
      rw [hs1, hs2]
      omega
    have hCoeffC_sum : ∀ e : ↥E,
        walkCoeff C e = ∑ r ∈ Finset.range (q - p), stepSign (uSeq (p + r), uSeq (p + r + 1)) e := by
      intro e
      have hgen : ∀ m : ℕ,
          walkCoeff (segWalk m) e =
            ∑ r ∈ Finset.range m, stepSign (uSeq (p + r), uSeq (p + r + 1)) e := by
        intro m
        induction m with
        | zero => simp [segWalk, walkCoeff]
        | succ m ih =>
            have hsucc : segWalk (m + 1) = segWalk m ++ [(uSeq (p + m), uSeq (p + m + 1))] := by
              simp [segWalk, List.range_succ, Nat.add_assoc]
            rw [hsucc, hCoeff_append, ih, Finset.sum_range_succ]
            simp [walkCoeff]
      exact hgen (q - p)
    have hAtMostOne : ∀ (e : ↥E) {r₁ r₂ : ℕ},
        r₁ < q - p → r₂ < q - p →
        stepSign (uSeq (p + r₁), uSeq (p + r₁ + 1)) e ≠ 0 →
        stepSign (uSeq (p + r₂), uSeq (p + r₂ + 1)) e ≠ 0 →
        r₁ = r₂ := by
      intro e r₁ r₂ hr₁ hr₂ hs₁ hs₂
      by_contra hne
      have hpair : ∀ {r : ℕ}, stepSign (uSeq (p + r), uSeq (p + r + 1)) e ≠ 0 →
          (uSeq (p + r), uSeq (p + r + 1)) = e.1 ∨
          (uSeq (p + r), uSeq (p + r + 1)) = (e.1.2, e.1.1) := by
        intro r hsr
        dsimp only [stepSign] at hsr
        by_cases h1 : (uSeq (p + r), uSeq (p + r + 1)) = e.1
        · exact Or.inl h1
        · by_cases h2 : (uSeq (p + r), uSeq (p + r + 1)) = (e.1.2, e.1.1)
          · exact Or.inr h2
          · exfalso; simp [h1, h2] at hsr
      have hSameOrOpp :
          uSeq (p + r₁) = uSeq (p + r₂) ∨
          (uSeq (p + r₁) = uSeq (p + r₂ + 1) ∧ uSeq (p + r₁ + 1) = uSeq (p + r₂)) := by
        rcases hpair hs₁ with h1 | h1 <;> rcases hpair hs₂ with h2 | h2
        · left; exact congrArg Prod.fst (h1.trans h2.symm)
        · right
          exact ⟨(congrArg Prod.fst h1).trans (congrArg Prod.snd h2).symm,
                 (congrArg Prod.snd h1).trans (congrArg Prod.fst h2).symm⟩
        · right
          exact ⟨(congrArg Prod.fst h1).trans (congrArg Prod.snd h2).symm,
                 (congrArg Prod.snd h1).trans (congrArg Prod.fst h2).symm⟩
        · left; exact congrArg Prod.fst (h1.trans h2.symm)
      rcases hSameOrOpp with hSame | ⟨hOpp1, hOpp2⟩
      · rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hDistinct (by omega : p + r₁ < p + r₂) (by omega : p + r₂ < q) hSame
        · exact hDistinct (by omega : p + r₂ < p + r₁) (by omega : p + r₁ < q) hSame.symm
      · have hf1 := hFlowPos (p + r₁)
        have hf2 := hFlowPos (p + r₂)
        rw [← hOpp2, ← hOpp1, hFlow_swap] at hf2
        omega
    have hStepDrop : ∀ (e : ↥E) (r₀ : ℕ), r₀ < q - p →
        stepSign (uSeq (p + r₀), uSeq (p + r₀ + 1)) e ≠ 0 →
        (z' e - walkCoeff C e).natAbs < (z' e).natAbs := by
      intro e r₀ hr₀ hsr₀
      have hsingle : walkCoeff C e = stepSign (uSeq (p + r₀), uSeq (p + r₀ + 1)) e := by
        rw [hCoeffC_sum e, Finset.sum_eq_single r₀]
        · intro r hr hne
          by_contra hsr
          exact hne (hAtMostOne e (Finset.mem_range.mp hr) hr₀ hsr hsr₀)
        · intro h; exact absurd (Finset.mem_range.mpr hr₀) h
      rw [hsingle]
      have hfpos := hFlowPos (p + r₀)
      by_cases h1 : (uSeq (p + r₀), uSeq (p + r₀ + 1)) = e.1
      · have hs_eq : stepSign (uSeq (p + r₀), uSeq (p + r₀ + 1)) e = 1 := by
          rw [h1]; exact hStepSign_self e
        have hz_pos : 0 < z' e := by
          have he1 : uSeq (p + r₀) = e.1.1 := congrArg Prod.fst h1
          have he2 : uSeq (p + r₀ + 1) = e.1.2 := congrArg Prod.snd h1
          rw [he1, he2, hFlow_edge] at hfpos
          exact hfpos
        rw [hs_eq]
        omega
      · have h2 : (uSeq (p + r₀), uSeq (p + r₀ + 1)) = (e.1.2, e.1.1) := by
          by_contra hn2
          dsimp only [stepSign] at hsr₀
          simp [h1, hn2] at hsr₀
        have hs_eq : stepSign (uSeq (p + r₀), uSeq (p + r₀ + 1)) e = -1 := by
          have hsw := hStepSign_swap e.1 e
          dsimp only [Prod.swap] at hsw
          rw [h2, hsw, hStepSign_self e]
        have hz_neg : z' e < 0 := by
          have he1 : uSeq (p + r₀) = e.1.2 := congrArg Prod.fst h2
          have he2 : uSeq (p + r₀ + 1) = e.1.1 := congrArg Prod.snd h2
          rw [he1, he2, hFlow_swap, hFlow_edge] at hfpos
          omega
        rw [hs_eq]
        omega
    have hLeAll : ∀ e ∈ (Finset.univ : Finset ↥E),
        (z' e - walkCoeff C e).natAbs ≤ (z' e).natAbs := by
      intro e _
      by_cases hex : ∃ r₀ : ℕ, r₀ < q - p ∧ stepSign (uSeq (p + r₀), uSeq (p + r₀ + 1)) e ≠ 0
      · obtain ⟨r₀, hr₀, hsr₀⟩ := hex
        exact le_of_lt (hStepDrop e r₀ hr₀ hsr₀)
      · have hc0 : walkCoeff C e = 0 := by
          rw [hCoeffC_sum e]
          refine Finset.sum_eq_zero fun r hr => ?_
          by_contra hsr
          exact hex ⟨r, Finset.mem_range.mp hr, hsr⟩
        simp [hc0]
    have hLtExists : ∃ e ∈ (Finset.univ : Finset ↥E),
        (z' e - walkCoeff C e).natAbs < (z' e).natAbs := by
      have hf0 : flowZ z' (uSeq p) (uSeq (p + 1)) ≠ 0 := ne_of_gt (hFlowPos p)
      have hex_e : ∃ e0 : ↥E, stepSign (uSeq p, uSeq (p + 1)) e0 ≠ 0 := by
        by_contra! hall
        apply hf0
        dsimp only [flowZ]
        simp [hall]
      obtain ⟨e0, he0⟩ := hex_e
      refine ⟨e0, Finset.mem_univ e0, hStepDrop e0 0 (by omega) ?_⟩
      simpa using he0
    exact ⟨uSeq p, C, hWalkC, hBalDiff, Finset.sum_lt_sum hLeAll hLtExists⟩
  
  have hRealizeAll : ∀ M : ℕ, ∀ z' : ↥E → ℤ,
      (∑ e : ↥E, (z' e).natAbs) = M →
      IsBalInt z' →
      ∃ W_idx : List (Fin n × Fin n), isIdxWalk W_idx v₀ v₀ ∧ walkCoeff W_idx = z' := by
    intro M
    refine WellFoundedLT.induction
      (motive := fun M : ℕ => ∀ z' : ↥E → ℤ,
        (∑ e : ↥E, (z' e).natAbs) = M →
        IsBalInt z' →
        ∃ W_idx : List (Fin n × Fin n), isIdxWalk W_idx v₀ v₀ ∧ walkCoeff W_idx = z')
      M ?_
    intro m ih z' hm hz'_bal
    by_cases hz'0 : z' = 0
    · refine ⟨[], rfl, ?_⟩
      ext e
      simp [hz'0, walkCoeff]
    · obtain ⟨x, C, hWalkC, hBalDiff, hLtNorm⟩ := hPeelCycle z' hz'_bal hz'0
      rw [hm] at hLtNorm
      obtain ⟨W_rest, hWalkRest, hCoeffRest⟩ :=
        ih (∑ e : ↥E, (z' e - walkCoeff C e).natAbs) hLtNorm
          (fun e => z' e - walkCoeff C e) rfl hBalDiff
      obtain ⟨P, hWalkP⟩ := hExistsWalk v₀ x
      let W_conj : List (Fin n × Fin n) := P ++ C ++ P.reverse.map Prod.swap
      have hWalkConj : isIdxWalk W_conj v₀ v₀ :=
        hWalk_append (P ++ C) (P.reverse.map Prod.swap) v₀ x v₀
          (hWalk_append P C v₀ x x hWalkP hWalkC)
          (hWalk_reverseSwap P v₀ x hWalkP)
      refine ⟨W_conj ++ W_rest,
        hWalk_append W_conj W_rest v₀ v₀ v₀ hWalkConj hWalkRest, ?_⟩
      ext e
      dsimp only [W_conj]
      rw [hCoeff_append, hCoeff_append, hCoeff_append, hCoeff_reverseSwap]
      have hr : walkCoeff W_rest e = z' e - walkCoeff C e := congrFun hCoeffRest e
      omega
  obtain ⟨W_idx, hWalkIdx, hCoeffIdx⟩ :=
    hRealizeAll (∑ e : ↥E, (z e).natAbs) z rfl hz_bal
  have hW_idx_ne : W_idx ≠ [] := by
    intro hnil
    apply hz_ne
    rw [← hCoeffIdx, hnil]
    ext e
    simp [walkCoeff]

  
  
  
  have hWalkProps : ∀ (L : List (Fin n × Fin n)) (u w : Fin n),
      isIdxWalk L u w → ∀ hne : L ≠ [],
        (∀ p ∈ L, UndirIdx p.1 p.2) ∧
        (L[0]'(List.length_pos_of_ne_nil hne)).1 = u ∧
        (L[L.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one)).2 = w ∧
        (∀ i : ℕ, (hi : i + 1 < L.length) →
          (L[i]'(Nat.lt_of_succ_lt hi)).2 = (L[i + 1]'hi).1) := by
    intro L
    induction L with
    | nil =>
        intro _ _ _ hne
        exact absurd rfl hne
    | cons p rest ih =>
        intro u w hwalk _
        rcases hwalk with ⟨hp, rfl, hrest⟩
        cases rest with
        | nil =>
            change p.2 = w at hrest
            refine ⟨?_, rfl, hrest, ?_⟩
            · intro q hq
              simp only [List.mem_singleton] at hq
              rwa [hq]
            · intro i hi
              simp at hi
        | cons q rest' =>
            have hne' : q :: rest' ≠ [] := List.cons_ne_nil q rest'
            obtain ⟨hall', hfirst', hlast', hconsec'⟩ := ih p.2 w hrest hne'
            refine ⟨?_, rfl, ?_, ?_⟩
            · intro r hr
              rcases List.mem_cons.mp hr with rfl | hr'
              · exact hp
              · exact hall' r hr'
            · simpa using hlast'
            · intro i hi
              cases i with
              | zero => exact hfirst'.symm
              | succ j =>
                  have hj : j + 1 < (q :: rest').length := by
                    simpa only [List.length_cons] using Nat.lt_of_succ_lt_succ hi
                  exact hconsec' j hj
  obtain ⟨hAllEdges, hFirst0, hLast0, hConsec0⟩ := hWalkProps W_idx v₀ v₀ hWalkIdx hW_idx_ne
  let W : List (R3 × R3) := W_idx.map pairMap
  have hW_ne : W ≠ [] := by
    dsimp only [W]
    cases W_idx with
    | nil => exact absurd rfl hW_idx_ne
    | cons _ _ => exact List.cons_ne_nil _ _
  have hClosedW : IsSurfClosedWalk S W := by
    refine ⟨hW_ne, ?_, ?_, ?_⟩
    · intro q hq
      rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
      rcases hAllEdges p hp with hpE | hpE'
      · exact ((hMemE_iff p).mp hpE).2
      · exact ((hMemE_iff (p.2, p.1)).mp hpE').2.symm
    · intro i hi
      have hi' : i + 1 < W_idx.length := by simpa [W] using hi
      have hc := hConsec0 i hi'
      simp only [W, pairMap, List.getElem_map]
      rw [hc]
    · simp only [W, pairMap, List.length_map, List.getElem_map]
      rw [hLast0, hFirst0]
  
  have hStepDelta : ∀ p : Fin n × Fin n, UndirIdx p.1 p.2 →
      δθ (pairMap p) =
        (∑ e : ↥E, (stepSign p e : ℝ) * (Δ e).1,
         ∑ e : ↥E, (stepSign p e : ℝ) * (Δ e).2) := by
    intro p hp
    rcases hp with hpE | hpE'
    · let e₀ : ↥E := ⟨p, hpE⟩
      have hs1 : ∑ e : ↥E, (stepSign p e : ℝ) * (Δ e).1 = (Δ e₀).1 := by
        rw [Finset.sum_eq_single e₀]
        · rw [hStepSign_self e₀]; simp
        · intro e _ hne
          rw [hStepSign_eq_zero_of_lt p e ((hMemE_iff p).mp hpE).1
              (fun h => hne (Subtype.ext h.symm))]
          simp
        · intro h; exact absurd (Finset.mem_univ e₀) h
      have hs2 : ∑ e : ↥E, (stepSign p e : ℝ) * (Δ e).2 = (Δ e₀).2 := by
        rw [Finset.sum_eq_single e₀]
        · rw [hStepSign_self e₀]; simp
        · intro e _ hne
          rw [hStepSign_eq_zero_of_lt p e ((hMemE_iff p).mp hpE).1
              (fun h => hne (Subtype.ext h.symm))]
          simp
        · intro h; exact absurd (Finset.mem_univ e₀) h
      rw [hs1, hs2]
    · let e₀ : ↥E := ⟨(p.2, p.1), hpE'⟩
      have hs_p : ∀ e : ↥E, stepSign p e = -stepSign (p.2, p.1) e := by
        intro e
        have hs := hStepSign_swap (p.2, p.1) e
        simpa [Prod.swap] using hs
      have hs1 : ∑ e : ↥E, (stepSign p e : ℝ) * (Δ e).1 = -(Δ e₀).1 := by
        rw [Finset.sum_eq_single e₀]
        · rw [hs_p e₀, hStepSign_self e₀]; simp
        · intro e _ hne
          rw [hs_p e, hStepSign_eq_zero_of_lt (p.2, p.1) e ((hMemE_iff _).mp hpE').1
              (fun h => hne (Subtype.ext h.symm))]
          simp
        · intro h; exact absurd (Finset.mem_univ e₀) h
      have hs2 : ∑ e : ↥E, (stepSign p e : ℝ) * (Δ e).2 = -(Δ e₀).2 := by
        rw [Finset.sum_eq_single e₀]
        · rw [hs_p e₀, hStepSign_self e₀]; simp
        · intro e _ hne
          rw [hs_p e, hStepSign_eq_zero_of_lt (p.2, p.1) e ((hMemE_iff _).mp hpE').1
              (fun h => hne (Subtype.ext h.symm))]
          simp
        · intro h; exact absurd (Finset.mem_univ e₀) h
      have hanti : δθ (vOf p.1, vOf p.2) = -δθ (vOf p.2, vOf p.1) :=
        hAnti (vOf p.2) (vOf p.1) ((hMemE_iff (p.2, p.1)).mp hpE').2
      rw [hs1, hs2]
      dsimp only [pairMap, Δ, e₀]
      rw [hanti]
      rfl
  have hWalkDeltaSum : ∀ L : List (Fin n × Fin n), (∀ p ∈ L, UndirIdx p.1 p.2) →
      (L.map (fun p => δθ (pairMap p))).sum =
        (∑ e : ↥E, (walkCoeff L e : ℝ) * (Δ e).1,
         ∑ e : ↥E, (walkCoeff L e : ℝ) * (Δ e).2) := by
    intro L
    induction L with
    | nil =>
        intro _
        simp [walkCoeff]
        rfl
    | cons p rest ih =>
        intro hall
        have hp : UndirIdx p.1 p.2 := hall p List.mem_cons_self
        have hrest : ∀ q ∈ rest, UndirIdx q.1 q.2 :=
          fun q hq => hall q (List.mem_cons_of_mem p hq)
        simp only [List.map_cons, List.sum_cons, hStepDelta p hp, ih hrest]
        ext
        · simp only [Prod.fst_add, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun e _ => ?_
          have hc : walkCoeff (p :: rest) e = stepSign p e + walkCoeff rest e := rfl
          rw [hc, Int.cast_add, add_mul]
        · simp only [Prod.snd_add, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun e _ => ?_
          have hc : walkCoeff (p :: rest) e = stepSign p e + walkCoeff rest e := rfl
          rw [hc, Int.cast_add, add_mul]
  have hSumZeroW : (W.map δθ).sum = (0, 0) := by
    have hmap : W.map δθ = W_idx.map (fun p => δθ (pairMap p)) := by
      simp [W, List.map_map, Function.comp]
    rw [hmap, hWalkDeltaSum W_idx hAllEdges, hCoeffIdx, hz_sum1, hz_sum2]
  
  let ρ_E : (R3 × R3 → ℚ) →ₗ[ℚ] (↥E → ℚ) := {
    toFun := fun c e => c (vOf e.1.1, vOf e.1.2)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  have hPairChain_eq : ∀ (p : Fin n × Fin n) (e : ↥E),
      pairChain1 (vOf p.1) (vOf p.2) (vOf e.1.1, vOf e.1.2) = (stepSign p e : ℚ) := by
    intro p e
    have h1 : ((vOf e.1.1, vOf e.1.2) = (vOf p.1, vOf p.2)) ↔ p = e.1 := by
      constructor
      · intro h
        rcases Prod.mk.inj h with ⟨ha, hb⟩
        exact Prod.ext (hvOf_inj ha).symm (hvOf_inj hb).symm
      · intro h
        rw [← h]
    have h2 : ((vOf e.1.1, vOf e.1.2) = (vOf p.2, vOf p.1)) ↔ p = (e.1.2, e.1.1) := by
      constructor
      · intro h
        rcases Prod.mk.inj h with ⟨ha, hb⟩
        exact Prod.ext (hvOf_inj hb).symm (hvOf_inj ha).symm
      · intro h
        rw [h]
    dsimp only [pairChain1, stepSign]
    push_cast
    congr 1
    · split_ifs with c1 c2 c2
      · rfl
      · exact absurd (h1.mp c1) c2
      · exact absurd (h1.mpr c2) c1
      · rfl
    · split_ifs with c1 c2 c2
      · rfl
      · exact absurd (h2.mp c1) c2
      · exact absurd (h2.mpr c2) c1
      · rfl
  have hWalkChain_eq : ∀ L : List (Fin n × Fin n),
      ρ_E (walkChain1 (L.map pairMap)) = fun e : ↥E => (walkCoeff L e : ℚ) := by
    intro L
    induction L with
    | nil =>
        ext e
        simp [walkChain1, walkCoeff, ρ_E]
    | cons p rest ih =>
        have hcons : walkChain1 ((p :: rest).map pairMap) =
            pairChain1 (vOf p.1) (vOf p.2) + walkChain1 (rest.map pairMap) := by
          simp [walkChain1, pairMap]
        rw [hcons, map_add, ih]
        ext e
        simp only [Pi.add_apply]
        change pairChain1 (vOf p.1) (vOf p.2) (vOf e.1.1, vOf e.1.2) +
            (walkCoeff rest e : ℚ) = (walkCoeff (p :: rest) e : ℚ)
        rw [hPairChain_eq p e]
        have hc : walkCoeff (p :: rest) e = stepSign p e + walkCoeff rest e := rfl
        rw [hc, Int.cast_add]
  have hNotBdryW : ¬ IsSurfBoundary1 S (walkChain1 W) := by
    intro hBdry
    have hSpanSub : Submodule.span ℚ {b : R3 × R3 → ℚ | ∃ t ∈ S, b = triBdry1 t} ≤
        B_span.comap ρ_E := by
      rw [Submodule.span_le]
      rintro b ⟨t, ht, rfl⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ht
      change ρ_E (triBdry1 (S[k]'hk)) ∈ B_span
      exact Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩
    have hInB : ρ_E (walkChain1 W) ∈ B_span := hSpanSub hBdry
    rw [show W = W_idx.map pairMap from rfl, hWalkChain_eq W_idx, hCoeffIdx] at hInB
    exact hz_not_span hInB
  exact ⟨W, hClosedW, hSumZeroW, hNotBdryW⟩


theorem closed_walk_essential_of_not_surf_boundary1 : ∀ (S : List AnnTri3) (W : List (R3 × R3)),
      S ≠ [] →
      IsOrientedTriSurf2 S →
      IsSurfClosedWalk S W →
      ¬ IsSurfBoundary1 S (walkChain1 W) →
      ¬ IsNullhomotopicLoopIn (annSurfCarrier S) (walkLoop W) :=
by
  classical
  intro S W hS_ne hSurf hWalk hNotBdry hNull
  apply hNotBdry
  obtain ⟨_, _, hNonCol, hInter, _⟩ := hSurf
  obtain ⟨hW_ne, hWalkEdges, hWalkChain, hWalkClose⟩ := hWalk
  obtain ⟨H, hCont_H, hMaps_H, hEnd_H, hPer_H⟩ := hNull

  let X : Set R3 := annSurfCarrier S

  
  have hCompTri : ∀ t : AnnTri3, IsCompact (annTriSet t) := by
    intro t
    unfold annTriSet
    exact Set.Finite.isCompact_convexHull (𝕜 := ℝ)
      (((Set.finite_singleton t.2.2).insert t.2.1).insert t.1)

  have hCompCarrier : ∀ L : List AnnTri3, IsCompact {y : R3 | ∃ t ∈ L, y ∈ annTriSet t} := by
    intro L
    induction L with
    | nil =>
      have hEq : {y : R3 | ∃ t ∈ ([] : List AnnTri3), y ∈ annTriSet t} = ∅ := by
        ext y; simp
      rw [hEq]
      exact isCompact_empty
    | cons t ts ih =>
      have hEq : {y : R3 | ∃ t' ∈ t :: ts, y ∈ annTriSet t'} =
          annTriSet t ∪ {y : R3 | ∃ t' ∈ ts, y ∈ annTriSet t'} := by
        ext y; simp
      rw [hEq]
      exact (hCompTri t).union ih

  have hComp_X : IsCompact X := hCompCarrier S

  let t_hd : AnnTri3 := S.head hS_ne
  have ht_hd : t_hd ∈ S := List.head_mem hS_ne
  have ht_hd_mem : t_hd.1 ∈ annTriSet t_hd :=
    subset_convexHull ℝ ({t_hd.1, t_hd.2.1, t_hd.2.2} : Set R3) (by simp)
  have hX_ne : X.Nonempty := ⟨t_hd.1, t_hd, ht_hd, ht_hd_mem⟩

  obtain ⟨R_max, hR_pos, hR_lt⟩ := hComp_X.isBounded.exists_pos_norm_lt
  let p_far : R3 := BraidClosure.mkR3 R_max 0 0
  have hp_far_not_X : p_far ∉ X := by
    intro hp_in
    have hlt : ‖p_far‖ < R_max := hR_lt p_far hp_in
    have hp0 : p_far 0 = R_max := by simp [p_far, BraidClosure.mkR3]
    have hp_coord : |p_far 0| ≤ ‖p_far‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le p_far 0
    rw [hp0, abs_of_pos hR_pos] at hp_coord
    linarith

  
  let F_opp : R3 → Set R3 := fun v =>
    {p_far} ∪ {y : R3 | ∃ t ∈ S, v ∉ ({t.1, t.2.1, t.2.2} : Set R3) ∧ y ∈ annTriSet t}
  let d_star : R3 → R3 → ℝ := fun v x => Metric.infDist x (F_opp v)

  have hClosed_F : ∀ v : R3, IsClosed (F_opp v) := by
    intro v
    have hClosedSub : ∀ L : List AnnTri3,
        IsClosed {y : R3 | ∃ t ∈ L, v ∉ ({t.1, t.2.1, t.2.2} : Set R3) ∧ y ∈ annTriSet t} := by
      intro L
      induction L with
      | nil =>
        have hEq : {y : R3 | ∃ t ∈ ([] : List AnnTri3),
            v ∉ ({t.1, t.2.1, t.2.2} : Set R3) ∧ y ∈ annTriSet t} = ∅ := by
          ext y; simp
        rw [hEq]
        exact isClosed_empty
      | cons t ts ih =>
        by_cases hv : v ∈ ({t.1, t.2.1, t.2.2} : Set R3)
        · have hEq : {y : R3 | ∃ t' ∈ t :: ts,
              v ∉ ({t'.1, t'.2.1, t'.2.2} : Set R3) ∧ y ∈ annTriSet t'} =
              {y : R3 | ∃ t' ∈ ts,
                v ∉ ({t'.1, t'.2.1, t'.2.2} : Set R3) ∧ y ∈ annTriSet t'} := by
            ext y
            simp only [List.mem_cons, Set.mem_ofPred_eq]
            constructor
            · rintro ⟨t', rfl | hts, hnv, hy⟩
              · exact absurd hv hnv
              · exact ⟨t', hts, hnv, hy⟩
            · rintro ⟨t', hts, hnv, hy⟩
              exact ⟨t', Or.inr hts, hnv, hy⟩
          rw [hEq]
          exact ih
        · have hEq : {y : R3 | ∃ t' ∈ t :: ts,
              v ∉ ({t'.1, t'.2.1, t'.2.2} : Set R3) ∧ y ∈ annTriSet t'} =
              annTriSet t ∪ {y : R3 | ∃ t' ∈ ts,
                v ∉ ({t'.1, t'.2.1, t'.2.2} : Set R3) ∧ y ∈ annTriSet t'} := by
            ext y
            simp only [List.mem_cons, Set.mem_ofPred_eq, Set.mem_union]
            constructor
            · rintro ⟨t', rfl | hts, hnv, hy⟩
              · exact Or.inl hy
              · exact Or.inr ⟨t', hts, hnv, hy⟩
            · rintro (hy | ⟨t', hts, hnv, hy⟩)
              · exact ⟨t, Or.inl rfl, hv, hy⟩
              · exact ⟨t', Or.inr hts, hnv, hy⟩
          rw [hEq]
          exact (hCompTri t).isClosed.union ih
    exact isClosed_singleton.union (hClosedSub S)

  have hNe_F : ∀ v : R3, (F_opp v).Nonempty := fun _ => ⟨p_far, Or.inl rfl⟩
  have hCont_d : ∀ v : R3, Continuous (d_star v) := fun v => Metric.continuous_infDist_pt (F_opp v)

  have hStarMem : ∀ {v x y : R3} {η : ℝ},
      η ≤ d_star v x → dist x y < η →
      ∀ t ∈ S, y ∈ annTriSet t → v ∈ ({t.1, t.2.1, t.2.2} : Set R3) := by
    intro v x y η hη hdist t ht hy
    by_contra hv_not
    have hy_F : y ∈ F_opp v := Or.inr ⟨t, ht, hv_not, hy⟩
    exact Metric.notMem_of_dist_lt_infDist (lt_of_lt_of_le hdist hη) hy_F

  have hPersist : ∀ (t₀ : AnnTri3), t₀ ∈ S → ∀ (a b c : R3),
      ({a, b, c} : Set R3) = {t₀.1, t₀.2.1, t₀.2.2} →
      ∀ z ∈ segment ℝ b c, ∀ μ : ℝ, 0 ≤ μ → μ < 1 →
      0 < d_star a ((1 - μ) • a + μ • z) := by
    intro t₀ ht₀ a b c hPerm z hz μ hμ0 hμ1
    let x : R3 := (1 - μ) • a + μ • z
    have hx_seg_az : x ∈ segment ℝ a z := by
      rw [segment_eq_image]
      exact ⟨μ, ⟨hμ0, le_of_lt hμ1⟩, rfl⟩
    have hx_hull : x ∈ convexHull ℝ ({a, b, c} : Set R3) := by
      rw [← convexJoin_singleton_segment (𝕜 := ℝ) a b c]
      exact mem_convexJoin.mpr ⟨a, Set.mem_singleton a, z, hz, hx_seg_az⟩
    have hx_t0 : x ∈ annTriSet t₀ := by
      unfold annTriSet
      rwa [← hPerm]
    have hx_X : x ∈ X := ⟨t₀, ht₀, hx_t0⟩
    rw [← (hClosed_F a).notMem_iff_infDist_pos (hNe_F a)]
    rintro (hx_far | ⟨t, ht, ha_not, hx_t⟩)
    · have hEq : x = p_far := Set.mem_singleton_iff.mp hx_far
      exact hp_far_not_X (hEq ▸ hx_X)
    · have hx_inter : x ∈ annTriSet t₀ ∩ annTriSet t := ⟨hx_t0, hx_t⟩
      rw [hInter t₀ ht₀ t ht, ← hPerm] at hx_inter
      have hSub : ({a, b, c} : Set R3) ∩ {t.1, t.2.1, t.2.2} ⊆ {b, c} := by
        intro w hw
        rcases hw.1 with rfl | rfl | hwc
        · exact absurd hw.2 ha_not
        · exact Or.inl rfl
        · exact Or.inr (Set.mem_singleton_iff.mp hwc)
      have hx_bc : x ∈ segment ℝ b c := by
        rw [← convexHull_pair (𝕜 := ℝ) b c]
        exact convexHull_mono hSub hx_inter
      rw [segment_eq_image] at hx_bc hz
      rcases hx_bc with ⟨lam, _, hlam_eq⟩
      rcases hz with ⟨tau, _, htau_eq⟩
      dsimp only at hlam_eq htau_eq
      have h1μ_ne : 1 - μ ≠ 0 := by linarith
      let r : ℝ := (lam - μ * tau) / (1 - μ)
      have hr_mul : (1 - μ) * r = lam - μ * tau := mul_div_cancel₀ _ h1μ_ne
      have hr_one : (1 - μ) * (1 - r) = (1 - lam) - μ * (1 - tau) := by linarith
      have hsmul_eq : (1 - μ) • a = (1 - μ) • AffineMap.lineMap b c r := by
        calc (1 - μ) • a
            = ((1 - lam) • b + lam • c) - μ • z := eq_sub_of_add_eq hlam_eq.symm
          _ = ((1 - lam) • b + lam • c) - μ • ((1 - tau) • b + tau • c) := by rw [← htau_eq]
          _ = ((1 - lam) • b + lam • c) - ((μ * (1 - tau)) • b + (μ * tau) • c) := by
                rw [smul_add, smul_smul, smul_smul]
          _ = ((1 - lam) • b - (μ * (1 - tau)) • b) + (lam • c - (μ * tau) • c) :=
                add_sub_add_comm _ _ _ _
          _ = ((1 - lam) - μ * (1 - tau)) • b + (lam - μ * tau) • c := by
                rw [← sub_smul, ← sub_smul]
          _ = ((1 - μ) * (1 - r)) • b + ((1 - μ) * r) • c := by rw [← hr_one, ← hr_mul]
          _ = (1 - μ) • ((1 - r) • b + r • c) := by rw [smul_add, smul_smul, smul_smul]
          _ = (1 - μ) • AffineMap.lineMap b c r := by rw [AffineMap.lineMap_apply_module]
      have ha_eq : a = AffineMap.lineMap b c r := by
        simpa [inv_smul_smul₀ h1μ_ne] using congrArg ((1 - μ)⁻¹ • ·) hsmul_eq
      have ha_aff : a ∈ affineSpan ℝ ({b, c} : Set R3) :=
        ha_eq ▸ AffineMap.lineMap_mem_affineSpan_pair r b c
      have hCol : Collinear ℝ ({a, b, c} : Set R3) :=
        collinear_insert_of_mem_affineSpan_pair ha_aff
      rw [hPerm] at hCol
      exact hNonCol t₀ ht₀ hCol

  let V_fin : Finset R3 := (S.flatMap fun t => [t.1, t.2.1, t.2.2]).toFinset
  have hV_ne : V_fin.Nonempty :=
    ⟨t_hd.1, List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨t_hd, ht_hd, by simp⟩)⟩

  have hPtPos : ∀ x ∈ X, ∃ v ∈ V_fin, 0 < d_star v x := by
    rintro x ⟨t₀, ht₀, hx_t0⟩
    have hv1 : t₀.1 ∈ V_fin :=
      List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨t₀, ht₀, by simp⟩)
    have hv2 : t₀.2.1 ∈ V_fin :=
      List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨t₀, ht₀, by simp⟩)
    have hv3 : t₀.2.2 ∈ V_fin :=
      List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨t₀, ht₀, by simp⟩)
    unfold annTriSet at hx_t0
    rw [← convexJoin_singleton_segment (𝕜 := ℝ) t₀.1 t₀.2.1 t₀.2.2, mem_convexJoin] at hx_t0
    rcases hx_t0 with ⟨a, ha_eq, z, hz, hx_az⟩
    rw [Set.mem_singleton_iff.mp ha_eq] at hx_az
    rw [segment_eq_image] at hx_az
    rcases hx_az with ⟨μ, ⟨hμ0, hμ1⟩, rfl⟩
    dsimp only
    rcases lt_or_eq_of_le hμ1 with hμ_lt | rfl
    · exact ⟨t₀.1, hv1, hPersist t₀ ht₀ t₀.1 t₀.2.1 t₀.2.2 rfl z hz μ hμ0 hμ_lt⟩
    · have hx_z : (1 - (1 : ℝ)) • t₀.1 + (1 : ℝ) • z = z := by simp
      rw [hx_z]
      rw [segment_eq_image] at hz
      rcases hz with ⟨tau, ⟨htau0, htau1⟩, rfl⟩
      dsimp only
      rcases lt_or_eq_of_le htau1 with htau_lt | rfl
      · have hPerm2 : ({t₀.2.1, t₀.2.2, t₀.1} : Set R3) = {t₀.1, t₀.2.1, t₀.2.2} := by
          ext w; simp; tauto
        exact ⟨t₀.2.1, hv2, hPersist t₀ ht₀ t₀.2.1 t₀.2.2 t₀.1 hPerm2
          t₀.2.2 (left_mem_segment ℝ t₀.2.2 t₀.1) tau htau0 htau_lt⟩
      · have hz_end : (1 - (1 : ℝ)) • t₀.2.1 + (1 : ℝ) • t₀.2.2 =
            (1 - (0 : ℝ)) • t₀.2.2 + (0 : ℝ) • t₀.1 := by simp
        rw [hz_end]
        have hPerm3 : ({t₀.2.2, t₀.1, t₀.2.1} : Set R3) = {t₀.1, t₀.2.1, t₀.2.2} := by
          ext w; simp; tauto
        exact ⟨t₀.2.2, hv3, hPersist t₀ ht₀ t₀.2.2 t₀.1 t₀.2.1 hPerm3
          t₀.1 (left_mem_segment ℝ t₀.1 t₀.2.1) 0 le_rfl zero_lt_one⟩

  let f_sup : R3 → ℝ := fun x => V_fin.sup' hV_ne (fun v => d_star v x)
  have hCont_fsup : Continuous f_sup :=
    Continuous.finset_sup'_apply hV_ne (fun v _ => hCont_d v)
  obtain ⟨x_min, hx_min, hMin_f⟩ := hComp_X.exists_isMinOn hX_ne hCont_fsup.continuousOn
  let ε₁ : ℝ := f_sup x_min
  have hε₁_pos : 0 < ε₁ := by
    obtain ⟨v, hv, hv_pos⟩ := hPtPos x_min hx_min
    exact (Finset.lt_sup'_iff hV_ne).mpr ⟨v, hv, hv_pos⟩

  let E_fin : Finset (R3 × R3) := W.toFinset
  have hE_ne : E_fin.Nonempty :=
    ⟨W.head hW_ne, List.mem_toFinset.mpr (List.head_mem hW_ne)⟩

  have hEdgeTri : ∀ e ∈ E_fin, ∃ t₀ ∈ S, ∃ q : R3,
      ({e.1, e.2, q} : Set R3) = {t₀.1, t₀.2.1, t₀.2.2} ∧
      ({e.2, e.1, q} : Set R3) = {t₀.1, t₀.2.1, t₀.2.2} := by
    intro e he
    have heW : e ∈ W := List.mem_toFinset.mp he
    rcases hWalkEdges e heW with hdir | hrev
    · rw [annDirEdges, List.mem_flatMap] at hdir
      rcases hdir with ⟨t₀, ht₀, hmem3⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem3
      rcases hmem3 with h1 | h2 | h3
      · refine ⟨t₀, ht₀, t₀.2.2, ?_, ?_⟩ <;> (ext z; simp [h1]; try tauto)
      · refine ⟨t₀, ht₀, t₀.1, ?_, ?_⟩ <;> (ext z; simp [h2]; try tauto)
      · refine ⟨t₀, ht₀, t₀.2.1, ?_, ?_⟩ <;> (ext z; simp [h3]; try tauto)
    · rw [annDirEdges, List.mem_flatMap] at hrev
      rcases hrev with ⟨t₀, ht₀, hmem3⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem3
      rcases hmem3 with h1 | h2 | h3
      · have he1 : e.2 = t₀.1 := congrArg Prod.fst h1
        have he2 : e.1 = t₀.2.1 := congrArg Prod.snd h1
        refine ⟨t₀, ht₀, t₀.2.2, ?_, ?_⟩ <;> (ext z; simp [he1, he2]; try tauto)
      · have he1 : e.2 = t₀.2.1 := congrArg Prod.fst h2
        have he2 : e.1 = t₀.2.2 := congrArg Prod.snd h2
        refine ⟨t₀, ht₀, t₀.1, ?_, ?_⟩ <;> (ext z; simp [he1, he2]; try tauto)
      · have he1 : e.2 = t₀.2.2 := congrArg Prod.fst h3
        have he2 : e.1 = t₀.1 := congrArg Prod.snd h3
        refine ⟨t₀, ht₀, t₀.2.1, ?_, ?_⟩ <;> (ext z; simp [he1, he2]; try tauto)

  let g_inf : ℝ → ℝ := fun α =>
    E_fin.inf' hE_ne (fun e =>
      min (d_star e.1 ((1 - α) • e.1 + α • e.2))
          (d_star e.2 (α • e.1 + (1 - α) • e.2)))
  have hCont_ginf : Continuous g_inf := by
    refine Continuous.finset_inf'_apply hE_ne (fun e _ => ?_)
    have hc1 : Continuous (fun α : ℝ => (1 - α) • e.1 + α • e.2) :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hc2 : Continuous (fun α : ℝ => α • e.1 + (1 - α) • e.2) :=
      (continuous_id.smul continuous_const).add
        ((continuous_const.sub continuous_id).smul continuous_const)
    exact ((hCont_d e.1).comp hc1).min ((hCont_d e.2).comp hc2)

  have hIcc_half_ne : (Set.Icc (0 : ℝ) (1 / 2)).Nonempty := ⟨0, by norm_num⟩
  obtain ⟨α_min, hα_min, hMin_g⟩ :=
    isCompact_Icc.exists_isMinOn hIcc_half_ne hCont_ginf.continuousOn
  let ε₂ : ℝ := g_inf α_min
  have hε₂_pos : 0 < ε₂ := by
    rw [Finset.lt_inf'_iff hE_ne]
    intro e he
    obtain ⟨t₀, ht₀, q, hP1, hP2⟩ := hEdgeTri e he
    have hα0 : 0 ≤ α_min := hα_min.1
    have hα1 : α_min < 1 := by linarith [hα_min.2]
    have hd1 : 0 < d_star e.1 ((1 - α_min) • e.1 + α_min • e.2) :=
      hPersist t₀ ht₀ e.1 e.2 q hP1 e.2 (left_mem_segment ℝ e.2 q) α_min hα0 hα1
    have hd2 : 0 < d_star e.2 (α_min • e.1 + (1 - α_min) • e.2) := by
      rw [add_comm]
      exact hPersist t₀ ht₀ e.2 e.1 q hP2 e.1 (left_mem_segment ℝ e.1 q) α_min hα0 hα1
    exact lt_min hd1 hd2

  let ε : ℝ := min ε₁ ε₂
  have hε_pos : 0 < ε := lt_min hε₁_pos hε₂_pos

  have hPtStar : ∀ x ∈ X, ∃ v : R3, ε ≤ d_star v x := by
    intro x hx
    have hle : ε ≤ f_sup x := le_trans (min_le_left _ _) (isMinOn_iff.mp hMin_f x hx)
    obtain ⟨v, _, hv_le⟩ := (Finset.le_sup'_iff hV_ne).mp hle
    exact ⟨v, hv_le⟩

  have hEdgeStar1 : ∀ e ∈ W, ∀ α ∈ Set.Icc (0 : ℝ) (1 / 2),
      ε ≤ d_star e.1 ((1 - α) • e.1 + α • e.2) := by
    intro e heW α hα
    have he : e ∈ E_fin := List.mem_toFinset.mpr heW
    have hle1 : ε ≤ g_inf α := le_trans (min_le_right _ _) (isMinOn_iff.mp hMin_g α hα)
    have hle2 : g_inf α ≤ min (d_star e.1 ((1 - α) • e.1 + α • e.2))
        (d_star e.2 (α • e.1 + (1 - α) • e.2)) :=
      Finset.inf'_le _ he
    exact le_trans hle1 ( le_trans hle2 (min_le_left _ _) )

  have hEdgeStar2 : ∀ e ∈ W, ∀ β ∈ Set.Icc (1 / 2 : ℝ) 1,
      ε ≤ d_star e.2 ((1 - β) • e.1 + β • e.2) := by
    intro e heW β hβ
    have he : e ∈ E_fin := List.mem_toFinset.mpr heW
    let α : ℝ := 1 - β
    have hα : α ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by dsimp [α]; linarith [hβ.2], by dsimp [α]; linarith [hβ.1]⟩
    have hle1 : ε ≤ g_inf α := le_trans (min_le_right _ _) (isMinOn_iff.mp hMin_g α hα)
    have hle2 : g_inf α ≤ min (d_star e.1 ((1 - α) • e.1 + α • e.2))
        (d_star e.2 (α • e.1 + (1 - α) • e.2)) :=
      Finset.inf'_le _ he
    have hEqPt : (1 - β) • e.1 + β • e.2 = α • e.1 + (1 - α) • e.2 := by
      dsimp [α]
      rw [sub_sub_cancel]
    rw [hEqPt]
    exact le_trans hle1 (le_trans hle2 (min_le_right _ _))

  
  let L : ℕ := W.length
  have hL_pos : 0 < L := List.length_pos_of_ne_nil hW_ne
  let K_sq : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hComp_sq : IsCompact K_sq := isCompact_Icc.prod isCompact_Icc
  obtain ⟨δ, hδ_pos, hUnif_H⟩ :=
    Metric.uniformContinuousOn_iff.mp (hComp_sq.uniformContinuousOn_of_continuous hCont_H) ε hε_pos

  obtain ⟨M₀, hM₀_gt⟩ := exists_nat_gt (1 / δ)
  let M : ℕ := max 1 M₀
  have hM1 : 1 ≤ M := le_max_left 1 M₀
  have hM_M₀ : M₀ ≤ M := le_max_right 1 M₀
  let N : ℕ := 2 * M * L
  have hN_pos : 0 < N := by dsimp [N]; nlinarith
  have hN_rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hN_rne : (N : ℝ) ≠ 0 := ne_of_gt hN_rpos
  have hN_gt_M₀ : (M₀ : ℝ) < (N : ℝ) := by
    have hlt_nat : M₀ < N := by dsimp [N]; nlinarith
    exact_mod_cast hlt_nat
  have hStep_lt_δ : (1 : ℝ) / (N : ℝ) < δ := by
    have h1 : 1 / δ < (N : ℝ) := lt_trans hM₀_gt hN_gt_M₀
    have h2 : 1 < δ * (N : ℝ) := by
      have := (div_lt_iff₀ hδ_pos).mp h1
      linarith
    exact (div_lt_iff₀ hN_rpos).mpr (by linarith)

  have hget : ∀ (a b : ℕ) (ha : a < W.length) (hb : b < W.length),
      a = b → W[a]'ha = W[b]'hb := by
    rintro a _ ha hb rfl
    rfl

  have hWalkEval : ∀ (r : ℕ) (hr : r < L) (t α : ℝ),
      0 ≤ t → t ≤ 1 → 0 ≤ α → α < 1 →
      t * (L : ℝ) = (r : ℝ) + α →
      walkLoop W t = (1 - α) • (W[r]'hr).1 + α • (W[r]'hr).2 := by
    intro r hr t α ht0 ht1 hα0 hα1 hs_eq
    have hclamp : max (0 : ℝ) (min 1 t) = t := by
      rw [min_eq_right ht1, max_eq_right ht0]
    let s : ℝ := max (0 : ℝ) (min 1 t) * (L : ℝ)
    have hs : s = (r : ℝ) + α := by
      dsimp [s]
      rw [hclamp, hs_eq]
    have hfloor : Int.floor s = (r : ℤ) :=
      Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    have htoNat : (Int.floor s).toNat = r := by
      rw [hfloor]
      exact Int.toNat_natCast r
    have hr_idx : min (W.length - 1) (Int.floor s).toNat = r := by
      rw [htoNat]
      exact min_eq_right (by dsimp [L] at hr; omega)
    have hα_val : s - ((min (W.length - 1) (Int.floor s).toNat : ℕ) : ℝ) = α := by
      rw [hr_idx, hs]
      ring
    simp only [walkLoop, hW_ne, ↓reduceDIte]
    have hw_eq : W[min (W.length - 1) (Int.floor s).toNat]'
        (Nat.lt_of_le_of_lt (min_le_left _ _)
          (Nat.sub_lt (List.length_pos_of_ne_nil hW_ne) Nat.zero_lt_one)) = W[r]'hr :=
      hget _ r _ hr hr_idx
    change (1 - (s - ((min (W.length - 1) (Int.floor s).toNat : ℕ) : ℝ))) •
        (W[min (W.length - 1) (Int.floor s).toNat]'_).1 +
      (s - ((min (W.length - 1) (Int.floor s).toNat : ℕ) : ℝ)) •
        (W[min (W.length - 1) (Int.floor s).toNat]'_).2 = _
    rw [hw_eq, hα_val]

  let v_top : R3 := (W[0]'hL_pos).1
  have hWalk0 : walkLoop W 0 = v_top := by
    have h := hWalkEval 0 hL_pos 0 0 le_rfl zero_le_one le_rfl zero_lt_one (by simp)
    simpa [v_top] using h

  let chooseVert : R3 → R3 := fun x =>
    if hx : x ∈ X then Classical.choose (hPtStar x hx) else v_top

  let row0 : ℕ → R3 := fun j =>
    if hj : j < N then
      let r : ℕ := j / (2 * M)
      let q : ℕ := j % (2 * M)
      have hr : r < L := Nat.div_lt_of_lt_mul hj
      if q < M then (W[r]'hr).1 else (W[r]'hr).2
    else v_top

  let ψ : ℕ × ℕ → R3 := fun p =>
    if p.1 = 0 then row0 p.2
    else if p.1 < N then
      if p.2 < N then chooseVert (H ((p.1 : ℝ) / (N : ℝ), (p.2 : ℝ) / (N : ℝ)))
      else chooseVert (H ((p.1 : ℝ) / (N : ℝ), 0))
    else v_top

  have hPer : ∀ i ≤ N, ψ (i, N) = ψ (i, 0) := by
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0
      dsimp only [ψ, row0]
      have hN_not_lt : ¬ (N < N) := lt_irrefl N
      have h0_div : 0 / (2 * M) = 0 := Nat.zero_div _
      have h0_mod : 0 % (2 * M) < M := by
        rw [Nat.zero_mod]
        omega
      simp only [↓reduceIte, ↓reduceDIte, hN_not_lt, hN_pos, h0_mod]
      exact congrArg Prod.fst (hget _ 0 _ hL_pos h0_div).symm
    · by_cases hiN : i < N
      · have hN_not_lt : ¬ (N < N) := lt_irrefl N
        dsimp only [ψ]
        simp only [hi0, hiN, hN_not_lt, hN_pos, ↓reduceIte, Nat.cast_zero, zero_div]
      · have hi_eq : i = N := by omega
        subst hi_eq
        have hN_ne0 : N ≠ 0 := by omega
        have hN_not_lt : ¬ (N < N) := lt_irrefl N
        dsimp only [ψ]
        simp only [hN_ne0, hN_not_lt, ↓reduceIte]

  have hTop : ∀ j ≤ N, ψ (N, j) = v_top := by
    intro j _
    have hN_ne0 : N ≠ 0 := by omega
    have hN_not_lt : ¬ (N < N) := lt_irrefl N
    dsimp only [ψ]
    simp only [hN_ne0, hN_not_lt, ↓reduceIte]

  have hRow0 : ∀ (r : ℕ) (hr : r < L), ∀ q < 2 * M,
      ψ (0, 2 * M * r + q) = if q < M then (W[r]'hr).1 else (W[r]'hr).2 := by
    intro r hr q hq
    have hj_lt : 2 * M * r + q < N := by
      dsimp [N]
      have hr1 : r + 1 ≤ L := hr
      nlinarith
    have h2M_pos : 0 < 2 * M := by omega
    have hdiv : (2 * M * r + q) / (2 * M) = r := by
      rw [Nat.mul_add_div h2M_pos r q, Nat.div_eq_of_lt hq, Nat.add_zero]
    have hmod : (2 * M * r + q) % (2 * M) = q := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hq]
    dsimp only [ψ, row0]
    simp only [hj_lt, ↓reduceIte, ↓reduceDIte]
    have hw_eq : W[(2 * M * r + q) / (2 * M)]'(Nat.div_lt_of_lt_mul hj_lt) = W[r]'hr :=
      hget _ r _ hr hdiv
    rw [hw_eq, hmod]

  have hIcc_grid : ∀ k ≤ N, (k : ℝ) / (N : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    intro k hk
    have hk_le : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
    exact ⟨div_nonneg (Nat.cast_nonneg k) (le_of_lt hN_rpos), (div_le_one hN_rpos).mpr hk_le⟩

  have hTopStar0 : ε ≤ d_star v_top (walkLoop W 0) := by
    have h0_mem : W[0]'hL_pos ∈ W := List.getElem_mem hL_pos
    have h := hEdgeStar1 (W[0]'hL_pos) h0_mem 0 ⟨le_rfl, by norm_num⟩
    rw [hWalk0]
    simpa [v_top] using h

  have hPsiStar : ∀ i ≤ N, ∀ j ≤ N,
      ε ≤ d_star (ψ (i, j)) (H ((i : ℝ) / (N : ℝ), (j : ℝ) / (N : ℝ))) := by
    intro i hi j hj
    have hi_Icc := hIcc_grid i hi
    have hj_Icc := hIcc_grid j hj
    by_cases hi0 : i = 0
    · subst hi0
      rw [Nat.cast_zero, zero_div]
      by_cases hjN : j < N
      · let r : ℕ := j / (2 * M)
        let q : ℕ := j % (2 * M)
        have hr : r < L := Nat.div_lt_of_lt_mul hjN
        have h2M_pos : 0 < 2 * M := by omega
        have hq : q < 2 * M := Nat.mod_lt j h2M_pos
        have hj_decomp : 2 * M * r + q = j := Nat.div_add_mod j (2 * M)
        have h2M_rpos : (0 : ℝ) < 2 * (M : ℝ) := by positivity
        have h2M_rne : 2 * (M : ℝ) ≠ 0 := ne_of_gt h2M_rpos
        let α : ℝ := (q : ℝ) / (2 * (M : ℝ))
        have hα0 : 0 ≤ α := div_nonneg (Nat.cast_nonneg q) (le_of_lt h2M_rpos)
        have hα1 : α < 1 := by
          dsimp [α]
          refine (div_lt_one h2M_rpos).mpr ?_
          have hq_real : (q : ℝ) < ((2 * M : ℕ) : ℝ) := by exact_mod_cast hq
          simpa [Nat.cast_mul] using hq_real
        have hs_eq : ((j : ℝ) / (N : ℝ)) * (L : ℝ) = (r : ℝ) + α := by
          have hj_real : (j : ℝ) = 2 * (M : ℝ) * (r : ℝ) + (q : ℝ) := by
            have := congrArg (fun n : ℕ => (n : ℝ)) hj_decomp.symm
            simpa [Nat.cast_add, Nat.cast_mul, mul_assoc] using this
          have hN_real : (N : ℝ) = 2 * (M : ℝ) * (L : ℝ) := by
            dsimp [N]
            push_cast
            ring
          have hL_rne : (L : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hL_pos)
          dsimp [α]
          rw [hj_real, hN_real]
          field_simp [h2M_rne, hL_rne]
        have hH0 : H (0, (j : ℝ) / (N : ℝ)) = (1 - α) • (W[r]'hr).1 + α • (W[r]'hr).2 := by
          rw [(hEnd_H ((j : ℝ) / (N : ℝ)) hj_Icc).1]
          exact hWalkEval r hr ((j : ℝ) / (N : ℝ)) α hj_Icc.1 hj_Icc.2 hα0 hα1 hs_eq
        have hψ0 : ψ (0, j) = if q < M then (W[r]'hr).1 else (W[r]'hr).2 := by
          rw [← hj_decomp]
          exact hRow0 r hr q hq
        rw [hH0, hψ0]
        have heW : W[r]'hr ∈ W := List.getElem_mem hr
        by_cases hqM : q < M
        · simp only [hqM, ↓reduceIte]
          have hα_half : α ≤ 1 / 2 := by
            dsimp [α]
            rw [div_le_iff₀ h2M_rpos]
            have hq_le : (q : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_of_lt hqM
            linarith
          exact hEdgeStar1 (W[r]'hr) heW α ⟨hα0, hα_half⟩
        · simp only [hqM, ↓reduceIte]
          have hα_half : 1 / 2 ≤ α := by
            dsimp [α]
            rw [le_div_iff₀ h2M_rpos]
            have hq_ge : (M : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.le_of_not_lt hqM
            linarith
          exact hEdgeStar2 (W[r]'hr) heW α ⟨hα_half, le_of_lt hα1⟩
      · have hj_eq : j = N := by omega
        subst hj_eq
        have hN_not_lt : ¬ (N < N) := lt_irrefl N
        rw [div_self hN_rne, ← hPer_H 0 ⟨le_rfl, zero_le_one⟩, (hEnd_H 0 ⟨le_rfl, zero_le_one⟩).1]
        dsimp only [ψ, row0]
        simp only [hN_not_lt, ↓reduceIte]
        exact hTopStar0
    · by_cases hiN : i < N
      · by_cases hjN : j < N
        · have hmem : H ((i : ℝ) / (N : ℝ), (j : ℝ) / (N : ℝ)) ∈ X :=
            hMaps_H _ hi_Icc _ hj_Icc
          dsimp only [ψ, chooseVert]
          simp only [hi0, hiN, hjN, hmem, ↓reduceIte, ↓reduceDIte]
          exact Classical.choose_spec (hPtStar _ hmem)
        · have hj_eq : j = N := by omega
          subst hj_eq
          have hN_not_lt : ¬ (N < N) := lt_irrefl N
          have hmem0 : H ((i : ℝ) / (N : ℝ), 0) ∈ X :=
            hMaps_H _ hi_Icc 0 ⟨le_rfl, zero_le_one⟩
          rw [div_self hN_rne, ← hPer_H ((i : ℝ) / (N : ℝ)) hi_Icc]
          dsimp only [ψ, chooseVert]
          simp only [hi0, hiN, hN_not_lt, hmem0, ↓reduceIte, ↓reduceDIte]
          exact Classical.choose_spec (hPtStar _ hmem0)
      · have hi_eq : i = N := by omega
        subst hi_eq
        rw [hTop j hj, div_self hN_rne, (hEnd_H ((j : ℝ) / (N : ℝ)) hj_Icc).2]
        exact hTopStar0

  have hCell : ∀ i < N, ∀ j < N, ∃ t ∈ S,
      ψ (i, j) ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧
      ψ (i, j + 1) ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧
      ψ (i + 1, j) ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧
      ψ (i + 1, j + 1) ∈ ({t.1, t.2.1, t.2.2} : Set R3) := by
    intro i hi j hj
    let p₀ : ℝ × ℝ := ((i : ℝ) / (N : ℝ), (j : ℝ) / (N : ℝ))
    have hp₀_sq : p₀ ∈ K_sq := ⟨hIcc_grid i (le_of_lt hi), hIcc_grid j (le_of_lt hj)⟩
    have hHp₀_X : H p₀ ∈ X := hMaps_H _ hp₀_sq.1 _ hp₀_sq.2
    rcases hHp₀_X with ⟨t, ht, hHp₀_t⟩
    have hCorner : ∀ i' j' : ℕ, i ≤ i' → i' ≤ i + 1 → j ≤ j' → j' ≤ j + 1 →
        ψ (i', j') ∈ ({t.1, t.2.1, t.2.2} : Set R3) := by
      intro i' j' hii' hi'1 hjj' hj'1
      have hi'N : i' ≤ N := by omega
      have hj'N : j' ≤ N := by omega
      let p' : ℝ × ℝ := ((i' : ℝ) / (N : ℝ), (j' : ℝ) / (N : ℝ))
      have hp'_sq : p' ∈ K_sq := ⟨hIcc_grid i' hi'N, hIcc_grid j' hj'N⟩
      have hd1 : dist p'.1 p₀.1 ≤ 1 / (N : ℝ) := by
        dsimp [p', p₀]
        rw [Real.dist_eq, ← sub_div]
        have hlo : (i : ℝ) ≤ (i' : ℝ) := by exact_mod_cast hii'
        have hhi : (i' : ℝ) ≤ (i : ℝ) + 1 := by exact_mod_cast hi'1
        rw [abs_of_nonneg (div_nonneg (by linarith) (le_of_lt hN_rpos))]
        exact (div_le_div_iff_of_pos_right hN_rpos).mpr (by linarith)
      have hd2 : dist p'.2 p₀.2 ≤ 1 / (N : ℝ) := by
        dsimp [p', p₀]
        rw [Real.dist_eq, ← sub_div]
        have hlo : (j : ℝ) ≤ (j' : ℝ) := by exact_mod_cast hjj'
        have hhi : (j' : ℝ) ≤ (j : ℝ) + 1 := by exact_mod_cast hj'1
        rw [abs_of_nonneg (div_nonneg (by linarith) (le_of_lt hN_rpos))]
        exact (div_le_div_iff_of_pos_right hN_rpos).mpr (by linarith)
      have hdist_p : dist p' p₀ < δ := by
        rw [Prod.dist_eq]
        exact lt_of_le_of_lt (max_le hd1 hd2) hStep_lt_δ
      have hdist_H : dist (H p') (H p₀) < ε := hUnif_H p' hp'_sq p₀ hp₀_sq hdist_p
      exact hStarMem (hPsiStar i' hi'N j' hj'N) hdist_H t ht hHp₀_t
    exact ⟨t, ht,
      hCorner i j le_rfl (Nat.le_succ i) le_rfl (Nat.le_succ j),
      hCorner i (j + 1) le_rfl (Nat.le_succ i) (Nat.le_succ j) le_rfl,
      hCorner (i + 1) j (Nat.le_succ i) le_rfl le_rfl (Nat.le_succ j),
      hCorner (i + 1) (j + 1) (Nat.le_succ i) le_rfl (Nat.le_succ j) le_rfl⟩

  
  let B₁ : Submodule ℚ (R3 × R3 → ℚ) :=
    Submodule.span ℚ {b : R3 × R3 → ℚ | ∃ t ∈ S, b = triBdry1 t}
  change walkChain1 W ∈ B₁

  have hPairSelf : ∀ a : R3, pairChain1 a a = 0 := by
    intro a
    ext p
    dsimp [pairChain1]
    ring

  have hPairSwap : ∀ a b : R3, pairChain1 b a = -pairChain1 a b := by
    intro a b
    ext p
    dsimp [pairChain1]
    ring

  have hTriMem : ∀ t ∈ S,
      ∀ x ∈ ({t.1, t.2.1, t.2.2} : Set R3),
      ∀ y ∈ ({t.1, t.2.1, t.2.2} : Set R3),
      ∀ z ∈ ({t.1, t.2.1, t.2.2} : Set R3),
        pairChain1 x y + pairChain1 y z + pairChain1 z x ∈ B₁ := by
    intro t ht x hx y hy z hz
    by_cases hxy : x = y
    · subst hxy
      rw [hPairSelf, zero_add, hPairSwap x z, add_neg_cancel]
      exact B₁.zero_mem
    · by_cases hyz : y = z
      · subst hyz
        rw [hPairSelf, add_zero, hPairSwap x y, add_neg_cancel]
        exact B₁.zero_mem
      · by_cases hzx : z = x
        · subst hzx
          rw [hPairSelf, add_zero, hPairSwap z y, add_neg_cancel]
          exact B₁.zero_mem
        · have ht_pos : triBdry1 t ∈ B₁ := Submodule.subset_span ⟨t, ht, rfl⟩
          have ht_neg : -triBdry1 t ∈ B₁ := B₁.neg_mem ht_pos
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy hz
          rcases hx with rfl | rfl | rfl <;>
            rcases hy with rfl | rfl | rfl <;>
            rcases hz with rfl | rfl | rfl
          
          · exact absurd rfl hxy
          
          · exact absurd rfl hxy
          
          · exact absurd rfl hxy
          
          · exact absurd rfl hzx
          
          · exact absurd rfl hyz
          
          · exact ht_pos
          
          · exact absurd rfl hzx
          
          · have hEq : pairChain1 t.1 t.2.2 + pairChain1 t.2.2 t.2.1 + pairChain1 t.2.1 t.1 =
                -triBdry1 t := by
              unfold triBdry1
              rw [hPairSwap t.2.2 t.1, hPairSwap t.2.1 t.2.2, hPairSwap t.1 t.2.1]
              abel
            rwa [hEq]
          
          · exact absurd rfl hyz
          
          · exact absurd rfl hyz
          
          · exact absurd rfl hzx
          
          · have hEq : pairChain1 t.2.1 t.1 + pairChain1 t.1 t.2.2 + pairChain1 t.2.2 t.2.1 =
                -triBdry1 t := by
              unfold triBdry1
              rw [hPairSwap t.1 t.2.1, hPairSwap t.2.2 t.1, hPairSwap t.2.1 t.2.2]
              abel
            rwa [hEq]
          
          · exact absurd rfl hxy
          
          · exact absurd rfl hxy
          
          · exact absurd rfl hxy
          
          · have hEq : pairChain1 t.2.1 t.2.2 + pairChain1 t.2.2 t.1 + pairChain1 t.1 t.2.1 =
                triBdry1 t := by
              unfold triBdry1
              abel
            rwa [hEq]
          
          · exact absurd rfl hzx
          
          · exact absurd rfl hyz
          
          · exact absurd rfl hyz
          
          · have hEq : pairChain1 t.2.2 t.1 + pairChain1 t.1 t.2.1 + pairChain1 t.2.1 t.2.2 =
                triBdry1 t := by
              unfold triBdry1
              abel
            rwa [hEq]
          
          · exact absurd rfl hzx
          
          · have hEq : pairChain1 t.2.2 t.2.1 + pairChain1 t.2.1 t.1 + pairChain1 t.1 t.2.2 =
                -triBdry1 t := by
              unfold triBdry1
              rw [hPairSwap t.2.1 t.2.2, hPairSwap t.1 t.2.1, hPairSwap t.2.2 t.1]
              abel
            rwa [hEq]
          
          · exact absurd rfl hyz
          
          · exact absurd rfl hzx
          
          · exact absurd rfl hxy
          
          · exact absurd rfl hxy
          
          · exact absurd rfl hxy

  let horiz : ℕ → ℕ → (R3 × R3 → ℚ) := fun i j => pairChain1 (ψ (i, j)) (ψ (i, j + 1))
  let vert : ℕ → ℕ → (R3 × R3 → ℚ) := fun i j => pairChain1 (ψ (i, j)) (ψ (i + 1, j))
  let rowSum : ℕ → (R3 × R3 → ℚ) := fun i => ∑ j ∈ Finset.range N, horiz i j

  have hSqMem : ∀ i < N, ∀ j < N,
      (horiz i j - horiz (i + 1) j) + (vert i (j + 1) - vert i j) ∈ B₁ := by
    intro i hi j hj
    obtain ⟨t, ht, h00, h01, h10, h11⟩ := hCell i hi j hj
    have h1 := hTriMem t ht _ h00 _ h01 _ h11
    have h2 := hTriMem t ht _ h00 _ h11 _ h10
    have hsum := B₁.add_mem h1 h2
    have hEq :
        (pairChain1 (ψ (i, j)) (ψ (i, j + 1)) +
          pairChain1 (ψ (i, j + 1)) (ψ (i + 1, j + 1)) +
          pairChain1 (ψ (i + 1, j + 1)) (ψ (i, j))) +
        (pairChain1 (ψ (i, j)) (ψ (i + 1, j + 1)) +
          pairChain1 (ψ (i + 1, j + 1)) (ψ (i + 1, j)) +
          pairChain1 (ψ (i + 1, j)) (ψ (i, j))) =
        (horiz i j - horiz (i + 1) j) + (vert i (j + 1) - vert i j) := by
      dsimp only [horiz, vert]
      rw [hPairSwap (ψ (i, j)) (ψ (i + 1, j + 1)),
          hPairSwap (ψ (i + 1, j)) (ψ (i + 1, j + 1)),
          hPairSwap (ψ (i, j)) (ψ (i + 1, j))]
      abel
    rwa [hEq] at hsum

  have hRowDiff : ∀ i < N, rowSum i - rowSum (i + 1) ∈ B₁ := by
    intro i hi
    have hsum : ∑ j ∈ Finset.range N,
        ((horiz i j - horiz (i + 1) j) + (vert i (j + 1) - vert i j)) ∈ B₁ :=
      B₁.sum_mem fun j hj => hSqMem i hi j (Finset.mem_range.mp hj)
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_range_sub (fun j => vert i j) N] at hsum
    have hvertPer : vert i N = vert i 0 := by
      dsimp only [vert]
      rw [hPer i (le_of_lt hi), hPer (i + 1) (by omega)]
    rw [hvertPer, sub_self, add_zero] at hsum
    exact hsum

  have hRow0_sub_RowN : rowSum 0 - rowSum N ∈ B₁ := by
    have hsum : ∑ i ∈ Finset.range N, (rowSum i - rowSum (i + 1)) ∈ B₁ :=
      B₁.sum_mem fun i hi => hRowDiff i (Finset.mem_range.mp hi)
    rwa [Finset.sum_range_sub' rowSum N] at hsum

  have hRowN_zero : rowSum N = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj_lt : j < N := Finset.mem_range.mp hj
    dsimp only [horiz]
    rw [hTop j (le_of_lt hj_lt), hTop (j + 1) (by omega), hPairSelf]

  have hRow0_mem : rowSum 0 ∈ B₁ := by
    simpa [hRowN_zero] using hRow0_sub_RowN

  have hRow0_prefix : ∀ k ≤ L,
      ∑ j ∈ Finset.range (2 * M * k), horiz 0 j =
        ((W.take k).map fun e => pairChain1 e.1 e.2).sum := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk1
      have hk : k < L := Nat.lt_of_succ_le hk1
      have hmul_succ : 2 * M * (k + 1) = 2 * M * k + 2 * M := by ring
      rw [hmul_succ, Finset.sum_range_add, ih (le_of_lt hk),
          List.take_succ_eq_append_getElem hk, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      congr 1
      rw [Finset.sum_eq_single (M - 1)]
      · have hM_sub_lt2M : M - 1 < 2 * M := by omega
        have hM_sub_ltM : M - 1 < M := by omega
        have hM_lt2M : M < 2 * M := by omega
        have hM_not_ltM : ¬ (M < M) := lt_irrefl M
        have hidx_next : 2 * M * k + (M - 1) + 1 = 2 * M * k + M := by omega
        dsimp only [horiz]
        rw [hidx_next, hRow0 k hk (M - 1) hM_sub_lt2M, hRow0 k hk M hM_lt2M]
        simp only [hM_sub_ltM, hM_not_ltM, ↓reduceIte]
      · intro q hq_mem hq_ne
        have hq_lt2M : q < 2 * M := Finset.mem_range.mp hq_mem
        dsimp only [horiz]
        by_cases hq_lt_sub : q < M - 1
        · have hq_ltM : q < M := by omega
          have hq1_ltM : q + 1 < M := by omega
          have hq1_lt2M : q + 1 < 2 * M := by omega
          have hidx : 2 * M * k + q + 1 = 2 * M * k + (q + 1) := by omega
          rw [hidx, hRow0 k hk q hq_lt2M, hRow0 k hk (q + 1) hq1_lt2M]
          simp only [hq_ltM, hq1_ltM, ↓reduceIte, hPairSelf]
        · have hq_geM : M ≤ q := by omega
          have hq_not_ltM : ¬ (q < M) := not_lt.mpr hq_geM
          by_cases hq1_lt2M : q + 1 < 2 * M
          · have hq1_not_ltM : ¬ (q + 1 < M) := by omega
            have hidx : 2 * M * k + q + 1 = 2 * M * k + (q + 1) := by omega
            rw [hidx, hRow0 k hk q hq_lt2M, hRow0 k hk (q + 1) hq1_lt2M]
            simp only [hq_not_ltM, hq1_not_ltM, ↓reduceIte, hPairSelf]
          · have hq1_eq : q + 1 = 2 * M := by omega
            have hidx : 2 * M * k + q + 1 = 2 * M * (k + 1) := by linear_combination hq1_eq
            rw [hRow0 k hk q hq_lt2M, hidx]
            simp only [hq_not_ltM, ↓reduceIte]
            rcases lt_or_eq_of_le hk1 with hk1_lt | hk1_eq
            · have h0_lt2M : 0 < 2 * M := by omega
              have h0_ltM : 0 < M := by omega
              have hright : ψ (0, 2 * M * (k + 1)) = (W[k + 1]'hk1_lt).1 := by
                simpa [h0_ltM] using hRow0 (k + 1) hk1_lt 0 h0_lt2M
              have hch : (W[k]'hk).2 = (W[k + 1]'hk1_lt).1 := by
                have hc := hWalkChain k hk1_lt
                rwa [hget k k (Nat.lt_of_succ_lt hk1_lt) hk rfl] at hc
              rw [hright, hch, hPairSelf]
            · have hrightN : 2 * M * (k + 1) = N := by
                dsimp [N]
                rw [hk1_eq]
              have hpsi00 : ψ (0, 0) = (W[0]'hL_pos).1 := by
                have h0_lt2M : 0 < 2 * M := by omega
                have h0_ltM : 0 < M := by omega
                simpa [h0_ltM] using hRow0 0 hL_pos 0 h0_lt2M
              have hpsi0N : ψ (0, N) = (W[0]'hL_pos).1 := by
                rw [hPer 0 (Nat.zero_le N), hpsi00]
              have hk_eq_last : k = W.length - 1 := by
                dsimp [L] at hk1_eq
                omega
              have hcl : (W[k]'hk).2 = (W[0]'hL_pos).1 := by
                rw [hget k (W.length - 1) hk
                  (Nat.sub_lt (List.length_pos_of_ne_nil hW_ne) Nat.zero_lt_one) hk_eq_last]
                exact hWalkClose
              rw [hrightN, hpsi0N, hcl, hPairSelf]
      · intro hnot
        exfalso
        exact hnot (Finset.mem_range.mpr (by omega))

  have hRow0_eq : rowSum 0 = walkChain1 W := by
    dsimp [rowSum, N, walkChain1]
    rw [hRow0_prefix L le_rfl, List.take_length]

  rwa [← hRow0_eq]


theorem high_genus_torus_winding_kernel_loop : ∀ (S : List AnnTri3) (Φ : R3 → R3),
      S ≠ [] →
      IsOrientedTriSurf2 S →
      annBdryEdges S ≠ [] →
      IsPreconnected (annSurfCarrier S) →
      4 ≤ annNegTwoChi S →
      ContinuousOn Φ (annSurfCarrier S) →
      Set.MapsTo Φ (annSurfCarrier S) (plTorusShell (1 / 4) (1 / 2)) →
      ∃ γ₀ : ℝ → R3,
        ContinuousOn γ₀ (Set.Icc (0 : ℝ) 1) ∧
        γ₀ 0 = γ₀ 1 ∧
        Set.MapsTo γ₀ (Set.Icc (0 : ℝ) 1) (annSurfCarrier S) ∧
        ¬ IsNullhomotopicLoopIn (annSurfCarrier S) γ₀ ∧
        IsNullhomotopicLoopIn (plTorusShell (1 / 4) (1 / 2)) (Φ ∘ γ₀) :=
by
  intro S Φ hS_ne hSurf hBdry_ne hConn hChi hCont_Φ hMaps_Φ
  obtain ⟨δθ, ψ_ang, hAnti, hTri, hMod1, hWalkNull⟩ :=
    torus_shell_edge_cocycle_and_walk_nullhomotopy S Φ hS_ne hSurf hCont_Φ hMaps_Φ
  obtain ⟨W, hWalk, hSum0, hNotBdry⟩ :=
    high_genus_cocycle_kernel_closed_walk S δθ ψ_ang
      hS_ne hSurf hBdry_ne hConn hChi hAnti hTri hMod1
  obtain ⟨hCont_loop, hClosed_loop, hMaps_loop, hNull_shell⟩ :=
    hWalkNull W hWalk hSum0
  have hEss_loop : ¬ IsNullhomotopicLoopIn (annSurfCarrier S) (walkLoop W) :=
    closed_walk_essential_of_not_surf_boundary1 S W hS_ne hSurf hWalk hNotBdry
  exact ⟨walkLoop W, hCont_loop, hClosed_loop, hMaps_loop, hEss_loop, hNull_shell⟩


theorem planar_square_frame_tri_surf_zero_chi : ∀ (c r₁ r₂ : ℝ) (T_cap : List AnnTri3),
      0 < r₁ →
      r₁ < r₂ →
      IsOrientedTriSurf2 T_cap →
      annSurfCarrier T_cap = planarFrame c r₁ r₂ →
      annBdryCarrier T_cap = planarFrameBdry c r₁ ∪ planarFrameBdry c r₂ →
      annNegTwoChi T_cap = 0 :=
by
  intro c r₁ r₂ T_cap hr₁ hr₁₂ hSurf hCar hBdry
  classical
  have hr₁_nn : 0 ≤ r₁ := le_of_lt hr₁
  have hr₁₂_le : r₁ ≤ r₂ := le_of_lt hr₁₂
  have hr₂ : 0 < r₂ := lt_trans hr₁ hr₁₂
  have hr₂_nn : 0 ≤ r₂ := le_of_lt hr₂
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  let f_rad : R3 → ℝ := fun u => max (|u 0 - 2|) (|u 2|)
  have hCont_rad : Continuous f_rad :=
    (((hCont_coord 0).sub continuous_const).abs).max ((hCont_coord 2).abs)
  have hMkR3_0 : ∀ a b d : ℝ, (BraidClosure.mkR3 a b d) 0 = a := fun _ _ _ => rfl
  have hMkR3_1 : ∀ a b d : ℝ, (BraidClosure.mkR3 a b d) 1 = b := fun _ _ _ => rfl
  have hMkR3_2 : ∀ a b d : ℝ, (BraidClosure.mkR3 a b d) 2 = d := fun _ _ _ => rfl

  have hConvLo : ∀ {α β a d₁ d₂ : ℝ}, 0 ≤ α → 0 ≤ β → α + β = 1 → a ≤ d₁ → a ≤ d₂ →
      a ≤ α * d₁ + β * d₂ := by
    intro α β a d₁ d₂ hα hβ hαβ hd₁ hd₂
    calc a = (α + β) * a := by rw [hαβ, one_mul]
      _ = α * a + β * a := by ring
      _ ≤ α * d₁ + β * d₂ :=
        add_le_add (mul_le_mul_of_nonneg_left hd₁ hα) (mul_le_mul_of_nonneg_left hd₂ hβ)
  have hConvHi : ∀ {α β b d₁ d₂ : ℝ}, 0 ≤ α → 0 ≤ β → α + β = 1 → d₁ ≤ b → d₂ ≤ b →
      α * d₁ + β * d₂ ≤ b := by
    intro α β b d₁ d₂ hα hβ hαβ hd₁ hd₂
    calc α * d₁ + β * d₂
        ≤ α * b + β * b :=
          add_le_add (mul_le_mul_of_nonneg_left hd₁ hα) (mul_le_mul_of_nonneg_left hd₂ hβ)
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

  have hPreconnFrame : ∀ a b : ℝ, 0 ≤ a → a ≤ b → IsPreconnected (planarFrame c a b) := by
    intro a b ha hab
    have hb : 0 ≤ b := le_trans ha hab
    let B_E : Set R3 := {u | 2 + a ≤ u 0 ∧ u 0 ≤ 2 + b ∧ c ≤ u 1 ∧ u 1 ≤ c ∧ -b ≤ u 2 ∧ u 2 ≤ b}
    let B_N : Set R3 := {u | 2 - b ≤ u 0 ∧ u 0 ≤ 2 + b ∧ c ≤ u 1 ∧ u 1 ≤ c ∧ a ≤ u 2 ∧ u 2 ≤ b}
    let B_W : Set R3 := {u | 2 - b ≤ u 0 ∧ u 0 ≤ 2 - a ∧ c ≤ u 1 ∧ u 1 ≤ c ∧ -b ≤ u 2 ∧ u 2 ≤ b}
    let B_S : Set R3 := {u | 2 - b ≤ u 0 ∧ u 0 ≤ 2 + b ∧ c ≤ u 1 ∧ u 1 ≤ c ∧ -b ≤ u 2 ∧ u 2 ≤ -a}
    have hPE : IsPreconnected B_E := (hBoxConv _ _ _ _ _ _).isPreconnected
    have hPN : IsPreconnected B_N := (hBoxConv _ _ _ _ _ _).isPreconnected
    have hPW : IsPreconnected B_W := (hBoxConv _ _ _ _ _ _).isPreconnected
    have hPS : IsPreconnected B_S := (hBoxConv _ _ _ _ _ _).isPreconnected
    have hEN : IsPreconnected (B_E ∪ B_N) := by
      refine hPE.union (BraidClosure.mkR3 (2 + b) c b) ?_ ?_ hPN
      · exact ⟨by change 2 + a ≤ 2 + b; linarith, le_rfl, le_rfl, le_rfl,
               by change -b ≤ b; linarith, le_rfl⟩
      · exact ⟨by change 2 - b ≤ 2 + b; linarith, le_rfl, le_rfl, le_rfl, hab, le_rfl⟩
    have hENW : IsPreconnected ((B_E ∪ B_N) ∪ B_W) := by
      refine hEN.union (BraidClosure.mkR3 (2 - b) c b) ?_ ?_ hPW
      · right
        exact ⟨le_rfl, by change 2 - b ≤ 2 + b; linarith, le_rfl, le_rfl, hab, le_rfl⟩
      · exact ⟨le_rfl, by change 2 - b ≤ 2 - a; linarith, le_rfl, le_rfl,
               by change -b ≤ b; linarith, le_rfl⟩
    have hENWS : IsPreconnected (((B_E ∪ B_N) ∪ B_W) ∪ B_S) := by
      refine hENW.union (BraidClosure.mkR3 (2 - b) c (-b)) ?_ ?_ hPS
      · right
        exact ⟨le_rfl, by change 2 - b ≤ 2 - a; linarith, le_rfl, le_rfl, le_rfl,
               by change -b ≤ b; linarith⟩
      · exact ⟨le_rfl, by change 2 - b ≤ 2 + b; linarith, le_rfl, le_rfl, le_rfl,
               by change -b ≤ -a; linarith⟩
    have hEqBoxes : planarFrame c a b = (((B_E ∪ B_N) ∪ B_W) ∪ B_S) := by
      ext u
      constructor
      · rintro ⟨h_lo, h_hi, hu1⟩
        have h0_abs : |u 0 - 2| ≤ b := le_trans (le_max_left _ _) h_hi
        have h2_abs : |u 2| ≤ b := le_trans (le_max_right _ _) h_hi
        rcases abs_le.mp h0_abs with ⟨h0_lo, h0_hi⟩
        rcases abs_le.mp h2_abs with ⟨h2_lo, h2_hi⟩
        rcases le_max_iff.mp h_lo with h0_big | h2_big
        · rcases le_abs.mp h0_big with h0_pos | h0_neg
          · left; left; left
            exact ⟨by linarith, by linarith, le_of_eq hu1.symm, le_of_eq hu1, h2_lo, h2_hi⟩
          · left; right
            exact ⟨by linarith, by linarith, le_of_eq hu1.symm, le_of_eq hu1, h2_lo, h2_hi⟩
        · rcases le_abs.mp h2_big with h2_pos | h2_neg
          · left; left; right
            exact ⟨by linarith, by linarith, le_of_eq hu1.symm, le_of_eq hu1, h2_pos, h2_hi⟩
          · right
            exact ⟨by linarith, by linarith, le_of_eq hu1.symm, le_of_eq hu1, h2_lo, by linarith⟩
      · rintro (((hE | hN) | hW) | hS)
        · rcases hE with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
          refine ⟨le_trans (by linarith [le_abs_self (u 0 - 2)]) (le_max_left _ _),
            max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨h2a, h2b⟩),
            le_antisymm h1b h1a⟩
        · rcases hN with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
          refine ⟨le_trans (by linarith [le_abs_self (u 2)]) (le_max_right _ _),
            max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, h2b⟩),
            le_antisymm h1b h1a⟩
        · rcases hW with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
          refine ⟨le_trans (by linarith [neg_le_abs (u 0 - 2)]) (le_max_left _ _),
            max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨h2a, h2b⟩),
            le_antisymm h1b h1a⟩
        · rcases hS with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
          refine ⟨le_trans (by linarith [neg_le_abs (u 2)]) (le_max_right _ _),
            max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨h2a, by linarith⟩),
            le_antisymm h1b h1a⟩
    rw [hEqBoxes]
    exact hENWS

  have hBdryEqFrame : ∀ r : ℝ, planarFrameBdry c r = planarFrame c r r := by
    intro r
    ext u
    constructor
    · rintro ⟨hr_eq, hu1⟩
      exact ⟨le_of_eq hr_eq.symm, le_of_eq hr_eq, hu1⟩
    · rintro ⟨hr_lo, hr_hi, hu1⟩
      exact ⟨le_antisymm hr_hi hr_lo, hu1⟩

  have hClosedBdry : ∀ r : ℝ, IsClosed (planarFrameBdry c r) := by
    intro r
    have hEq : planarFrameBdry c r = {u : R3 | f_rad u = r} ∩ {u : R3 | u 1 = c} := rfl
    rw [hEq]
    exact (isClosed_eq hCont_rad continuous_const).inter
      (isClosed_eq (hCont_coord 1) continuous_const)

  have hPtBdry : ∀ r : ℝ, 0 ≤ r → BraidClosure.mkR3 (2 + r) c 0 ∈ planarFrameBdry c r := by
    intro r hr
    refine ⟨?_, rfl⟩
    change max (|(BraidClosure.mkR3 (2 + r) c 0) 0 - 2|) (|(BraidClosure.mkR3 (2 + r) c 0) 2|) = r
    rw [hMkR3_0, hMkR3_2, show 2 + r - 2 = r by ring, abs_of_nonneg hr, abs_zero, max_eq_left hr]

  have hNonempty₁ : (planarFrameBdry c r₁).Nonempty := ⟨_, hPtBdry r₁ hr₁_nn⟩
  have hNonempty₂ : (planarFrameBdry c r₂).Nonempty := ⟨_, hPtBdry r₂ hr₂_nn⟩
  have hDisj₁₂ : Disjoint (planarFrameBdry c r₁) (planarFrameBdry c r₂) := by
    rw [Set.disjoint_left]
    rintro u ⟨hu₁, _⟩ ⟨hu₂, _⟩
    have hEq : r₁ = r₂ := hu₁.symm.trans hu₂
    linarith

  have hp₁_car : BraidClosure.mkR3 (2 + r₁) c 0 ∈ annSurfCarrier T_cap := by
    rw [hCar]
    have hb₁ := hPtBdry r₁ hr₁_nn
    exact ⟨le_of_eq hb₁.1.symm, by linarith [hb₁.1], hb₁.2⟩

  have hNe_T : T_cap ≠ [] := by
    intro hNil
    rw [hNil] at hp₁_car
    rcases hp₁_car with ⟨_, ht, _⟩
    cases ht

  have hNe_Bdry : annBdryEdges T_cap ≠ [] := by
    intro hNil
    have hp₁_bdry : BraidClosure.mkR3 (2 + r₁) c 0 ∈ annBdryCarrier T_cap := by
      rw [hBdry]
      exact Or.inl (hPtBdry r₁ hr₁_nn)
    dsimp only [annBdryCarrier] at hp₁_bdry
    rw [hNil] at hp₁_bdry
    rcases hp₁_bdry with ⟨_, he, _⟩
    cases he

  have hPreconn_T : IsPreconnected (annSurfCarrier T_cap) := by
    rw [hCar]
    exact hPreconnFrame r₁ r₂ hr₁_nn hr₁₂_le
  have hPreconn_B₁ : IsPreconnected (planarFrameBdry c r₁) := by
    rw [hBdryEqFrame r₁]
    exact hPreconnFrame r₁ r₁ hr₁_nn le_rfl
  have hPreconn_B₂ : IsPreconnected (planarFrameBdry c r₂) := by
    rw [hBdryEqFrame r₂]
    exact hPreconnFrame r₂ r₂ hr₂_nn le_rfl

  obtain ⟨g, hg⟩ := oriented_tri_surf_bdry_cycles_and_genus_parity
    T_cap (planarFrameBdry c r₁) (planarFrameBdry c r₂)
    hNe_T hSurf hPreconn_T
    (hClosedBdry r₁) (hClosedBdry r₂)
    hNonempty₁ hNonempty₂
    hPreconn_B₁ hPreconn_B₂
    hDisj₁₂ hBdry

  by_cases hg0 : g = 0
  · omega
  · exfalso
    have hGe4 : 4 ≤ annNegTwoChi T_cap := by omega
    let d_cl : R3 → ℝ := fun u => max (f_rad u) r₁
    have hCont_d : Continuous d_cl := hCont_rad.max continuous_const
    have hNe_d : ∀ u : R3, d_cl u ≠ 0 :=
      fun u => ne_of_gt (lt_of_lt_of_le hr₁ (le_max_right _ _))
    let Φ : R3 → R3 := fun u =>
      BraidClosure.mkR3 ((2 / d_cl u) * (u 0 - 2)) ((2 / d_cl u) * (u 2)) (3 / 8)
    have hCont_Φ : Continuous Φ := by
      have hCont_sc : Continuous (fun u : R3 => 2 / d_cl u) :=
        continuous_const.div hCont_d hNe_d
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      fin_cases i <;> dsimp [Φ, BraidClosure.mkR3]
      · exact hCont_sc.mul ((hCont_coord 0).sub continuous_const)
      · exact hCont_sc.mul (hCont_coord 2)
      · exact continuous_const
    have hΦ_max : ∀ u ∈ planarFrame c r₁ r₂,
        d_cl u = f_rad u ∧ max (|(Φ u) 0|) (|(Φ u) 1|) = 2 := by
      rintro u ⟨hu_lo, _, _⟩
      have hd_eq : d_cl u = f_rad u := max_eq_left hu_lo
      have hf_pos : 0 < f_rad u := lt_of_lt_of_le hr₁ hu_lo
      have hf_ne : f_rad u ≠ 0 := ne_of_gt hf_pos
      have hsc_pos : 0 < 2 / f_rad u := div_pos (by norm_num) hf_pos
      have hsc_nn : 0 ≤ 2 / f_rad u := le_of_lt hsc_pos
      refine ⟨hd_eq, ?_⟩
      change max (|((2 / d_cl u) * (u 0 - 2))|) (|((2 / d_cl u) * (u 2))|) = 2
      rw [hd_eq, abs_mul, abs_mul, abs_of_pos hsc_pos, ← mul_max_of_nonneg _ _ hsc_nn]
      change (2 / f_rad u) * f_rad u = 2
      exact div_mul_cancel₀ 2 hf_ne
    have hMaps_Φ : Set.MapsTo Φ (annSurfCarrier T_cap) (plTorusShell (1 / 4) (1 / 2)) := by
      intro u hu
      rw [hCar] at hu
      have hmax := (hΦ_max u hu).2
      have hΦ2 : (Φ u) 2 = 3 / 8 := rfl
      have hdist : plTorusDist (Φ u) = 3 / 8 := by
        dsimp only [plTorusDist]
        rw [hmax, hΦ2]
        norm_num
      exact ⟨by rw [hdist]; norm_num, by rw [hdist]; norm_num⟩

    obtain ⟨γ₀, hCont_γ₀, hLoop_γ₀, hMaps_γ₀, hEss_γ₀, hNull_Φγ₀⟩ :=
      high_genus_torus_winding_kernel_loop T_cap Φ
        hNe_T hSurf hNe_Bdry hPreconn_T hGe4 hCont_Φ.continuousOn hMaps_Φ
    obtain ⟨H₁, hCont_H₁, hMaps_H₁, hEnd_H₁, hPer_H₁⟩ := hNull_Φγ₀

    let M_cl : R3 → ℝ := fun w => max (max (|w 0|) (|w 1|)) (3 / 2)
    have hCont_M : Continuous M_cl :=
      ((hCont_coord 0).abs.max (hCont_coord 1).abs).max continuous_const
    have hNe_M : ∀ w : R3, M_cl w ≠ 0 :=
      fun w => ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
    let Ψ : R3 → R3 := fun w =>
      BraidClosure.mkR3 (2 + (r₁ / M_cl w) * w 0) c ((r₁ / M_cl w) * w 1)
    have hCont_Ψ : Continuous Ψ := by
      have hCont_sc : Continuous (fun w : R3 => r₁ / M_cl w) :=
        continuous_const.div hCont_M hNe_M
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      fin_cases i <;> dsimp [Ψ, BraidClosure.mkR3]
      · exact continuous_const.add (hCont_sc.mul (hCont_coord 0))
      · exact continuous_const
      · exact hCont_sc.mul (hCont_coord 1)
    have hMaps_Ψ : ∀ w ∈ plTorusShell (1 / 4) (1 / 2), Ψ w ∈ planarFrame c r₁ r₂ := by
      rintro w ⟨_, hw_hi⟩
      let M₀ : ℝ := max (|w 0|) (|w 1|)
      have hsub : |M₀ - 2| ≤ 1 / 2 := le_trans (le_max_left _ _) hw_hi
      have hM_lo : 3 / 2 ≤ M₀ := by linarith [(abs_le.mp hsub).1]
      have hM_pos : 0 < M₀ := by linarith
      have hM_ne : M₀ ≠ 0 := ne_of_gt hM_pos
      have hM_eq : M_cl w = M₀ := max_eq_left hM_lo
      have hsc_pos : 0 < r₁ / M₀ := div_pos hr₁ hM_pos
      have hsc_nn : 0 ≤ r₁ / M₀ := le_of_lt hsc_pos
      have hΨ_rad : f_rad (Ψ w) = r₁ := by
        change max (|(2 + (r₁ / M_cl w) * w 0) - 2|) (|(r₁ / M_cl w) * w 1|) = r₁
        rw [hM_eq, show 2 + (r₁ / M₀) * w 0 - 2 = (r₁ / M₀) * w 0 by ring,
          abs_mul, abs_mul, abs_of_pos hsc_pos, ← mul_max_of_nonneg _ _ hsc_nn]
        change (r₁ / M₀) * M₀ = r₁
        exact div_mul_cancel₀ r₁ hM_ne
      exact ⟨le_of_eq hΨ_rad.symm, le_trans (le_of_eq hΨ_rad) hr₁₂_le, rfl⟩

    have hLerpFrame : ∀ u ∈ planarFrame c r₁ r₂, ∀ α ∈ Set.Icc (0 : ℝ) 1,
        (1 - α) • u + α • Ψ (Φ u) ∈ planarFrame c r₁ r₂ := by
      rintro u hu α ⟨hα0, hα1⟩
      obtain ⟨hd_eq, hmax_Φ⟩ := hΦ_max u hu
      rcases hu with ⟨hu_lo, hu_hi, hu1⟩
      have hf_pos : 0 < f_rad u := lt_of_lt_of_le hr₁ hu_lo
      have hf_ne : f_rad u ≠ 0 := ne_of_gt hf_pos
      have hM_Φ : M_cl (Φ u) = 2 := by
        dsimp only [M_cl]
        rw [hmax_Φ]
        norm_num
      have hΨΦ0 : (Ψ (Φ u)) 0 = 2 + (r₁ / f_rad u) * (u 0 - 2) := by
        change 2 + (r₁ / M_cl (Φ u)) * ((2 / d_cl u) * (u 0 - 2)) = 2 + (r₁ / f_rad u) * (u 0 - 2)
        rw [hM_Φ, hd_eq]
        ring
      have hΨΦ1 : (Ψ (Φ u)) 1 = c := rfl
      have hΨΦ2 : (Ψ (Φ u)) 2 = (r₁ / f_rad u) * (u 2) := by
        change (r₁ / M_cl (Φ u)) * ((2 / d_cl u) * (u 2)) = (r₁ / f_rad u) * (u 2)
        rw [hM_Φ, hd_eq]
        ring
      let z : R3 := (1 - α) • u + α • Ψ (Φ u)
      let lam : ℝ := (1 - α) + α * (r₁ / f_rad u)
      have h1α0 : 0 ≤ 1 - α := by linarith
      have hdiv_pos : 0 < r₁ / f_rad u := div_pos hr₁ hf_pos
      have hlam_nn : 0 ≤ lam := add_nonneg h1α0 (mul_nonneg hα0 (le_of_lt hdiv_pos))
      have hz0 : z 0 - 2 = lam * (u 0 - 2) := by
        change (1 - α) * u 0 + α * (Ψ (Φ u)) 0 - 2 = lam * (u 0 - 2)
        rw [hΨΦ0]
        dsimp only [lam]
        ring
      have hz1 : z 1 = c := by
        change (1 - α) * u 1 + α * (Ψ (Φ u)) 1 = c
        rw [hu1, hΨΦ1]
        ring
      have hz2 : z 2 = lam * u 2 := by
        change (1 - α) * u 2 + α * (Ψ (Φ u)) 2 = lam * u 2
        rw [hΨΦ2]
        dsimp only [lam]
        ring
      have hz_rad : f_rad z = (1 - α) * f_rad u + α * r₁ := by
        dsimp only [f_rad]
        rw [hz0, hz2, abs_mul, abs_mul, abs_of_nonneg hlam_nn,
          ← mul_max_of_nonneg _ _ hlam_nn]
        change lam * f_rad u = (1 - α) * f_rad u + α * r₁
        dsimp only [lam]
        calc ((1 - α) + α * (r₁ / f_rad u)) * f_rad u
            = (1 - α) * f_rad u + α * ((r₁ / f_rad u) * f_rad u) := by ring
          _ = (1 - α) * f_rad u + α * r₁ := by rw [div_mul_cancel₀ r₁ hf_ne]
      refine ⟨?_, ?_, hz1⟩
      · change r₁ ≤ f_rad z
        rw [hz_rad]
        nlinarith
      · change f_rad z ≤ r₂
        rw [hz_rad]
        nlinarith

    let H_full : ℝ × ℝ → R3 := fun p =>
      if p.1 ≤ 1 / 2 then
        (1 - 2 * p.1) • γ₀ p.2 + (2 * p.1) • Ψ (Φ (γ₀ p.2))
      else if p.1 ≤ 3 / 4 then
        Ψ (H₁ (4 * p.1 - 2, p.2))
      else
        (4 - 4 * p.1) • Ψ (Φ (γ₀ 0)) + (4 * p.1 - 3) • γ₀ 0

    let R₁ : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) 1
    let R₂ : Set (ℝ × ℝ) := Set.Icc (1 / 2 : ℝ) (3 / 4) ×ˢ Set.Icc (0 : ℝ) 1
    let R₃ : Set (ℝ × ℝ) := Set.Icc (3 / 4 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
    have hCl₁ : IsClosed R₁ := isClosed_Icc.prod isClosed_Icc
    have hCl₂ : IsClosed R₂ := isClosed_Icc.prod isClosed_Icc
    have hCl₃ : IsClosed R₃ := isClosed_Icc.prod isClosed_Icc
    have hSqUnion : Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 = (R₁ ∪ R₂) ∪ R₃ := by
      ext ⟨s, t⟩
      simp only [R₁, R₂, R₃, Set.mem_prod, Set.mem_Icc, Set.mem_union]
      constructor
      · rintro ⟨⟨hs0, hs1⟩, ht0, ht1⟩
        rcases le_total s (1 / 2) with h12 | h12
        · exact Or.inl (Or.inl ⟨⟨hs0, h12⟩, ht0, ht1⟩)
        · rcases le_total s (3 / 4) with h34 | h34
          · exact Or.inl (Or.inr ⟨⟨h12, h34⟩, ht0, ht1⟩)
          · exact Or.inr ⟨⟨h34, hs1⟩, ht0, ht1⟩
      · rintro ((⟨⟨hs0, hs12⟩, ht⟩ | ⟨⟨hs12, hs34⟩, ht⟩) | ⟨⟨hs34, hs1⟩, ht⟩)
        · exact ⟨⟨hs0, by linarith⟩, ht⟩
        · exact ⟨⟨by linarith, by linarith⟩, ht⟩
        · exact ⟨⟨by linarith, hs1⟩, ht⟩

    have hEq₁ : Set.EqOn H_full
        (fun p : ℝ × ℝ => (1 - 2 * p.1) • γ₀ p.2 + (2 * p.1) • Ψ (Φ (γ₀ p.2))) R₁ := by
      rintro ⟨s, t⟩ ⟨⟨_, hs12⟩, _⟩
      dsimp only [H_full]
      simp only [hs12, ↓reduceIte]
    have hEq₂ : Set.EqOn H_full
        (fun p : ℝ × ℝ => Ψ (H₁ (4 * p.1 - 2, p.2))) R₂ := by
      rintro ⟨s, t⟩ ⟨⟨hs12, hs34⟩, ht⟩
      dsimp only [H_full]
      rcases lt_or_eq_of_le hs12 with hgt | rfl
      · have hn12 : ¬ (s ≤ 1 / 2) := not_le.mpr hgt
        simp only [hn12, hs34, ↓reduceIte]
      · simp only [le_rfl, ↓reduceIte]
        have h4 : (4 : ℝ) * (1 / 2) - 2 = 0 := by norm_num
        have h2 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
        have h1 : (1 : ℝ) - 2 * (1 / 2) = 0 := by norm_num
        rw [h4, (hEnd_H₁ t ht).1, h1, h2, zero_smul, one_smul, zero_add]
        rfl
    have hEq₃ : Set.EqOn H_full
        (fun p : ℝ × ℝ => (4 - 4 * p.1) • Ψ (Φ (γ₀ 0)) + (4 * p.1 - 3) • γ₀ 0) R₃ := by
      rintro ⟨s, t⟩ ⟨⟨hs34, _⟩, ht⟩
      dsimp only [H_full]
      have hn12 : ¬ (s ≤ 1 / 2) := by linarith
      rcases lt_or_eq_of_le hs34 with hgt | rfl
      · have hn34 : ¬ (s ≤ 3 / 4) := not_le.mpr hgt
        simp only [hn12, hn34, ↓reduceIte]
      · simp only [hn12, le_rfl, ↓reduceIte]
        have h4 : (4 : ℝ) * (3 / 4) - 2 = 1 := by norm_num
        have ha : (4 : ℝ) - 4 * (3 / 4) = 1 := by norm_num
        have hb : (4 : ℝ) * (3 / 4) - 3 = 0 := by norm_num
        rw [h4, (hEnd_H₁ t ht).2, ha, hb, one_smul, zero_smul, add_zero]
        rfl

    have hCont_γp : ContinuousOn (fun p : ℝ × ℝ => γ₀ p.2) R₁ :=
      hCont_γ₀.comp continuous_snd.continuousOn (fun p hp => hp.2)
    have hCont₁ : ContinuousOn H_full R₁ := by
      refine (((continuous_const.sub (continuous_const.mul continuous_fst)).continuousOn.smul
        hCont_γp).add
        (((continuous_const.mul continuous_fst)).continuousOn.smul
          ((hCont_Ψ.comp hCont_Φ).comp_continuousOn hCont_γp))).congr hEq₁
    have hCont₂ : ContinuousOn H_full R₂ := by
      have hSubMap : Continuous (fun p : ℝ × ℝ => (4 * p.1 - 2, p.2)) :=
        ((continuous_const.mul continuous_fst).sub continuous_const).prodMk continuous_snd
      have hSubMapsTo : Set.MapsTo (fun p : ℝ × ℝ => (4 * p.1 - 2, p.2))
          R₂ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
        rintro ⟨s, t⟩ ⟨⟨hs12, hs34⟩, ht⟩
        exact ⟨⟨by linarith, by linarith⟩, ht⟩
      exact (hCont_Ψ.comp_continuousOn (hCont_H₁.comp hSubMap.continuousOn hSubMapsTo)).congr hEq₂
    have hCont₃ : ContinuousOn H_full R₃ := by
      have hGlob₃ : Continuous (fun p : ℝ × ℝ =>
          (4 - 4 * p.1) • Ψ (Φ (γ₀ 0)) + (4 * p.1 - 3) • γ₀ 0) :=
        ((continuous_const.sub (continuous_const.mul continuous_fst)).smul continuous_const).add
          (((continuous_const.mul continuous_fst).sub continuous_const).smul continuous_const)
      exact hGlob₃.continuousOn.congr hEq₃
    have hCont_Hfull : ContinuousOn H_full (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
      rw [hSqUnion]
      exact (hCont₁.union_of_isClosed hCont₂ hCl₁ hCl₂).union_of_isClosed
        hCont₃ (hCl₁.union hCl₂) hCl₃

    refine hEss_γ₀ ⟨H_full, hCont_Hfull, ?_, ?_, ?_⟩
    · intro s hs t ht
      rw [hCar]
      dsimp only [H_full]
      by_cases hs12 : s ≤ 1 / 2
      · simp only [hs12, ↓reduceIte]
        have hγt : γ₀ t ∈ planarFrame c r₁ r₂ := hCar ▸ hMaps_γ₀ ht
        exact hLerpFrame (γ₀ t) hγt (2 * s) ⟨by linarith [hs.1], by linarith⟩
      · by_cases hs34 : s ≤ 3 / 4
        · simp only [hs12, hs34, ↓reduceIte]
          exact hMaps_Ψ _ (hMaps_H₁ (4 * s - 2) ⟨by linarith, by linarith⟩ t ht)
        · simp only [hs12, hs34, ↓reduceIte]
          have hγ0 : γ₀ 0 ∈ planarFrame c r₁ r₂ := hCar ▸ hMaps_γ₀ ⟨le_rfl, zero_le_one⟩
          have hRew : (4 - 4 * s) • Ψ (Φ (γ₀ 0)) + (4 * s - 3) • γ₀ 0 =
              (1 - (4 - 4 * s)) • γ₀ 0 + (4 - 4 * s) • Ψ (Φ (γ₀ 0)) := by
            rw [show 1 - (4 - 4 * s) = 4 * s - 3 by ring, add_comm]
          rw [hRew]
          exact hLerpFrame (γ₀ 0) hγ0 (4 - 4 * s) ⟨by linarith [hs.2], by linarith⟩
    · intro t _ht
      refine ⟨?_, ?_⟩
      · dsimp only [H_full]
        have h012 : (0 : ℝ) ≤ 1 / 2 := by norm_num
        simp only [h012, ↓reduceIte]
        rw [show (1 : ℝ) - 2 * 0 = 1 by ring, show (2 : ℝ) * 0 = 0 by ring,
          one_smul, zero_smul, add_zero]
      · dsimp only [H_full]
        have hn12 : ¬ ((1 : ℝ) ≤ 1 / 2) := by norm_num
        have hn34 : ¬ ((1 : ℝ) ≤ 3 / 4) := by norm_num
        simp only [hn12, hn34, ↓reduceIte]
        rw [show (4 : ℝ) - 4 * 1 = 0 by ring, show (4 : ℝ) * 1 - 3 = 1 by ring,
          zero_smul, one_smul, zero_add]
    · intro s _hs
      dsimp only [H_full]
      by_cases hs12 : s ≤ 1 / 2
      · simp only [hs12, ↓reduceIte, hLoop_γ₀]
      · by_cases hs34 : s ≤ 3 / 4
        · simp only [hs12, hs34, ↓reduceIte]
          rw [hPer_H₁ (4 * s - 2) ⟨by linarith, by linarith⟩]
        · simp only [hs12, hs34, ↓reduceIte]


theorem star_bundle_link_arrows_deg_and_clopen_reduction (stars : List (List Bool × R3 × List R3)) (v : R3)
    (hNodup_fst : (stars.map Prod.fst).Nodup)
    (hNodup_E : (annDirEdges (starsTriList stars)).Nodup)
    (hNonCol : ∀ t ∈ starsTriList stars, ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3))
    (hSimp : ∀ t₁ ∈ starsTriList stars, ∀ t₂ ∈ starsTriList stars,
      annTriSet t₁ ∩ annTriSet t₂ =
        convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3)))
    (hPoly : ∀ s ∈ stars, 3 ≤ s.2.2.length ∧ s.2.2.Nodup)
    (hCent_inj : ∀ s₁ ∈ stars, ∀ s₂ ∈ stars, s₁.2.1 = s₂.2.1 → s₁ = s₂)
    (hCent_disj : ∀ s₁ ∈ stars, ∀ s₂ ∈ stars, ∀ q ∈ s₂.2.2, s₁.2.1 ≠ q)
    (hv : v ∈ annSurfVerts (starsTriList stars))
    (hWit : (∃ s₀ ∈ stars, v ∈ s₀.2.2) → ∀ δ₁ : ℝ, 0 < δ₁ →
      ∃ Z : Set R3,
        IsPreconnected Z ∧
        Z ⊆ (annSurfCarrier (starsTriList stars) ∩ Metric.ball v δ₁) \ {v} ∧
        (∀ s ∈ stars, v ∈ s.2.2 → (Z ∩ annSurfCarrier (pullbackStarTris s.2.1 s.2.2)).Nonempty)) :
    let arrows := annLinkArrows (starsTriList stars) v
    arrows ≠ [] ∧
    arrows.Nodup ∧
    (∀ e ∈ arrows, e.1 ≠ v ∧ e.2 ≠ v) ∧
    (∀ e ∈ arrows, e.1 ≠ e.2) ∧
    (∀ e ∈ arrows, (e.2, e.1) ∉ arrows) ∧
    (∀ e₁ ∈ arrows, ∀ e₂ ∈ arrows, e₁.1 = e₂.1 → e₁ = e₂) ∧
    (∀ e₁ ∈ arrows, ∀ e₂ ∈ arrows, e₁.2 = e₂.2 → e₁ = e₂) ∧
    (∀ e₁ ∈ arrows, ∀ e₂ ∈ arrows,
      Relation.ReflTransGen
        (fun x y => x ∈ arrows ∧ y ∈ arrows ∧ (x.2 = y.1 ∨ y.2 = x.1)) e₁ e₂) :=
by
  let arrows := annLinkArrows (starsTriList stars) v
  let ArrowAdj : (R3 × R3) → (R3 × R3) → Prop :=
    fun x y => x ∈ arrows ∧ y ∈ arrows ∧ (x.2 = y.1 ∨ y.2 = x.1)
  change
    arrows ≠ [] ∧
    arrows.Nodup ∧
    (∀ e ∈ arrows, e.1 ≠ v ∧ e.2 ≠ v) ∧
    (∀ e ∈ arrows, e.1 ≠ e.2) ∧
    (∀ e ∈ arrows, (e.2, e.1) ∉ arrows) ∧
    (∀ e₁ ∈ arrows, ∀ e₂ ∈ arrows, e₁.1 = e₂.1 → e₁ = e₂) ∧
    (∀ e₁ ∈ arrows, ∀ e₂ ∈ arrows, e₁.2 = e₂.2 → e₁ = e₂) ∧
    (∀ e₁ ∈ arrows, ∀ e₂ ∈ arrows, Relation.ReflTransGen ArrowAdj e₁ e₂)
  let linkOpt : R3 → AnnTri3 → Option (R3 × R3) := fun w t =>
    if @decide (w = t.1) (Classical.propDecidable _) then some (t.2.1, t.2.2)
    else if @decide (w = t.2.1) (Classical.propDecidable _) then some (t.2.2, t.1)
    else if @decide (w = t.2.2) (Classical.propDecidable _) then some (t.1, t.2.1)
    else none
  have hLink_eq : ∀ (L : List AnnTri3) (w : R3), annLinkArrows L w = L.filterMap (linkOpt w) :=
    fun _ _ => rfl
  have hLinkOpt_eval : ∀ (w : R3) (t : AnnTri3),
      (w = t.1 → linkOpt w t = some (t.2.1, t.2.2)) ∧
      (w ≠ t.1 → w = t.2.1 → linkOpt w t = some (t.2.2, t.1)) ∧
      (w ≠ t.1 → w ≠ t.2.1 → w = t.2.2 → linkOpt w t = some (t.1, t.2.1)) ∧
      (w ≠ t.1 → w ≠ t.2.1 → w ≠ t.2.2 → linkOpt w t = none) := by
    intro w t
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h1; simp only [linkOpt, decide_eq_true_eq, h1, ↓reduceIte]
    · intro h1 h2
      simp only [linkOpt, decide_eq_true_eq, h1, ↓reduceIte]
      simp only [h2, ↓reduceIte]
    · intro h1 h2 h3
      simp only [linkOpt, decide_eq_true_eq, h1, h2, ↓reduceIte]
      simp only [h3, ↓reduceIte]
    · intro h1 h2 h3; simp only [linkOpt, decide_eq_true_eq, h1, h2, h3, ↓reduceIte]
  have hLinkOpt_none : ∀ (w : R3) (t : AnnTri3),
      linkOpt w t = none ↔ w ∉ ({t.1, t.2.1, t.2.2} : Set R3) := by
    intro w t
    have hev := hLinkOpt_eval w t
    by_cases h1 : w = t.1
    · rw [hev.1 h1]; simp [h1]
    · by_cases h2 : w = t.2.1
      · rw [hev.2.1 h1 h2]; simp [h2]
      · by_cases h3 : w = t.2.2
        · rw [hev.2.2.1 h1 h2 h3]; simp [h3]
        · rw [hev.2.2.2 h1 h2 h3]; simp [h1, h2, h3]
  have hLinkOpt_some : ∀ (w : R3) (t : AnnTri3) (e : R3 × R3),
      linkOpt w t = some e →
      w ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧ ({t.1, t.2.1, t.2.2} : Set R3) = {w, e.1, e.2} := by
    intro w t e hs
    have hev := hLinkOpt_eval w t
    by_cases h1 : w = t.1
    · rw [hev.1 h1] at hs
      injection hs with he
      subst he
      subst h1
      exact ⟨by simp, by ext x; simp⟩
    · by_cases h2 : w = t.2.1
      · rw [hev.2.1 h1 h2] at hs
        injection hs with he
        subst he
        subst h2
        exact ⟨by simp, by ext x; simp; tauto⟩
      · by_cases h3 : w = t.2.2
        · rw [hev.2.2.1 h1 h2 h3] at hs
          injection hs with he
          subst he
          subst h3
          exact ⟨by simp, by ext x; simp; tauto⟩
        · rw [hev.2.2.2 h1 h2 h3] at hs
          cases hs
  have hAdj_symm : ∀ {a b : R3 × R3},
      Relation.ReflTransGen ArrowAdj a b → Relation.ReflTransGen ArrowAdj b a := by
    intro a b hrel
    induction hrel with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      exact Relation.ReflTransGen.head ⟨hstep.2.1, hstep.1, hstep.2.2.symm⟩ ih
  have hNodup_stars : stars.Nodup := List.Nodup.of_map Prod.fst hNodup_fst
  have hArrows_flat :
      arrows = stars.flatMap (fun s => annLinkArrows (pullbackStarTris s.2.1 s.2.2) v) := by
    change (stars.flatMap (fun s => pullbackStarTris s.2.1 s.2.2)).filterMap (linkOpt v) =
      stars.flatMap (fun s => (pullbackStarTris s.2.1 s.2.2).filterMap (linkOpt v))
    exact List.filterMap_flatMap
  have hFlat_uniq : ∀ {α β : Type} {L : List α} {f : α → List β},
      L.Nodup → (L.flatMap f).Nodup →
      ∀ a ∈ L, ∀ b ∈ L, ∀ d ∈ f a, d ∈ f b → a = b := by
    intro α β L f hL hf
    induction L with
    | nil => intro a ha; cases ha
    | cons x xs ih =>
      rw [List.nodup_cons] at hL
      rw [List.flatMap_cons, List.nodup_append] at hf
      intro a ha b hb d hda hdb
      rcases List.mem_cons.mp ha with rfl | ha'
      · rcases List.mem_cons.mp hb with rfl | hb'
        · rfl
        · exfalso
          exact hf.2.2 d hda d (List.mem_flatMap.mpr ⟨b, hb', hdb⟩) rfl
      · rcases List.mem_cons.mp hb with rfl | hb'
        · exfalso
          exact hf.2.2 d hdb d (List.mem_flatMap.mpr ⟨a, ha', hda⟩) rfl
        · exact ih hL.2 hf.2.1 a ha' b hb' d hda hdb
  have hFlat_nodup : ∀ {α β : Type} {L : List α} {f : α → List β},
      L.Nodup → (∀ a ∈ L, (f a).Nodup) →
      (∀ a ∈ L, ∀ b ∈ L, ∀ d ∈ f a, d ∈ f b → a = b) →
      (L.flatMap f).Nodup := by
    intro α β L f hL hfn huniq
    induction L with
    | nil => simp
    | cons x xs ih =>
      rw [List.nodup_cons] at hL
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨hfn x (List.mem_cons_self ..),
        ih hL.2 (fun a ha => hfn a (List.mem_cons_of_mem _ ha))
          (fun a ha b hb => huniq a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)),
        ?_⟩
      intro d1 hd1 d2 hd2 heq
      subst heq
      rcases List.mem_flatMap.mp hd2 with ⟨y, hy, hdy⟩
      have hxy : x = y :=
        huniq x (List.mem_cons_self ..) y (List.mem_cons_of_mem _ hy) d1 hd1 hdy
      subst hxy
      exact hL.1 hy
  
  have hv_dich : (∃ s₀ ∈ stars, v = s₀.2.1) ∨ (∃ s₀ ∈ stars, v ∈ s₀.2.2) := by
    unfold annSurfVerts at hv
    have hv1 : v ∈ (starsTriList stars).flatMap (fun t => [t.1, t.2.1, t.2.2]) :=
      (@List.mem_dedup R3 (Classical.decEq R3) _ _).mp hv
    rcases List.mem_flatMap.mp hv1 with ⟨t, ht, hvt⟩
    unfold starsTriList at ht
    rcases List.mem_flatMap.mp ht with ⟨s₀, hs₀, ht_s₀⟩
    unfold pullbackStarTris at ht_s₀
    rcases List.mem_map.mp ht_s₀ with ⟨j, _, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hvt
    rcases hvt with h1 | h2 | h3
    · exact Or.inl ⟨s₀, hs₀, h1⟩
    · exact Or.inr ⟨s₀, hs₀, h2 ▸ List.getElem_mem _⟩
    · exact Or.inr ⟨s₀, hs₀, h3 ▸ List.getElem_mem _⟩
  rcases hv_dich with ⟨s₀, hs₀, hv_cent⟩ | ⟨s₀, hs₀, hv₀⟩
  · 
    
    
    let qs := s₀.2.2
    let k := qs.length
    have hk3 : 3 ≤ k := (hPoly s₀ hs₀).1
    have hk_pos : 0 < k := by omega
    have hqs_nodup : qs.Nodup := (hPoly s₀ hs₀).2
    have hEqElem : ∀ (a b : ℕ) (ha : a < k) (hb : b < k), a = b → qs[a]'ha = qs[b]'hb := by
      rintro a _ ha hb rfl; rfl
    have hInjElem : ∀ (a b : ℕ) (ha : a < k) (hb : b < k), qs[a]'ha = qs[b]'hb → a = b := by
      intro a b ha hb heq
      exact (hqs_nodup.getElem_inj_iff (i := a) (j := b) (hi := ha) (hj := hb)).mp heq
    have hOther_nil : ∀ s ∈ stars, s ≠ s₀ →
        annLinkArrows (pullbackStarTris s.2.1 s.2.2) v = [] := by
      intro s hs hne
      rw [hLink_eq, List.eq_nil_iff_forall_not_mem]
      intro e he
      rcases List.mem_filterMap.mp he with ⟨t, ht, hopt⟩
      have hmem_v := (hLinkOpt_some v t e hopt).1
      unfold pullbackStarTris at ht
      rcases List.mem_map.mp ht with ⟨j, _, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem_v
      rcases hmem_v with h1 | h2 | h3
      · apply hne
        exact (hCent_inj s₀ hs₀ s hs (hv_cent.symm.trans h1)).symm
      · exact hCent_disj s₀ hs₀ s hs _ (List.getElem_mem _) (hv_cent.symm.trans h2)
      · exact hCent_disj s₀ hs₀ s hs _ (List.getElem_mem _) (hv_cent.symm.trans h3)
    have hCollapse : arrows = annLinkArrows (pullbackStarTris v qs) v := by
      rcases List.append_of_mem hs₀ with ⟨L₁, L₂, hstars_eq⟩
      have hnd := hstars_eq ▸ hNodup_stars
      rw [List.nodup_append] at hnd
      rcases hnd with ⟨_, hnd2, hdisj12⟩
      rw [List.nodup_cons] at hnd2
      have hL1_nil : L₁.flatMap (fun s => annLinkArrows (pullbackStarTris s.2.1 s.2.2) v) = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro e he
        rcases List.mem_flatMap.mp he with ⟨s, hsL1, hes⟩
        have hs_stars : s ∈ stars := by
          rw [hstars_eq]; exact List.mem_append_left _ hsL1
        have hs_ne : s ≠ s₀ := hdisj12 s hsL1 s₀ (List.mem_cons_self ..)
        rw [hOther_nil s hs_stars hs_ne] at hes
        cases hes
      have hL2_nil : L₂.flatMap (fun s => annLinkArrows (pullbackStarTris s.2.1 s.2.2) v) = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro e he
        rcases List.mem_flatMap.mp he with ⟨s, hsL2, hes⟩
        have hs_stars : s ∈ stars := by
          rw [hstars_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hsL2)
        have hs_ne : s ≠ s₀ := fun h => hnd2.1 (h ▸ hsL2)
        rw [hOther_nil s hs_stars hs_ne] at hes
        cases hes
      rw [hArrows_flat, hstars_eq, List.flatMap_append, List.flatMap_cons, hL1_nil, hL2_nil,
        List.nil_append, List.append_nil, ← hv_cent]
    let cycEdge : Fin k → R3 × R3 := fun j =>
      (qs[j.val]'j.isLt, qs[(j.val + 1) % k]'(Nat.mod_lt _ hk_pos))
    let cyc : List (R3 × R3) := (List.finRange k).map cycEdge
    have hFilterMap_some : ∀ {α β : Type} (g : α → β) (l : List α),
        l.filterMap (fun x => some (g x)) = l.map g := by
      intro α β g l
      induction l with
      | nil => rfl
      | cons x xs ih => simp [ih]
    have hArrows_cyc : arrows = cyc := by
      rw [hCollapse, hLink_eq]
      unfold pullbackStarTris
      rw [List.filterMap_map]
      have hcomp : (linkOpt v ∘ fun j : Fin k =>
          (v, qs[j.val]'j.isLt, qs[(j.val + 1) % k]'(Nat.mod_lt _ hk_pos))) =
          fun j : Fin k => some (cycEdge j) := by
        funext j
        exact (hLinkOpt_eval v _).1 rfl
      rw [hcomp]
      exact hFilterMap_some cycEdge (List.finRange k)
    have hNe : arrows ≠ [] := by
      rw [hArrows_cyc]
      intro hnil
      have hlen : cyc.length = 0 := by rw [hnil]; rfl
      have hlen_k : cyc.length = k := by
        dsimp only [cyc]
        rw [List.length_map, List.length_finRange]
      omega
    have hNodup : arrows.Nodup := by
      rw [hArrows_cyc]
      refine (List.nodup_map_iff_inj_on (List.nodup_finRange k)).mpr ?_
      intro i _ j _ hij
      have hfst : qs[i.val]'i.isLt = qs[j.val]'j.isLt := congrArg Prod.fst hij
      exact Fin.ext (hInjElem i.val j.val i.isLt j.isLt hfst)
    have hAvoid : ∀ e ∈ arrows, e.1 ≠ v ∧ e.2 ≠ v := by
      intro e he
      rw [hArrows_cyc] at he
      rcases List.mem_map.mp he with ⟨j, _, rfl⟩
      refine ⟨?_, ?_⟩
      · intro h1
        exact hCent_disj s₀ hs₀ s₀ hs₀ (qs[j.val]'j.isLt) (List.getElem_mem _)
          (hv_cent.symm.trans h1.symm)
      · intro h2
        exact hCent_disj s₀ hs₀ s₀ hs₀ (qs[(j.val + 1) % k]'(Nat.mod_lt _ hk_pos))
          (List.getElem_mem _) (hv_cent.symm.trans h2.symm)
    have hNoLoop : ∀ e ∈ arrows, e.1 ≠ e.2 := by
      intro e he
      rw [hArrows_cyc] at he
      rcases List.mem_map.mp he with ⟨j, _, rfl⟩
      intro heq
      have hidx := hInjElem j.val ((j.val + 1) % k) j.isLt (Nat.mod_lt _ hk_pos) heq
      have hj : j.val < k := j.isLt
      by_cases hlt : j.val + 1 < k
      · rw [Nat.mod_eq_of_lt hlt] at hidx; omega
      · have heqk : j.val + 1 = k := by omega
        rw [heqk, Nat.mod_self] at hidx; omega
    have hNoTwo : ∀ e ∈ arrows, (e.2, e.1) ∉ arrows := by
      intro e he hrev
      rw [hArrows_cyc] at he hrev
      rcases List.mem_map.mp he with ⟨j, _, rfl⟩
      rcases List.mem_map.mp hrev with ⟨i, _, hi_eq⟩
      have h1 : qs[i.val]'i.isLt = qs[(j.val + 1) % k]'(Nat.mod_lt _ hk_pos) :=
        congrArg Prod.fst hi_eq
      have h2 : qs[(i.val + 1) % k]'(Nat.mod_lt _ hk_pos) = qs[j.val]'j.isLt :=
        congrArg Prod.snd hi_eq
      have hi_val : i.val = (j.val + 1) % k :=
        hInjElem i.val ((j.val + 1) % k) i.isLt (Nat.mod_lt _ hk_pos) h1
      have hj_val : (i.val + 1) % k = j.val :=
        hInjElem ((i.val + 1) % k) j.val (Nat.mod_lt _ hk_pos) j.isLt h2
      have hj_lt : j.val < k := j.isLt
      by_cases hlt1 : j.val + 1 < k
      · rw [Nat.mod_eq_of_lt hlt1] at hi_val
        rw [hi_val] at hj_val
        by_cases hlt2 : j.val + 1 + 1 < k
        · rw [Nat.mod_eq_of_lt hlt2] at hj_val; omega
        · have heqk : j.val + 1 + 1 = k := by omega
          rw [heqk, Nat.mod_self] at hj_val; omega
      · have heqk : j.val + 1 = k := by omega
        rw [heqk, Nat.mod_self] at hi_val
        rw [hi_val, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < k)] at hj_val
        omega
    have hOutLe1 : ∀ e₁ ∈ arrows, ∀ e₂ ∈ arrows, e₁.1 = e₂.1 → e₁ = e₂ := by
      intro e₁ he₁ e₂ he₂ hf
      rw [hArrows_cyc] at he₁ he₂
      rcases List.mem_map.mp he₁ with ⟨i, _, rfl⟩
      rcases List.mem_map.mp he₂ with ⟨j, _, rfl⟩
      have hij : i = j := Fin.ext (hInjElem i.val j.val i.isLt j.isLt hf)
      rw [hij]
    have hInLe1 : ∀ e₁ ∈ arrows, ∀ e₂ ∈ arrows, e₁.2 = e₂.2 → e₁ = e₂ := by
      intro e₁ he₁ e₂ he₂ hsnd
      rw [hArrows_cyc] at he₁ he₂
      rcases List.mem_map.mp he₁ with ⟨i, _, rfl⟩
      rcases List.mem_map.mp he₂ with ⟨j, _, rfl⟩
      have hmod : (i.val + 1) % k = (j.val + 1) % k :=
        hInjElem ((i.val + 1) % k) ((j.val + 1) % k) (Nat.mod_lt _ hk_pos) (Nat.mod_lt _ hk_pos) hsnd
      have hi_lt : i.val < k := i.isLt
      have hj_lt : j.val < k := j.isLt
      have hij_val : i.val = j.val := by
        by_cases hi1 : i.val + 1 < k <;> by_cases hj1 : j.val + 1 < k
        · rw [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hj1] at hmod; omega
        · have hjk : j.val + 1 = k := by omega
          rw [Nat.mod_eq_of_lt hi1, hjk, Nat.mod_self] at hmod; omega
        · have hik : i.val + 1 = k := by omega
          rw [hik, Nat.mod_self, Nat.mod_eq_of_lt hj1] at hmod; omega
        · omega
      rw [Fin.ext hij_val]
    have hConn : ∀ e₁ ∈ arrows, ∀ e₂ ∈ arrows, Relation.ReflTransGen ArrowAdj e₁ e₂ := by
      have hMemCyc : ∀ j : Fin k, cycEdge j ∈ arrows := by
        intro j
        rw [hArrows_cyc]
        exact List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
      have hFrom0 : ∀ (m : ℕ) (hm : m < k),
          Relation.ReflTransGen ArrowAdj (cycEdge ⟨0, hk_pos⟩) (cycEdge ⟨m, hm⟩) := by
        intro m
        induction m with
        | zero => intro _; exact Relation.ReflTransGen.refl
        | succ m ih =>
          intro hm1
          have hm : m < k := Nat.lt_of_succ_lt hm1
          refine Relation.ReflTransGen.tail (ih hm) ⟨hMemCyc ⟨m, hm⟩, hMemCyc ⟨m + 1, hm1⟩, Or.inl ?_⟩
          exact hEqElem ((m + 1) % k) (m + 1) (Nat.mod_lt _ hk_pos) hm1 (Nat.mod_eq_of_lt hm1)
      intro e₁ he₁ e₂ he₂
      rw [hArrows_cyc] at he₁ he₂
      rcases List.mem_map.mp he₁ with ⟨i, _, rfl⟩
      rcases List.mem_map.mp he₂ with ⟨j, _, rfl⟩
      exact Relation.ReflTransGen.trans (hAdj_symm (hFrom0 i.val i.isLt)) (hFrom0 j.val j.isLt)
    exact ⟨hNe, hNodup, hAvoid, hNoLoop, hNoTwo, hOutLe1, hInLe1, hConn⟩
  · 
    
    
    have hv_ne_cent : ∀ s ∈ stars, v ≠ s.2.1 :=
      fun s hs heq => hCent_disj s hs s₀ hs₀ v hv₀ heq.symm
    have hDirEdges_flat :
        annDirEdges (starsTriList stars) =
          stars.flatMap (fun s => annDirEdges (pullbackStarTris s.2.1 s.2.2)) := by
      unfold annDirEdges starsTriList
      exact List.flatMap_assoc
    have hEdgeUniqStar : ∀ s₁ ∈ stars, ∀ s₂ ∈ stars, ∀ d : R3 × R3,
        d ∈ annDirEdges (pullbackStarTris s₁.2.1 s₁.2.2) →
        d ∈ annDirEdges (pullbackStarTris s₂.2.1 s₂.2.2) → s₁ = s₂ := by
      have hndE : (stars.flatMap (fun s => annDirEdges (pullbackStarTris s.2.1 s.2.2))).Nodup :=
        hDirEdges_flat ▸ hNodup_E
      exact fun s₁ hs₁ s₂ hs₂ d hd₁ hd₂ => hFlat_uniq hNodup_stars hndE s₁ hs₁ s₂ hs₂ d hd₁ hd₂
    have hEmptyOfNotMem : ∀ s ∈ stars, v ∉ s.2.2 →
        annLinkArrows (pullbackStarTris s.2.1 s.2.2) v = [] := by
      intro s hs hv_not
      rw [hLink_eq, List.eq_nil_iff_forall_not_mem]
      intro e he
      rcases List.mem_filterMap.mp he with ⟨t, ht, hopt⟩
      have hmem_v := (hLinkOpt_some v t e hopt).1
      unfold pullbackStarTris at ht
      rcases List.mem_map.mp ht with ⟨j, _, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem_v
      rcases hmem_v with h1 | h2 | h3
      · exact hv_ne_cent s hs h1
      · exact hv_not (h2 ▸ List.getElem_mem _)
      · exact hv_not (h3 ▸ List.getElem_mem _)
    have hPerStar : ∀ s ∈ stars, v ∈ s.2.2 →
        ∃ q_next q_prev : R3,
          q_next ∈ s.2.2 ∧
          q_prev ∈ s.2.2 ∧
          q_next ≠ v ∧
          q_prev ≠ v ∧
          q_next ≠ q_prev ∧
          (v, q_next) ∈ annDirEdges (pullbackStarTris s.2.1 s.2.2) ∧
          (q_prev, v) ∈ annDirEdges (pullbackStarTris s.2.1 s.2.2) ∧
          (annLinkArrows (pullbackStarTris s.2.1 s.2.2) v).Nodup ∧
          (∀ e : R3 × R3,
            e ∈ annLinkArrows (pullbackStarTris s.2.1 s.2.2) v ↔
              e = (q_next, s.2.1) ∨ e = (s.2.1, q_prev)) := by
      intro s hs hv_s
      let b := s.2.1
      let qs := s.2.2
      let k := qs.length
      have hk3 : 3 ≤ k := (hPoly s hs).1
      have hk_pos : 0 < k := by omega
      have hqs_nodup : qs.Nodup := (hPoly s hs).2
      have hEqElem : ∀ (x y : ℕ) (hx : x < k) (hy : y < k), x = y → qs[x]'hx = qs[y]'hy := by
        rintro x _ hx hy rfl; rfl
      have hInjElem : ∀ (x y : ℕ) (hx : x < k) (hy : y < k), qs[x]'hx = qs[y]'hy → x = y := by
        intro x y hx hy heq
        exact (hqs_nodup.getElem_inj_iff (i := x) (j := y) (hi := hx) (hj := hy)).mp heq
      rcases List.mem_iff_getElem.mp hv_s with ⟨i_v, hiv_raw, hqs_iv⟩
      have hiv : i_v < k := hiv_raw
      let i_next : ℕ := (i_v + 1) % k
      have hi_next : i_next < k := Nat.mod_lt _ hk_pos
      let i_prev : ℕ := (i_v + k - 1) % k
      have hi_prev : i_prev < k := Nat.mod_lt _ hk_pos
      let q_next : R3 := qs[i_next]'hi_next
      let q_prev : R3 := qs[i_prev]'hi_prev
      have hIdxCases :
          (i_v = 0 ∧ i_next = 1 ∧ i_prev = k - 1) ∨
          (0 < i_v ∧ i_v + 1 < k ∧ i_next = i_v + 1 ∧ i_prev = i_v - 1) ∨
          (i_v + 1 = k ∧ i_next = 0 ∧ i_prev = k - 2) := by
        by_cases h0 : i_v = 0
        · left
          refine ⟨h0, ?_, ?_⟩
          · dsimp only [i_next]; rw [h0, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
          · dsimp only [i_prev]; rw [h0, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
        · by_cases hlt : i_v + 1 < k
          · right; left
            refine ⟨by omega, hlt, Nat.mod_eq_of_lt hlt, ?_⟩
            dsimp only [i_prev]
            have hrew : i_v + k - 1 = (i_v - 1) + k := by omega
            rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          · right; right
            have heqk : i_v + 1 = k := by omega
            refine ⟨heqk, ?_, ?_⟩
            · dsimp only [i_next]; rw [heqk, Nat.mod_self]
            · dsimp only [i_prev]
              have hrew : i_v + k - 1 = (k - 2) + k := by omega
              rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hi_prev_succ : (i_prev + 1) % k = i_v := by
        rcases hIdxCases with ⟨h1, _, h3⟩ | ⟨h1, h2, _, h4⟩ | ⟨h1, _, h3⟩
        · rw [h3, show k - 1 + 1 = k by omega, Nat.mod_self, h1]
        · rw [h4, show i_v - 1 + 1 = i_v by omega, Nat.mod_eq_of_lt hiv]
        · rw [h3, show k - 2 + 1 = i_v by omega, Nat.mod_eq_of_lt hiv]
      have hi_prev_iff : ∀ j : ℕ, j < k → ((j + 1) % k = i_v ↔ j = i_prev) := by
        intro j hj
        constructor
        · intro hmod
          rw [← hi_prev_succ] at hmod
          by_cases hj1 : j + 1 < k <;> by_cases hp1 : i_prev + 1 < k
          · rw [Nat.mod_eq_of_lt hj1, Nat.mod_eq_of_lt hp1] at hmod; omega
          · have hpk : i_prev + 1 = k := by omega
            rw [Nat.mod_eq_of_lt hj1, hpk, Nat.mod_self] at hmod; omega
          · have hjk : j + 1 = k := by omega
            rw [hjk, Nat.mod_self, Nat.mod_eq_of_lt hp1] at hmod; omega
          · omega
        · rintro rfl; exact hi_prev_succ
      have hne_nv : i_next ≠ i_v := by
        rcases hIdxCases with ⟨h1, h2, _⟩ | ⟨_, _, h3, _⟩ | ⟨h1, h2, _⟩ <;> omega
      have hne_pv : i_prev ≠ i_v := by
        rcases hIdxCases with ⟨h1, _, h3⟩ | ⟨h1, _, _, h4⟩ | ⟨h1, _, h3⟩ <;> omega
      have hne_np : i_next ≠ i_prev := by
        rcases hIdxCases with ⟨_, h2, h3⟩ | ⟨h1, _, h3, h4⟩ | ⟨_, h2, h3⟩ <;> omega
      have hqn_mem : q_next ∈ qs := List.getElem_mem hi_next
      have hqp_mem : q_prev ∈ qs := List.getElem_mem hi_prev
      have hqn_ne_v : q_next ≠ v := by
        intro heq
        exact hne_nv (hInjElem i_next i_v hi_next hiv (heq.trans hqs_iv.symm))
      have hqp_ne_v : q_prev ≠ v := by
        intro heq
        exact hne_pv (hInjElem i_prev i_v hi_prev hiv (heq.trans hqs_iv.symm))
      have hqn_ne_qp : q_next ≠ q_prev := by
        intro heq
        exact hne_np (hInjElem i_next i_prev hi_next hi_prev heq)
      let triAt : Fin k → AnnTri3 := fun j =>
        (b, qs[j.val]'j.isLt, qs[(j.val + 1) % k]'(Nat.mod_lt _ hk_pos))
      have hPhi_eval : ∀ j : Fin k,
          (j.val = i_v → linkOpt v (triAt j) = some (q_next, b)) ∧
          (j.val = i_prev → linkOpt v (triAt j) = some (b, q_prev)) ∧
          (j.val ≠ i_v → j.val ≠ i_prev → linkOpt v (triAt j) = none) := by
        intro j
        have hvb : v ≠ b := hv_ne_cent s hs
        refine ⟨?_, ?_, ?_⟩
        · intro hjv
          have h2 : v = (triAt j).2.1 :=
            hqs_iv.symm.trans (hEqElem i_v j.val hiv j.isLt hjv.symm)
          rw [(hLinkOpt_eval v (triAt j)).2.1 hvb h2]
          have h3 : (triAt j).2.2 = q_next := by
            dsimp only [triAt, q_next]
            exact hEqElem ((j.val + 1) % k) i_next (Nat.mod_lt _ hk_pos) hi_next
              (by dsimp only [i_next]; rw [hjv])
          rw [h3]
        · intro hjp
          have h2 : v ≠ (triAt j).2.1 := by
            intro heq
            have hij := hInjElem i_v j.val hiv j.isLt (hqs_iv.trans heq)
            exact hne_pv (hjp.symm.trans hij.symm)
          have h3 : v = (triAt j).2.2 := by
            dsimp only [triAt]
            exact hqs_iv.symm.trans (hEqElem i_v ((j.val + 1) % k) hiv (Nat.mod_lt _ hk_pos)
              (by rw [hjp, hi_prev_succ]))
          rw [(hLinkOpt_eval v (triAt j)).2.2.1 hvb h2 h3]
          have h2' : (triAt j).2.1 = q_prev :=
            hEqElem j.val i_prev j.isLt hi_prev hjp
          rw [h2']
        · intro hjv hjp
          have h2 : v ≠ (triAt j).2.1 := by
            intro heq
            exact hjv (hInjElem j.val i_v j.isLt hiv (heq.symm.trans hqs_iv.symm))
          have h3 : v ≠ (triAt j).2.2 := by
            intro heq
            have hmod := hInjElem ((j.val + 1) % k) i_v (Nat.mod_lt _ hk_pos) hiv
              (heq.symm.trans hqs_iv.symm)
            exact hjp ((hi_prev_iff j.val j.isLt).mp hmod)
          exact (hLinkOpt_eval v (triAt j)).2.2.2 hvb h2 h3
      have hMemPer : ∀ e : R3 × R3,
          e ∈ annLinkArrows (pullbackStarTris b qs) v ↔ e = (q_next, b) ∨ e = (b, q_prev) := by
        intro e
        rw [hLink_eq]
        unfold pullbackStarTris
        rw [List.filterMap_map, List.mem_filterMap]
        constructor
        · rintro ⟨j, _, hj_opt⟩
          dsimp only [Function.comp_apply] at hj_opt
          by_cases hjv : j.val = i_v
          · rw [(hPhi_eval j).1 hjv] at hj_opt
            injection hj_opt with he; exact Or.inl he.symm
          · by_cases hjp : j.val = i_prev
            · rw [(hPhi_eval j).2.1 hjp] at hj_opt
              injection hj_opt with he; exact Or.inr he.symm
            · rw [(hPhi_eval j).2.2 hjv hjp] at hj_opt; cases hj_opt
        · rintro (rfl | rfl)
          · exact ⟨⟨i_v, hiv⟩, List.mem_finRange _, (hPhi_eval ⟨i_v, hiv⟩).1 rfl⟩
          · exact ⟨⟨i_prev, hi_prev⟩, List.mem_finRange _, (hPhi_eval ⟨i_prev, hi_prev⟩).2.1 rfl⟩
      have hNodupPer : (annLinkArrows (pullbackStarTris b qs) v).Nodup := by
        rw [hLink_eq]
        unfold pullbackStarTris
        rw [List.filterMap_map]
        have hPairNe : (q_next, b) ≠ (b, q_prev) := by
          intro heq
          exact hCent_disj s hs s hs q_next hqn_mem (congrArg Prod.fst heq).symm
        refine List.Nodup.filterMap ?_ (List.nodup_finRange k)
        intro j₁ j₂ e he₁ he₂
        rw [Option.mem_def] at he₁ he₂
        dsimp only [Function.comp_apply] at he₁ he₂
        by_cases hj₁v : j₁.val = i_v
        · rw [(hPhi_eval j₁).1 hj₁v] at he₁
          injection he₁ with he₁'
          subst he₁'
          by_cases hj₂v : j₂.val = i_v
          · exact Fin.ext (hj₁v.trans hj₂v.symm)
          · by_cases hj₂p : j₂.val = i_prev
            · rw [(hPhi_eval j₂).2.1 hj₂p] at he₂
              injection he₂ with he₂'
              exact False.elim (hPairNe he₂'.symm)
            · rw [(hPhi_eval j₂).2.2 hj₂v hj₂p] at he₂; cases he₂
        · by_cases hj₁p : j₁.val = i_prev
          · rw [(hPhi_eval j₁).2.1 hj₁p] at he₁
            injection he₁ with he₁'
            subst he₁'
            by_cases hj₂v : j₂.val = i_v
            · rw [(hPhi_eval j₂).1 hj₂v] at he₂
              injection he₂ with he₂'
              exact False.elim (hPairNe he₂')
            · by_cases hj₂p : j₂.val = i_prev
              · exact Fin.ext (hj₁p.trans hj₂p.symm)
              · rw [(hPhi_eval j₂).2.2 hj₂v hj₂p] at he₂; cases he₂
          · rw [(hPhi_eval j₁).2.2 hj₁v hj₁p] at he₁; cases he₁
      have hEdgeNext : (v, q_next) ∈ annDirEdges (pullbackStarTris b qs) := by
        unfold annDirEdges pullbackStarTris
        refine List.mem_flatMap.mpr ⟨triAt ⟨i_v, hiv⟩,
          List.mem_map.mpr ⟨⟨i_v, hiv⟩, List.mem_finRange _, rfl⟩, ?_⟩
        simp only [List.mem_cons]
        right; left
        exact Prod.ext hqs_iv.symm rfl
      have hEdgePrev : (q_prev, v) ∈ annDirEdges (pullbackStarTris b qs) := by
        unfold annDirEdges pullbackStarTris
        refine List.mem_flatMap.mpr ⟨triAt ⟨i_prev, hi_prev⟩,
          List.mem_map.mpr ⟨⟨i_prev, hi_prev⟩, List.mem_finRange _, rfl⟩, ?_⟩
        simp only [List.mem_cons]
        right; left
        have h_end : qs[(i_prev + 1) % k]'(Nat.mod_lt _ hk_pos) = v :=
          (hEqElem ((i_prev + 1) % k) i_v (Nat.mod_lt _ hk_pos) hiv hi_prev_succ).trans hqs_iv
        exact Prod.ext rfl h_end.symm
      exact ⟨q_next, q_prev, hqn_mem, hqp_mem, hqn_ne_v, hqp_ne_v, hqn_ne_qp,
        hEdgeNext, hEdgePrev, hNodupPer, hMemPer⟩
    have hMemImpV : ∀ s ∈ stars, ∀ e ∈ annLinkArrows (pullbackStarTris s.2.1 s.2.2) v,
        v ∈ s.2.2 := by
      intro s hs e he
      by_contra hnv
      rw [hEmptyOfNotMem s hs hnv] at he
      cases he
    have hNe : arrows ≠ [] := by
      rcases hPerStar s₀ hs₀ hv₀ with ⟨qn₀, _, _, _, _, _, _, _, _, _, hmem₀⟩
      intro hnil
      have hm : (qn₀, s₀.2.1) ∈ arrows := by
        rw [hArrows_flat]
        exact List.mem_flatMap.mpr ⟨s₀, hs₀, (hmem₀ _).mpr (Or.inl rfl)⟩
      rw [hnil] at hm
      cases hm
    have hArrowStarUniq : ∀ s₁ ∈ stars, ∀ s₂ ∈ stars, ∀ e : R3 × R3,
        e ∈ annLinkArrows (pullbackStarTris s₁.2.1 s₁.2.2) v →
        e ∈ annLinkArrows (pullbackStarTris s₂.2.1 s₂.2.2) v → s₁ = s₂ := by
      intro s₁ hs₁ s₂ hs₂ e he₁ he₂
      rcases hPerStar s₁ hs₁ (hMemImpV s₁ hs₁ e he₁) with
        ⟨qn₁, qp₁, hqn₁, hqp₁, _, _, _, _, _, _, hm₁⟩
      rcases hPerStar s₂ hs₂ (hMemImpV s₂ hs₂ e he₂) with
        ⟨qn₂, qp₂, hqn₂, hqp₂, _, _, _, _, _, _, hm₂⟩
      rcases (hm₁ e).mp he₁ with rfl | rfl <;> rcases (hm₂ _).mp he₂ with hEq | hEq
      · exact hCent_inj s₁ hs₁ s₂ hs₂ (Prod.mk.inj hEq).2
      · exact False.elim (hCent_disj s₂ hs₂ s₁ hs₁ qn₁ hqn₁ (Prod.mk.inj hEq).1.symm)
      · exact False.elim (hCent_disj s₁ hs₁ s₂ hs₂ qn₂ hqn₂ (Prod.mk.inj hEq).1)
      · exact hCent_inj s₁ hs₁ s₂ hs₂ (Prod.mk.inj hEq).1
    have hNodup : arrows.Nodup := by
      rw [hArrows_flat]
      refine hFlat_nodup (f := fun s => annLinkArrows (pullbackStarTris s.2.1 s.2.2) v)
        hNodup_stars (fun s hs => ?_) hArrowStarUniq
      by_cases hvs : v ∈ s.2.2
      · obtain ⟨_, _, _, _, _, _, _, _, _, hnd_s, _⟩ := hPerStar s hs hvs
        exact hnd_s
      · rw [hEmptyOfNotMem s hs hvs]
        exact List.nodup_nil
    have hAvoid : ∀ e ∈ arrows, e.1 ≠ v ∧ e.2 ≠ v := by
      intro e he
      rw [hArrows_flat] at he
      rcases List.mem_flatMap.mp he with ⟨s, hs, hes⟩
      rcases hPerStar s hs (hMemImpV s hs e hes) with
        ⟨qn, qp, _, _, hqn_ne, hqp_ne, _, _, _, _, hm⟩
      rcases (hm e).mp hes with rfl | rfl
      · exact ⟨hqn_ne, (hv_ne_cent s hs).symm⟩
      · exact ⟨(hv_ne_cent s hs).symm, hqp_ne⟩
    have hNoLoop : ∀ e ∈ arrows, e.1 ≠ e.2 := by
      intro e he
      rw [hArrows_flat] at he
      rcases List.mem_flatMap.mp he with ⟨s, hs, hes⟩
      rcases hPerStar s hs (hMemImpV s hs e hes) with
        ⟨qn, qp, hqn, hqp, _, _, _, _, _, _, hm⟩
      rcases (hm e).mp hes with rfl | rfl
      · exact fun h => hCent_disj s hs s hs qn hqn h.symm
      · exact fun h => hCent_disj s hs s hs qp hqp h
    have hNoTwo : ∀ e ∈ arrows, (e.2, e.1) ∉ arrows := by
      intro e he hrev
      rw [hArrows_flat] at he hrev
      rcases List.mem_flatMap.mp he with ⟨s₁, hs₁, he₁⟩
      rcases List.mem_flatMap.mp hrev with ⟨s₂, hs₂, he₂⟩
      rcases hPerStar s₁ hs₁ (hMemImpV s₁ hs₁ e he₁) with
        ⟨qn₁, qp₁, hqn₁, hqp₁, _, _, hne₁, _, _, _, hm₁⟩
      rcases hPerStar s₂ hs₂ (hMemImpV s₂ hs₂ (e.2, e.1) he₂) with
        ⟨qn₂, qp₂, hqn₂, hqp₂, _, _, _, _, _, _, hm₂⟩
      rcases (hm₁ e).mp he₁ with rfl | rfl
      · rcases (hm₂ (s₁.2.1, qn₁)).mp he₂ with hEq | hEq
        · exact hCent_disj s₁ hs₁ s₂ hs₂ qn₂ hqn₂ (Prod.mk.inj hEq).1
        · have hs_eq : s₁ = s₂ := hCent_inj s₁ hs₁ s₂ hs₂ (Prod.mk.inj hEq).1
          subst hs_eq
          rcases (hm₁ (s₁.2.1, qn₁)).mp he₂ with hEq' | hEq'
          · exact hCent_disj s₁ hs₁ s₁ hs₁ qn₁ hqn₁ (Prod.mk.inj hEq').1
          · exact hne₁ (Prod.mk.inj hEq').2
      · rcases (hm₂ (qp₁, s₁.2.1)).mp he₂ with hEq | hEq
        · have hs_eq : s₁ = s₂ := hCent_inj s₁ hs₁ s₂ hs₂ (Prod.mk.inj hEq).2
          subst hs_eq
          rcases (hm₁ (qp₁, s₁.2.1)).mp he₂ with hEq' | hEq'
          · exact hne₁ (Prod.mk.inj hEq').1.symm
          · exact hCent_disj s₁ hs₁ s₁ hs₁ qp₁ hqp₁ (Prod.mk.inj hEq').1.symm
        · exact hCent_disj s₂ hs₂ s₁ hs₁ qp₁ hqp₁ (Prod.mk.inj hEq).1.symm
    have hOutLe1 : ∀ e₁ ∈ arrows, ∀ e₂ ∈ arrows, e₁.1 = e₂.1 → e₁ = e₂ := by
      intro e₁ he₁ e₂ he₂ hf
      rw [hArrows_flat] at he₁ he₂
      rcases List.mem_flatMap.mp he₁ with ⟨s₁, hs₁, hm_e₁⟩
      rcases List.mem_flatMap.mp he₂ with ⟨s₂, hs₂, hm_e₂⟩
      rcases hPerStar s₁ hs₁ (hMemImpV s₁ hs₁ e₁ hm_e₁) with
        ⟨qn₁, qp₁, hqn₁, _, _, _, _, hEdNext₁, _, _, hm₁⟩
      rcases hPerStar s₂ hs₂ (hMemImpV s₂ hs₂ e₂ hm_e₂) with
        ⟨qn₂, qp₂, hqn₂, _, _, _, _, hEdNext₂, _, _, hm₂⟩
      rcases (hm₁ e₁).mp hm_e₁ with rfl | rfl <;> rcases (hm₂ e₂).mp hm_e₂ with rfl | rfl
      · dsimp only at hf
        subst hf
        have hs_eq : s₁ = s₂ := hEdgeUniqStar s₁ hs₁ s₂ hs₂ (v, qn₁) hEdNext₁ hEdNext₂
        rw [hs_eq]
      · exact False.elim (hCent_disj s₂ hs₂ s₁ hs₁ qn₁ hqn₁ hf.symm)
      · exact False.elim (hCent_disj s₁ hs₁ s₂ hs₂ qn₂ hqn₂ hf)
      · have hs_eq : s₁ = s₂ := hCent_inj s₁ hs₁ s₂ hs₂ hf
        subst hs_eq
        rcases (hm₁ (s₁.2.1, qp₂)).mp hm_e₂ with hEq | hEq
        · exact False.elim (hCent_disj s₁ hs₁ s₁ hs₁ qn₁ hqn₁ (Prod.mk.inj hEq).1)
        · exact hEq.symm
    have hInLe1 : ∀ e₁ ∈ arrows, ∀ e₂ ∈ arrows, e₁.2 = e₂.2 → e₁ = e₂ := by
      intro e₁ he₁ e₂ he₂ hsnd
      rw [hArrows_flat] at he₁ he₂
      rcases List.mem_flatMap.mp he₁ with ⟨s₁, hs₁, hm_e₁⟩
      rcases List.mem_flatMap.mp he₂ with ⟨s₂, hs₂, hm_e₂⟩
      rcases hPerStar s₁ hs₁ (hMemImpV s₁ hs₁ e₁ hm_e₁) with
        ⟨qn₁, qp₁, _, hqp₁, _, _, _, _, hEdPrev₁, _, hm₁⟩
      rcases hPerStar s₂ hs₂ (hMemImpV s₂ hs₂ e₂ hm_e₂) with
        ⟨qn₂, qp₂, _, hqp₂, _, _, _, _, hEdPrev₂, _, hm₂⟩
      rcases (hm₁ e₁).mp hm_e₁ with rfl | rfl <;> rcases (hm₂ e₂).mp hm_e₂ with rfl | rfl
      · have hs_eq : s₁ = s₂ := hCent_inj s₁ hs₁ s₂ hs₂ hsnd
        subst hs_eq
        rcases (hm₁ (qn₂, s₁.2.1)).mp hm_e₂ with hEq | hEq
        · exact hEq.symm
        · exact False.elim (hCent_disj s₁ hs₁ s₁ hs₁ qp₁ hqp₁ (Prod.mk.inj hEq).2)
      · exact False.elim (hCent_disj s₁ hs₁ s₂ hs₂ qp₂ hqp₂ hsnd)
      · exact False.elim (hCent_disj s₂ hs₂ s₁ hs₁ qp₁ hqp₁ hsnd.symm)
      · dsimp only at hsnd
        subst hsnd
        have hs_eq : s₁ = s₂ := hEdgeUniqStar s₁ hs₁ s₂ hs₂ (qp₁, v) hEdPrev₁ hEdPrev₂
        rw [hs_eq]
    have hStarConn : ∀ s ∈ stars,
        ∀ e₁ ∈ annLinkArrows (pullbackStarTris s.2.1 s.2.2) v,
        ∀ e₂ ∈ annLinkArrows (pullbackStarTris s.2.1 s.2.2) v,
        Relation.ReflTransGen ArrowAdj e₁ e₂ := by
      intro s hs e₁ he₁ e₂ he₂
      rcases hPerStar s hs (hMemImpV s hs e₁ he₁) with
        ⟨qn, qp, _, _, _, _, _, _, _, _, hm⟩
      have ha_mem : (qn, s.2.1) ∈ arrows := by
        rw [hArrows_flat]
        exact List.mem_flatMap.mpr ⟨s, hs, (hm _).mpr (Or.inl rfl)⟩
      have hb_mem : (s.2.1, qp) ∈ arrows := by
        rw [hArrows_flat]
        exact List.mem_flatMap.mpr ⟨s, hs, (hm _).mpr (Or.inr rfl)⟩
      have hadj_ab : ArrowAdj (qn, s.2.1) (s.2.1, qp) := ⟨ha_mem, hb_mem, Or.inl rfl⟩
      have hadj_ba : ArrowAdj (s.2.1, qp) (qn, s.2.1) := ⟨hb_mem, ha_mem, Or.inr rfl⟩
      rcases (hm e₁).mp he₁ with rfl | rfl <;> rcases (hm e₂).mp he₂ with rfl | rfl
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.tail Relation.ReflTransGen.refl hadj_ab
      · exact Relation.ReflTransGen.tail Relation.ReflTransGen.refl hadj_ba
      · exact Relation.ReflTransGen.refl
    
    have hClosed_carrier : ∀ L : List AnnTri3, IsClosed (annSurfCarrier L) := by
      intro L
      induction L with
      | nil =>
        have hEq : annSurfCarrier [] = ∅ := by ext y; simp [annSurfCarrier]
        rw [hEq]; exact isClosed_empty
      | cons t ts ih =>
        have hEq : annSurfCarrier (t :: ts) = annTriSet t ∪ annSurfCarrier ts := by
          ext y; simp [annSurfCarrier]
        rw [hEq]
        have hFin : ({t.1, t.2.1, t.2.2} : Set R3).Finite :=
          ((Set.finite_singleton t.2.2).insert t.2.1).insert t.1
        exact (Set.Finite.isCompact_convexHull (𝕜 := ℝ) hFin).isClosed.union ih
    have hConn : ∀ e₁ ∈ arrows, ∀ e₂ ∈ arrows, Relation.ReflTransGen ArrowAdj e₁ e₂ := by
      intro e₁ he₁ e₂ he₂
      by_contra hNotReach
      let K := starsTriList stars
      let K_nonV := K.filter (fun t => @decide (linkOpt v t = none) (Classical.propDecidable _))
      have hv_not_nonV : v ∉ annSurfCarrier K_nonV := by
        intro hv_in
        rcases hv_in with ⟨t, ht_nonV, hv_t⟩
        simp only [K_nonV, List.mem_filter, decide_eq_true_eq] at ht_nonV
        rcases ht_nonV with ⟨ht_K, ht_none⟩
        have hv_not_t : v ∉ ({t.1, t.2.1, t.2.2} : Set R3) := (hLinkOpt_none v t).mp ht_none
        have he₁_filt : e₁ ∈ K.filterMap (linkOpt v) := he₁
        rcases List.mem_filterMap.mp he₁_filt with ⟨t₀, ht₀_K, ht₀_opt⟩
        rcases hLinkOpt_some v t₀ e₁ ht₀_opt with ⟨hv_t₀_verts, ht₀_verts_eq⟩
        have hv_t₀ : v ∈ annTriSet t₀ := subset_convexHull ℝ _ hv_t₀_verts
        have hv_inter : v ∈ annTriSet t₀ ∩ annTriSet t := ⟨hv_t₀, hv_t⟩
        rw [hSimp t₀ ht₀_K t ht_K] at hv_inter
        have hSubVerts :
            ({t₀.1, t₀.2.1, t₀.2.2} : Set R3) ∩ ({t.1, t.2.1, t.2.2} : Set R3) ⊆
              ({e₁.1, e₁.2} : Set R3) := by
          intro x hx
          rcases hx with ⟨hx₀, hxt⟩
          rw [ht₀_verts_eq] at hx₀
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx₀ ⊢
          rcases hx₀ with rfl | hxe1 | hxe2
          · exact False.elim (hv_not_t hxt)
          · exact Or.inl hxe1
          · exact Or.inr hxe2
        have hv_seg : v ∈ segment ℝ e₁.1 e₁.2 := by
          rw [← convexHull_pair (𝕜 := ℝ) e₁.1 e₁.2]
          exact convexHull_mono hSubVerts hv_inter
        rw [segment_eq_image ℝ e₁.1 e₁.2] at hv_seg
        rcases hv_seg with ⟨θ, _, hv_θ⟩
        dsimp only at hv_θ
        have hCol_t₀ : Collinear ℝ ({t₀.1, t₀.2.1, t₀.2.2} : Set R3) := by
          rw [ht₀_verts_eq, collinear_iff_exists_forall_eq_smul_vadd]
          refine ⟨e₁.1, e₁.2 - e₁.1, ?_⟩
          intro p hp
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
          rcases hp with rfl | rfl | rfl
          · refine ⟨θ, ?_⟩
            rw [vadd_eq_add, ← hv_θ, smul_sub, sub_smul, one_smul]
            abel
          · exact ⟨0, by rw [vadd_eq_add, zero_smul, zero_add]⟩
          · exact ⟨1, by rw [vadd_eq_add, one_smul, sub_add_cancel]⟩
        exact hNonCol t₀ ht₀_K hCol_t₀
      have hOpen_compl : IsOpen (annSurfCarrier K_nonV)ᶜ :=
        isOpen_compl_iff.mpr (hClosed_carrier K_nonV)
      obtain ⟨δ₁, hδ₁, hBall_disj⟩ := Metric.isOpen_iff.mp hOpen_compl v hv_not_nonV
      obtain ⟨Z, hPreZ, hSubZ, hHitZ⟩ := hWit ⟨s₀, hs₀, hv₀⟩ δ₁ hδ₁
      let Reach : R3 × R3 → Prop := fun e => Relation.ReflTransGen ArrowAdj e₁ e
      let K_R := K.filter (fun t =>
        @decide (∃ e, linkOpt v t = some e ∧ Reach e) (Classical.propDecidable _))
      let K_U := K.filter (fun t =>
        @decide (∃ e, linkOpt v t = some e ∧ ¬ Reach e) (Classical.propDecidable _))
      let F₁ := annSurfCarrier K_R
      let F₂ := annSurfCarrier K_U
      have hCover : Z ⊆ F₁ ∪ F₂ := by
        intro y hyZ
        have hy_sub := hSubZ hyZ
        rcases hy_sub.1.1 with ⟨t, ht_K, hy_t⟩
        have hy_not_nonV : y ∉ annSurfCarrier K_nonV := hBall_disj hy_sub.1.2
        cases hopt : linkOpt v t with
        | none =>
          exfalso
          apply hy_not_nonV
          refine ⟨t, ?_, hy_t⟩
          simp only [K_nonV, List.mem_filter, decide_eq_true_eq]
          exact ⟨ht_K, hopt⟩
        | some e =>
          by_cases hr : Reach e
          · left
            refine ⟨t, ?_, hy_t⟩
            simp only [K_R, List.mem_filter, decide_eq_true_eq]
            exact ⟨ht_K, e, hopt, hr⟩
          · right
            refine ⟨t, ?_, hy_t⟩
            simp only [K_U, List.mem_filter, decide_eq_true_eq]
            exact ⟨ht_K, e, hopt, hr⟩
      have hNe₁ : (Z ∩ F₁).Nonempty := by
        have he₁_flat := he₁
        rw [hArrows_flat] at he₁_flat
        rcases List.mem_flatMap.mp he₁_flat with ⟨s₁, hs₁, he₁_s₁⟩
        have hv_s₁ : v ∈ s₁.2.2 := hMemImpV s₁ hs₁ e₁ he₁_s₁
        obtain ⟨y₁, hy₁Z, t₁, ht₁_s₁, hy₁_t₁⟩ := hHitZ s₁ hs₁ hv_s₁
        have ht₁_K : t₁ ∈ K := List.mem_flatMap.mpr ⟨s₁, hs₁, ht₁_s₁⟩
        have hy₁_not_nonV : y₁ ∉ annSurfCarrier K_nonV := hBall_disj (hSubZ hy₁Z).1.2
        cases hopt₁ : linkOpt v t₁ with
        | none =>
          exfalso
          apply hy₁_not_nonV
          refine ⟨t₁, ?_, hy₁_t₁⟩
          simp only [K_nonV, List.mem_filter, decide_eq_true_eq]
          exact ⟨ht₁_K, hopt₁⟩
        | some a₁ =>
          have ha₁_s₁ : a₁ ∈ annLinkArrows (pullbackStarTris s₁.2.1 s₁.2.2) v := by
            rw [hLink_eq]
            exact List.mem_filterMap.mpr ⟨t₁, ht₁_s₁, hopt₁⟩
          have hr_a₁ : Reach a₁ := hStarConn s₁ hs₁ e₁ he₁_s₁ a₁ ha₁_s₁
          refine ⟨y₁, hy₁Z, t₁, ?_, hy₁_t₁⟩
          simp only [K_R, List.mem_filter, decide_eq_true_eq]
          exact ⟨ht₁_K, a₁, hopt₁, hr_a₁⟩
      have hNe₂ : (Z ∩ F₂).Nonempty := by
        have he₂_flat := he₂
        rw [hArrows_flat] at he₂_flat
        rcases List.mem_flatMap.mp he₂_flat with ⟨s₂, hs₂, he₂_s₂⟩
        have hv_s₂ : v ∈ s₂.2.2 := hMemImpV s₂ hs₂ e₂ he₂_s₂
        obtain ⟨y₂, hy₂Z, t₂, ht₂_s₂, hy₂_t₂⟩ := hHitZ s₂ hs₂ hv_s₂
        have ht₂_K : t₂ ∈ K := List.mem_flatMap.mpr ⟨s₂, hs₂, ht₂_s₂⟩
        have hy₂_not_nonV : y₂ ∉ annSurfCarrier K_nonV := hBall_disj (hSubZ hy₂Z).1.2
        cases hopt₂ : linkOpt v t₂ with
        | none =>
          exfalso
          apply hy₂_not_nonV
          refine ⟨t₂, ?_, hy₂_t₂⟩
          simp only [K_nonV, List.mem_filter, decide_eq_true_eq]
          exact ⟨ht₂_K, hopt₂⟩
        | some a₂ =>
          have ha₂_s₂ : a₂ ∈ annLinkArrows (pullbackStarTris s₂.2.1 s₂.2.2) v := by
            rw [hLink_eq]
            exact List.mem_filterMap.mpr ⟨t₂, ht₂_s₂, hopt₂⟩
          have hnr_a₂ : ¬ Reach a₂ := by
            intro hr_a₂
            exact hNotReach
              (Relation.ReflTransGen.trans hr_a₂ (hStarConn s₂ hs₂ a₂ ha₂_s₂ e₂ he₂_s₂))
          refine ⟨y₂, hy₂Z, t₂, ?_, hy₂_t₂⟩
          simp only [K_U, List.mem_filter, decide_eq_true_eq]
          exact ⟨ht₂_K, a₂, hopt₂, hnr_a₂⟩
      obtain ⟨y, hyZ, hyF₁, hyF₂⟩ :=
        isPreconnected_closed_iff.mp hPreZ F₁ F₂
          (hClosed_carrier K_R) (hClosed_carrier K_U) hCover hNe₁ hNe₂
      have hy_ne_v : y ≠ v := (hSubZ hyZ).2
      rcases hyF₁ with ⟨t₁, ht₁_R, hy_t₁⟩
      rcases hyF₂ with ⟨t₂, ht₂_U, hy_t₂⟩
      simp only [K_R, List.mem_filter, decide_eq_true_eq] at ht₁_R
      simp only [K_U, List.mem_filter, decide_eq_true_eq] at ht₂_U
      rcases ht₁_R with ⟨ht₁_K, a₁, hopt₁, hr₁⟩
      rcases ht₂_U with ⟨ht₂_K, a₂, hopt₂, hnr₂⟩
      have ha₁_arr : a₁ ∈ arrows := List.mem_filterMap.mpr ⟨t₁, ht₁_K, hopt₁⟩
      have ha₂_arr : a₂ ∈ arrows := List.mem_filterMap.mpr ⟨t₂, ht₂_K, hopt₂⟩
      have hV₁ : ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) = {v, a₁.1, a₁.2} :=
        (hLinkOpt_some v t₁ a₁ hopt₁).2
      have hV₂ : ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) = {v, a₂.1, a₂.2} :=
        (hLinkOpt_some v t₂ a₂ hopt₂).2
      have hInterSub :
          ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) ⊆ ({v} : Set R3) := by
        intro x hx
        rcases hx with ⟨hx₁, hx₂⟩
        rw [hV₁] at hx₁
        rw [hV₂] at hx₂
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx₁ hx₂ ⊢
        by_cases hxv : x = v
        · exact hxv
        · exfalso
          rcases hx₁ with rfl | h11 | h12
          · exact hxv rfl
          · rcases hx₂ with rfl | h21 | h22
            · exact hxv rfl
            · have ha_eq : a₁ = a₂ := hOutLe1 a₁ ha₁_arr a₂ ha₂_arr (h11.symm.trans h21)
              exact hnr₂ (ha_eq ▸ hr₁)
            · have hadj : ArrowAdj a₁ a₂ := ⟨ha₁_arr, ha₂_arr, Or.inr (h22.symm.trans h11)⟩
              exact hnr₂ (Relation.ReflTransGen.tail hr₁ hadj)
          · rcases hx₂ with rfl | h21 | h22
            · exact hxv rfl
            · have hadj : ArrowAdj a₁ a₂ := ⟨ha₁_arr, ha₂_arr, Or.inl (h12.symm.trans h21)⟩
              exact hnr₂ (Relation.ReflTransGen.tail hr₁ hadj)
            · have ha_eq : a₁ = a₂ := hInLe1 a₁ ha₁_arr a₂ ha₂_arr (h12.symm.trans h22)
              exact hnr₂ (ha_eq ▸ hr₁)
      have hy_both : y ∈ annTriSet t₁ ∩ annTriSet t₂ := ⟨hy_t₁, hy_t₂⟩
      rw [hSimp t₁ ht₁_K t₂ ht₂_K] at hy_both
      have hy_v : y ∈ ({v} : Set R3) := by
        rw [← convexHull_singleton (𝕜 := ℝ) v]
        exact convexHull_mono hInterSub hy_both
      exact hy_ne_v (Set.mem_singleton_iff.mp hy_v)
    exact ⟨hNe, hNodup, hAvoid, hNoLoop, hNoTwo, hOutLe1, hInLe1, hConn⟩


theorem tri_surf_inj_piecewise_affine_pushforward (S : List AnnTri3) (X : Set R3) (f : R3 → R3)
    (hOri : IsOrientedTriSurf2 S)
    (hSub : annSurfCarrier S ⊆ X)
    (hInj : Set.InjOn f X)
    (hAff : ∀ t ∈ S, ∃ B : R3 →ᵃ[ℝ] R3, Set.EqOn f B (annTriSet t)) :
    let S' := S.map (fun t => (f t.1, f t.2.1, f t.2.2))
    IsOrientedTriSurf2 S' ∧
    annSurfCarrier S' = f '' annSurfCarrier S ∧
    annBdryCarrier S' = f '' annBdryCarrier S ∧
    annNegTwoChi S' = annNegTwoChi S :=
by
  let mapTri : AnnTri3 → AnnTri3 := fun t => (f t.1, f t.2.1, f t.2.2)
  let S' : List AnnTri3 := S.map mapTri
  change IsOrientedTriSurf2 S' ∧
    annSurfCarrier S' = f '' annSurfCarrier S ∧
    annBdryCarrier S' = f '' annBdryCarrier S ∧
    annNegTwoChi S' = annNegTwoChi S
  rcases hOri with ⟨hS_nd, hDir_nd, hS_noncol, hS_inter, hS_fans⟩

  have hTri_verts_mem : ∀ t : AnnTri3,
      t.1 ∈ annTriSet t ∧ t.2.1 ∈ annTriSet t ∧ t.2.2 ∈ annTriSet t := by
    intro t
    have hsub := subset_convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3)
    exact ⟨hsub (by simp), hsub (by simp), hsub (by simp)⟩

  have ht_sub : ∀ t ∈ S, annTriSet t ⊆ X := by
    intro t ht y hy
    exact hSub ⟨t, ht, hy⟩

  have ht_X : ∀ t ∈ S, t.1 ∈ X ∧ t.2.1 ∈ X ∧ t.2.2 ∈ X := by
    intro t ht
    obtain ⟨h1, h2, h3⟩ := hTri_verts_mem t
    exact ⟨ht_sub t ht h1, ht_sub t ht h2, ht_sub t ht h3⟩

  have hDir_X : ∀ e ∈ annDirEdges S, e.1 ∈ X ∧ e.2 ∈ X := by
    intro e he
    simp only [annDirEdges, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with ⟨t, ht, rfl | rfl | rfl⟩
    · exact ⟨(ht_X t ht).1, (ht_X t ht).2.1⟩
    · exact ⟨(ht_X t ht).2.1, (ht_X t ht).2.2⟩
    · exact ⟨(ht_X t ht).2.2, (ht_X t ht).1⟩

  have hMem_verts : ∀ (K : List AnnTri3) (x : R3),
      x ∈ annSurfVerts K ↔ ∃ t ∈ K, x = t.1 ∨ x = t.2.1 ∨ x = t.2.2 := by
    intro K x
    unfold annSurfVerts
    rw [@List.mem_dedup R3 (Classical.decEq R3)]
    simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]

  have hVerts_X : ∀ v ∈ annSurfVerts S, v ∈ X := by
    intro v hv
    rcases (hMem_verts S v).mp hv with ⟨t, ht, rfl | rfl | rfl⟩
    · exact (ht_X t ht).1
    · exact (ht_X t ht).2.1
    · exact (ht_X t ht).2.2

  have hArrow_X : ∀ (v : R3), ∀ p ∈ annLinkArrows S v, p.1 ∈ X ∧ p.2 ∈ X := by
    intro v p hp
    unfold annLinkArrows at hp
    rw [List.mem_filterMap] at hp
    rcases hp with ⟨t, ht, hEq⟩
    obtain ⟨h1, h2, h3⟩ := ht_X t ht
    split_ifs at hEq <;> cases hEq
    · exact ⟨h2, h3⟩
    · exact ⟨h3, h1⟩
    · exact ⟨h1, h2⟩

  have hCombo3 : ∀ (t : AnnTri3) (a₀ a₁ a₂ : ℝ),
      0 < a₀ → 0 < a₁ → 0 < a₂ → a₀ + a₁ + a₂ = 1 →
      a₀ • t.1 + a₁ • t.2.1 + a₂ • t.2.2 ∈ annTriSet t := by
    intro t a₀ a₁ a₂ ha₀ ha₁ ha₂ hsum
    have hconv : Convex ℝ (annTriSet t) := convex_convexHull ℝ _
    obtain ⟨hp₀, hp₁, hp₂⟩ := hTri_verts_mem t
    let s₁₂ : ℝ := a₁ + a₂
    have hs₁₂_pos : 0 < s₁₂ := by dsimp [s₁₂]; linarith
    have hs₁₂_ne : s₁₂ ≠ 0 := ne_of_gt hs₁₂_pos
    let q₁₂ : R3 := (a₁ / s₁₂) • t.2.1 + (a₂ / s₁₂) • t.2.2
    have hq₁₂ : q₁₂ ∈ annTriSet t := by
      refine hconv hp₁ hp₂ (div_nonneg (le_of_lt ha₁) (le_of_lt hs₁₂_pos))
        (div_nonneg (le_of_lt ha₂) (le_of_lt hs₁₂_pos)) ?_
      dsimp [s₁₂]
      field_simp
    have hcomb : a₀ • t.1 + s₁₂ • q₁₂ ∈ annTriSet t :=
      hconv hp₀ hq₁₂ (le_of_lt ha₀) (le_of_lt hs₁₂_pos) (by dsimp [s₁₂]; linarith)
    have hsq : s₁₂ • q₁₂ = a₁ • t.2.1 + a₂ • t.2.2 := by
      dsimp [q₁₂]
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hs₁₂_ne, mul_div_cancel₀ _ hs₁₂_ne]
    rw [hsq, ← add_assoc] at hcomb
    exact hcomb

  have hTri_img : ∀ t ∈ S, annTriSet (mapTri t) = f '' annTriSet t := by
    intro t ht
    obtain ⟨B, hB⟩ := hAff t ht
    obtain ⟨hp₀, hp₁, hp₂⟩ := hTri_verts_mem t
    have hImg_verts : B '' ({t.1, t.2.1, t.2.2} : Set R3) = {f t.1, f t.2.1, f t.2.2} := by
      rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton,
        ← hB hp₀, ← hB hp₁, ← hB hp₂]
    calc annTriSet (mapTri t)
        = convexHull ℝ ({f t.1, f t.2.1, f t.2.2} : Set R3) := rfl
      _ = convexHull ℝ (B '' ({t.1, t.2.1, t.2.2} : Set R3)) := by rw [hImg_verts]
      _ = B '' convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3) :=
          (AffineMap.image_convexHull B _).symm
      _ = f '' annTriSet t := hB.image_eq.symm

  have hCar_eq : annSurfCarrier S' = f '' annSurfCarrier S := by
    ext y
    simp only [annSurfCarrier, S', List.mem_map, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, hy⟩
      rw [hTri_img t ht] at hy
      rcases hy with ⟨x, hx, rfl⟩
      exact ⟨x, ⟨t, ht, hx⟩, rfl⟩
    · rintro ⟨x, ⟨t, ht, hx⟩, rfl⟩
      refine ⟨mapTri t, ⟨t, ht, rfl⟩, ?_⟩
      rw [hTri_img t ht]
      exact Set.mem_image_of_mem f hx

  have hSeg_img : ∀ e ∈ annDirEdges S,
      segment ℝ (f e.1) (f e.2) = f '' segment ℝ e.1 e.2 := by
    intro e he
    simp only [annDirEdges, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with ⟨t, ht, he_cases⟩
    have hSub_e : ({e.1, e.2} : Set R3) ⊆ ({t.1, t.2.1, t.2.2} : Set R3) := by
      intro u hu
      rcases Set.mem_insert_iff.mp hu with rfl | hu'
      · rcases he_cases with rfl | rfl | rfl <;> simp
      · rw [Set.mem_singleton_iff.mp hu']
        rcases he_cases with rfl | rfl | rfl <;> simp
    obtain ⟨B, hB⟩ := hAff t ht
    have hSeg_sub : segment ℝ e.1 e.2 ⊆ annTriSet t := by
      rw [← convexHull_pair]
      exact convexHull_mono hSub_e
    have he1_mem : e.1 ∈ annTriSet t :=
      (subset_convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3)) (hSub_e (by simp))
    have he2_mem : e.2 ∈ annTriSet t :=
      (subset_convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3)) (hSub_e (by simp))
    have hImg_pair : B '' ({e.1, e.2} : Set R3) = {f e.1, f e.2} := by
      rw [Set.image_insert_eq, Set.image_singleton, ← hB he1_mem, ← hB he2_mem]
    calc segment ℝ (f e.1) (f e.2)
        = convexHull ℝ ({f e.1, f e.2} : Set R3) := by rw [convexHull_pair]
      _ = convexHull ℝ (B '' ({e.1, e.2} : Set R3)) := by rw [hImg_pair]
      _ = B '' convexHull ℝ ({e.1, e.2} : Set R3) := (AffineMap.image_convexHull B _).symm
      _ = B '' segment ℝ e.1 e.2 := by rw [convexHull_pair]
      _ = f '' segment ℝ e.1 e.2 := (hB.mono hSeg_sub).image_eq.symm

  have hS'_nd : S'.Nodup := by
    refine hS_nd.map_on ?_
    intro t₁ ht₁ t₂ ht₂ hEq
    have h1 : f t₁.1 = f t₂.1 := congrArg Prod.fst hEq
    have h2 : f t₁.2.1 = f t₂.2.1 := congrArg (fun x => x.2.1) hEq
    have h3 : f t₁.2.2 = f t₂.2.2 := congrArg (fun x => x.2.2) hEq
    exact Prod.ext (hInj (ht_X t₁ ht₁).1 (ht_X t₂ ht₂).1 h1)
      (Prod.ext (hInj (ht_X t₁ ht₁).2.1 (ht_X t₂ ht₂).2.1 h2)
                (hInj (ht_X t₁ ht₁).2.2 (ht_X t₂ ht₂).2.2 h3))

  have hDir_eq : annDirEdges S' = (annDirEdges S).map (Prod.map f f) := by
    dsimp only [annDirEdges, S', mapTri]
    rw [List.flatMap_map, List.map_flatMap]
    rfl

  have hDir'_nd : (annDirEdges S').Nodup := by
    rw [hDir_eq]
    refine hDir_nd.map_on ?_
    intro e₁ he₁ e₂ he₂ hEq
    have h1 : f e₁.1 = f e₂.1 := congrArg Prod.fst hEq
    have h2 : f e₁.2 = f e₂.2 := congrArg Prod.snd hEq
    exact Prod.ext (hInj (hDir_X e₁ he₁).1 (hDir_X e₂ he₂).1 h1)
                   (hInj (hDir_X e₁ he₁).2 (hDir_X e₂ he₂).2 h2)

  have hS'_noncol : ∀ t' ∈ S', ¬ Collinear ℝ ({t'.1, t'.2.1, t'.2.2} : Set R3) := by
    intro t' ht' hCol'
    rcases List.mem_map.mp ht' with ⟨t, ht, rfl⟩
    let p₀ : R3 := t.1
    let p₁ : R3 := t.2.1
    let p₂ : R3 := t.2.2
    obtain ⟨B, hB⟩ := hAff t ht
    obtain ⟨hp₀_mem, hp₁_mem, hp₂_mem⟩ := hTri_verts_mem t
    obtain ⟨hp₀_X, hp₁_X, hp₂_X⟩ := ht_X t ht
    have hColB : Collinear ℝ ({B p₀, B p₁, B p₂} : Set R3) := by
      have hSetEq : ({f p₀, f p₁, f p₂} : Set R3) = {B p₀, B p₁, B p₂} := by
        rw [hB hp₀_mem, hB hp₁_mem, hB hp₂_mem]
      rwa [← hSetEq]
    obtain ⟨w, hw⟩ :=
      (collinear_iff_of_mem (show B p₀ ∈ ({B p₀, B p₁, B p₂} : Set R3) by simp)).mp hColB
    obtain ⟨r₁, hr₁_eq⟩ := hw (B p₁) (by simp)
    obtain ⟨r₂, hr₂_eq⟩ := hw (B p₂) (by simp)
    rw [vadd_eq_add] at hr₁_eq hr₂_eq
    let M : ℝ := |r₁| + |r₂| + 1
    have hM_pos : 0 < M := by
      dsimp [M]
      linarith [abs_nonneg r₁, abs_nonneg r₂]
    let ε : ℝ := 1 / (3 * M)
    have hε_pos : 0 < ε := div_pos one_pos (by linarith)
    have hε_ne : ε ≠ 0 := ne_of_gt hε_pos
    have hεM : ε * M = 1 / 3 := by
      dsimp [ε]
      field_simp
    let a₀ : ℝ := 1 / 3 + ε * (r₁ - r₂)
    let a₁ : ℝ := 1 / 3 + ε * r₂
    let a₂ : ℝ := 1 / 3 - ε * r₁
    have ha₀_pos : 0 < a₀ := by
      have hgt : -M < r₁ - r₂ := by
        dsimp [M]
        linarith [neg_le_abs r₁, le_abs_self r₂]
      have hmul : ε * (-M) < ε * (r₁ - r₂) := mul_lt_mul_of_pos_left hgt hε_pos
      rw [mul_neg, hεM] at hmul
      dsimp [a₀]
      linarith
    have ha₁_pos : 0 < a₁ := by
      have hgt : -M < r₂ := by
        dsimp [M]
        linarith [abs_nonneg r₁, neg_le_abs r₂]
      have hmul : ε * (-M) < ε * r₂ := mul_lt_mul_of_pos_left hgt hε_pos
      rw [mul_neg, hεM] at hmul
      dsimp [a₁]
      linarith
    have ha₂_pos : 0 < a₂ := by
      have hlt : r₁ < M := by
        dsimp [M]
        linarith [le_abs_self r₁, abs_nonneg r₂]
      have hmul : ε * r₁ < ε * M := mul_lt_mul_of_pos_left hlt hε_pos
      rw [hεM] at hmul
      dsimp [a₂]
      linarith
    have ha_sum : a₀ + a₁ + a₂ = 1 := by
      dsimp [a₀, a₁, a₂]
      ring
    let c : R3 := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • p₁ + (1 / 3 : ℝ) • p₂
    let c' : R3 := a₀ • p₀ + a₁ • p₁ + a₂ • p₂
    have hc_mem : c ∈ annTriSet t :=
      hCombo3 t (1 / 3) (1 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num) (by ring)
    have hc'_mem : c' ∈ annTriSet t :=
      hCombo3 t a₀ a₁ a₂ ha₀_pos ha₁_pos ha₂_pos ha_sum
    have hdiff_c : c' - c = (ε * r₂) • (p₁ - p₀) - (ε * r₁) • (p₂ - p₀) := by
      ext i
      simp only [c', c, a₀, a₁, a₂, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hB_vsub : ∀ x y : R3, B x - B y = B.linear (x - y) := by
      intro x y
      simpa only [vsub_eq_sub] using (AffineMap.linear_apply_vsub B x y).symm
    have hBp₁ : B.linear (p₁ - p₀) = r₁ • w := by
      rw [← hB_vsub, hr₁_eq, add_sub_cancel_right]
    have hBp₂ : B.linear (p₂ - p₀) = r₂ • w := by
      rw [← hB_vsub, hr₂_eq, add_sub_cancel_right]
    have hBc_sub : B c' - B c = 0 := by
      rw [hB_vsub, hdiff_c, map_sub, map_smul, map_smul, hBp₁, hBp₂,
        smul_smul, smul_smul, ← sub_smul]
      have hzero : (ε * r₂) * r₁ - (ε * r₁) * r₂ = 0 := by ring
      rw [hzero, zero_smul]
    have hfc_eq : f c' = f c := by
      rw [hB hc'_mem, hB hc_mem, sub_eq_zero.mp hBc_sub]
    have hc_eq : c' = c := hInj (ht_sub t ht hc'_mem) (ht_sub t ht hc_mem) hfc_eq
    have hlin_rel : (ε * r₂) • (p₁ - p₀) = (ε * r₁) • (p₂ - p₀) := by
      have h0 : c' - c = 0 := sub_eq_zero.mpr hc_eq
      rw [hdiff_c] at h0
      exact sub_eq_zero.mp h0
    have hrel : r₂ • (p₁ - p₀) = r₁ • (p₂ - p₀) := by
      have hscaled := congrArg (fun u : R3 => ε⁻¹ • u) hlin_rel
      rwa [smul_smul, smul_smul, inv_mul_cancel_left₀ hε_ne, inv_mul_cancel_left₀ hε_ne] at hscaled
    by_cases hr₁ : r₁ = 0
    · have hBp₁₀ : B p₁ = B p₀ := by rw [hr₁_eq, hr₁, zero_smul, zero_add]
      have hfp₁₀ : f p₁ = f p₀ := by rw [hB hp₁_mem, hB hp₀_mem, hBp₁₀]
      have hp₁₀ : p₁ = p₀ := hInj hp₁_X hp₀_X hfp₁₀
      have hPair : ({p₀, p₁, p₂} : Set R3) = {p₀, p₂} := by
        ext x
        simp [hp₁₀]
      apply hS_noncol t ht
      change Collinear ℝ ({p₀, p₁, p₂} : Set R3)
      rw [hPair]
      exact collinear_pair ℝ p₀ p₂
    · have hp₂_sub : p₂ - p₀ = (r₁⁻¹ * r₂) • (p₁ - p₀) := by
        have hscaled := congrArg (fun u : R3 => r₁⁻¹ • u) hrel.symm
        rwa [smul_smul, inv_mul_cancel₀ hr₁, one_smul, smul_smul] at hscaled
      apply hS_noncol t ht
      change Collinear ℝ ({p₀, p₁, p₂} : Set R3)
      rw [collinear_iff_of_mem (show p₀ ∈ ({p₀, p₁, p₂} : Set R3) by simp)]
      refine ⟨p₁ - p₀, ?_⟩
      intro q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨0, by rw [vadd_eq_add, zero_smul, zero_add]⟩
      · exact ⟨1, by rw [vadd_eq_add, one_smul, sub_add_cancel]⟩
      · refine ⟨r₁⁻¹ * r₂, ?_⟩
        rw [vadd_eq_add, ← hp₂_sub, sub_add_cancel]

  have hS'_inter : ∀ t₁' ∈ S', ∀ t₂' ∈ S',
      annTriSet t₁' ∩ annTriSet t₂' =
        convexHull ℝ (({t₁'.1, t₁'.2.1, t₁'.2.2} : Set R3) ∩
          ({t₂'.1, t₂'.2.1, t₂'.2.2} : Set R3)) := by
    intro t₁' ht₁' t₂' ht₂'
    rcases List.mem_map.mp ht₁' with ⟨t₁, ht₁, rfl⟩
    rcases List.mem_map.mp ht₂' with ⟨t₂, ht₂, rfl⟩
    let V₁ : Set R3 := {t₁.1, t₁.2.1, t₁.2.2}
    let V₂ : Set R3 := {t₂.1, t₂.2.1, t₂.2.2}
    have hV₁_X : V₁ ⊆ X := (subset_convexHull ℝ V₁).trans (ht_sub t₁ ht₁)
    have hV₂_X : V₂ ⊆ X := (subset_convexHull ℝ V₂).trans (ht_sub t₂ ht₂)
    obtain ⟨B₁, hB₁⟩ := hAff t₁ ht₁
    have hInter_sub : V₁ ∩ V₂ ⊆ annTriSet t₁ :=
      Set.inter_subset_left.trans (subset_convexHull ℝ V₁)
    have hHull_sub : convexHull ℝ (V₁ ∩ V₂) ⊆ annTriSet t₁ :=
      convexHull_mono Set.inter_subset_left
    have hfV₁ : f '' V₁ = {(mapTri t₁).1, (mapTri t₁).2.1, (mapTri t₁).2.2} := by
      dsimp [V₁, mapTri]
      rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]
    have hfV₂ : f '' V₂ = {(mapTri t₂).1, (mapTri t₂).2.1, (mapTri t₂).2.2} := by
      dsimp [V₂, mapTri]
      rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]
    calc annTriSet (mapTri t₁) ∩ annTriSet (mapTri t₂)
        = (f '' annTriSet t₁) ∩ (f '' annTriSet t₂) := by
            rw [hTri_img t₁ ht₁, hTri_img t₂ ht₂]
      _ = f '' (annTriSet t₁ ∩ annTriSet t₂) :=
            (hInj.image_inter (ht_sub t₁ ht₁) (ht_sub t₂ ht₂)).symm
      _ = f '' convexHull ℝ (V₁ ∩ V₂) := by
            rw [hS_inter t₁ ht₁ t₂ ht₂]
      _ = B₁ '' convexHull ℝ (V₁ ∩ V₂) :=
            (hB₁.mono hHull_sub).image_eq
      _ = convexHull ℝ (B₁ '' (V₁ ∩ V₂)) :=
            AffineMap.image_convexHull B₁ (V₁ ∩ V₂)
      _ = convexHull ℝ (f '' (V₁ ∩ V₂)) := by
            rw [(hB₁.mono hInter_sub).image_eq]
      _ = convexHull ℝ ((f '' V₁) ∩ (f '' V₂)) := by
            rw [hInj.image_inter hV₁_X hV₂_X]
      _ = convexHull ℝ (({(mapTri t₁).1, (mapTri t₁).2.1, (mapTri t₁).2.2} : Set R3) ∩
            ({(mapTri t₂).1, (mapTri t₂).2.1, (mapTri t₂).2.2} : Set R3)) := by
            rw [hfV₁, hfV₂]

  have hVerts_perm : (annSurfVerts S').Perm ((annSurfVerts S).map f) := by
    have hV'_nd : (annSurfVerts S').Nodup := by
      unfold annSurfVerts
      exact @List.nodup_dedup R3 (Classical.decEq R3) _
    have hV_nd : (annSurfVerts S).Nodup := by
      unfold annSurfVerts
      exact @List.nodup_dedup R3 (Classical.decEq R3) _
    have hVf_nd : ((annSurfVerts S).map f).Nodup :=
      hV_nd.map_on fun u hu w hw hEq => hInj (hVerts_X u hu) (hVerts_X w hw) hEq
    refine (List.perm_ext_iff_of_nodup hV'_nd hVf_nd).mpr fun y => ?_
    rw [hMem_verts S' y, List.mem_map]
    simp only [S', mapTri, List.mem_map]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl | rfl | rfl⟩
      · exact ⟨t.1, (hMem_verts S t.1).mpr ⟨t, ht, Or.inl rfl⟩, rfl⟩
      · exact ⟨t.2.1, (hMem_verts S t.2.1).mpr ⟨t, ht, Or.inr (Or.inl rfl)⟩, rfl⟩
      · exact ⟨t.2.2, (hMem_verts S t.2.2).mpr ⟨t, ht, Or.inr (Or.inr rfl)⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      rcases (hMem_verts S x).mp hx with ⟨t, ht, rfl | rfl | rfl⟩
      · exact ⟨mapTri t, ⟨t, ht, rfl⟩, Or.inl rfl⟩
      · exact ⟨mapTri t, ⟨t, ht, rfl⟩, Or.inr (Or.inl rfl)⟩
      · exact ⟨mapTri t, ⟨t, ht, rfl⟩, Or.inr (Or.inr rfl)⟩

  have hVerts_len : (annSurfVerts S').length = (annSurfVerts S).length := by
    rw [hVerts_perm.length_eq, List.length_map]

  have hArrows_eq : ∀ v ∈ annSurfVerts S,
      annLinkArrows S' (f v) = (annLinkArrows S v).map (Prod.map f f) := by
    intro v hv
    have hv_X : v ∈ X := hVerts_X v hv
    unfold annLinkArrows
    dsimp only [S']
    rw [List.filterMap_map, List.map_filterMap]
    refine List.filterMap_congr fun t ht => ?_
    obtain ⟨h1_X, h2_X, h3_X⟩ := ht_X t ht
    have heq1 : (f v = f t.1) ↔ (v = t.1) :=
      ⟨fun h => hInj hv_X h1_X h, congrArg f⟩
    have heq2 : (f v = f t.2.1) ↔ (v = t.2.1) :=
      ⟨fun h => hInj hv_X h2_X h, congrArg f⟩
    have heq3 : (f v = f t.2.2) ↔ (v = t.2.2) :=
      ⟨fun h => hInj hv_X h3_X h, congrArg f⟩
    dsimp only [Function.comp_apply, mapTri]
    have hd1 : @decide (f v = f t.1) (Classical.propDecidable _) =
        @decide (v = t.1) (Classical.propDecidable _) := by
      simp [heq1]
    have hd2 : @decide (f v = f t.2.1) (Classical.propDecidable _) =
        @decide (v = t.2.1) (Classical.propDecidable _) := by
      simp [heq2]
    have hd3 : @decide (f v = f t.2.2) (Classical.propDecidable _) =
        @decide (v = t.2.2) (Classical.propDecidable _) := by
      simp [heq3]
    rw [hd1, hd2, hd3]
    split_ifs <;> rfl

  have hS'_fans : ∀ v' ∈ annSurfVerts S', IsValidVertexFan (annLinkArrows S' v') v' := by
    intro v' hv'
    have hv'_map : v' ∈ (annSurfVerts S).map f := hVerts_perm.mem_iff.mp hv'
    rcases List.mem_map.mp hv'_map with ⟨v, hv, rfl⟩
    have hv_X : v ∈ X := hVerts_X v hv
    obtain ⟨us, hus_nd, hv_not, hFan⟩ := hS_fans v hv
    have hus_X : ∀ u ∈ us, u ∈ X := by
      intro u hu
      rcases List.mem_iff_getElem.mp hu with ⟨j, hj, rfl⟩
      rcases hFan with ⟨_, hPerm_cyc⟩ | ⟨h2, hPerm_lin⟩
      · have hMem_arrow :
            (us[j]'hj, us[(j + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hj))) ∈
              annLinkArrows S v := by
          rw [hPerm_cyc.mem_iff, List.mem_map]
          exact ⟨⟨j, hj⟩, List.mem_finRange ⟨j, hj⟩, rfl⟩
        exact (hArrow_X v _ hMem_arrow).1
      · by_cases hj_lt : j < us.length - 1
        · have hMem_arrow :
              (us[j]'hj, us[j + 1]'(by omega)) ∈ annLinkArrows S v := by
            rw [hPerm_lin.mem_iff, List.mem_map]
            exact ⟨⟨j, hj_lt⟩, List.mem_finRange ⟨j, hj_lt⟩, rfl⟩
          exact (hArrow_X v _ hMem_arrow).1
        · have hjm1_lt : j - 1 < us.length - 1 := by omega
          have hMem_arrow :
              (us[j - 1]'(by omega), us[(j - 1) + 1]'(by omega)) ∈ annLinkArrows S v := by
            rw [hPerm_lin.mem_iff, List.mem_map]
            exact ⟨⟨j - 1, hjm1_lt⟩, List.mem_finRange ⟨j - 1, hjm1_lt⟩, rfl⟩
          have h2_X : us[(j - 1) + 1]'(by omega) ∈ X := (hArrow_X v _ hMem_arrow).2
          have hIdx : (j - 1) + 1 = j := by omega
          simpa [hIdx] using h2_X
    let us' : List R3 := us.map f
    have hus'_nd : us'.Nodup :=
      hus_nd.map_on fun a ha b hb hab => hInj (hus_X a ha) (hus_X b hb) hab
    have hfv_not : f v ∉ us' := by
      intro hmem
      rcases List.mem_map.mp hmem with ⟨u, hu, hfu⟩
      exact hv_not (hInj (hus_X u hu) hv_X hfu ▸ hu)
    refine ⟨us', hus'_nd, hfv_not, ?_⟩
    rw [hArrows_eq v hv]
    rcases hFan with ⟨h3, hPerm_cyc⟩ | ⟨h2, hPerm_lin⟩
    · left
      refine ⟨by simp [us', h3], ?_⟩
      have hMapPerm := hPerm_cyc.map (Prod.map f f)
      have hRhs_eq :
          (((List.finRange us.length).map fun i =>
              (us[i.val]'i.isLt,
               us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))).map
            (Prod.map f f)) =
          ((List.finRange us'.length).map fun i =>
            (us'[i.val]'i.isLt,
             us'[(i.val + 1) % us'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) := by
        refine List.ext_getElem (by simp [us']) fun k hk1 hk2 => ?_
        simp [us', Prod.map]
      rwa [hRhs_eq] at hMapPerm
    · right
      refine ⟨by simp [us', h2], ?_⟩
      have hMapPerm := hPerm_lin.map (Prod.map f f)
      have hRhs_eq :
          (((List.finRange (us.length - 1)).map fun i =>
              (us[i.val]'(by omega), us[i.val + 1]'(by omega))).map
            (Prod.map f f)) =
          ((List.finRange (us'.length - 1)).map fun i =>
            (us'[i.val]'(by omega), us'[i.val + 1]'(by omega))) := by
        refine List.ext_getElem (by simp [us']) fun k hk1 hk2 => ?_
        simp [us', Prod.map]
      rwa [hRhs_eq] at hMapPerm

  have hDir_mem_iff : ∀ a ∈ X, ∀ b ∈ X,
      (f a, f b) ∈ annDirEdges S' ↔ (a, b) ∈ annDirEdges S := by
    intro a ha b hb
    rw [hDir_eq, List.mem_map]
    constructor
    · rintro ⟨e, he, hEq⟩
      have h1 : f e.1 = f a := congrArg Prod.fst hEq
      have h2 : f e.2 = f b := congrArg Prod.snd hEq
      have he1 : e.1 = a := hInj (hDir_X e he).1 ha h1
      have he2 : e.2 = b := hInj (hDir_X e he).2 hb h2
      have he_ab : e = (a, b) := Prod.ext he1 he2
      rwa [← he_ab]
    · intro hab
      exact ⟨(a, b), hab, rfl⟩

  have hBdry_eq : annBdryEdges S' = (annBdryEdges S).map (Prod.map f f) := by
    have hOuter : annBdryEdges S' =
        ((annDirEdges S).map (Prod.map f f)).filter (fun e' =>
          @decide ((e'.2, e'.1) ∉ annDirEdges S') (Classical.propDecidable _)) := by
      unfold annBdryEdges
      congr 1
    rw [hOuter, List.filter_map]
    unfold annBdryEdges
    congr 1
    refine List.filter_congr fun e he => ?_
    obtain ⟨he1_X, he2_X⟩ := hDir_X e he
    have hiff : (f e.2, f e.1) ∉ annDirEdges S' ↔ (e.2, e.1) ∉ annDirEdges S :=
      not_congr (hDir_mem_iff e.2 he2_X e.1 he1_X)
    dsimp only [Function.comp_apply, Prod.map]
    simp [hiff]

  have hBdryCar_eq : annBdryCarrier S' = f '' annBdryCarrier S := by
    ext y
    simp only [annBdryCarrier, hBdry_eq, List.mem_map, Set.mem_ofPred_eq, Set.mem_image, Prod.map]
    constructor
    · rintro ⟨_, ⟨e, he, rfl⟩, hy⟩
      have he_dir : e ∈ annDirEdges S := List.mem_of_mem_filter he
      rw [hSeg_img e he_dir] at hy
      rcases hy with ⟨x, hx, rfl⟩
      exact ⟨x, ⟨e, he, hx⟩, rfl⟩
    · rintro ⟨x, ⟨e, he, hx⟩, rfl⟩
      have he_dir : e ∈ annDirEdges S := List.mem_of_mem_filter he
      refine ⟨(f e.1, f e.2), ⟨e, he, rfl⟩, ?_⟩
      rw [hSeg_img e he_dir]
      exact Set.mem_image_of_mem f hx

  have hChi_eq : annNegTwoChi S' = annNegTwoChi S := by
    unfold annNegTwoChi
    have hLen_S : S'.length = S.length := List.length_map _
    have hLen_B : (annBdryEdges S').length = (annBdryEdges S).length := by
      rw [hBdry_eq, List.length_map]
    rw [hLen_S, hLen_B, hVerts_len]

  exact ⟨⟨hS'_nd, hDir'_nd, hS'_noncol, hS'_inter, hS'_fans⟩, hCar_eq, hBdryCar_eq, hChi_eq⟩


theorem global_pa_extension_comp_and_cutoff : GlobalPAExtAndClampProp :=
by
  classical
  have hFarkasDom := farkas_pa_extension_and_collar_inverse.2
  obtain ⟨hGPA_aff, hGPA_smul, hGPA_bin, hGPA_toPA, _⟩ := global_pa_lattice_and_mcshane_approx

  
  have hMkR3_coord : ∀ (g : Fin 3 → ℝ) (i : Fin 3),
      (BraidClosure.mkR3 (g 0) (g 1) (g 2)) i = g i := by
    intro g i
    fin_cases i <;> simp [BraidClosure.mkR3]

  have hMkR3_eta : ∀ y : R3, BraidClosure.mkR3 (y 0) (y 1) (y 2) = y := by
    intro y
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp [BraidClosure.mkR3]

  let e₀ : R3 := BraidClosure.mkR3 1 0 0
  let e₁ : R3 := BraidClosure.mkR3 0 1 0
  let e₂ : R3 := BraidClosure.mkR3 0 0 1
  have hInner_e : ∀ x : R3,
      inner ℝ e₀ x = x 0 ∧ inner ℝ e₁ x = x 1 ∧ inner ℝ e₂ x = x 2 := by
    intro x
    refine ⟨?_, ?_, ?_⟩ <;>
    · rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [e₀, e₁, e₂, BraidClosure.mkR3]

  have hInner_expand : ∀ v y : R3,
      inner ℝ v y = v 0 * y 0 + v 1 * y 1 + v 2 * y 2 := by
    intro v y
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp
    ring

  have hGPA_const : ∀ c : ℝ, IsGlobalPA (fun _ : R3 => c) := by
    intro c
    have h0 := hGPA_aff 0 c
    have hEq : (fun x : R3 => inner ℝ (0 : R3) x + c) = (fun _ : R3 => c) := by
      funext x
      simp
    rwa [hEq] at h0

  have hGPA_add : ∀ {f g : R3 → ℝ}, IsGlobalPA f → IsGlobalPA g →
      IsGlobalPA (fun x => f x + g x) :=
    fun hf hg => (hGPA_bin _ _ hf hg).1
  have hGPA_sub : ∀ {f g : R3 → ℝ}, IsGlobalPA f → IsGlobalPA g →
      IsGlobalPA (fun x => f x - g x) :=
    fun hf hg => (hGPA_bin _ _ hf hg).2.1
  have hGPA_max : ∀ {f g : R3 → ℝ}, IsGlobalPA f → IsGlobalPA g →
      IsGlobalPA (fun x => max (f x) (g x)) :=
    fun hf hg => (hGPA_bin _ _ hf hg).2.2.1
  have hGPA_min : ∀ {f g : R3 → ℝ}, IsGlobalPA f → IsGlobalPA g →
      IsGlobalPA (fun x => min (f x) (g x)) :=
    fun hf hg => (hGPA_bin _ _ hf hg).2.2.2

  have hGPA_neg : ∀ {f : R3 → ℝ}, IsGlobalPA f → IsGlobalPA (fun x => -f x) := by
    intro f hf
    have h := hGPA_smul (-1) f hf
    have hEq : (fun x : R3 => (-1 : ℝ) * f x) = (fun x : R3 => -f x) := by
      funext x
      ring
    rwa [hEq] at h

  have hGPA_abs : ∀ {f : R3 → ℝ}, IsGlobalPA f → IsGlobalPA (fun x => |f x|) := by
    intro f hf
    have h := hGPA_max hf (hGPA_neg hf)
    have hEq : (fun x : R3 => max (f x) (-f x)) = (fun x : R3 => |f x|) := by
      funext x
      exact abs_eq_max_neg.symm
    rwa [hEq] at h

  have hGPA_coord : ∀ i : Fin 3, IsGlobalPA (fun x : R3 => x i) := by
    intro i
    fin_cases i
    · have h := hGPA_aff e₀ 0
      have hEq : (fun x : R3 => inner ℝ e₀ x + 0) = (fun x : R3 => x 0) := by
        funext x; rw [(hInner_e x).1, add_zero]
      rwa [hEq] at h
    · have h := hGPA_aff e₁ 0
      have hEq : (fun x : R3 => inner ℝ e₁ x + 0) = (fun x : R3 => x 1) := by
        funext x; rw [(hInner_e x).2.1, add_zero]
      rwa [hEq] at h
    · have h := hGPA_aff e₂ 0
      have hEq : (fun x : R3 => inner ℝ e₂ x + 0) = (fun x : R3 => x 2) := by
        funext x; rw [(hInner_e x).2.2, add_zero]
      rwa [hEq] at h

  have hGPA_inner_comp : ∀ (v : R3) (d : ℝ) {G : R3 → R3},
      IsGlobalPAVec G → IsGlobalPA (fun x => inner ℝ v (G x) + d) := by
    intro v d G hG
    have h := hGPA_add
      (hGPA_add (hGPA_smul (v 0) _ (hG 0)) (hGPA_smul (v 1) _ (hG 1)))
      (hGPA_add (hGPA_smul (v 2) _ (hG 2)) (hGPA_const d))
    have hEq :
        (fun x : R3 => (v 0 * G x 0 + v 1 * G x 1) + (v 2 * G x 2 + d)) =
          (fun x : R3 => inner ℝ v (G x) + d) := by
      funext x
      rw [hInner_expand v (G x)]
      ring
    rwa [hEq] at h

  have hGPA_cellDist_comp : ∀ (H : PolyCell3) {G : R3 → R3},
      IsGlobalPAVec G → IsGlobalPA (fun x => cellDist H (G x)) := by
    intro H G hG
    induction H with
    | nil =>
      exact hGPA_const 0
    | cons p H' ih =>
      have hSub : IsGlobalPA (fun x => inner ℝ p.1 (G x) - p.2) := by
        have h := hGPA_inner_comp p.1 (-p.2) hG
        have hEq : (fun x : R3 => inner ℝ p.1 (G x) + (-p.2)) =
            (fun x : R3 => inner ℝ p.1 (G x) - p.2) := by
          funext x
          ring
        rwa [hEq] at h
      exact hGPA_max hSub ih

  let supDist : R3 → R3 → ℝ := fun y z =>
    max (|y 0 - z 0|) (max (|y 1 - z 1|) (|y 2 - z 2|))

  have hGPA_supDist : ∀ z : R3, IsGlobalPA (fun y => supDist y z) := by
    intro z
    exact hGPA_max
      (hGPA_abs (hGPA_sub (hGPA_coord 0) (hGPA_const (z 0))))
      (hGPA_max
        (hGPA_abs (hGPA_sub (hGPA_coord 1) (hGPA_const (z 1))))
        (hGPA_abs (hGPA_sub (hGPA_coord 2) (hGPA_const (z 2)))))

  have hCont_coord : ∀ i : Fin 3, Continuous (fun y : R3 => y i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

  have hCont_GPAVec : ∀ {G : R3 → R3}, IsGlobalPAVec G → Continuous G := by
    intro G hG
    have hEq : G = (fun x : R3 => WithLp.toLp 2 (fun i : Fin 3 => G x i)) := by
      funext x
      exact PiLp.ext fun _ => rfl
    rw [hEq]
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      (continuous_pi fun i => (hG i).1)

  have hGPA_foldr_min : ∀ {α : Type} (g : α → R3 → ℝ) (a₀ : α) (L : List α),
      IsGlobalPA (g a₀) →
      (∀ a ∈ L, IsGlobalPA (g a)) →
      IsGlobalPA (fun x => L.foldr (fun a acc => min (g a x) acc) (g a₀ x)) := by
    intro α g a₀ L hg0 hgL
    induction L with
    | nil =>
      exact hg0
    | cons b L' ih =>
      exact hGPA_min (hgL b List.mem_cons_self)
        (ih (fun a ha => hgL a (List.mem_cons_of_mem b ha)))

  have hFoldr_min_ge : ∀ {α : Type} (g : α → R3 → ℝ) (a₀ : α) (L : List α)
      (x : R3) (v : ℝ),
      (∀ a ∈ a₀ :: L, v ≤ g a x) →
      v ≤ L.foldr (fun a acc => min (g a x) acc) (g a₀ x) := by
    intro α g a₀ L x v hAll
    induction L with
    | nil =>
      exact hAll a₀ List.mem_cons_self
    | cons b L' ih =>
      refine le_min (hAll b (List.mem_cons_of_mem a₀ List.mem_cons_self)) (ih ?_)
      intro a ha
      rcases List.mem_cons.mp ha with hEq | ha'
      · rw [hEq]
        exact hAll a₀ List.mem_cons_self
      · exact hAll a (List.mem_cons_of_mem a₀ (List.mem_cons_of_mem b ha'))

  have hFoldr_min_le_of_mem : ∀ {α : Type} (g : α → R3 → ℝ) (a₀ : α) (L : List α)
      (x : R3) {a_star : α},
      a_star ∈ a₀ :: L →
      L.foldr (fun a acc => min (g a x) acc) (g a₀ x) ≤ g a_star x := by
    intro α g a₀ L x a_star hMem
    induction L with
    | nil =>
      rcases List.mem_singleton.mp hMem with rfl
      exact le_rfl
    | cons b L' ih =>
      rcases List.mem_cons.mp hMem with rfl | hTail
      · exact le_trans (min_le_right _ _) (ih List.mem_cons_self)
      · rcases List.mem_cons.mp hTail with rfl | hRest
        · exact min_le_left _ _
        · exact le_trans (min_le_right _ _) (ih (List.mem_cons_of_mem a₀ hRest))

  have hGPA_foldr_max : ∀ {α : Type} (g : α → R3 → ℝ) (L : List α),
      (∀ a ∈ L, IsGlobalPA (g a)) →
      IsGlobalPA (fun x => L.foldr (fun a acc => max (g a x) acc) 0) := by
    intro α g L hgL
    induction L with
    | nil =>
      exact hGPA_const 0
    | cons b L' ih =>
      exact hGPA_max (hgL b List.mem_cons_self)
        (ih (fun a ha => hgL a (List.mem_cons_of_mem b ha)))

  have hFoldr_max_nonneg : ∀ {α : Type} (g : α → R3 → ℝ) (L : List α) (x : R3),
      0 ≤ L.foldr (fun a acc => max (g a x) acc) 0 := by
    intro α g L x
    induction L with
    | nil =>
      exact le_rfl
    | cons b L' ih =>
      exact le_trans ih (le_max_right _ _)

  have hFoldr_max_ge_of_mem : ∀ {α : Type} (g : α → R3 → ℝ) (L : List α)
      (x : R3) {a_star : α},
      a_star ∈ L →
      g a_star x ≤ L.foldr (fun a acc => max (g a x) acc) 0 := by
    intro α g L x a_star hMem
    induction L with
    | nil =>
      cases hMem
    | cons b L' ih =>
      rcases List.mem_cons.mp hMem with rfl | hRest
      · exact le_max_left _ _
      · exact le_trans (ih hRest) (le_max_right _ _)

  have hFoldr_max_eq_zero : ∀ {α : Type} (g : α → R3 → ℝ) (L : List α) (x : R3),
      (∀ a ∈ L, g a x = 0) →
      L.foldr (fun a acc => max (g a x) acc) 0 = 0 := by
    intro α g L x hZero
    induction L with
    | nil =>
      rfl
    | cons b L' ih =>
      change max (g b x) (L'.foldr (fun a acc => max (g a x) acc) 0) = 0
      rw [hZero b List.mem_cons_self,
        ih (fun a ha => hZero a (List.mem_cons_of_mem b ha)), max_self]

  
  have hExtProp : ∀ (K : Set R3) (F : R3 → R3),
      IsCompact K → K.Nonempty → IsPiecewiseAffineMapOn K F →
      ∃ F_ext : R3 → R3,
        Set.EqOn F_ext F K ∧
        (∀ G : R3 → R3, IsGlobalPAVec G → IsGlobalPAVec (fun x => F_ext (G x))) := by
    intro K F hComp_K hNe_K hPA_F
    obtain ⟨cells_b, M, w, c, hCells_ne, _, _, hFarkas⟩ :=
      hFarkasDom K F hComp_K hNe_K hPA_F
    cases cells_b with
    | nil => exact absurd rfl hCells_ne
    | cons H₀ Hs =>
      let term : Fin 3 → PolyCell3 → R3 → ℝ :=
        fun i H y => (inner ℝ (w i H) y + c i H) + M * cellDist H y
      let f_coord : Fin 3 → R3 → ℝ :=
        fun i y => Hs.foldr (fun H acc => min (term i H y) acc) (term i H₀ y)
      let F_ext : R3 → R3 :=
        fun y => BraidClosure.mkR3 (f_coord 0 y) (f_coord 1 y) (f_coord 2 y)
      refine ⟨F_ext, ?_, ?_⟩
      · intro y hy
        refine PiLp.ext fun i => ?_
        change (BraidClosure.mkR3 (f_coord 0 y) (f_coord 1 y) (f_coord 2 y)) i = F y i
        rw [hMkR3_coord (fun j => f_coord j y) i]
        obtain ⟨hAllLe, H_star, hMem_star, hDist0, hEq_star⟩ := hFarkas i y hy
        have hGe : F y i ≤ f_coord i y :=
          hFoldr_min_ge (term i) H₀ Hs y (F y i) hAllLe
        have hLe : f_coord i y ≤ F y i := by
          have h1 : f_coord i y ≤ term i H_star y :=
            hFoldr_min_le_of_mem (term i) H₀ Hs y hMem_star
          have h2 : term i H_star y = F y i := by
            dsimp only [term]
            rw [hDist0, mul_zero, add_zero, ← hEq_star]
          exact h2 ▸ h1
        exact le_antisymm hLe hGe
      · intro G hG i
        have hTermPA : ∀ H : PolyCell3, IsGlobalPA (fun x => term i H (G x)) := by
          intro H
          exact hGPA_add (hGPA_inner_comp (w i H) (c i H) hG)
            (hGPA_smul M _ (hGPA_cellDist_comp H hG))
        have hCoordPA : IsGlobalPA (fun x => f_coord i (G x)) :=
          hGPA_foldr_min (fun H x => term i H (G x)) H₀ Hs
            (hTermPA H₀) (fun H _ => hTermPA H)
        have hEq : (fun x : R3 => f_coord i (G x)) = (fun x : R3 => F_ext (G x) i) := by
          funext x
          exact (hMkR3_coord (fun j => f_coord j (G x)) i).symm
        rwa [hEq] at hCoordPA

  
  have hCompProp : ∀ (X : Set R3) (F₁ F₂ : R3 → R3),
      IsCompact X → IsGlobalPAVec F₁ → IsGlobalPAVec F₂ →
      ∃ F_comp : R3 → R3,
        IsGlobalPAVec F_comp ∧
        ∀ x ∈ X, F_comp x = F₂ (F₁ x) := by
    intro X F₁ F₂ hComp_X hF₁ hF₂
    obtain ⟨B, hB⟩ := (hComp_X.image (hCont_GPAVec hF₁)).isBounded.exists_norm_le
    let R : ℝ := max B 0 + 1
    have hR_pos : 0 < R := by
      dsimp only [R]
      linarith [le_max_right B 0]
    have hSub_cube : ∀ x ∈ X, F₁ x ∈ closedCube3 R := by
      intro x hx i
      have hnorm : ‖F₁ x‖ ≤ B := hB (F₁ x) (Set.mem_image_of_mem F₁ hx)
      have hcoord : |F₁ x i| ≤ ‖F₁ x‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (F₁ x) i
      have hBM : B ≤ max B 0 := le_max_left B 0
      dsimp only [R]
      linarith
    have hClosedCubeR : IsClosed (closedCube3 R) := by
      have hEq : closedCube3 R = ⋂ i : Fin 3, {y : R3 | |y i| ≤ R} := by
        ext y; simp [closedCube3]
      rw [hEq]
      exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
    have hOpenCubeR : IsOpen (openCube3 R) := by
      have hEq : openCube3 R = ⋂ i : Fin 3, {y : R3 | |y i| < R} := by
        ext y; simp [openCube3]
      rw [hEq]
      exact isOpen_iInter_of_finite fun i => isOpen_lt (hCont_coord i).abs continuous_const
    have hComp_cubeR : IsCompact (closedCube3 R) := by
      refine IsCompact.of_isClosed_subset
        (isCompact_closedBall (0 : R3) (2 * R)) hClosedCubeR ?_
      intro y hy
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ∀ i : Fin 3, |y i| ^ 2 ≤ R ^ 2 := by
        intro i
        have hi : |y i| ≤ R := hy i
        nlinarith [abs_nonneg (y i)]
      have hnorm_sq : ‖y‖ ^ 2 = ∑ i : Fin 3, ‖y.ofLp i‖ ^ 2 :=
        PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) y
      rw [Fin.sum_univ_three] at hnorm_sq
      have h0' : ‖y.ofLp 0‖ ^ 2 = |y 0| ^ 2 := by simp [Real.norm_eq_abs]
      have h1' : ‖y.ofLp 1‖ ^ 2 = |y 1| ^ 2 := by simp [Real.norm_eq_abs]
      have h2' : ‖y.ofLp 2‖ ^ 2 = |y 2| ^ 2 := by simp [Real.norm_eq_abs]
      have hsq0 := hsq 0
      have hsq1 := hsq 1
      have hsq2 := hsq 2
      nlinarith [norm_nonneg y]
    have hNe_cubeR : (closedCube3 R).Nonempty :=
      ⟨0, fun i => by simp [le_of_lt hR_pos]⟩
    let cubeCell : PolyCell3 :=
      [(e₀, R), (-e₀, R), (e₁, R), (-e₁, R), (e₂, R), (-e₂, R)]
    have hCubeCellSet : polyCellSet cubeCell = closedCube3 R := by
      ext y
      simp only [polyCellSet, cubeCell, closedCube3, Set.mem_ofPred_eq, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, inner_neg_left,
        (hInner_e y).1, (hInner_e y).2.1, (hInner_e y).2.2]
      constructor
      · rintro ⟨h0p, h0n, h1p, h1n, h2p, h2n⟩ i
        fin_cases i
        · change |y 0| ≤ R; exact abs_le.mpr ⟨by linarith, h0p⟩
        · change |y 1| ≤ R; exact abs_le.mpr ⟨by linarith, h1p⟩
        · change |y 2| ≤ R; exact abs_le.mpr ⟨by linarith, h2p⟩
      · intro hy
        rcases abs_le.mp (hy 0) with ⟨h0a, h0b⟩
        rcases abs_le.mp (hy 1) with ⟨h1a, h1b⟩
        rcases abs_le.mp (hy 2) with ⟨h2a, h2b⟩
        exact ⟨h0b, by linarith, h1b, by linarith, h2b, by linarith⟩
    have hPart_cubeR : IsPolyCellPartition (closedCube3 R) [cubeCell] := by
      refine ⟨?_, ?_, ?_⟩
      · intro H hH
        rcases List.mem_singleton.mp hH with rfl
        rw [hCubeCellSet]
        have hOpenSub : openCube3 R ⊆ closedCube3 R := fun y hy i => le_of_lt (hy i)
        refine ⟨0, interior_maximal hOpenSub hOpenCubeR ?_⟩
        intro i
        simp [hR_pos]
      · intro i j hij
        have hi0 : i.val = 0 := Nat.lt_one_iff.mp i.isLt
        have hj0 : j.val = 0 := Nat.lt_one_iff.mp j.isLt
        exact absurd (Fin.ext (hi0.trans hj0.symm)) hij
      · ext y
        simp [hCubeCellSet]
    have hPA_F₂ : IsPiecewiseAffineMapOn (closedCube3 R) F₂ := by
      have hRaw := hGPA_toPA (closedCube3 R) [cubeCell]
        (fun y => F₂ y 0) (fun y => F₂ y 1) (fun y => F₂ y 2)
        hPart_cubeR (hF₂ 0) (hF₂ 1) (hF₂ 2)
      have hFunEq :
          (fun y : R3 => BraidClosure.mkR3 (F₂ y 0) (F₂ y 1) (F₂ y 2)) = F₂ := by
        funext y
        exact hMkR3_eta (F₂ y)
      rwa [hFunEq] at hRaw
    obtain ⟨F₂_ext, hEq_F₂, hPull_F₂⟩ :=
      hExtProp (closedCube3 R) F₂ hComp_cubeR hNe_cubeR hPA_F₂
    exact ⟨fun x => F₂_ext (F₁ x), hPull_F₂ F₁ hF₁,
      fun x hx => hEq_F₂ (hSub_cube x hx)⟩

  
  have hTentCutoff : ∀ (K₁ F₂ : Set R3) (C : ℝ),
      IsCompact K₁ → IsClosed F₂ → Disjoint K₁ F₂ → 0 < C →
      ∃ 𝒯 : R3 → ℝ,
        IsGlobalPA 𝒯 ∧
        (∀ y : R3, 0 ≤ 𝒯 y) ∧
        (∀ y ∈ K₁, C ≤ 𝒯 y) ∧
        (∀ y ∈ F₂, 𝒯 y = 0) := by
    intro K₁ F₂ C hComp₁ hClosed₂ hDisj hC
    have hExBall : ∀ p : ↥K₁, ∃ ε : ℝ, 0 < ε ∧ Metric.ball p.val ε ⊆ F₂ᶜ := by
      intro p
      exact Metric.isOpen_iff.mp hClosed₂.isOpen_compl p.val
        (Set.disjoint_left.mp hDisj p.property)
    let ε_pt : ↥K₁ → ℝ := fun p => Classical.choose (hExBall p)
    have hε_pos : ∀ p : ↥K₁, 0 < ε_pt p :=
      fun p => (Classical.choose_spec (hExBall p)).1
    have hBall : ∀ p : ↥K₁, Metric.ball p.val (ε_pt p) ⊆ F₂ᶜ :=
      fun p => (Classical.choose_spec (hExBall p)).2
    let δ_pt : ↥K₁ → ℝ := fun p => ε_pt p / 4
    have hδ_pos : ∀ p : ↥K₁, 0 < δ_pt p := by
      intro p
      dsimp only [δ_pt]
      linarith [hε_pos p]
    let W : ↥K₁ → Set R3 :=
      fun p => {y : R3 | ∀ i : Fin 3, |y i - p.val i| < δ_pt p}
    have hOpen_W : ∀ p : ↥K₁, IsOpen (W p) := by
      intro p
      have hEq : W p = ⋂ i : Fin 3, {y : R3 | |y i - p.val i| < δ_pt p} := by
        ext y; simp [W]
      rw [hEq]
      exact isOpen_iInter_of_finite fun i =>
        isOpen_lt ((hCont_coord i).sub continuous_const).abs continuous_const
    have hCov_W : K₁ ⊆ ⋃ p : ↥K₁, W p := by
      intro y hy
      refine Set.mem_iUnion.mpr ⟨⟨y, hy⟩, ?_⟩
      intro i
      simp [hδ_pos ⟨y, hy⟩]
    obtain ⟨s, hSubcov⟩ := hComp₁.elim_finite_subcover W hOpen_W hCov_W
    let τ_pt : ↥K₁ → R3 → ℝ :=
      fun p y => max 0 ((C / δ_pt p) * (2 * δ_pt p - supDist y p.val))
    have hPA_τ : ∀ p : ↥K₁, IsGlobalPA (τ_pt p) := by
      intro p
      exact hGPA_max (hGPA_const 0)
        (hGPA_smul (C / δ_pt p) _
          (hGPA_sub (hGPA_const (2 * δ_pt p)) (hGPA_supDist p.val)))
    have hDom_τ : ∀ p : ↥K₁, ∀ y ∈ W p, C ≤ τ_pt p y := by
      intro p y hy
      have h0 : |y 0 - p.val 0| ≤ δ_pt p := le_of_lt (hy 0)
      have h1 : |y 1 - p.val 1| ≤ δ_pt p := le_of_lt (hy 1)
      have h2 : |y 2 - p.val 2| ≤ δ_pt p := le_of_lt (hy 2)
      have hSup_le : supDist y p.val ≤ δ_pt p :=
        max_le h0 (max_le h1 h2)
      have hDiff_ge : δ_pt p ≤ 2 * δ_pt p - supDist y p.val := by linarith
      have hSlope_nn : 0 ≤ C / δ_pt p :=
        div_nonneg (le_of_lt hC) (le_of_lt (hδ_pos p))
      have hMul_ge : C ≤ (C / δ_pt p) * (2 * δ_pt p - supDist y p.val) := by
        calc C = (C / δ_pt p) * δ_pt p :=
              (div_mul_cancel₀ C (ne_of_gt (hδ_pos p))).symm
          _ ≤ (C / δ_pt p) * (2 * δ_pt p - supDist y p.val) :=
              mul_le_mul_of_nonneg_left hDiff_ge hSlope_nn
      exact le_trans hMul_ge (le_max_right _ _)
    have hVan_τ : ∀ p : ↥K₁, ∀ y ∈ F₂, τ_pt p y = 0 := by
      intro p y hyF₂
      have hSup_ge : 2 * δ_pt p ≤ supDist y p.val := by
        by_contra hlt_not
        have hlt : supDist y p.val < 2 * δ_pt p := not_le.mp hlt_not
        have h0_le : |y 0 - p.val 0| ≤ supDist y p.val := le_max_left _ _
        have h1_le : |y 1 - p.val 1| ≤ supDist y p.val :=
          le_trans (le_max_left _ _) (le_max_right _ _)
        have h2_le : |y 2 - p.val 2| ≤ supDist y p.val :=
          le_trans (le_max_right _ _) (le_max_right _ _)
        have h0_half : |y 0 - p.val 0| ≤ ε_pt p / 2 := by
          dsimp only [δ_pt] at hlt; linarith
        have h1_half : |y 1 - p.val 1| ≤ ε_pt p / 2 := by
          dsimp only [δ_pt] at hlt; linarith
        have h2_half : |y 2 - p.val 2| ≤ ε_pt p / 2 := by
          dsimp only [δ_pt] at hlt; linarith
        have hsq0 : |y 0 - p.val 0| ^ 2 ≤ (ε_pt p / 2) ^ 2 := by
          nlinarith [abs_nonneg (y 0 - p.val 0)]
        have hsq1 : |y 1 - p.val 1| ^ 2 ≤ (ε_pt p / 2) ^ 2 := by
          nlinarith [abs_nonneg (y 1 - p.val 1)]
        have hsq2 : |y 2 - p.val 2| ^ 2 ≤ (ε_pt p / 2) ^ 2 := by
          nlinarith [abs_nonneg (y 2 - p.val 2)]
        have hnorm_sq : ‖y - p.val‖ ^ 2 = ∑ i : Fin 3, ‖(y - p.val).ofLp i‖ ^ 2 :=
          PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (y - p.val)
        rw [Fin.sum_univ_three] at hnorm_sq
        have hd0 : ‖(y - p.val).ofLp 0‖ ^ 2 = |y 0 - p.val 0| ^ 2 := by
          simp [Real.norm_eq_abs]
        have hd1 : ‖(y - p.val).ofLp 1‖ ^ 2 = |y 1 - p.val 1| ^ 2 := by
          simp [Real.norm_eq_abs]
        have hd2 : ‖(y - p.val).ofLp 2‖ ^ 2 = |y 2 - p.val 2| ^ 2 := by
          simp [Real.norm_eq_abs]
        have hnorm_lt : ‖y - p.val‖ < ε_pt p := by
          nlinarith [norm_nonneg (y - p.val), hε_pos p]
        have hInBall : y ∈ Metric.ball p.val (ε_pt p) := by
          rwa [Metric.mem_ball, dist_eq_norm]
        exact hBall p hInBall hyF₂
      have hSlope_nn : 0 ≤ C / δ_pt p :=
        div_nonneg (le_of_lt hC) (le_of_lt (hδ_pos p))
      have hProd_np : (C / δ_pt p) * (2 * δ_pt p - supDist y p.val) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hSlope_nn (by linarith)
      exact max_eq_left hProd_np
    let 𝒯 : R3 → ℝ := fun y => s.toList.foldr (fun p acc => max (τ_pt p y) acc) 0
    refine ⟨𝒯,
      hGPA_foldr_max τ_pt s.toList (fun p _ => hPA_τ p),
      hFoldr_max_nonneg τ_pt s.toList,
      ?_, ?_⟩
    · intro y hyK₁
      have hInUnion := hSubcov hyK₁
      simp only [Set.mem_iUnion, exists_prop] at hInUnion
      obtain ⟨p, hp_s, hyWp⟩ := hInUnion
      exact le_trans (hDom_τ p y hyWp)
        (hFoldr_max_ge_of_mem τ_pt s.toList y (Finset.mem_toList.mpr hp_s))
    · intro y hyF₂
      exact hFoldr_max_eq_zero τ_pt s.toList y (fun p _ => hVan_τ p y hyF₂)

  
  let clampSym : ℝ → ℝ → ℝ := fun t d => max (-t) (min d t)

  have hClamp_id : ∀ {t d : ℝ}, 0 ≤ t → |d| ≤ t → clampSym t d = d := by
    intro t d _ hd
    rcases abs_le.mp hd with ⟨hlo, hhi⟩
    dsimp only [clampSym]
    rw [min_eq_left hhi, max_eq_right hlo]

  have hClamp_zero_val : ∀ {t : ℝ}, 0 ≤ t → clampSym t 0 = 0 := by
    intro t ht
    exact hClamp_id ht (by simp [ht])

  have hClamp_zero_cap : ∀ d : ℝ, clampSym 0 d = 0 := by
    intro d
    dsimp only [clampSym]
    rw [neg_zero]
    exact max_eq_left (min_le_right d 0)

  have hClamp_range : ∀ {t d a b : ℝ},
      0 ≤ t → a ≤ 0 → 0 ≤ b → a ≤ d → d ≤ b →
      a ≤ clampSym t d ∧ clampSym t d ≤ b := by
    intro t d a b ht ha hb had hdb
    dsimp only [clampSym]
    exact ⟨le_trans (le_min had (le_trans ha ht)) (le_max_right _ _),
      max_le (by linarith) (le_trans (min_le_left d t) hdb)⟩

  have hClampScalar : ∀ (K₁ F₂ : Set R3) (f_raw : R3 → ℝ),
      IsCompact K₁ → IsClosed F₂ → Disjoint K₁ F₂ → IsGlobalPA f_raw →
      ∃ f_clamp : R3 → ℝ,
        IsGlobalPA f_clamp ∧
        (∀ y ∈ K₁, f_clamp y = f_raw y) ∧
        (∀ y : R3, f_raw y = 0 → f_clamp y = 0) ∧
        (∀ y ∈ F₂, f_clamp y = 0) ∧
        (∀ a b : ℝ, a ≤ 0 → 0 ≤ b →
          (∀ y : R3, a ≤ f_raw y ∧ f_raw y ≤ b) →
          ∀ y : R3, a ≤ f_clamp y ∧ f_clamp y ≤ b) := by
    intro K₁ F₂ f_raw hComp₁ hClosed₂ hDisj hf
    obtain ⟨B, hB⟩ := (hComp₁.image hf.1).isBounded.exists_norm_le
    let C : ℝ := max B 0 + 1
    have hC_pos : 0 < C := by
      dsimp only [C]
      linarith [le_max_right B 0]
    have hBound_K₁ : ∀ y ∈ K₁, |f_raw y| ≤ C := by
      intro y hy
      have hnorm : ‖f_raw y‖ ≤ B := hB (f_raw y) (Set.mem_image_of_mem f_raw hy)
      rw [Real.norm_eq_abs] at hnorm
      have hBM : B ≤ max B 0 := le_max_left B 0
      dsimp only [C]
      linarith
    obtain ⟨𝒯, hPA_𝒯, hNN_𝒯, hDom_𝒯, hVan_𝒯⟩ :=
      hTentCutoff K₁ F₂ C hComp₁ hClosed₂ hDisj hC_pos
    let f_clamp : R3 → ℝ := fun y => clampSym (𝒯 y) (f_raw y)
    refine ⟨f_clamp,
      hGPA_max (hGPA_neg hPA_𝒯) (hGPA_min hf hPA_𝒯),
      ?_, ?_, ?_, ?_⟩
    · intro y hy
      exact hClamp_id (hNN_𝒯 y) (le_trans (hBound_K₁ y hy) (hDom_𝒯 y hy))
    · intro y hy0
      dsimp only [f_clamp]
      rw [hy0]
      exact hClamp_zero_val (hNN_𝒯 y)
    · intro y hyF₂
      dsimp only [f_clamp]
      rw [hVan_𝒯 y hyF₂]
      exact hClamp_zero_cap (f_raw y)
    · intro a b ha hb hBd y
      exact hClamp_range (hNN_𝒯 y) ha hb (hBd y).1 (hBd y).2

  have hClampVec : ∀ (K₁ F₂ : Set R3) (F_raw : R3 → R3),
      IsCompact K₁ → IsClosed F₂ → Disjoint K₁ F₂ → IsGlobalPAVec F_raw →
      ∃ F_clamp : R3 → R3,
        IsGlobalPAVec F_clamp ∧
        (∀ y ∈ K₁, F_clamp y = F_raw y) ∧
        (∀ y : R3, F_raw y = y → F_clamp y = y) ∧
        (∀ y ∈ F₂, F_clamp y = y) := by
    intro K₁ F₂ F_raw hComp₁ hClosed₂ hDisj hF
    let d_raw : Fin 3 → R3 → ℝ := fun i y => F_raw y i - y i
    have hPA_d : ∀ i : Fin 3, IsGlobalPA (d_raw i) :=
      fun i => hGPA_sub (hF i) (hGPA_coord i)
    obtain ⟨d₀, hPA_d₀, hK₁_d₀, hZero_d₀, hF₂_d₀, _⟩ :=
      hClampScalar K₁ F₂ (d_raw 0) hComp₁ hClosed₂ hDisj (hPA_d 0)
    obtain ⟨d₁, hPA_d₁, hK₁_d₁, hZero_d₁, hF₂_d₁, _⟩ :=
      hClampScalar K₁ F₂ (d_raw 1) hComp₁ hClosed₂ hDisj (hPA_d 1)
    obtain ⟨d₂, hPA_d₂, hK₁_d₂, hZero_d₂, hF₂_d₂, _⟩ :=
      hClampScalar K₁ F₂ (d_raw 2) hComp₁ hClosed₂ hDisj (hPA_d 2)
    let F_clamp : R3 → R3 :=
      fun y => BraidClosure.mkR3 (y 0 + d₀ y) (y 1 + d₁ y) (y 2 + d₂ y)
    refine ⟨F_clamp, ?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · have h := hGPA_add (hGPA_coord 0) hPA_d₀
        have hEq : (fun x : R3 => x 0 + d₀ x) = (fun x : R3 => F_clamp x 0) := by
          funext x
          exact (hMkR3_coord (fun j => x j + ![d₀ x, d₁ x, d₂ x] j) 0).symm
        rwa [hEq] at h
      · have h := hGPA_add (hGPA_coord 1) hPA_d₁
        have hEq : (fun x : R3 => x 1 + d₁ x) = (fun x : R3 => F_clamp x 1) := by
          funext x
          exact (hMkR3_coord (fun j => x j + ![d₀ x, d₁ x, d₂ x] j) 1).symm
        rwa [hEq] at h
      · have h := hGPA_add (hGPA_coord 2) hPA_d₂
        have hEq : (fun x : R3 => x 2 + d₂ x) = (fun x : R3 => F_clamp x 2) := by
          funext x
          exact (hMkR3_coord (fun j => x j + ![d₀ x, d₁ x, d₂ x] j) 2).symm
        rwa [hEq] at h
    · intro y hy
      refine PiLp.ext fun i => ?_
      fin_cases i
      · change (BraidClosure.mkR3 (y 0 + d₀ y) (y 1 + d₁ y) (y 2 + d₂ y)) 0 = F_raw y 0
        simp only [BraidClosure.mkR3, Fin.val_zero, ↓reduceIte, hK₁_d₀ y hy, d_raw, add_sub_cancel]
      · change (BraidClosure.mkR3 (y 0 + d₀ y) (y 1 + d₁ y) (y 2 + d₂ y)) 1 = F_raw y 1
        simp [BraidClosure.mkR3, hK₁_d₁ y hy, d_raw]
      · change (BraidClosure.mkR3 (y 0 + d₀ y) (y 1 + d₁ y) (y 2 + d₂ y)) 2 = F_raw y 2
        simp [BraidClosure.mkR3, hK₁_d₂ y hy, d_raw]
    · intro y hFix
      have hd0 : d₀ y = 0 := hZero_d₀ y (by simp [d_raw, hFix])
      have hd1 : d₁ y = 0 := hZero_d₁ y (by simp [d_raw, hFix])
      have hd2 : d₂ y = 0 := hZero_d₂ y (by simp [d_raw, hFix])
      change BraidClosure.mkR3 (y 0 + d₀ y) (y 1 + d₁ y) (y 2 + d₂ y) = y
      rw [hd0, hd1, hd2, add_zero, add_zero, add_zero]
      exact hMkR3_eta y
    · intro y hyF₂
      change BraidClosure.mkR3 (y 0 + d₀ y) (y 1 + d₁ y) (y 2 + d₂ y) = y
      rw [hF₂_d₀ y hyF₂, hF₂_d₁ y hyF₂, hF₂_d₂ y hyF₂, add_zero, add_zero, add_zero]
      exact hMkR3_eta y

  exact ⟨hExtProp, hCompProp, hClampVec, hClampScalar⟩


theorem nullhomotopy_unsigned_level_cut_innermost_loop (W_core U_win F_core M_K Sig_p Sig_m : Set R3)
    (cells_core : List PolyCell3)
    (c_slit : ℝ) (Ψ_K Φ_bic : R3 → ℝ) (π₀ ρ_out : R3 → R3) (γ₀ : ℝ → R3)
    (hc_slit : c_slit ∈ Set.Ioo (3 / 8 : ℝ) (5 / 8))
    (hComp_W : IsCompact W_core)
    (hPart_W : IsPolyCellPartition W_core cells_core)
    (hOpen_U : IsOpen U_win)
    (hSub_UW : U_win ⊆ W_core)
    (hSub_FW : F_core ⊆ W_core)
    (hMK_def : M_K = {y : R3 | y ∈ W_core ∧ c_slit ≤ Ψ_K y})
    (hSigp_def : Sig_p = {y : R3 | y ∈ U_win ∧ Ψ_K y ≤ 3 / 4 ∧ Φ_bic y = c_slit})
    (hSigm_def : Sig_m = {y : R3 | y ∈ U_win ∧ Ψ_K y ≤ 3 / 4 ∧ Φ_bic y = -c_slit})
    (hCont_Ψ : ContinuousOn Ψ_K W_core)
    (hNonneg_Ψ : ∀ y ∈ W_core, 0 ≤ Ψ_K y)
    (hAff_Ψ : ∀ H ∈ cells_core, ∃ (w : R3) (d : ℝ), ∀ y ∈ polyCellSet H, Ψ_K y = inner ℝ w y + d)
    (hZero_Ψ : ∀ y ∈ W_core, Ψ_K y = 0 ↔ y ∈ F_core)
    (hCont_bic : ContinuousOn Φ_bic {y : R3 | y ∈ W_core ∧ Ψ_K y ≤ 3 / 4})
    (hAbs_bic : ∀ y ∈ W_core, Ψ_K y ≤ 3 / 4 → |Φ_bic y| = Ψ_K y)
    (hCont_π : ContinuousOn π₀ {y : R3 | y ∈ W_core ∧ Ψ_K y ≤ c_slit})
    (hMaps_π : Set.MapsTo π₀ {y : R3 | y ∈ W_core ∧ Ψ_K y ≤ c_slit} F_core)
    (hId_π : ∀ q ∈ F_core, π₀ q = q)
    (hCont_ρ : ContinuousOn ρ_out (W_core \ F_core))
    (hMaps_ρ : Set.MapsTo ρ_out (W_core \ F_core) M_K)
    (hId_ρ : ∀ y ∈ M_K, ρ_out y = y)
    (hPos_ρ : ∀ y ∈ U_win, Ψ_K y ≤ c_slit → 0 < Φ_bic y →
      ρ_out y ∈ Sig_p ∧ π₀ (ρ_out y) = π₀ y)
    (hNeg_ρ : ∀ y ∈ U_win, Ψ_K y ≤ c_slit → Φ_bic y < 0 →
      ρ_out y ∈ Sig_m ∧ π₀ (ρ_out y) = π₀ y)
    (hLift_p : ∀ α : ℝ → R3, ContinuousOn α (Set.Icc (0 : ℝ) 1) → α 0 = α 1 →
      Set.MapsTo α (Set.Icc (0 : ℝ) 1) Sig_p →
      IsNullhomotopicLoopIn F_core (π₀ ∘ α) → IsNullhomotopicLoopIn Sig_p α)
    (hLift_m : ∀ α : ℝ → R3, ContinuousOn α (Set.Icc (0 : ℝ) 1) → α 0 = α 1 →
      Set.MapsTo α (Set.Icc (0 : ℝ) 1) Sig_m →
      IsNullhomotopicLoopIn F_core (π₀ ∘ α) → IsNullhomotopicLoopIn Sig_m α)
    (hCont_γ : ContinuousOn γ₀ (Set.Icc (0 : ℝ) 1))
    (hLoop_γ : γ₀ 0 = γ₀ 1)
    (hMaps_γ : Set.MapsTo γ₀ (Set.Icc (0 : ℝ) 1) (U_win ∩ F_core))
    (hEss_γ : ¬ IsNullhomotopicLoopIn F_core γ₀)
    (hNull_γ : IsNullhomotopicLoopIn U_win γ₀) :
    ∃ γ_star : ℝ → R3,
      ContinuousOn γ_star (Set.Icc (0 : ℝ) 1) ∧
      γ_star 0 = γ_star 1 ∧
      IsNullhomotopicLoopIn M_K γ_star ∧
      ((Set.MapsTo γ_star (Set.Icc (0 : ℝ) 1) Sig_p ∧ ¬ IsNullhomotopicLoopIn Sig_p γ_star) ∨
       (Set.MapsTo γ_star (Set.Icc (0 : ℝ) 1) Sig_m ∧ ¬ IsNullhomotopicLoopIn Sig_m γ_star)) :=
by
  clear hComp_W hPart_W hOpen_U hSub_FW hNonneg_Ψ hAff_Ψ hId_ρ
  clear cells_core

  
  
  
  have h0_Icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1_Icc : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩

  have hNullCongr : ∀ {X : Set R3} {β₁ β₂ : ℝ → R3},
      IsNullhomotopicLoopIn X β₁ →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, β₁ t = β₂ t) →
      IsNullhomotopicLoopIn X β₂ := by
    rintro X β₁ β₂ ⟨H, hContH, hMapsH, hEndH, hPerH⟩ hEq
    refine ⟨H, hContH, hMapsH, fun t ht => ?_, hPerH⟩
    rw [(hEndH t ht).1, (hEndH t ht).2, hEq t ht, hEq 0 h0_Icc]
    exact ⟨rfl, rfl⟩

  have hNullMono : ∀ {X Y : Set R3} {β : ℝ → R3},
      X ⊆ Y → IsNullhomotopicLoopIn X β → IsNullhomotopicLoopIn Y β := by
    rintro X Y β hSub ⟨H, hContH, hMapsH, hEndH, hPerH⟩
    exact ⟨H, hContH, fun s hs t ht => hSub (hMapsH s hs t ht), hEndH, hPerH⟩

  have hNullComp : ∀ {X Y : Set R3} {g : R3 → R3} {β : ℝ → R3},
      ContinuousOn g X → Set.MapsTo g X Y →
      IsNullhomotopicLoopIn X β → IsNullhomotopicLoopIn Y (g ∘ β) := by
    rintro X Y g β hCont_g hMaps_g ⟨H, hContH, hMapsH, hEndH, hPerH⟩
    refine ⟨g ∘ H, hCont_g.comp hContH (fun p hp => hMapsH p.1 hp.1 p.2 hp.2),
      fun s hs t ht => hMaps_g (hMapsH s hs t ht),
      fun t ht => by
        simp only [Function.comp_apply, (hEndH t ht).1, (hEndH t ht).2, and_self],
      fun s hs => by simp only [Function.comp_apply, hPerH s hs]⟩

  have hQuotCont : ∀ {A B C : Type} [TopologicalSpace A] [TopologicalSpace B] [T2Space B]
      [TopologicalSpace C] {K : Set A} {q : A → B} {h : A → C} (D : B → C),
      IsCompact K → IsClosed K → ContinuousOn q K → ContinuousOn h K →
      (∀ x ∈ K, D (q x) = h x) → ContinuousOn D (q '' K) := by
    intro A B C _ _ _ _ K q h D hCompK hClosedK hCont_q hCont_h hEq
    rw [continuousOn_iff_isClosed]
    intro F hClosedF
    have hClosedPre : IsClosed (K ∩ h ⁻¹' F) :=
      hCont_h.preimage_isClosed_of_isClosed hClosedK hClosedF
    have hCompPre : IsCompact (K ∩ h ⁻¹' F) :=
      hCompK.of_isClosed_subset hClosedPre Set.inter_subset_left
    have hClosedImg : IsClosed (q '' (K ∩ h ⁻¹' F)) :=
      (hCompPre.image_of_continuousOn (hCont_q.mono Set.inter_subset_left)).isClosed
    refine ⟨q '' (K ∩ h ⁻¹' F), hClosedImg, ?_⟩
    ext y
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨hyF, x, hxK, rfl⟩
      rw [hEq x hxK] at hyF
      exact ⟨⟨x, ⟨hxK, hyF⟩, rfl⟩, x, hxK, rfl⟩
    · rintro ⟨⟨x, ⟨hxK, hxF⟩, rfl⟩, _⟩
      rw [hEq x hxK]
      exact ⟨hxF, x, hxK, rfl⟩

  
  
  
  
  have hSqEqIcc : closedSquare2 1 = Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
    ext p
    simp only [closedSquare2, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc, abs_le]
  have hCompSq : IsCompact (closedSquare2 1) := by
    rw [hSqEqIcc]
    exact isCompact_Icc.prod isCompact_Icc
  have hClosedSq : IsClosed (closedSquare2 1) := hCompSq.isClosed

  let perim01 : ℝ → ℝ × ℝ := fun t =>
    if t ≤ 1 / 4 then (1, -1 + 8 * t)
    else if t ≤ 1 / 2 then (3 - 8 * t, 1)
    else if t ≤ 3 / 4 then (-1, 5 - 8 * t)
    else (-7 + 8 * t, -1)

  have hCont_p3 : Continuous (fun t : ℝ =>
      if t ≤ 3 / 4 then ((-1 : ℝ), 5 - 8 * t) else (-7 + 8 * t, -1)) := by
    refine Continuous.if_le ?_ ?_ continuous_id continuous_const ?_
    · exact continuous_const.prodMk (continuous_const.sub (continuous_const.mul continuous_id))
    · exact (continuous_const.add (continuous_const.mul continuous_id)).prodMk continuous_const
    · intro t ht; rw [ht]; ext <;> norm_num
  have hCont_p2 : Continuous (fun t : ℝ =>
      if t ≤ 1 / 2 then (3 - 8 * t, (1 : ℝ))
      else if t ≤ 3 / 4 then (-1, 5 - 8 * t) else (-7 + 8 * t, -1)) := by
    refine Continuous.if_le ?_ hCont_p3 continuous_id continuous_const ?_
    · exact (continuous_const.sub (continuous_const.mul continuous_id)).prodMk continuous_const
    · intro t ht; rw [ht]; ext <;> norm_num
  have hCont_perim : Continuous perim01 := by
    refine Continuous.if_le ?_ hCont_p2 continuous_id continuous_const ?_
    · exact continuous_const.prodMk (continuous_const.add (continuous_const.mul continuous_id))
    · intro t ht; rw [ht]; ext <;> norm_num

  have hPerimQ1 : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 / 4 → perim01 t = (1, -1 + 8 * t) := by
    intro t _ h1; dsimp only [perim01]; rw [if_pos h1]
  have hPerimQ2 : ∀ {t : ℝ}, 1 / 4 ≤ t → t ≤ 1 / 2 → perim01 t = (3 - 8 * t, 1) := by
    intro t h0 h1
    dsimp only [perim01]
    split_ifs with c1
    · ext <;> dsimp <;> linarith
    · rfl
  have hPerimQ3 : ∀ {t : ℝ}, 1 / 2 ≤ t → t ≤ 3 / 4 → perim01 t = (-1, 5 - 8 * t) := by
    intro t h0 h1
    dsimp only [perim01]
    split_ifs with c1 c2
    · linarith
    · ext <;> dsimp <;> linarith
    · rfl
  have hPerimQ4 : ∀ {t : ℝ}, 3 / 4 ≤ t → t ≤ 1 → perim01 t = (-7 + 8 * t, -1) := by
    intro t h0 _
    dsimp only [perim01]
    split_ifs with c1 c2 c3
    · linarith
    · linarith
    · ext <;> dsimp <;> linarith
    · rfl

  have hPerimEq : ∀ t ∈ Set.Icc (0 : ℝ) 1, sqPerimParam 1 (8 * t) = perim01 t := by
    rintro t ⟨ht0, ht1⟩
    rcases lt_or_eq_of_le ht1 with ht_lt | rfl
    · have hfl : Int.floor ((8 * t) / (8 * (1 : ℝ))) = 0 := by
        rw [show (8 * t) / (8 * (1 : ℝ)) = t by ring, Int.floor_eq_iff]
        exact ⟨by simpa using ht0, by simpa using ht_lt⟩
      unfold sqPerimParam
      rw [if_neg (by norm_num : ¬ ((1 : ℝ) ≤ 0))]
      dsimp only
      rw [hfl]
      simp only [Int.cast_zero, mul_zero, sub_zero, mul_one]
      dsimp only [perim01]
      split_ifs <;> ext <;> dsimp <;> linarith
    · unfold sqPerimParam
      rw [if_neg (by norm_num : ¬ ((1 : ℝ) ≤ 0))]
      dsimp only
      have hfl1 : Int.floor ((8 * (1 : ℝ)) / (8 * (1 : ℝ))) = 1 := by norm_num
      rw [hfl1, hPerimQ4 (by norm_num) le_rfl]
      norm_num

  have hPerim0 : perim01 0 = (1, -1) := by
    rw [hPerimQ1 le_rfl (by norm_num)]; norm_num
  have hPerim1 : perim01 1 = (1, -1) := by
    rw [hPerimQ4 (by norm_num) le_rfl]; norm_num

  have hPerimMem : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      perim01 t ∈ closedSquare2 1 ∧ max (|(perim01 t).1|) (|(perim01 t).2|) = 1 := by
    rintro t ⟨ht0, ht1⟩
    by_cases c1 : t ≤ 1 / 4
    · rw [hPerimQ1 ht0 c1]
      have ha : |-1 + 8 * t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      exact ⟨⟨by norm_num, ha⟩, by dsimp; rw [abs_one, max_eq_left ha]⟩
    · by_cases c2 : t ≤ 1 / 2
      · rw [hPerimQ2 (by linarith) c2]
        have ha : |3 - 8 * t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        exact ⟨⟨ha, by norm_num⟩, by dsimp; rw [abs_one, max_eq_right ha]⟩
      · by_cases c3 : t ≤ 3 / 4
        · rw [hPerimQ3 (by linarith) c3]
          have ha : |5 - 8 * t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
          exact ⟨⟨by norm_num, ha⟩, by dsimp; rw [abs_neg, abs_one, max_eq_left ha]⟩
        · rw [hPerimQ4 (by linarith) ht1]
          have ha : |-7 + 8 * t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
          exact ⟨⟨ha, by norm_num⟩, by dsimp; rw [abs_neg, abs_one, max_eq_right ha]⟩

  have hPerimSurj0 : ∀ p ∈ closedSquare2 1, max (|p.1|) (|p.2|) = 1 →
      ∃ t ∈ Set.Icc (0 : ℝ) 1, perim01 t = p := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩ hmax
    rcases abs_le.mp hx with ⟨hx_lo, hx_hi⟩
    rcases abs_le.mp hy with ⟨hy_lo, hy_hi⟩
    by_cases hE : x = 1
    · refine ⟨(1 + y) / 8, ⟨by linarith, by linarith⟩, ?_⟩
      rw [hPerimQ1 (by linarith) (by linarith), hE]
      ext <;> dsimp <;> ring
    · by_cases hN : y = 1
      · refine ⟨(3 - x) / 8, ⟨by linarith, by linarith⟩, ?_⟩
        rw [hPerimQ2 (by linarith) (by linarith), hN]
        ext <;> dsimp <;> ring
      · by_cases hW : x = -1
        · refine ⟨(5 - y) / 8, ⟨by linarith, by linarith⟩, ?_⟩
          rw [hPerimQ3 (by linarith) (by linarith), hW]
          ext <;> dsimp <;> ring
        · have hS : y = -1 := by
            rcases max_choice (|x|) (|y|) with hm | hm
            · rw [hm] at hmax
              rcases eq_or_eq_neg_of_abs_eq hmax with rfl | rfl
              · exact absurd rfl hE
              · exact absurd rfl hW
            · rw [hm] at hmax
              rcases eq_or_eq_neg_of_abs_eq hmax with rfl | rfl
              · exact absurd rfl hN
              · rfl
          refine ⟨(7 + x) / 8, ⟨by linarith, by linarith⟩, ?_⟩
          rw [hPerimQ4 (by linarith) (by linarith), hS]
          ext <;> dsimp <;> ring

  have hPerimFiber : ∀ {t₁ t₂ : ℝ}, t₁ ∈ Set.Icc (0 : ℝ) 1 → t₂ ∈ Set.Icc (0 : ℝ) 1 →
      perim01 t₁ = perim01 t₂ → t₁ = t₂ ∨ (t₁ = 0 ∧ t₂ = 1) ∨ (t₁ = 1 ∧ t₂ = 0) := by
    rintro t₁ t₂ ⟨ht1_0, ht1_1⟩ ⟨ht2_0, ht2_1⟩ hEq
    have hBr : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 →
        (t ≤ 1 / 4 ∧ perim01 t = (1, -1 + 8 * t)) ∨
        (1 / 4 ≤ t ∧ t ≤ 1 / 2 ∧ perim01 t = (3 - 8 * t, 1)) ∨
        (1 / 2 ≤ t ∧ t ≤ 3 / 4 ∧ perim01 t = (-1, 5 - 8 * t)) ∨
        (3 / 4 ≤ t ∧ perim01 t = (-7 + 8 * t, -1)) := by
      intro t h0 h1
      by_cases c1 : t ≤ 1 / 4
      · exact Or.inl ⟨c1, hPerimQ1 h0 c1⟩
      · by_cases c2 : t ≤ 1 / 2
        · exact Or.inr (Or.inl ⟨by linarith, c2, hPerimQ2 (by linarith) c2⟩)
        · by_cases c3 : t ≤ 3 / 4
          · exact Or.inr (Or.inr (Or.inl ⟨by linarith, c3, hPerimQ3 (by linarith) c3⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨by linarith, hPerimQ4 (by linarith) h1⟩))
    rcases hBr ht1_0 ht1_1 with ⟨b1, e1⟩ | ⟨b1a, b1b, e1⟩ | ⟨b1a, b1b, e1⟩ | ⟨b1, e1⟩ <;>
    rcases hBr ht2_0 ht2_1 with ⟨b2, e2⟩ | ⟨b2a, b2b, e2⟩ | ⟨b2a, b2b, e2⟩ | ⟨b2, e2⟩ <;>
    rw [e1, e2, Prod.mk.injEq] at hEq
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · linarith
    · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · linarith
    · linarith
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
    · linarith
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)

  let Q_sq : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hCompQ : IsCompact Q_sq := isCompact_Icc.prod isCompact_Icc
  have hClosedQ : IsClosed Q_sq := isClosed_Icc.prod isClosed_Icc
  let q_sq : ℝ × ℝ → ℝ × ℝ := fun p =>
    ((1 - p.1) * (perim01 p.2).1, (1 - p.1) * (perim01 p.2).2)
  have hCont_qsq : Continuous q_sq :=
    (((continuous_const.sub continuous_fst).mul
        (continuous_fst.comp (hCont_perim.comp continuous_snd))).prodMk
      ((continuous_const.sub continuous_fst).mul
        (continuous_snd.comp (hCont_perim.comp continuous_snd))))
  have hNorm_qsq : ∀ p ∈ Q_sq, max (|(q_sq p).1|) (|(q_sq p).2|) = 1 - p.1 := by
    rintro ⟨s, t⟩ ⟨⟨hs0, hs1⟩, ht⟩
    have h1s : 0 ≤ 1 - s := by linarith
    dsimp only [q_sq]
    rw [abs_mul, abs_mul, abs_of_nonneg h1s, ← mul_max_of_nonneg _ _ h1s,
      (hPerimMem t ht).2, mul_one]
  have hImg_qsq : q_sq '' Q_sq = closedSquare2 1 := by
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hm := hNorm_qsq p hp
      have h1 : 1 - p.1 ≤ 1 := by linarith [hp.1.1]
      exact ⟨le_trans (le_max_left _ _) (hm.trans_le h1),
        le_trans (le_max_right _ _) (hm.trans_le h1)⟩
    · intro hz
      let r : ℝ := max (|z.1|) (|z.2|)
      have hr0 : 0 ≤ r := le_trans (abs_nonneg _) (le_max_left _ _)
      have hr1 : r ≤ 1 := max_le hz.1 hz.2
      rcases eq_or_lt_of_le hr0 with hr_zero | hr_pos
      · have hz1 : z.1 = 0 :=
          abs_eq_zero.mp (le_antisymm (le_trans (le_max_left _ _) hr_zero.symm.le) (abs_nonneg _))
        have hz2 : z.2 = 0 :=
          abs_eq_zero.mp (le_antisymm (le_trans (le_max_right _ _) hr_zero.symm.le) (abs_nonneg _))
        refine ⟨(1, 0), ⟨h1_Icc, h0_Icc⟩, ?_⟩
        ext <;> simp [q_sq, hz1, hz2]
      · have hzr_mem : (z.1 / r, z.2 / r) ∈ closedSquare2 1 := by
          refine ⟨?_, ?_⟩ <;> dsimp <;> rw [abs_div, abs_of_pos hr_pos, div_le_one hr_pos]
          · exact le_max_left _ _
          · exact le_max_right _ _
        have hzr_max : max (|(z.1 / r, z.2 / r).1|) (|(z.2 / r : ℝ)|) = 1 := by
          dsimp only
          rw [abs_div, abs_div, abs_of_pos hr_pos]
          rcases max_choice (|z.1|) (|z.2|) with hm | hm
          · have hle : |z.2| ≤ r := le_max_right _ _
            have h1 : |z.1| / r = 1 := by rw [← hm]; exact div_self (ne_of_gt hr_pos)
            have h2 : |z.2| / r ≤ 1 := (div_le_one hr_pos).mpr hle
            rw [h1, max_eq_left h2]
          · have hle : |z.1| ≤ r := le_max_left _ _
            have h2 : |z.2| / r = 1 := by rw [← hm]; exact div_self (ne_of_gt hr_pos)
            have h1 : |z.1| / r ≤ 1 := (div_le_one hr_pos).mpr hle
            rw [h2, max_eq_right h1]
        obtain ⟨t, ht, hpt⟩ := hPerimSurj0 (z.1 / r, z.2 / r) hzr_mem hzr_max
        refine ⟨(1 - r, t), ⟨⟨by linarith, by linarith⟩, ht⟩, ?_⟩
        dsimp only [q_sq]
        rw [hpt]
        ext <;> dsimp <;> field_simp [ne_of_gt hr_pos] <;> ring

  have hSqCap : ∀ {X : Set R3} {β : ℝ → R3},
      IsNullhomotopicLoopIn X β →
      ∃ F : ℝ × ℝ → R3,
        ContinuousOn F (closedSquare2 1) ∧
        Set.MapsTo F (closedSquare2 1) X ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, F (sqPerimParam 1 (8 * t)) = β t := by
    rintro X β ⟨H, hContH, hMapsH, hEndH, hPerH⟩
    have hCompat : ∀ p₁ ∈ Q_sq, ∀ p₂ ∈ Q_sq, q_sq p₁ = q_sq p₂ → H p₁ = H p₂ := by
      rintro ⟨s₁, t₁⟩ hp₁ ⟨s₂, t₂⟩ hp₂ hqeq
      have hs_eq : s₁ = s₂ := by
        have h1 := hNorm_qsq (s₁, t₁) hp₁
        have h2 := hNorm_qsq (s₂, t₂) hp₂
        rw [hqeq] at h1
        linarith
      subst hs_eq
      rcases lt_or_eq_of_le hp₁.1.2 with hs_lt | rfl
      · have h1s_ne : 1 - s₁ ≠ 0 := by linarith
        dsimp only [q_sq] at hqeq
        rw [Prod.mk.injEq] at hqeq
        have hp_eq : perim01 t₁ = perim01 t₂ := by
          ext
          · exact mul_left_cancel₀ h1s_ne hqeq.1
          · exact mul_left_cancel₀ h1s_ne hqeq.2
        rcases hPerimFiber hp₁.2 hp₂.2 hp_eq with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact hPerH s₁ hp₁.1
        · exact (hPerH s₁ hp₁.1).symm
      · rw [(hEndH t₁ hp₁.2).2, (hEndH t₂ hp₂.2).2]
    let F : ℝ × ℝ → R3 := fun z =>
      @dite _ (z ∈ q_sq '' Q_sq) (Classical.propDecidable _)
        (fun hz => H (Classical.choose hz)) (fun _ => β 0)
    have hFq : ∀ p ∈ Q_sq, F (q_sq p) = H p := by
      intro p hp
      have hz : q_sq p ∈ q_sq '' Q_sq := ⟨p, hp, rfl⟩
      dsimp only [F]
      rw [dif_pos hz]
      obtain ⟨hp', hq'⟩ := Classical.choose_spec hz
      exact hCompat _ hp' _ hp hq'
    have hCont_F : ContinuousOn F (closedSquare2 1) := by
      rw [← hImg_qsq]
      exact hQuotCont F hCompQ hClosedQ hCont_qsq.continuousOn hContH hFq
    have hMaps_F : Set.MapsTo F (closedSquare2 1) X := by
      rw [← hImg_qsq]
      rintro _ ⟨p, hp, rfl⟩
      rw [hFq p hp]
      exact hMapsH p.1 hp.1 p.2 hp.2
    refine ⟨F, hCont_F, hMaps_F, fun t ht => ?_⟩
    rw [hPerimEq t ht]
    have h0t : ((0 : ℝ), t) ∈ Q_sq := ⟨h0_Icc, ht⟩
    have hq0 : q_sq (0, t) = perim01 t := by ext <;> simp [q_sq]
    rw [← hq0, hFq (0, t) h0t, (hEndH t ht).1]

  have hSqNull : ∀ {X : Set R3} (F : ℝ × ℝ → R3),
      ContinuousOn F (closedSquare2 1) →
      Set.MapsTo F (closedSquare2 1) X →
      IsNullhomotopicLoopIn X (fun t => F (sqPerimParam 1 (8 * t))) := by
    intro X F hContF hMapsF
    let c_map : ℝ × ℝ → ℝ × ℝ := fun p =>
      ((1 - p.1) * (perim01 p.2).1 + p.1, (1 - p.1) * (perim01 p.2).2 - p.1)
    have hCont_c : Continuous c_map :=
      ((((continuous_const.sub continuous_fst).mul
          (continuous_fst.comp (hCont_perim.comp continuous_snd))).add continuous_fst).prodMk
        (((continuous_const.sub continuous_fst).mul
          (continuous_snd.comp (hCont_perim.comp continuous_snd))).sub continuous_fst))
    have hMaps_c : Set.MapsTo c_map Q_sq (closedSquare2 1) := by
      rintro ⟨s, t⟩ ⟨⟨hs0, hs1⟩, ht⟩
      obtain ⟨⟨hx, hy⟩, _⟩ := hPerimMem t ht
      rcases abs_le.mp hx with ⟨hx_lo, hx_hi⟩
      rcases abs_le.mp hy with ⟨hy_lo, hy_hi⟩
      have h1s : 0 ≤ 1 - s := by linarith
      refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩ <;> dsimp [c_map]
      · nlinarith
      · nlinarith
      · nlinarith
      · nlinarith
    refine ⟨F ∘ c_map, hContF.comp hCont_c.continuousOn hMaps_c,
      fun s hs t ht => hMapsF (hMaps_c ⟨hs, ht⟩), fun t ht => ?_, fun s _ => ?_⟩
    · simp only [Function.comp_apply]
      rw [hPerimEq t ht, hPerimEq 0 h0_Icc, hPerim0]
      constructor
      · congr 1; ext <;> simp [c_map]
      · congr 1; ext <;> simp [c_map]
    · simp only [Function.comp_apply]
      congr 1
      ext <;> simp [c_map, hPerim0, hPerim1]

  
  
  
  have hc_pos : 0 < c_slit := by linarith [hc_slit.1]
  have hc_lt34 : c_slit < 3 / 4 := by linarith [hc_slit.2]

  have hSigp_sub : Sig_p ⊆ M_K ∧ Sig_p ⊆ {y : R3 | y ∈ W_core ∧ Ψ_K y ≤ c_slit} := by
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩ <;>
      (rw [hSigp_def] at hy; rcases hy with ⟨hyU, hy34, hyBic⟩;
       have hyW : y ∈ W_core := hSub_UW hyU;
       have hEqΨ : Ψ_K y = c_slit := by
         have h := hAbs_bic y hyW hy34
         rw [hyBic, abs_of_pos hc_pos] at h
         exact h.symm)
    · rw [hMK_def]; exact ⟨hyW, hEqΨ.symm.le⟩
    · exact ⟨hyW, hEqΨ.le⟩

  have hSigm_sub : Sig_m ⊆ M_K ∧ Sig_m ⊆ {y : R3 | y ∈ W_core ∧ Ψ_K y ≤ c_slit} := by
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩ <;>
      (rw [hSigm_def] at hy; rcases hy with ⟨hyU, hy34, hyBic⟩;
       have hyW : y ∈ W_core := hSub_UW hyU;
       have hEqΨ : Ψ_K y = c_slit := by
         have h := hAbs_bic y hyW hy34
         rw [hyBic, abs_neg, abs_of_pos hc_pos] at h
         exact h.symm)
    · rw [hMK_def]; exact ⟨hyW, hEqΨ.symm.le⟩
    · exact ⟨hyW, hEqΨ.le⟩

  have hSeamTransfer : ∀ α : ℝ → R3,
      ContinuousOn α (Set.Icc (0 : ℝ) 1) →
      α 0 = α 1 →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, α t ∈ U_win ∧ 0 < Ψ_K (α t) ∧ Ψ_K (α t) ≤ c_slit) →
      (IsNullhomotopicLoopIn F_core (π₀ ∘ α) → IsNullhomotopicLoopIn M_K (ρ_out ∘ α)) ∧
      (IsNullhomotopicLoopIn M_K (ρ_out ∘ α) →
        IsNullhomotopicLoopIn F_core (π₀ ∘ α) ∨
        ∃ γ_star : ℝ → R3,
          ContinuousOn γ_star (Set.Icc (0 : ℝ) 1) ∧
          γ_star 0 = γ_star 1 ∧
          IsNullhomotopicLoopIn M_K γ_star ∧
          ((Set.MapsTo γ_star (Set.Icc (0 : ℝ) 1) Sig_p ∧ ¬ IsNullhomotopicLoopIn Sig_p γ_star) ∨
           (Set.MapsTo γ_star (Set.Icc (0 : ℝ) 1) Sig_m ∧ ¬ IsNullhomotopicLoopIn Sig_m γ_star))) := by
    intro α hCont_α hLoop_α hBand_α
    have hMaps_WF : Set.MapsTo α (Set.Icc (0 : ℝ) 1) (W_core \ F_core) := by
      intro t ht
      obtain ⟨hU, hPos, _⟩ := hBand_α t ht
      have hW : α t ∈ W_core := hSub_UW hU
      exact ⟨hW, fun hF => ne_of_gt hPos ((hZero_Ψ (α t) hW).mpr hF)⟩
    have hMaps_34 : Set.MapsTo α (Set.Icc (0 : ℝ) 1) {y : R3 | y ∈ W_core ∧ Ψ_K y ≤ 3 / 4} := by
      intro t ht
      obtain ⟨hU, _, hLe⟩ := hBand_α t ht
      exact ⟨hSub_UW hU, le_trans hLe hc_lt34.le⟩
    let γ : ℝ → R3 := ρ_out ∘ α
    have hCont_γs : ContinuousOn γ (Set.Icc (0 : ℝ) 1) := hCont_ρ.comp hCont_α hMaps_WF
    have hLoop_γs : γ 0 = γ 1 := congrArg ρ_out hLoop_α
    let g : ℝ → ℝ := Φ_bic ∘ α
    have hCont_g : ContinuousOn g (Set.Icc (0 : ℝ) 1) := hCont_bic.comp hCont_α hMaps_34
    have hg_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t ≠ 0 := by
      intro t ht h0
      obtain ⟨hU, hPos, hLe⟩ := hBand_α t ht
      have hAbs := hAbs_bic (α t) (hSub_UW hU) (le_trans hLe hc_lt34.le)
      change |g t| = Ψ_K (α t) at hAbs
      rw [h0, abs_zero] at hAbs
      linarith
    rcases lt_or_gt_of_ne (hg_ne 0 h0_Icc) with hg0_neg | hg0_pos
    · have hg_all_neg : ∀ t ∈ Set.Icc (0 : ℝ) 1, Φ_bic (α t) < 0 := by
        intro t ht
        rcases lt_or_gt_of_ne (hg_ne t ht) with hneg | hpos
        · exact hneg
        · exfalso
          have hIVT : (0 : ℝ) ∈ g '' Set.Icc (0 : ℝ) 1 :=
            isPreconnected_Icc.intermediate_value h0_Icc ht hCont_g
              ⟨hg0_neg.le, hpos.le⟩
          rcases hIVT with ⟨s, hs, hgs⟩
          exact hg_ne s hs hgs
      have hMaps_m : Set.MapsTo γ (Set.Icc (0 : ℝ) 1) Sig_m :=
        fun t ht => (hNeg_ρ (α t) (hBand_α t ht).1 (hBand_α t ht).2.2 (hg_all_neg t ht)).1
      have hEq_π : ∀ t ∈ Set.Icc (0 : ℝ) 1, (π₀ ∘ γ) t = (π₀ ∘ α) t :=
        fun t ht => (hNeg_ρ (α t) (hBand_α t ht).1 (hBand_α t ht).2.2 (hg_all_neg t ht)).2
      refine ⟨fun hNullF => ?_, fun hNullMK => ?_⟩
      · have hNullF' : IsNullhomotopicLoopIn F_core (π₀ ∘ γ) :=
          hNullCongr hNullF (fun t ht => (hEq_π t ht).symm)
        exact hNullMono hSigm_sub.1 (hLift_m γ hCont_γs hLoop_γs hMaps_m hNullF')
      · by_cases hNullSig : IsNullhomotopicLoopIn Sig_m γ
        · left
          have hNullDom := hNullMono hSigm_sub.2 hNullSig
          have hNullF' := hNullComp hCont_π hMaps_π hNullDom
          exact hNullCongr hNullF' hEq_π
        · exact Or.inr ⟨γ, hCont_γs, hLoop_γs, hNullMK, Or.inr ⟨hMaps_m, hNullSig⟩⟩
    · have hg_all_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < Φ_bic (α t) := by
        intro t ht
        rcases lt_or_gt_of_ne (hg_ne t ht) with hneg | hpos
        · exfalso
          have hIVT : (0 : ℝ) ∈ g '' Set.Icc (0 : ℝ) 1 :=
            isPreconnected_Icc.intermediate_value ht h0_Icc hCont_g
              ⟨hneg.le, hg0_pos.le⟩
          rcases hIVT with ⟨s, hs, hgs⟩
          exact hg_ne s hs hgs
        · exact hpos
      have hMaps_p : Set.MapsTo γ (Set.Icc (0 : ℝ) 1) Sig_p :=
        fun t ht => (hPos_ρ (α t) (hBand_α t ht).1 (hBand_α t ht).2.2 (hg_all_pos t ht)).1
      have hEq_π : ∀ t ∈ Set.Icc (0 : ℝ) 1, (π₀ ∘ γ) t = (π₀ ∘ α) t :=
        fun t ht => (hPos_ρ (α t) (hBand_α t ht).1 (hBand_α t ht).2.2 (hg_all_pos t ht)).2
      refine ⟨fun hNullF => ?_, fun hNullMK => ?_⟩
      · have hNullF' : IsNullhomotopicLoopIn F_core (π₀ ∘ γ) :=
          hNullCongr hNullF (fun t ht => (hEq_π t ht).symm)
        exact hNullMono hSigp_sub.1 (hLift_p γ hCont_γs hLoop_γs hMaps_p hNullF')
      · by_cases hNullSig : IsNullhomotopicLoopIn Sig_p γ
        · left
          have hNullDom := hNullMono hSigp_sub.2 hNullSig
          have hNullF' := hNullComp hCont_π hMaps_π hNullDom
          exact hNullCongr hNullF' hEq_π
        · exact Or.inr ⟨γ, hCont_γs, hLoop_γs, hNullMK, Or.inl ⟨hMaps_p, hNullSig⟩⟩

  
  
  
  
  obtain ⟨D₀, hCont_D0, hMaps_D0_U, hD0_perim⟩ := hSqCap hNull_γ
  have hMaps_D0_W : Set.MapsTo D₀ (closedSquare2 1) W_core :=
    fun p hp => hSub_UW (hMaps_D0_U hp)
  have hD0_bdry_zero : ∀ p ∈ closedSquare2 1, max (|p.1|) (|p.2|) = 1 → Ψ_K (D₀ p) = 0 := by
    intro p hp hmax
    obtain ⟨t, ht, hpt⟩ := hPerimSurj0 p hp hmax
    have hsp : sqPerimParam 1 (8 * t) = p := (hPerimEq t ht).trans hpt
    have hDp : D₀ p = γ₀ t := by rw [← hsp, hD0_perim t ht]
    rw [hDp]
    have hγ_mem := hMaps_γ ht
    exact (hZero_Ψ (γ₀ t) (hSub_UW hγ_mem.1)).mpr hγ_mem.2

  have hCont_ΨD0 : ContinuousOn (fun p => Ψ_K (D₀ p)) (closedSquare2 1) :=
    hCont_Ψ.comp hCont_D0 hMaps_D0_W
  obtain ⟨δ_uc, hδ_pos, hδ_spec⟩ :=
    Metric.uniformContinuousOn_iff.mp
      (hCompSq.uniformContinuousOn_of_continuous hCont_ΨD0) (1 / 32) (by norm_num)

  let m : ℕ := max 2 (Nat.ceil (1 / δ_uc) + 1)
  have hm2 : 2 ≤ m := le_max_left _ _
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  have hInvM_lt_δ : 1 / (m : ℝ) < δ_uc := by
    have h1 : 1 / δ_uc ≤ (Nat.ceil (1 / δ_uc) : ℝ) := Nat.le_ceil (1 / δ_uc)
    have h2 : Nat.ceil (1 / δ_uc) + 1 ≤ m := le_max_right _ _
    have h3 : (Nat.ceil (1 / δ_uc) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast h2
    have h4 : 1 / δ_uc < (m : ℝ) := by linarith
    have h5 : 1 < (m : ℝ) * δ_uc := (div_lt_iff₀ hδ_pos).mp h4
    exact (div_lt_iff₀ hm_pos).mpr (by linarith)

  have hOsc32 : ∀ p ∈ closedSquare2 1, ∀ q ∈ closedSquare2 1,
      |p.1 - q.1| ≤ 1 / (m : ℝ) → |p.2 - q.2| ≤ 1 / (m : ℝ) →
      |Ψ_K (D₀ p) - Ψ_K (D₀ q)| < 1 / 32 := by
    intro p hp q hq h1 h2
    have hdist : dist p q < δ_uc := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact lt_of_le_of_lt (max_le h1 h2) hInvM_lt_δ
    simpa only [Real.dist_eq] using hδ_spec p hp q hq hdist

  have hGridMem : ∀ u : GridVert m, gridVertNom2D m u ∈ closedSquare2 1 := by
    intro u
    have h1_le : (u.1.val : ℝ) ≤ 2 * (m : ℝ) := by
      have : u.1.val ≤ 2 * m := Nat.le_of_lt_succ u.1.isLt
      exact_mod_cast this
    have h2_le : (u.2.val : ℝ) ≤ 2 * (m : ℝ) := by
      have : u.2.val ≤ 2 * m := Nat.le_of_lt_succ u.2.isLt
      exact_mod_cast this
    have hdiv1_0 : 0 ≤ (u.1.val : ℝ) / (m : ℝ) := div_nonneg (Nat.cast_nonneg _) hm_pos.le
    have hdiv1_2 : (u.1.val : ℝ) / (m : ℝ) ≤ 2 := (div_le_iff₀ hm_pos).mpr h1_le
    have hdiv2_0 : 0 ≤ (u.2.val : ℝ) / (m : ℝ) := div_nonneg (Nat.cast_nonneg _) hm_pos.le
    have hdiv2_2 : (u.2.val : ℝ) / (m : ℝ) ≤ 2 := (div_le_iff₀ hm_pos).mpr h2_le
    exact ⟨abs_le.mpr ⟨by dsimp [gridVertNom2D]; linarith, by dsimp [gridVertNom2D]; linarith⟩,
      abs_le.mpr ⟨by dsimp [gridVertNom2D]; linarith, by dsimp [gridVertNom2D]; linarith⟩⟩

  let Deep : Finset (GridVert m) :=
    Finset.univ.filter (fun u : GridVert m => (3 / 16 : ℝ) ≤ Ψ_K (D₀ (gridVertNom2D m u)))

  have hDeepMem : ∀ u : GridVert m,
      u ∈ Deep ↔ (3 / 16 : ℝ) ≤ Ψ_K (D₀ (gridVertNom2D m u)) := by
    intro u
    simp only [Deep, Finset.mem_filter, Finset.mem_univ, true_and]

  have hDeepInt : ∀ u ∈ Deep, ¬ isGridBdryVert m u := by
    intro u hu hBdry
    have hge : (3 / 16 : ℝ) ≤ Ψ_K (D₀ (gridVertNom2D m u)) := (hDeepMem u).mp hu
    have hq_mem : gridVertNom2D m u ∈ closedSquare2 1 := hGridMem u
    have hmax1 : max (|(gridVertNom2D m u).1|) (|(gridVertNom2D m u).2|) = 1 := by
      have hle : max (|(gridVertNom2D m u).1|) (|(gridVertNom2D m u).2|) ≤ 1 :=
        max_le hq_mem.1 hq_mem.2
      have hge1 : 1 ≤ max (|(gridVertNom2D m u).1|) (|(gridVertNom2D m u).2|) := by
        rcases hBdry with h0 | h2m | h0 | h2m
        · refine le_trans ?_ (le_max_left _ _)
          dsimp [gridVertNom2D]; rw [h0]; norm_num
        · refine le_trans ?_ (le_max_left _ _)
          dsimp [gridVertNom2D]
          rw [h2m, Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_right₀ _ hm_ne]
          norm_num
        · refine le_trans ?_ (le_max_right _ _)
          dsimp [gridVertNom2D]; rw [h0]; norm_num
        · refine le_trans ?_ (le_max_right _ _)
          dsimp [gridVertNom2D]
          rw [h2m, Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_right₀ _ hm_ne]
          norm_num
      exact le_antisymm hle hge1
    have hzero := hD0_bdry_zero (gridVertNom2D m u) hq_mem hmax1
    linarith

  obtain ⟨N_D, geom_D, tris_of, cyc_of, comps, filled_of, holes_of,
    _tris_int_of, _tris_col_of, _lam_bdry,
    hInjGeom, hImgSq, hImgBdry, hAllA, _hCompsNodup, _hCompsNe, hCompsBasic,
    hTopSpec, hPerU⟩ :=
    fc1sc_kuhn_sd1_filled_disk_and_laminar_spec
      comb_disk2_f2_homology_and_bdry_spec m Deep hm2 hDeepInt

  let S_sq : Set (Fin N_D → ℝ) := surf2Carrier N_D (tris_of Finset.univ)
  let G : (Fin N_D → ℝ) → R3 := fun w => D₀ (geom_D w)
  have hContGeom : Continuous geom_D := geom_D.continuous_of_finiteDimensional
  have hMaps_geom_sq : Set.MapsTo geom_D S_sq (closedSquare2 1) := by
    intro w hw; rw [← hImgSq]; exact ⟨w, hw, rfl⟩
  have hCont_G : ContinuousOn G S_sq := hCont_D0.comp hContGeom.continuousOn hMaps_geom_sq
  have hMaps_G_U : Set.MapsTo G S_sq U_win := hMaps_D0_U.comp hMaps_geom_sq
  have hMaps_G_W : Set.MapsTo G S_sq W_core := fun w hw => hSub_UW (hMaps_G_U hw)

  have hLow : ∀ A : Finset (GridVert m), Disjoint A Deep →
      ∀ w ∈ surf2Carrier N_D (tris_of A), Ψ_K (G w) ≤ c_slit := by
    intro A hDisj w hw
    obtain ⟨u, huA, hd1, hd2⟩ := (hAllA A).2.2 w hw
    have hu_not : u ∉ Deep := Finset.disjoint_left.mp hDisj huA
    have hlt_u : Ψ_K (D₀ (gridVertNom2D m u)) < 3 / 16 := not_le.mp ((hDeepMem u).not.mp hu_not)
    have hw_sq : geom_D w ∈ closedSquare2 1 := hMaps_geom_sq ((hAllA A).2.1 hw)
    have hdiff := hOsc32 (geom_D w) hw_sq (gridVertNom2D m u) (hGridMem u) hd1 hd2
    have hlt7 : Ψ_K (G w) < 7 / 32 := by
      dsimp only [G]
      linarith [(abs_lt.mp hdiff).2]
    linarith [hc_slit.1]

  have hHigh : ∀ A : Finset (GridVert m), A ⊆ Deep →
      ∀ w ∈ surf2Carrier N_D (tris_of A), 0 < Ψ_K (G w) := by
    intro A hSub w hw
    obtain ⟨u, huA, hd1, hd2⟩ := (hAllA A).2.2 w hw
    have hge_u : (3 / 16 : ℝ) ≤ Ψ_K (D₀ (gridVertNom2D m u)) := (hDeepMem u).mp (hSub huA)
    have hw_sq : geom_D w ∈ closedSquare2 1 := hMaps_geom_sq ((hAllA A).2.1 hw)
    have hdiff := hOsc32 (geom_D w) hw_sq (gridVertNom2D m u) (hGridMem u) hd1 hd2
    dsimp only [G]
    linarith [(abs_lt.mp hdiff).1]

  
  let hasDiskProp : Finset (GridVert m) → Prop := fun B =>
    IsCombDisk2 N_D (tris_of B) ∧ IsBdryCycleWalk2 N_D (tris_of B) (cyc_of B)

  have hExSqMap : ∀ B : Finset (GridVert m), hasDiskProp B →
      ∃ Φ : ℝ × ℝ → (Fin N_D → ℝ),
        ContinuousOn Φ (closedSquare2 1) ∧
        Set.InjOn Φ (closedSquare2 1) ∧
        Φ '' (closedSquare2 1) = surf2Carrier N_D (tris_of B) ∧
        (∀ p ∈ closedSquare2 1,
          Φ p ∈ surf2BdryCarrier N_D (tris_of B) ↔ max (|p.1|) (|p.2|) = 1) := by
    intro B ⟨hD, hW⟩
    obtain ⟨_, Φ, _, _, hCont, hInj, hImg, _, hBdry, _⟩ :=
      comb_disk2_square_pl_param N_D (tris_of B) (cyc_of B) hD hW
    exact ⟨Φ, hCont, hInj, hImg, hBdry⟩

  let sqMapOf : Finset (GridVert m) → (ℝ × ℝ → (Fin N_D → ℝ)) := fun B =>
    @dite _ (hasDiskProp B) (Classical.propDecidable _)
      (fun hB => Classical.choose (hExSqMap B hB))
      (fun _ => fun _ => 0)

  let rimLoopOf : Finset (GridVert m) → (ℝ → (Fin N_D → ℝ)) := fun B t =>
    sqMapOf B (sqPerimParam 1 (8 * t))

  have hBdrySubCar : ∀ B : Finset (GridVert m),
      surf2BdryCarrier N_D (tris_of B) ⊆ surf2Carrier N_D (tris_of B) := by
    rintro B w ⟨e, he, hw⟩
    have he_ed : e ∈ surf2Edges N_D (tris_of B) := (Finset.mem_filter.mp he).1
    obtain ⟨_, _, f, hf, hef⟩ := Finset.mem_filter.mp he_ed
    exact ⟨f, hf, hw.1, hw.2.1, fun i hi => hw.2.2 i (fun hie => hi (hef hie))⟩

  have hRimProps : ∀ B : Finset (GridVert m), hasDiskProp B →
      ContinuousOn (rimLoopOf B) (Set.Icc (0 : ℝ) 1) ∧
      rimLoopOf B 0 = rimLoopOf B 1 ∧
      rimLoopOf B '' Set.Icc (0 : ℝ) 1 = surf2BdryCarrier N_D (tris_of B) ∧
      Set.MapsTo (rimLoopOf B) (Set.Icc (0 : ℝ) 1) (surf2BdryCarrier N_D (tris_of B)) := by
    intro B hB
    have hΦ_eq : sqMapOf B = Classical.choose (hExSqMap B hB) := by
      dsimp only [sqMapOf]; exact dif_pos hB
    obtain ⟨hCont_Φ, _hInj_Φ, hImg_Φ, hBdry_Φ⟩ := Classical.choose_spec (hExSqMap B hB)
    rw [← hΦ_eq] at hCont_Φ hImg_Φ hBdry_Φ
    have hCont_ω : ContinuousOn (rimLoopOf B) (Set.Icc (0 : ℝ) 1) := by
      have h1 : ContinuousOn (fun t => sqMapOf B (perim01 t)) (Set.Icc (0 : ℝ) 1) :=
        hCont_Φ.comp hCont_perim.continuousOn (fun t ht => (hPerimMem t ht).1)
      exact h1.congr fun t ht => congrArg (sqMapOf B) (hPerimEq t ht)
    have hLoop_ω : rimLoopOf B 0 = rimLoopOf B 1 := by
      dsimp only [rimLoopOf]
      rw [hPerimEq 0 h0_Icc, hPerimEq 1 h1_Icc, hPerim0, hPerim1]
    have hImg_ω : rimLoopOf B '' Set.Icc (0 : ℝ) 1 = surf2BdryCarrier N_D (tris_of B) := by
      ext w
      constructor
      · rintro ⟨t, ht, rfl⟩
        dsimp only [rimLoopOf]
        rw [hPerimEq t ht]
        exact (hBdry_Φ (perim01 t) (hPerimMem t ht).1).mpr (hPerimMem t ht).2
      · intro hw
        have hw_c : w ∈ sqMapOf B '' closedSquare2 1 := hImg_Φ.symm ▸ hBdrySubCar B hw
        rcases hw_c with ⟨p, hp, rfl⟩
        have hmax : max (|p.1|) (|p.2|) = 1 := (hBdry_Φ p hp).mp hw
        obtain ⟨t, ht, hpt⟩ := hPerimSurj0 p hp hmax
        refine ⟨t, ht, ?_⟩
        dsimp only [rimLoopOf]
        rw [hPerimEq t ht, hpt]
    exact ⟨hCont_ω, hLoop_ω, hImg_ω, fun t ht => by rw [← hImg_ω]; exact ⟨t, ht, rfl⟩⟩

  have hDiskCap : ∀ {B : Finset (GridVert m)} {X : Set R3} {f : (Fin N_D → ℝ) → R3},
      hasDiskProp B →
      IsNullhomotopicLoopIn X (f ∘ rimLoopOf B) →
      ∃ g : (Fin N_D → ℝ) → R3,
        ContinuousOn g (surf2Carrier N_D (tris_of B)) ∧
        Set.MapsTo g (surf2Carrier N_D (tris_of B)) X ∧
        ∀ w ∈ surf2BdryCarrier N_D (tris_of B), g w = f w := by
    intro B X f hB hNull
    have hΦ_eq : sqMapOf B = Classical.choose (hExSqMap B hB) := by
      dsimp only [sqMapOf]; exact dif_pos hB
    obtain ⟨hCont_Φ, hInj_Φ, hImg_Φ, _hBdry_Φ⟩ := Classical.choose_spec (hExSqMap B hB)
    rw [← hΦ_eq] at hCont_Φ hInj_Φ hImg_Φ
    obtain ⟨F, hCont_F, hMaps_F, hF_rim⟩ := hSqCap hNull
    let Φ_inv : (Fin N_D → ℝ) → ℝ × ℝ := fun w =>
      @dite _ (w ∈ sqMapOf B '' closedSquare2 1) (Classical.propDecidable _)
        (fun hw => Classical.choose hw) (fun _ => (0, 0))
    have hΦ_inv_eq : ∀ p ∈ closedSquare2 1, Φ_inv (sqMapOf B p) = p := by
      intro p hp
      have hw : sqMapOf B p ∈ sqMapOf B '' closedSquare2 1 := ⟨p, hp, rfl⟩
      dsimp only [Φ_inv]
      rw [dif_pos hw]
      obtain ⟨hp', hEq'⟩ := Classical.choose_spec hw
      exact hInj_Φ hp' hp hEq'
    have hCont_Φinv : ContinuousOn Φ_inv (surf2Carrier N_D (tris_of B)) := by
      rw [← hImg_Φ]
      exact hQuotCont Φ_inv hCompSq hClosedSq hCont_Φ continuousOn_id hΦ_inv_eq
    have hMaps_Φinv : Set.MapsTo Φ_inv (surf2Carrier N_D (tris_of B)) (closedSquare2 1) := by
      rw [← hImg_Φ]
      rintro _ ⟨p, hp, rfl⟩
      rw [hΦ_inv_eq p hp]
      exact hp
    refine ⟨F ∘ Φ_inv, hCont_F.comp hCont_Φinv hMaps_Φinv, hMaps_F.comp hMaps_Φinv, ?_⟩
    intro w hw
    rw [← (hRimProps B hB).2.2.1] at hw
    rcases hw with ⟨t, ht, rfl⟩
    have hsp_mem : sqPerimParam 1 (8 * t) ∈ closedSquare2 1 := by
      rw [hPerimEq t ht]
      exact (hPerimMem t ht).1
    simp only [Function.comp_apply, rimLoopOf]
    rw [hΦ_inv_eq (sqPerimParam 1 (8 * t)) hsp_mem, hF_rim t ht]
    rfl

  have hDiskNull : ∀ {B : Finset (GridVert m)} {X : Set R3} (g : (Fin N_D → ℝ) → R3),
      hasDiskProp B →
      ContinuousOn g (surf2Carrier N_D (tris_of B)) →
      Set.MapsTo g (surf2Carrier N_D (tris_of B)) X →
      IsNullhomotopicLoopIn X (g ∘ rimLoopOf B) := by
    intro B X g hB hCont_g hMaps_g
    have hΦ_eq : sqMapOf B = Classical.choose (hExSqMap B hB) := by
      dsimp only [sqMapOf]; exact dif_pos hB
    obtain ⟨hCont_Φ, _, hImg_Φ, _⟩ := Classical.choose_spec (hExSqMap B hB)
    rw [← hΦ_eq] at hCont_Φ hImg_Φ
    have hMaps_Φ : Set.MapsTo (sqMapOf B) (closedSquare2 1) (surf2Carrier N_D (tris_of B)) := by
      intro p hp; rw [← hImg_Φ]; exact ⟨p, hp, rfl⟩
    exact hSqNull (g ∘ sqMapOf B) (hCont_g.comp hCont_Φ hMaps_Φ) (hMaps_g.comp hMaps_Φ)

  have hPasteDisj : ∀ (C_tot : Set (Fin N_D → ℝ)) (W_base : Finset (GridVert m))
      (L : List (Finset (GridVert m))) (sub_of : Finset (GridVert m) → Finset (GridVert m))
      (X : Set R3) (f_base : (Fin N_D → ℝ) → R3),
      C_tot = surf2Carrier N_D (tris_of W_base) ∪
        ⋃ a ∈ L, surf2Carrier N_D (tris_of (sub_of a)) →
      (∀ i j : Fin L.length, i ≠ j →
        Disjoint (surf2Carrier N_D (tris_of (sub_of (L[i.val]'i.isLt))))
                 (surf2Carrier N_D (tris_of (sub_of (L[j.val]'j.isLt))))) →
      (∀ a ∈ L, hasDiskProp (sub_of a) ∧
        surf2Carrier N_D (tris_of (sub_of a)) ∩ surf2Carrier N_D (tris_of W_base) =
          surf2BdryCarrier N_D (tris_of (sub_of a))) →
      ContinuousOn f_base (surf2Carrier N_D (tris_of W_base)) →
      Set.MapsTo f_base (surf2Carrier N_D (tris_of W_base)) X →
      (∀ a ∈ L, IsNullhomotopicLoopIn X (f_base ∘ rimLoopOf (sub_of a))) →
      ∃ f_ext : (Fin N_D → ℝ) → R3,
        ContinuousOn f_ext C_tot ∧
        Set.MapsTo f_ext C_tot X ∧
        ∀ w ∈ surf2Carrier N_D (tris_of W_base), f_ext w = f_base w := by
    intro C_tot W_base L sub_of X f_base hTot hDisj hCut hContBase hMapsBase hLoops
    let C_base : Set (Fin N_D → ℝ) := surf2Carrier N_D (tris_of W_base)
    let C_sub : Fin L.length → Set (Fin N_D → ℝ) :=
      fun i => surf2Carrier N_D (tris_of (sub_of (L[i.val]'i.isLt)))
    let U_sub : Set (Fin N_D → ℝ) := ⋃ i : Fin L.length, C_sub i
    have hCap_i : ∀ i : Fin L.length,
        ∃ g_i : (Fin N_D → ℝ) → R3,
          ContinuousOn g_i (C_sub i) ∧
          Set.MapsTo g_i (C_sub i) X ∧
          ∀ w ∈ C_base ∩ C_sub i, g_i w = f_base w := by
      intro i
      have ha_mem : L[i.val]'i.isLt ∈ L := List.getElem_mem _
      obtain ⟨hDisk_i, hCut_i⟩ := hCut _ ha_mem
      obtain ⟨g_i, hCg, hMg, hBg⟩ := hDiskCap hDisk_i (hLoops _ ha_mem)
      refine ⟨g_i, hCg, hMg, fun w hw => ?_⟩
      have hw_bdry : w ∈ surf2BdryCarrier N_D (tris_of (sub_of (L[i.val]'i.isLt))) := by
        rw [← hCut_i]
        exact ⟨hw.2, hw.1⟩
      exact hBg w hw_bdry
    let g_sub : Fin L.length → (Fin N_D → ℝ) → R3 := fun i => Classical.choose (hCap_i i)
    have hg_spec : ∀ i : Fin L.length,
        ContinuousOn (g_sub i) (C_sub i) ∧
        Set.MapsTo (g_sub i) (C_sub i) X ∧
        ∀ w ∈ C_base ∩ C_sub i, g_sub i w = f_base w :=
      fun i => Classical.choose_spec (hCap_i i)
    have hClosedBase : IsClosed C_base := (hAllA W_base).1.isClosed
    have hClosedSub_i : ∀ i : Fin L.length, IsClosed (C_sub i) :=
      fun i => (hAllA _).1.isClosed
    have hClosedU : IsClosed U_sub := isClosed_iUnion_of_finite hClosedSub_i
    have hUnionEq : (⋃ a ∈ L, surf2Carrier N_D (tris_of (sub_of a))) = U_sub := by
      ext w
      simp only [Set.mem_iUnion, U_sub, C_sub]
      constructor
      · rintro ⟨a, ha, hw⟩
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ha
        exact ⟨⟨k, hk⟩, hw⟩
      · rintro ⟨i, hw⟩
        exact ⟨L[i.val]'i.isLt, List.getElem_mem _, hw⟩
    let f_ext : (Fin N_D → ℝ) → R3 := fun w =>
      @dite _ (∃ i : Fin L.length, w ∈ C_sub i) (Classical.propDecidable _)
        (fun hw => g_sub (Classical.choose hw) w) (fun _ => f_base w)
    have hf_on_sub : ∀ (i : Fin L.length), ∀ w ∈ C_sub i, f_ext w = g_sub i w := by
      intro i w hw
      have hex : ∃ j : Fin L.length, w ∈ C_sub j := ⟨i, hw⟩
      dsimp only [f_ext]
      rw [dif_pos hex]
      let j := Classical.choose hex
      have hw_j : w ∈ C_sub j := Classical.choose_spec hex
      have hij : j = i := by
        by_contra hne
        exact Set.disjoint_left.mp (hDisj j i hne) hw_j hw
      change g_sub j w = g_sub i w
      rw [hij]
    have hf_on_base : ∀ w ∈ C_base, f_ext w = f_base w := by
      intro w hw
      by_cases hex : ∃ i : Fin L.length, w ∈ C_sub i
      · rcases hex with ⟨i, hwi⟩
        rw [hf_on_sub i w hwi]
        exact (hg_spec i).2.2 w ⟨hw, hwi⟩
      · dsimp only [f_ext]
        rw [dif_neg hex]
    have hContU : ContinuousOn f_ext U_sub := by
      rw [continuousOn_iff_isClosed]
      intro F hF
      refine ⟨⋃ i : Fin L.length, C_sub i ∩ (g_sub i) ⁻¹' F,
        isClosed_iUnion_of_finite (fun i =>
          (hg_spec i).1.preimage_isClosed_of_isClosed (hClosedSub_i i) hF), ?_⟩
      ext w
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion, U_sub]
      constructor
      · rintro ⟨hwF, i, hwi⟩
        rw [hf_on_sub i w hwi] at hwF
        exact ⟨⟨i, hwi, hwF⟩, i, hwi⟩
      · rintro ⟨⟨i, hwi, hwF⟩, _⟩
        rw [hf_on_sub i w hwi]
        exact ⟨hwF, i, hwi⟩
    have hContBase' : ContinuousOn f_ext C_base :=
      hContBase.congr fun w hw => hf_on_base w hw
    have hTot' : C_tot = C_base ∪ U_sub := by
      rw [hTot, hUnionEq]
    refine ⟨f_ext, ?_, ?_, hf_on_base⟩
    · rw [hTot']
      exact hContBase'.union_of_isClosed hContU hClosedBase hClosedU
    · rw [hTot']
      rintro w (hw | hw)
      · rw [hf_on_base w hw]
        exact hMapsBase hw
      · obtain ⟨i, hwi⟩ := Set.mem_iUnion.mp hw
        rw [hf_on_sub i w hwi]
        exact (hg_spec i).2.1 hwi

  
  by_contra hNoStar

  have hCont_πG : ∀ A : Finset (GridVert m), Disjoint A Deep →
      ContinuousOn (π₀ ∘ G) (surf2Carrier N_D (tris_of A)) ∧
      Set.MapsTo (π₀ ∘ G) (surf2Carrier N_D (tris_of A)) F_core := by
    intro A hDisj
    have hSub : surf2Carrier N_D (tris_of A) ⊆ S_sq := (hAllA A).2.1
    have hMapsDom : Set.MapsTo G (surf2Carrier N_D (tris_of A))
        {y : R3 | y ∈ W_core ∧ Ψ_K y ≤ c_slit} :=
      fun w hw => ⟨hMaps_G_W (hSub hw), hLow A hDisj w hw⟩
    exact ⟨hCont_π.comp (hCont_G.mono hSub) hMapsDom, hMaps_π.comp hMapsDom⟩

  have hCont_ρG : ∀ A : Finset (GridVert m), A ⊆ Deep →
      ContinuousOn (ρ_out ∘ G) (surf2Carrier N_D (tris_of A)) ∧
      Set.MapsTo (ρ_out ∘ G) (surf2Carrier N_D (tris_of A)) M_K := by
    intro A hSubDeep
    have hSub : surf2Carrier N_D (tris_of A) ⊆ S_sq := (hAllA A).2.1
    have hMapsDom : Set.MapsTo G (surf2Carrier N_D (tris_of A)) (W_core \ F_core) := by
      intro w hw
      have hW : G w ∈ W_core := hMaps_G_W (hSub hw)
      have hPos : 0 < Ψ_K (G w) := hHigh A hSubDeep w hw
      exact ⟨hW, fun hF => ne_of_gt hPos ((hZero_Ψ (G w) hW).mpr hF)⟩
    exact ⟨hCont_ρ.comp (hCont_G.mono hSub) hMapsDom, hMaps_ρ.comp hMapsDom⟩

  have hInd : ∀ k : ℕ, ∀ U ∈ comps, (filled_of U).card = k →
      IsNullhomotopicLoopIn F_core ((π₀ ∘ G) ∘ rimLoopOf (filled_of U)) := by
    intro k
    refine Nat.strong_induction_on k ?_
    intro k ih U hU hk
    have hU_sub_Deep : U ⊆ Deep := (hCompsBasic U hU).2.1
    obtain ⟨hFillDisk, hFillCyc, hFillBdrySub, _hHsNodup, hHsDisj, hFillUnion, hPerH, _⟩ :=
      hPerU U hU
    have hFillProp : hasDiskProp (filled_of U) := ⟨hFillDisk, hFillCyc⟩
    
    have hHoleLoopsMK : ∀ H ∈ holes_of U,
        IsNullhomotopicLoopIn M_K ((ρ_out ∘ G) ∘ rimLoopOf H) := by
      intro H hH
      obtain ⟨hHDisk, hHCyc, hHInter, _hHDisjFill, hMHCardLt, hWHDisjDeep,
        hMHDisj, hMHCut, hHBdrySub, hHUnion⟩ := hPerH H hH
      have hHProp : hasDiskProp H := ⟨hHDisk, hHCyc⟩
      let M_H := comps.filter (fun U' =>
        decide (U' ⊆ H ∧ ∀ U'' ∈ comps, U'' ⊆ H → U'' ≠ U' → ¬ (U' ⊆ filled_of U'')))
      let W_H := H \ (M_H.foldr (fun U' acc => filled_of U' ∪ acc) ∅)
      obtain ⟨hContWH, hMapsWH⟩ := hCont_πG W_H hWHDisjDeep
      have hMH_cut : ∀ U' ∈ M_H, hasDiskProp (filled_of U') ∧
          surf2Carrier N_D (tris_of (filled_of U')) ∩ surf2Carrier N_D (tris_of W_H) =
            surf2BdryCarrier N_D (tris_of (filled_of U')) := by
        intro U' hU'
        have hU'_comp : U' ∈ comps := List.mem_of_mem_filter hU'
        obtain ⟨hD', hW', _⟩ := hPerU U' hU'_comp
        exact ⟨⟨hD', hW'⟩, hMHCut U' hU'⟩
      have hMH_loops : ∀ U' ∈ M_H,
          IsNullhomotopicLoopIn F_core ((π₀ ∘ G) ∘ rimLoopOf (filled_of U')) := by
        intro U' hU'
        have hU'_comp : U' ∈ comps := List.mem_of_mem_filter hU'
        have hlt : (filled_of U').card < k := hk ▸ hMHCardLt U' hU'
        exact ih (filled_of U').card hlt U' hU'_comp rfl
      obtain ⟨f_H, hCont_fH, hMaps_fH, hfH_eq⟩ :=
        hPasteDisj (surf2Carrier N_D (tris_of H)) W_H M_H filled_of F_core (π₀ ∘ G)
          hHUnion hMHDisj hMH_cut hContWH hMapsWH hMH_loops
      have hNull_fH := hDiskNull f_H hHProp hCont_fH hMaps_fH
      obtain ⟨hCont_ωH, hLoop_ωH, _, hMaps_ωH⟩ := hRimProps H hHProp
      have hNull_πH : IsNullhomotopicLoopIn F_core ((π₀ ∘ G) ∘ rimLoopOf H) :=
        hNullCongr hNull_fH (fun t ht => hfH_eq (rimLoopOf H t) (hHBdrySub (hMaps_ωH ht)))
      let α_H : ℝ → R3 := G ∘ rimLoopOf H
      have hMaps_ωH_sq : Set.MapsTo (rimLoopOf H) (Set.Icc (0 : ℝ) 1) S_sq :=
        fun t ht => (hAllA H).2.1 (hBdrySubCar H (hMaps_ωH ht))
      have hCont_αH : ContinuousOn α_H (Set.Icc (0 : ℝ) 1) :=
        hCont_G.comp hCont_ωH hMaps_ωH_sq
      have hLoop_αH : α_H 0 = α_H 1 := congrArg G hLoop_ωH
      have hBand_αH : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          α_H t ∈ U_win ∧ 0 < Ψ_K (α_H t) ∧ Ψ_K (α_H t) ≤ c_slit := by
        intro t ht
        have hw_bdry : rimLoopOf H t ∈ surf2BdryCarrier N_D (tris_of H) := hMaps_ωH ht
        have hw_U : rimLoopOf H t ∈ surf2Carrier N_D (tris_of U) := by
          rw [← hHInter] at hw_bdry; exact hw_bdry.1
        have hw_WH : rimLoopOf H t ∈ surf2Carrier N_D (tris_of W_H) := hHBdrySub hw_bdry
        exact ⟨hMaps_G_U (hMaps_ωH_sq ht),
          hHigh U hU_sub_Deep (rimLoopOf H t) hw_U,
          hLow W_H hWHDisjDeep (rimLoopOf H t) hw_WH⟩
      exact (hSeamTransfer α_H hCont_αH hLoop_αH hBand_αH).1 hNull_πH
    
    obtain ⟨hContU, hMapsU⟩ := hCont_ρG U hU_sub_Deep
    have hHs_cut : ∀ H ∈ holes_of U, hasDiskProp H ∧
        surf2Carrier N_D (tris_of H) ∩ surf2Carrier N_D (tris_of U) =
          surf2BdryCarrier N_D (tris_of H) := by
      intro H hH
      obtain ⟨hHDisk, hHCyc, hHInter, _⟩ := hPerH H hH
      exact ⟨⟨hHDisk, hHCyc⟩, Set.inter_comm _ _ |>.trans hHInter⟩
    obtain ⟨f_U, hCont_fU, hMaps_fU, hfU_eq⟩ :=
      hPasteDisj (surf2Carrier N_D (tris_of (filled_of U))) U (holes_of U) id M_K (ρ_out ∘ G)
        hFillUnion hHsDisj hHs_cut hContU hMapsU hHoleLoopsMK
    have hNull_fU := hDiskNull f_U hFillProp hCont_fU hMaps_fU
    obtain ⟨hCont_ωU, hLoop_ωU, _, hMaps_ωU⟩ := hRimProps (filled_of U) hFillProp
    have hNull_ρU : IsNullhomotopicLoopIn M_K ((ρ_out ∘ G) ∘ rimLoopOf (filled_of U)) :=
      hNullCongr hNull_fU (fun t ht => hfU_eq _ (hFillBdrySub (hMaps_ωU ht)).1)
    
    let α_U : ℝ → R3 := G ∘ rimLoopOf (filled_of U)
    have hMaps_ωU_sq : Set.MapsTo (rimLoopOf (filled_of U)) (Set.Icc (0 : ℝ) 1) S_sq :=
      fun t ht => (hAllA (filled_of U)).2.1 (hBdrySubCar (filled_of U) (hMaps_ωU ht))
    have hCont_αU : ContinuousOn α_U (Set.Icc (0 : ℝ) 1) :=
      hCont_G.comp hCont_ωU hMaps_ωU_sq
    have hLoop_αU : α_U 0 = α_U 1 := congrArg G hLoop_ωU
    have hBand_αU : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        α_U t ∈ U_win ∧ 0 < Ψ_K (α_U t) ∧ Ψ_K (α_U t) ≤ c_slit := by
      intro t ht
      have hw_inter := hFillBdrySub (hMaps_ωU ht)
      exact ⟨hMaps_G_U (hMaps_ωU_sq ht),
        hHigh U hU_sub_Deep _ hw_inter.1,
        hLow (Finset.univ \ Deep) Finset.sdiff_disjoint _ hw_inter.2⟩
    rcases (hSeamTransfer α_U hCont_αU hLoop_αU hBand_αU).2 hNull_ρU with hNull_πU | hStar
    · exact hNull_πU
    · exact absurd hStar hNoStar

  
  obtain ⟨hWextDisjDeep, hMtopDisj, hMtopCut, hUnivBdrySub, hSsqUnion⟩ := hTopSpec
  let M_top := comps.filter
    (fun U => decide (∀ U' ∈ comps, U' ≠ U → ¬ (U ⊆ filled_of U')))
  let W_ext := Finset.univ \ (M_top.foldr (fun U acc => filled_of U ∪ acc) ∅)
  obtain ⟨hContWext, hMapsWext⟩ := hCont_πG W_ext hWextDisjDeep
  have hMtop_cut : ∀ U ∈ M_top, hasDiskProp (filled_of U) ∧
      surf2Carrier N_D (tris_of (filled_of U)) ∩ surf2Carrier N_D (tris_of W_ext) =
        surf2BdryCarrier N_D (tris_of (filled_of U)) := by
    intro U hU
    have hU_comp : U ∈ comps := List.mem_of_mem_filter hU
    obtain ⟨hD, hW, _⟩ := hPerU U hU_comp
    exact ⟨⟨hD, hW⟩, hMtopCut U hU⟩
  have hMtop_loops : ∀ U ∈ M_top,
      IsNullhomotopicLoopIn F_core ((π₀ ∘ G) ∘ rimLoopOf (filled_of U)) := by
    intro U hU
    have hU_comp : U ∈ comps := List.mem_of_mem_filter hU
    exact hInd (filled_of U).card U hU_comp rfl

  obtain ⟨f_top, hCont_ftop, hMaps_ftop, hftop_eq⟩ :=
    hPasteDisj S_sq W_ext M_top filled_of F_core (π₀ ∘ G)
      hSsqUnion hMtopDisj hMtop_cut hContWext hMapsWext hMtop_loops

  let geom_inv : ℝ × ℝ → (Fin N_D → ℝ) := fun p =>
    @dite _ (p ∈ geom_D '' S_sq) (Classical.propDecidable _)
      (fun hp => Classical.choose hp) (fun _ => 0)
  have hGeomInv_left : ∀ w ∈ S_sq, geom_inv (geom_D w) = w := by
    intro w hw
    have hp : geom_D w ∈ geom_D '' S_sq := ⟨w, hw, rfl⟩
    dsimp only [geom_inv]
    rw [dif_pos hp]
    obtain ⟨hw', hEq'⟩ := Classical.choose_spec hp
    exact hInjGeom hw' hw hEq'
  have hCont_ginv : ContinuousOn geom_inv (closedSquare2 1) := by
    rw [← hImgSq]
    exact hQuotCont geom_inv (hAllA Finset.univ).1 (hAllA Finset.univ).1.isClosed
      hContGeom.continuousOn continuousOn_id hGeomInv_left
  have hMaps_ginv : Set.MapsTo geom_inv (closedSquare2 1) S_sq := by
    rw [← hImgSq]
    rintro _ ⟨w, hw, rfl⟩
    rw [hGeomInv_left w hw]
    exact hw

  have hNull_fin := hSqNull (f_top ∘ geom_inv)
    (hCont_ftop.comp hCont_ginv hMaps_ginv) (hMaps_ftop.comp hMaps_ginv)
  have hNull_γ0 : IsNullhomotopicLoopIn F_core γ₀ := by
    refine hNullCongr hNull_fin (fun t ht => ?_)
    let p : ℝ × ℝ := sqPerimParam 1 (8 * t)
    have hp_mem : p ∈ {q : ℝ × ℝ | q ∈ closedSquare2 1 ∧ max (|q.1|) (|q.2|) = 1} := by
      dsimp only [p]
      rw [hPerimEq t ht]
      exact hPerimMem t ht
    rw [← hImgBdry] at hp_mem
    rcases hp_mem with ⟨w₀, hw₀_bdry, hw₀_eq⟩
    have hw₀_Wext : w₀ ∈ surf2Carrier N_D (tris_of W_ext) := hUnivBdrySub hw₀_bdry
    have hw₀_Ssq : w₀ ∈ S_sq := (hAllA W_ext).2.1 hw₀_Wext
    simp only [Function.comp_apply]
    change f_top (geom_inv p) = γ₀ t
    rw [← hw₀_eq, hGeomInv_left w₀ hw₀_Ssq, hftop_eq w₀ hw₀_Wext]
    simp only [Function.comp_apply, G]
    rw [hw₀_eq]
    dsimp only [p]
    rw [hD0_perim t ht, hId_π (γ₀ t) (hMaps_γ ht).2]
  exact hEss_γ hNull_γ0

