import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part07

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem zero_crossing_chain_and_rect_split : WindingEngineSpec →
    MeistersParabolaProp →
    ∀ (a_star : ℝ) (φ φ_inv : ℝ × ℝ → ℝ × ℝ) (ts : List ℝ),
      IsZEquivStripPL2D φ φ_inv →
      IsTransverseStripTrace a_star φ ts →
      traceGridCrossings a_star φ ts = 0 →
      ∃ x_L x_R : ℝ,
        a_star - 1 < x_L ∧ x_L < 0 ∧ 0 < x_R ∧ x_R < a_star ∧
        (let V_list : List (ℝ × ℝ) := ts.map (stripMeridianPt φ)
         let Z_list : List (ℝ × ℝ) := ts.map (fun t => (0, -(3 / 16) + (3 / 8) * t))
         ∀ C ∈ ([V_list, Z_list] : List (List (ℝ × ℝ))),
           ∃ tris_L tris_R : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
             let Q_L := zcsLeftPoly2D x_L C
             let Q_R := zcsRightPoly2D x_R C
             IsSimplePoly2D Q_L ∧
             IsSimplePoly2D Q_R ∧
             PolyTriangulationData Q_L 1 tris_L ∧
             PolyTriangulationData Q_R 1 tris_R ∧
             IsClosed (filledPoly2D Q_L) ∧
             IsClosed (filledPoly2D Q_R) ∧
             filledPoly2D Q_L ∪ filledPoly2D Q_R = zcsRect2D x_L x_R ∧
             filledPoly2D Q_L ∩ filledPoly2D Q_R = polyChainSet2D C) :=
by
  intro hWind hMeisters a_star φ φ_inv ts hPL hTrans hZero
  rcases hWind with ⟨hW_skew, _hW_subdiv, hW_const, hW_jump, _hW_tri, _hW_sq⟩
  rcases hTrans with ⟨⟨ha_lo, ha_hi⟩, hlen, h0_ts, hL_ts, hmono_ts, haff_ts, hgrid_ts⟩

  
  let SpanChain : ℝ → ℝ → List (ℝ × ℝ) → Prop := fun x_a x_b C =>
    x_a < 0 ∧
    0 < x_b ∧
    2 ≤ C.length ∧
    (∀ h0 : 0 < C.length, C[0]'h0 = (0, -(3 / 16))) ∧
    (∀ hL : C.length - 1 < C.length, C[C.length - 1]'hL = (0, 3 / 16)) ∧
    (∀ p ∈ C, x_a < p.1 ∧ p.1 < x_b ∧ |p.2| ≤ 3 / 16) ∧
    (∀ (k : ℕ) (hk : k < C.length), 0 < k → k < C.length - 1 → |(C[k]'hk).2| < 3 / 16) ∧
    (∀ (k : ℕ) (hk : k + 1 < C.length),
      C[k]'(Nat.lt_of_succ_lt hk) ≠ C[k + 1]'hk) ∧
    (∀ (k : ℕ) (hk : k + 2 < C.length),
      segment ℝ (C[k]'(Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hk)))
          (C[k + 1]'(Nat.lt_of_succ_lt hk)) ∩
        segment ℝ (C[k + 1]'(Nat.lt_of_succ_lt hk)) (C[k + 2]'hk) ⊆
        {C[k + 1]'(Nat.lt_of_succ_lt hk)}) ∧
    (∀ (j k : ℕ) (hj : j + 1 < C.length) (hk : k + 1 < C.length),
      j + 2 ≤ k →
      Disjoint
        (segment ℝ (C[j]'(Nat.lt_of_succ_lt hj)) (C[j + 1]'hj))
        (segment ℝ (C[k]'(Nat.lt_of_succ_lt hk)) (C[k + 1]'hk)))

  
  
  
  have hts_lt : ∀ (i j : ℕ) (hij : i < j) (hj : j < ts.length),
      ts[i]'(Nat.lt_trans hij hj) < ts[j]'hj := by
    intro i j
    induction j with
    | zero => intro hij _; omega
    | succ m ih =>
      intro hij hm1
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hij) with rfl | him
      · exact hmono_ts i hm1
      · exact lt_trans (ih him (Nat.lt_of_succ_lt hm1)) (hmono_ts m hm1)

  have hts0 : 0 < ts.length := by omega
  have htsL : ts.length - 1 < ts.length := by omega

  have hts_Icc : ∀ (k : ℕ) (hk : k < ts.length), ts[k]'hk ∈ Set.Icc (0 : ℝ) 1 := by
    intro k hk
    refine ⟨?_, ?_⟩
    · rcases Nat.eq_zero_or_pos k with rfl | hk0
      · linarith [h0_ts hts0]
      · linarith [h0_ts hts0, hts_lt 0 k hk0 hk]
    · rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hk) with hk_eq | hk_lt
      · have hEq : ts[k]'hk = ts[ts.length - 1]'htsL := by congr 1
        linarith [hEq, hL_ts htsL]
      · linarith [hL_ts htsL, hts_lt k (ts.length - 1) hk_lt htsL]

  have hts_Ioo : ∀ (k : ℕ) (hk : k < ts.length), 0 < k → k < ts.length - 1 →
      ts[k]'hk ∈ Set.Ioo (0 : ℝ) 1 := by
    intro k hk hk0 hkL
    exact ⟨by linarith [h0_ts hts0, hts_lt 0 k hk0 hk],
           by linarith [hL_ts htsL, hts_lt k (ts.length - 1) hkL htsL]⟩

  have hMer0 : stripMeridianPt φ 0 = (0, -(3 / 16)) := by
    unfold stripMeridianPt
    rw [show (-(3 / 16 : ℝ) + (3 / 8) * 0) = -(3 / 16) by ring]
    exact (hPL.2.2.2.2.2.2.1 0).1

  have hMer1 : stripMeridianPt φ 1 = (0, 3 / 16) := by
    unfold stripMeridianPt
    rw [show (-(3 / 16 : ℝ) + (3 / 8) * 1) = 3 / 16 by ring]
    exact (hPL.2.2.2.2.2.2.1 0).2

  have hStepFloor : ∀ (i : ℕ) (hi : i + 1 < ts.length),
      Int.floor ((stripMeridianPt φ (ts[i + 1]'hi)).1 - a_star) =
        Int.floor ((stripMeridianPt φ (ts[i]'(Nat.lt_of_succ_lt hi))).1 - a_star) := by
    intro i hi
    have hZeroAll := List.sum_eq_zero_iff.mp hZero
    let idx : Fin (ts.length - 1) := ⟨i, Nat.lt_sub_of_add_lt hi⟩
    have hMem : segGridCrossings a_star
        (stripMeridianPt φ (ts[i]'(Nat.lt_of_succ_lt hi))).1
        (stripMeridianPt φ (ts[i + 1]'hi)).1 ∈
        (List.finRange (ts.length - 1)).map (fun j =>
          let t₀ := ts[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _))
          let t₁ := ts[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt)
          segGridCrossings a_star (stripMeridianPt φ t₀).1 (stripMeridianPt φ t₁).1) :=
      List.mem_map.mpr ⟨idx, List.mem_finRange idx, rfl⟩
    have hSeg0 := hZeroAll _ hMem
    unfold segGridCrossings at hSeg0
    have hSub0 := Int.natAbs_eq_zero.mp hSeg0
    omega

  have hFloorAll : ∀ (k : ℕ) (hk : k < ts.length),
      Int.floor ((stripMeridianPt φ (ts[k]'hk)).1 - a_star) = -1 := by
    intro k
    induction k with
    | zero =>
      intro hk
      rw [h0_ts hk, hMer0, Int.floor_eq_iff]
      constructor <;> push_cast <;> linarith
    | succ m ih =>
      intro hm1
      rw [hStepFloor m hm1, ih (Nat.lt_of_succ_lt hm1)]

  have hVertBox : ∀ t ∈ ts,
      a_star - 1 < (stripMeridianPt φ t).1 ∧ (stripMeridianPt φ t).1 < a_star := by
    intro t ht
    rcases List.mem_iff_getElem.mp ht with ⟨k, hk, rfl⟩
    obtain ⟨hge, hlt⟩ := Int.floor_eq_iff.mp (hFloorAll k hk)
    have hge' : a_star - 1 ≤ (stripMeridianPt φ (ts[k]'hk)).1 := by push_cast at hge; linarith
    have hlt' : (stripMeridianPt φ (ts[k]'hk)).1 < a_star := by push_cast at hlt; linarith
    have hne : (stripMeridianPt φ (ts[k]'hk)).1 ≠ a_star - 1 := by
      intro hEq
      apply hgrid_ts (ts[k]'hk) (List.getElem_mem hk) (-1)
      push_cast
      linarith
    exact ⟨lt_of_le_of_ne hge' hne.symm, hlt'⟩

  have hFoldMin : ∀ (l : List ℝ), (∀ x ∈ l, a_star - 1 < x) →
      a_star - 1 < l.foldr min 0 ∧ l.foldr min 0 ≤ 0 ∧ ∀ x ∈ l, l.foldr min 0 ≤ x := by
    intro l
    induction l with
    | nil =>
      intro _
      simp only [List.foldr_nil]
      exact ⟨by linarith, le_rfl, fun _ h => by simp at h⟩
    | cons hd tl ih =>
      intro hall
      obtain ⟨h1, h2, h3⟩ := ih (fun x hx => hall x (by simp [hx]))
      have hhd : a_star - 1 < hd := hall hd (by simp)
      simp only [List.foldr_cons]
      refine ⟨lt_min hhd h1, le_trans (min_le_right _ _) h2, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxtl
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (h3 x hxtl)

  have hFoldMax : ∀ (l : List ℝ), (∀ x ∈ l, x < a_star) →
      0 ≤ l.foldr max 0 ∧ l.foldr max 0 < a_star ∧ ∀ x ∈ l, x ≤ l.foldr max 0 := by
    intro l
    induction l with
    | nil =>
      intro _
      simp only [List.foldr_nil]
      exact ⟨le_rfl, by linarith, fun _ h => by simp at h⟩
    | cons hd tl ih =>
      intro hall
      obtain ⟨h1, h2, h3⟩ := ih (fun x hx => hall x (by simp [hx]))
      have hhd : hd < a_star := hall hd (by simp)
      simp only [List.foldr_cons]
      refine ⟨le_trans h1 (le_max_right _ _), max_lt hhd h2, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxtl
      · exact le_max_left _ _
      · exact le_trans (h3 x hxtl) (le_max_right _ _)

  let xs : List ℝ := ts.map (fun t => (stripMeridianPt φ t).1)
  obtain ⟨hxmin_gt, hxmin_le0, hxmin_le⟩ := hFoldMin xs (by
    intro x hx; rcases List.mem_map.mp hx with ⟨t, ht, rfl⟩; exact (hVertBox t ht).1)
  obtain ⟨hxmax_ge0, hxmax_lt, hxmax_ge⟩ := hFoldMax xs (by
    intro x hx; rcases List.mem_map.mp hx with ⟨t, ht, rfl⟩; exact (hVertBox t ht).2)

  let x_L : ℝ := ((a_star - 1) + xs.foldr min 0) / 2
  let x_R : ℝ := (xs.foldr max 0 + a_star) / 2
  have hxL_lo : a_star - 1 < x_L := by dsimp only [x_L]; linarith
  have hxL_neg : x_L < 0 := by dsimp only [x_L]; linarith
  have hxR_pos : 0 < x_R := by dsimp only [x_R]; linarith
  have hxR_hi : x_R < a_star := by dsimp only [x_R]; linarith

  have hCurveSpan : ∀ (γ : ℝ → ℝ × ℝ),
      Set.InjOn γ (Set.Icc (0 : ℝ) 1) →
      γ 0 = (0, -(3 / 16)) →
      γ 1 = (0, 3 / 16) →
      (∀ t ∈ ts, x_L < (γ t).1 ∧ (γ t).1 < x_R) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, |(γ t).2| ≤ 3 / 16) →
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, |(γ t).2| < 3 / 16) →
      (∀ (i : ℕ) (hi : i + 1 < ts.length) (α : ℝ), α ∈ Set.Icc (0 : ℝ) 1 →
        γ ((1 - α) * (ts[i]'(Nat.lt_of_succ_lt hi)) + α * (ts[i + 1]'hi)) =
          (1 - α) • γ (ts[i]'(Nat.lt_of_succ_lt hi)) + α • γ (ts[i + 1]'hi)) →
      SpanChain x_L x_R (ts.map γ) := by
    intro γ hInj hγ0 hγ1 hγx hγy_le hγy_lt hγ_aff
    have hSegParam : ∀ (k : ℕ) (hk : k + 1 < ts.length) (p : ℝ × ℝ),
        p ∈ segment ℝ (γ (ts[k]'(Nat.lt_of_succ_lt hk))) (γ (ts[k + 1]'hk)) →
        ∃ s ∈ Set.Icc (ts[k]'(Nat.lt_of_succ_lt hk)) (ts[k + 1]'hk),
          s ∈ Set.Icc (0 : ℝ) 1 ∧ p = γ s := by
      rintro k hk p ⟨u, v, hu, hv, huv, rfl⟩
      have hu_eq : u = 1 - v := by linarith
      have hv_Icc : v ∈ Set.Icc (0 : ℝ) 1 := ⟨hv, by linarith⟩
      have ht₀_Icc := hts_Icc k (Nat.lt_of_succ_lt hk)
      have ht₁_Icc := hts_Icc (k + 1) hk
      have ht₀_lt_t₁ := hmono_ts k hk
      let s : ℝ := (1 - v) * (ts[k]'(Nat.lt_of_succ_lt hk)) + v * (ts[k + 1]'hk)
      have hs_seg : s ∈ Set.Icc (ts[k]'(Nat.lt_of_succ_lt hk)) (ts[k + 1]'hk) := by
        refine ⟨?_, ?_⟩ <;> dsimp only [s] <;> nlinarith
      have hs_01 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans ht₀_Icc.1 hs_seg.1, le_trans hs_seg.2 ht₁_Icc.2⟩
      refine ⟨s, hs_seg, hs_01, ?_⟩
      rw [hu_eq, ← hγ_aff k hk v hv_Icc]
    refine ⟨hxL_neg, hxR_pos, by simp [hlen], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h0
      simp only [List.getElem_map]
      rw [h0_ts hts0, hγ0]
    · intro hL
      simp only [List.getElem_map, List.length_map]
      rw [hL_ts htsL, hγ1]
    · intro p hp
      rcases List.mem_map.mp hp with ⟨t, ht, rfl⟩
      rcases List.mem_iff_getElem.mp ht with ⟨k, hk, rfl⟩
      exact ⟨(hγx _ ht).1, (hγx _ ht).2, hγy_le _ (hts_Icc k hk)⟩
    · intro k hk hk0 hkL
      simp only [List.length_map] at hk hkL
      simp only [List.getElem_map]
      exact hγy_lt _ (hts_Ioo k hk hk0 hkL)
    · intro k hk hEq
      simp only [List.length_map] at hk
      simp only [List.getElem_map] at hEq
      have ht_eq := hInj (hts_Icc k (Nat.lt_of_succ_lt hk)) (hts_Icc (k + 1) hk) hEq
      linarith [hmono_ts k hk]
    · intro k hk p hp
      simp only [List.length_map] at hk
      simp only [List.getElem_map] at hp ⊢
      obtain ⟨s₁, hs₁, hs₁_01, hp₁⟩ := hSegParam k (Nat.lt_of_succ_lt hk) p hp.1
      obtain ⟨s₂, hs₂, hs₂_01, hp₂⟩ := hSegParam (k + 1) hk p hp.2
      have hs_eq : s₁ = s₂ := hInj hs₁_01 hs₂_01 (hp₁.symm.trans hp₂)
      have hs₁_val : s₁ = ts[k + 1]'(Nat.lt_of_succ_lt hk) := by linarith [hs₁.2, hs₂.1, hs_eq]
      rw [Set.mem_singleton_iff, hp₁, hs₁_val]
    · intro j k hj hk hjk
      simp only [List.length_map] at hj hk
      simp only [List.getElem_map]
      rw [Set.disjoint_left]
      intro p hpj hpk
      obtain ⟨s₁, hs₁, hs₁_01, hp₁⟩ := hSegParam j hj p hpj
      obtain ⟨s₂, hs₂, hs₂_01, hp₂⟩ := hSegParam k hk p hpk
      have hs_eq : s₁ = s₂ := hInj hs₁_01 hs₂_01 (hp₁.symm.trans hp₂)
      have hlt_jk : ts[j + 1]'hj < ts[k]'(Nat.lt_of_succ_lt hk) := by
        rcases eq_or_lt_of_le hjk with hEq_jk | hLt_jk
        · have : j + 1 < k := by omega
          exact hts_lt (j + 1) k this (Nat.lt_of_succ_lt hk)
        · have : j + 1 < k := by omega
          exact hts_lt (j + 1) k this (Nat.lt_of_succ_lt hk)
      linarith [hs₁.2, hs₂.1, hs_eq, hlt_jk]

  have hSpan_Z : SpanChain x_L x_R (ts.map (fun t => (0, -(3 / 16) + (3 / 8) * t))) := by
    refine hCurveSpan (fun t => (0, -(3 / 16) + (3 / 8) * t)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro t₁ _ t₂ _ hEq
      have h2 := congrArg Prod.snd hEq
      dsimp only at h2
      linarith
    · ext <;> norm_num
    · ext <;> norm_num
    · intro t _; exact ⟨hxL_neg, hxR_pos⟩
    · intro t ht; dsimp only; rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    · intro t ht; dsimp only; rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]
    · intro i hi α _
      ext <;> dsimp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;> ring

  have hSpan_V : SpanChain x_L x_R (ts.map (stripMeridianPt φ)) := by
    refine hCurveSpan (stripMeridianPt φ) ?_ hMer0 hMer1 ?_ ?_ ?_ ?_
    · intro t₁ ht₁ t₂ ht₂ hEq
      unfold stripMeridianPt at hEq
      have hz₁ : |-(3 / 16 : ℝ) + (3 / 8) * t₁| ≤ 3 / 16 := by
        rw [abs_le]; constructor <;> linarith [ht₁.1, ht₁.2]
      have hz₂ : |-(3 / 16 : ℝ) + (3 / 8) * t₂| ≤ 3 / 16 := by
        rw [abs_le]; constructor <;> linarith [ht₂.1, ht₂.2]
      have hInv := congrArg φ_inv hEq
      rw [hPL.2.2.1 0 _ hz₁, hPL.2.2.1 0 _ hz₂] at hInv
      have h2 := congrArg Prod.snd hInv
      dsimp only at h2
      linarith
    · intro t ht
      have hMem_xs : (stripMeridianPt φ t).1 ∈ xs := List.mem_map.mpr ⟨t, ht, rfl⟩
      have hlo := hxmin_le _ hMem_xs
      have hhi := hxmax_ge _ hMem_xs
      exact ⟨by dsimp only [x_L]; linarith, by dsimp only [x_R]; linarith⟩
    · intro t ht
      unfold stripMeridianPt
      apply hPL.1 0
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    · intro t ht
      unfold stripMeridianPt
      set z : ℝ := -(3 / 16 : ℝ) + (3 / 8) * t
      have hz_lt : |z| < 3 / 16 := by
        dsimp only [z]; rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]
      have hz_le : |z| ≤ 3 / 16 := le_of_lt hz_lt
      have hφ_le : |(φ (0, z)).2| ≤ 3 / 16 := hPL.1 0 z hz_le
      rcases lt_or_eq_of_le hφ_le with hlt | hEq_abs
      · exact hlt
      · exfalso
        let θ' : ℝ := (φ (0, z)).1
        have hCases : (φ (0, z)).2 = 3 / 16 ∨ (φ (0, z)).2 = -(3 / 16) := by
          rcases le_or_gt 0 (φ (0, z)).2 with h0 | h0
          · left; linarith [abs_of_nonneg h0]
          · right; linarith [abs_of_neg h0]
        rcases hCases with hy_pos | hy_neg
        · have hFix : φ (0, z) = φ (θ', 3 / 16) := by
            rw [(hPL.2.2.2.2.2.2.1 θ').2]
            exact Prod.ext rfl hy_pos
          have hInv := congrArg φ_inv hFix
          rw [hPL.2.2.1 0 z hz_le, hPL.2.2.1 θ' (3 / 16) (by norm_num)] at hInv
          have hz_eq : z = 3 / 16 := congrArg Prod.snd hInv
          linarith [abs_lt.mp hz_lt]
        · have hFix : φ (0, z) = φ (θ', -(3 / 16)) := by
            rw [(hPL.2.2.2.2.2.2.1 θ').1]
            exact Prod.ext rfl hy_neg
          have hInv := congrArg φ_inv hFix
          rw [hPL.2.2.1 0 z hz_le, hPL.2.2.1 θ' (-(3 / 16)) (by norm_num)] at hInv
          have hz_eq : z = -(3 / 16) := congrArg Prod.snd hInv
          linarith [abs_lt.mp hz_lt]
    · intro i hi α hα
      exact haff_ts i hi α hα

  
  
  
  have hChainSegProps : ∀ {x_a x_b : ℝ} {C : List (ℝ × ℝ)},
      SpanChain x_a x_b C →
      ∀ (k : ℕ) (hk : k + 1 < C.length) (p : ℝ × ℝ),
        p ∈ segment ℝ (C[k]'(Nat.lt_of_succ_lt hk)) (C[k + 1]'hk) →
        x_a < p.1 ∧ p.1 < x_b ∧ |p.2| ≤ 3 / 16 ∧
        (p.2 = -(3 / 16) → k = 0 ∧ p = (0, -(3 / 16))) ∧
        (p.2 = 3 / 16 → k + 1 = C.length - 1 ∧ p = (0, 3 / 16)) := by
    rintro x_a x_b C ⟨_, _, hC_len, hC0, hCL, hC_box, hC_int, _, _, _⟩ k hk p ⟨u, v, hu, hv, huv, rfl⟩
    let p₀ := C[k]'(Nat.lt_of_succ_lt hk)
    let p₁ := C[k + 1]'hk
    obtain ⟨hx₀_lo, hx₀_hi, hy₀_abs⟩ := hC_box p₀ (List.getElem_mem (Nat.lt_of_succ_lt hk))
    obtain ⟨hx₁_lo, hx₁_hi, hy₁_abs⟩ := hC_box p₁ (List.getElem_mem hk)
    rcases abs_le.mp hy₀_abs with ⟨hy₀_lo, hy₀_hi⟩
    rcases abs_le.mp hy₁_abs with ⟨hy₁_lo, hy₁_hi⟩
    have hy₀_lt_top : p₀.2 < 3 / 16 := by
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · have h0_eq : p₀ = (0, -(3 / 16)) := hC0 (by omega)
        rw [h0_eq]; norm_num
      · exact (abs_lt.mp (hC_int k (Nat.lt_of_succ_lt hk) hk_pos (by omega))).2
    have hy₁_gt_bot : -(3 / 16 : ℝ) < p₁.2 := by
      rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hk) with hk_eq | hk_lt
      · have hL_eq : p₁ = (0, 3 / 16) := by
          dsimp only [p₁]
          have hIdx : C[k + 1]'hk = C[C.length - 1]'(by omega) := by congr 1
          rw [hIdx, hCL (by omega)]
        rw [hL_eq]; norm_num
      · exact (abs_lt.mp (hC_int (k + 1) hk (by omega) hk_lt)).1
    have hp_x_lo : x_a < (u • p₀ + v • p₁).1 := by
      dsimp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      rcases eq_or_lt_of_le hu with rfl | hu_pos
      · have hv1 : v = 1 := by linarith
        rw [zero_mul, zero_add, hv1, one_mul]; exact hx₁_lo
      · have h1 : u * x_a < u * p₀.1 := mul_lt_mul_of_pos_left hx₀_lo hu_pos
        have h2 : v * x_a ≤ v * p₁.1 := mul_le_mul_of_nonneg_left (le_of_lt hx₁_lo) hv
        have h3 : u * x_a + v * x_a = x_a := by
          calc
            u * x_a + v * x_a = (u + v) * x_a := by ring
            _ = x_a := by rw [huv, one_mul]
        linarith
    have hp_x_hi : (u • p₀ + v • p₁).1 < x_b := by
      dsimp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      rcases eq_or_lt_of_le hu with rfl | hu_pos
      · have hv1 : v = 1 := by linarith
        rw [zero_mul, zero_add, hv1, one_mul]; exact hx₁_hi
      · have h1 : u * p₀.1 < u * x_b := mul_lt_mul_of_pos_left hx₀_hi hu_pos
        have h2 : v * p₁.1 ≤ v * x_b := mul_le_mul_of_nonneg_left (le_of_lt hx₁_hi) hv
        have h3 : u * x_b + v * x_b = x_b := by
          calc
            u * x_b + v * x_b = (u + v) * x_b := by ring
            _ = x_b := by rw [huv, one_mul]
        linarith
    have hp_y_abs : |(u • p₀ + v • p₁).2| ≤ 3 / 16 := by
      rw [abs_le]
      dsimp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      constructor <;> nlinarith
    refine ⟨hp_x_lo, hp_x_hi, hp_y_abs, ?_, ?_⟩
    · intro hy_bot
      dsimp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hy_bot
      have hv0 : v = 0 := by nlinarith
      have hu1 : u = 1 := by linarith
      have hp₀_y : p₀.2 = -(3 / 16) := by nlinarith
      have hk0 : k = 0 := by
        by_contra hk_ne0
        have hk_pos : 0 < k := Nat.pos_of_ne_zero hk_ne0
        have hlt := (abs_lt.mp (hC_int k (Nat.lt_of_succ_lt hk) hk_pos (by omega))).1
        dsimp only [p₀] at hp₀_y
        linarith
      refine ⟨hk0, ?_⟩
      subst hk0
      rw [hu1, hv0, one_smul, zero_smul, add_zero]
      exact hC0 (by omega)
    · intro hy_top
      dsimp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hy_top
      have hu0 : u = 0 := by nlinarith
      have hv1 : v = 1 := by linarith
      have hp₁_y : p₁.2 = 3 / 16 := by nlinarith
      have hkL : k + 1 = C.length - 1 := by
        by_contra hk_neL
        have hk_lt : k + 1 < C.length - 1 := lt_of_le_of_ne (Nat.le_sub_one_of_lt hk) hk_neL
        have hlt := (abs_lt.mp (hC_int (k + 1) hk (by omega) hk_lt)).2
        dsimp only [p₁] at hp₁_y
        linarith
      refine ⟨hkL, ?_⟩
      rw [hu0, hv1, zero_smul, one_smul, zero_add]
      change C[k + 1]'hk = (0, 3 / 16)
      have hIdx : C[k + 1]'hk = C[C.length - 1]'(by omega) := by congr 1
      rw [hIdx, hCL (by omega)]

  have hLeftSimple : ∀ {x_a x_b : ℝ} {C : List (ℝ × ℝ)},
      SpanChain x_a x_b C → IsSimplePoly2D (zcsLeftPoly2D x_a C) := by
    intro x_a x_b C hC
    have ⟨hxa_neg, hxb_pos, hC_len, hC0, hCL, _, _, hC_neq, hC_adj, hC_disj⟩ := hC
    set Q := zcsLeftPoly2D x_a C
    have hQ_len : Q.length = C.length + 2 := by
      simp only [Q, zcsLeftPoly2D, List.length_append, List.length_cons, List.length_nil]
      omega
    have hQ_ge3 : 3 ≤ Q.length := by omega
    have hQ_get0 : ∀ h : 0 < Q.length, Q[0]'h = (x_a, 3 / 16) := fun _ => rfl
    have hQ_get1 : ∀ h : 1 < Q.length, Q[1]'h = (x_a, -(3 / 16)) := fun _ => rfl
    have hQ_getC : ∀ (r : ℕ) (hr : r < Q.length), 2 ≤ r →
        Q[r]'hr = C[r - 2]'(by omega) := by
      intro r hr hr2
      simp only [Q, zcsLeftPoly2D]
      rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_cons, List.length_nil]
    let edgeOf : ∀ (r : ℕ), r < Q.length → Set (ℝ × ℝ) := fun r hr =>
      segment ℝ (Q[r]'hr) (Q[(r + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hr)))
    have hEdge0 : ∀ h : 0 < Q.length,
        edgeOf 0 h = segment ℝ (x_a, 3 / 16) (x_a, -(3 / 16)) := by
      intro h
      dsimp only [edgeOf]
      have hm : (0 + 1) % Q.length = 1 := Nat.mod_eq_of_lt (by omega)
      have h1 : Q[(0 + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt h)) = Q[1]'(by omega) := by
        congr 1
      rw [hQ_get0, h1, hQ_get1]
    have hEdge1 : ∀ h : 1 < Q.length,
        edgeOf 1 h = segment ℝ (x_a, -(3 / 16)) (0, -(3 / 16)) := by
      intro h
      dsimp only [edgeOf]
      have hm : (1 + 1) % Q.length = 2 := Nat.mod_eq_of_lt (by omega)
      have h2 : Q[(1 + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt h)) = Q[2]'(by omega) := by
        congr 1
      rw [hQ_get1, h2, hQ_getC 2 (by omega) (by omega)]
      simp only [Nat.sub_self, hC0 (by omega)]
    have hEdgeC : ∀ (k : ℕ) (hk : k + 1 < C.length) (hr : k + 2 < Q.length),
        edgeOf (k + 2) hr = segment ℝ (C[k]'(Nat.lt_of_succ_lt hk)) (C[k + 1]'hk) := by
      intro k hk hr
      dsimp only [edgeOf]
      have hm : (k + 2 + 1) % Q.length = k + 3 := Nat.mod_eq_of_lt (by omega)
      have hp1 : Q[k + 2]'hr = C[k]'(Nat.lt_of_succ_lt hk) := by
        rw [hQ_getC (k + 2) hr (by omega)]; congr 1
      have hp2 : Q[(k + 2 + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hr)) = C[k + 1]'hk := by
        have hN : Q[(k + 2 + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hr)) =
            Q[k + 3]'(by omega) := by congr 1
        rw [hN, hQ_getC (k + 3) (by omega) (by omega)]; congr 1
      rw [hp1, hp2]
    have hEdgeLast : ∀ hr : C.length + 1 < Q.length,
        edgeOf (C.length + 1) hr = segment ℝ (0, 3 / 16) (x_a, 3 / 16) := by
      intro hr
      dsimp only [edgeOf]
      have hm : (C.length + 1 + 1) % Q.length = 0 := by
        rw [show C.length + 1 + 1 = Q.length by omega, Nat.mod_self]
      have hp1 : Q[C.length + 1]'hr = (0, 3 / 16) := by
        rw [hQ_getC (C.length + 1) hr (by omega)]
        exact hCL (by omega)
      have hp2 : Q[(C.length + 1 + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hr)) =
          (x_a, 3 / 16) := by
        have hN : Q[(C.length + 1 + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hr)) =
            Q[0]'(by omega) := by congr 1
        rw [hN, hQ_get0]
      rw [hp1, hp2]

    refine ⟨hQ_ge3, ?_, ?_, ?_⟩
    · 
      intro i
      rcases eq_or_ne i.val 0 with hi0 | hi0
      · have hp1 : Q[i.val]'i.isLt = (x_a, 3 / 16) := by
          have : Q[i.val]'i.isLt = Q[0]'(by omega) := by congr 1
          rw [this, hQ_get0]
        have hm : (i.val + 1) % Q.length = 1 := by rw [hi0]; exact Nat.mod_eq_of_lt (by omega)
        have hp2 : Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
            (x_a, -(3 / 16)) := by
          have : Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
              Q[1]'(by omega) := by congr 1
          rw [this, hQ_get1]
        rw [hp1, hp2]
        intro hEq; have := congrArg Prod.snd hEq; norm_num at this
      · rcases eq_or_ne i.val 1 with hi1 | hi1
        · have hp1 : Q[i.val]'i.isLt = (x_a, -(3 / 16)) := by
            have : Q[i.val]'i.isLt = Q[1]'(by omega) := by congr 1
            rw [this, hQ_get1]
          have hm : (i.val + 1) % Q.length = 2 := by rw [hi1]; exact Nat.mod_eq_of_lt (by omega)
          have hp2 : Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
              (0, -(3 / 16)) := by
            have : Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
                Q[2]'(by omega) := by congr 1
            rw [this, hQ_getC 2 (by omega) (by omega)]
            exact hC0 (by omega)
          rw [hp1, hp2]
          intro hEq; have := congrArg Prod.fst hEq; dsimp only at this; linarith
        · rcases eq_or_ne i.val (C.length + 1) with hiL | hiL
          · have hp1 : Q[i.val]'i.isLt = (0, 3 / 16) := by
              rw [hQ_getC i.val i.isLt (by omega)]
              have : C[i.val - 2]'(by omega) = C[C.length - 1]'(by omega) := by congr 1 <;> omega
              rw [this, hCL (by omega)]
            have hm : (i.val + 1) % Q.length = 0 := by
              rw [hiL, show C.length + 1 + 1 = Q.length by omega, Nat.mod_self]
            have hp2 : Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
                (x_a, 3 / 16) := by
              have : Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
                  Q[0]'(by omega) := by congr 1
              rw [this, hQ_get0]
            rw [hp1, hp2]
            intro hEq; have := congrArg Prod.fst hEq; dsimp only at this; linarith
          · have hk : (i.val - 2) + 1 < C.length := by omega
            have hp1 : Q[i.val]'i.isLt = C[i.val - 2]'(Nat.lt_of_succ_lt hk) :=
              hQ_getC i.val i.isLt (by omega)
            have hm : (i.val + 1) % Q.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
            have hp2 : Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
                C[(i.val - 2) + 1]'hk := by
              have : Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
                  Q[i.val + 1]'(by omega) := by congr 1
              rw [this, hQ_getC (i.val + 1) (by omega) (by omega)]; congr 1 <;> omega
            rw [hp1, hp2]
            exact hC_neq (i.val - 2) hk
    · 
      intro i q hq
      have hSecondEdge :
          segment ℝ (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
            (Q[(i.val + 2) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
          edgeOf ((i.val + 1) % Q.length) (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) := by
        dsimp only [edgeOf]
        have hIdx2 : Q[(i.val + 2) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
            Q[((i.val + 1) % Q.length + 1) % Q.length]'(Nat.mod_lt _
              (Nat.zero_lt_of_lt (Nat.mod_lt (i.val + 1) (Nat.zero_lt_of_lt i.isLt)))) := by
          congr 1
          rw [Nat.mod_add_mod]
        rw [hIdx2]
      change q ∈ edgeOf i.val i.isLt ∧ _ at hq
      rw [hSecondEdge] at hq
      rw [Set.mem_singleton_iff]
      rcases eq_or_ne i.val 0 with hi0 | hi0
      · have he0 : edgeOf i.val i.isLt = segment ℝ (x_a, 3 / 16) (x_a, -(3 / 16)) := by
          have : edgeOf i.val i.isLt = edgeOf 0 (by omega) := by congr 1
          rw [this, hEdge0]
        have hm1 : (i.val + 1) % Q.length = 1 := by rw [hi0]; exact Nat.mod_eq_of_lt (by omega)
        have he1 : edgeOf ((i.val + 1) % Q.length) (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
            segment ℝ (x_a, -(3 / 16)) (0, -(3 / 16)) := by
          have : edgeOf ((i.val + 1) % Q.length) (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
              edgeOf 1 (by omega) := by congr 1
          rw [this, hEdge1]
        rw [he0, he1] at hq
        rcases hq.1 with ⟨u₁, v₁, _, _, huv₁, hq₁⟩
        rcases hq.2 with ⟨u₂, v₂, _, _, huv₂, hq₂⟩
        have hx : q.1 = x_a := by
          have := congrArg Prod.fst hq₁
          dsimp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at this
          nlinarith
        have hy : q.2 = -(3 / 16) := by
          have := congrArg Prod.snd hq₂
          dsimp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at this
          nlinarith
        have hMid : Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
            (x_a, -(3 / 16)) := by
          have : Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
              Q[1]'(by omega) := by congr 1
          rw [this, hQ_get1]
        rw [hMid]
        exact Prod.ext hx hy
      · rcases eq_or_ne i.val 1 with hi1 | hi1
        · have he1 : edgeOf i.val i.isLt = segment ℝ (x_a, -(3 / 16)) (0, -(3 / 16)) := by
            have : edgeOf i.val i.isLt = edgeOf 1 (by omega) := by congr 1
            rw [this, hEdge1]
          have hm2 : (i.val + 1) % Q.length = 2 := by rw [hi1]; exact Nat.mod_eq_of_lt (by omega)
          have he2 : edgeOf ((i.val + 1) % Q.length) (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
              segment ℝ (C[0]'(by omega)) (C[1]'(by omega)) := by
            have : edgeOf ((i.val + 1) % Q.length) (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
                edgeOf (0 + 2) (by omega) := by congr 1
            rw [this, hEdgeC 0 (by omega) (by omega)]
          rw [he1, he2] at hq
          rcases hq.1 with ⟨u₁, v₁, _, _, huv₁, hq₁⟩
          have hy : q.2 = -(3 / 16) := by
            have := congrArg Prod.snd hq₁
            dsimp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at this
            nlinarith
          have hq_eq := ((hChainSegProps hC 0 (by omega) q hq.2).2.2.2.1 hy).2
          have hMid : Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
              (0, -(3 / 16)) := by
            have : Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
                Q[2]'(by omega) := by congr 1
            rw [this, hQ_getC 2 (by omega) (by omega)]
            exact hC0 (by omega)
          rw [hMid, hq_eq]
        · rcases eq_or_ne i.val (C.length + 1) with hiL | hiL
          · have heL : edgeOf i.val i.isLt = segment ℝ (0, 3 / 16) (x_a, 3 / 16) := by
              have : edgeOf i.val i.isLt = edgeOf (C.length + 1) (by omega) := by congr 1
              rw [this, hEdgeLast]
            have hm0 : (i.val + 1) % Q.length = 0 := by
              rw [hiL, show C.length + 1 + 1 = Q.length by omega, Nat.mod_self]
            have he0 : edgeOf ((i.val + 1) % Q.length) (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
                segment ℝ (x_a, 3 / 16) (x_a, -(3 / 16)) := by
              have : edgeOf ((i.val + 1) % Q.length) (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
                  edgeOf 0 (by omega) := by congr 1
              rw [this, hEdge0]
            rw [heL, he0] at hq
            rcases hq.1 with ⟨u₁, v₁, _, _, huv₁, hq₁⟩
            rcases hq.2 with ⟨u₂, v₂, _, _, huv₂, hq₂⟩
            have hy : q.2 = 3 / 16 := by
              have := congrArg Prod.snd hq₁
              dsimp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at this
              nlinarith
            have hx : q.1 = x_a := by
              have := congrArg Prod.fst hq₂
              dsimp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at this
              nlinarith
            have hMid : Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
                (x_a, 3 / 16) := by
              have : Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
                  Q[0]'(by omega) := by congr 1
              rw [this, hQ_get0]
            rw [hMid]
            exact Prod.ext hx hy
          · rcases eq_or_ne i.val C.length with hiPen | hiPen
            · 
              let k := C.length - 2
              have heC : edgeOf i.val i.isLt =
                  segment ℝ (C[k]'(by omega)) (C[k + 1]'(by omega)) := by
                have : edgeOf i.val i.isLt = edgeOf (k + 2) (by omega) := by congr 1 <;> omega
                rw [this, hEdgeC k (by omega) (by omega)]
              have hmL : (i.val + 1) % Q.length = C.length + 1 := by
                rw [hiPen]; exact Nat.mod_eq_of_lt (by omega)
              have heL : edgeOf ((i.val + 1) % Q.length) (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
                  segment ℝ (0, 3 / 16) (x_a, 3 / 16) := by
                have : edgeOf ((i.val + 1) % Q.length) (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
                    edgeOf (C.length + 1) (by omega) := by congr 1
                rw [this, hEdgeLast]
              rw [heC, heL] at hq
              rcases hq.2 with ⟨u₂, v₂, _, _, huv₂, hq₂⟩
              have hy : q.2 = 3 / 16 := by
                have := congrArg Prod.snd hq₂
                dsimp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at this
                nlinarith
              have hq_eq := ((hChainSegProps hC k (by omega) q hq.1).2.2.2.2 hy).2
              have hMid : Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
                  (0, 3 / 16) := by
                have : Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
                    Q[C.length + 1]'(by omega) := by congr 1
                rw [this, hQ_getC (C.length + 1) (by omega) (by omega)]
                exact hCL (by omega)
              rw [hMid, hq_eq]
            · 
              let k := i.val - 2
              have hk2 : k + 2 < C.length := by omega
              have he1 : edgeOf i.val i.isLt =
                  segment ℝ (C[k]'(by omega)) (C[k + 1]'(by omega)) := by
                have : edgeOf i.val i.isLt = edgeOf (k + 2) (by omega) := by congr 1 <;> omega
                rw [this, hEdgeC k (by omega) (by omega)]
              have hm : (i.val + 1) % Q.length = k + 3 := by
                rw [show i.val + 1 = k + 3 by omega]
                exact Nat.mod_eq_of_lt (by omega)
              have he2 : edgeOf ((i.val + 1) % Q.length) (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
                  segment ℝ (C[k + 1]'(by omega)) (C[k + 2]'hk2) := by
                have : edgeOf ((i.val + 1) % Q.length) (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
                    edgeOf ((k + 1) + 2) (by omega) := by congr 1 <;> omega
                rw [this, hEdgeC (k + 1) hk2 (by omega)]
              rw [he1, he2] at hq
              have hMem := Set.mem_singleton_iff.mp (hC_adj k hk2 hq)
              have hMid : Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
                  C[k + 1]'(by omega) := by
                have : Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
                    Q[k + 3]'(by omega) := by congr 1
                rw [this, hQ_getC (k + 3) (by omega) (by omega)]
                congr 1 <;> omega
              rw [hMid, hMem]
    · 
      have hDisjLt : ∀ (i j : Fin Q.length),
          i.val + 2 ≤ j.val →
          ¬ (i.val = 0 ∧ j.val = C.length + 1) →
          Disjoint (edgeOf i.val i.isLt) (edgeOf j.val j.isLt) := by
        intro i j hij2 hNotWrap
        rw [Set.disjoint_left]
        intro q hqi hqj
        rcases eq_or_ne i.val 0 with hi0 | hi0
        · 
          have he0 : edgeOf i.val i.isLt = segment ℝ (x_a, 3 / 16) (x_a, -(3 / 16)) := by
            have : edgeOf i.val i.isLt = edgeOf 0 (by omega) := by congr 1
            rw [this, hEdge0]
          rw [he0] at hqi
          rcases hqi with ⟨u₁, v₁, _, _, huv₁, hq₁⟩
          have hqx : q.1 = x_a := by
            have := congrArg Prod.fst hq₁
            dsimp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at this
            nlinarith
          have hj_le : j.val ≤ C.length := by omega
          let k := j.val - 2
          have hej : edgeOf j.val j.isLt =
              segment ℝ (C[k]'(by omega)) (C[k + 1]'(by omega)) := by
            have : edgeOf j.val j.isLt = edgeOf (k + 2) (by omega) := by congr 1 <;> omega
            rw [this, hEdgeC k (by omega) (by omega)]
          rw [hej] at hqj
          have hqx_gt := (hChainSegProps hC k (by omega) q hqj).1
          linarith
        · rcases eq_or_ne i.val 1 with hi1 | hi1
          · 
            have he1 : edgeOf i.val i.isLt = segment ℝ (x_a, -(3 / 16)) (0, -(3 / 16)) := by
              have : edgeOf i.val i.isLt = edgeOf 1 (by omega) := by congr 1
              rw [this, hEdge1]
            rw [he1] at hqi
            rcases hqi with ⟨u₁, v₁, _, _, huv₁, hq₁⟩
            have hqy : q.2 = -(3 / 16) := by
              have := congrArg Prod.snd hq₁
              dsimp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at this
              nlinarith
            rcases eq_or_ne j.val (C.length + 1) with hjL | hjL
            · have heL : edgeOf j.val j.isLt = segment ℝ (0, 3 / 16) (x_a, 3 / 16) := by
                have : edgeOf j.val j.isLt = edgeOf (C.length + 1) (by omega) := by congr 1
                rw [this, hEdgeLast]
              rw [heL] at hqj
              rcases hqj with ⟨u₂, v₂, _, _, huv₂, hq₂⟩
              have hqy2 : q.2 = 3 / 16 := by
                have := congrArg Prod.snd hq₂
                dsimp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at this
                nlinarith
              linarith
            · let k := j.val - 2
              have hk_pos : 0 < k := by omega
              have hej : edgeOf j.val j.isLt =
                  segment ℝ (C[k]'(by omega)) (C[k + 1]'(by omega)) := by
                have : edgeOf j.val j.isLt = edgeOf (k + 2) (by omega) := by congr 1 <;> omega
                rw [this, hEdgeC k (by omega) (by omega)]
              rw [hej] at hqj
              have hk0 := ((hChainSegProps hC k (by omega) q hqj).2.2.2.1 hqy).1
              omega
          · 
            rcases eq_or_ne j.val (C.length + 1) with hjL | hjL
            · 
              let k := i.val - 2
              have hei : edgeOf i.val i.isLt =
                  segment ℝ (C[k]'(by omega)) (C[k + 1]'(by omega)) := by
                have : edgeOf i.val i.isLt = edgeOf (k + 2) (by omega) := by congr 1 <;> omega
                rw [this, hEdgeC k (by omega) (by omega)]
              have heL : edgeOf j.val j.isLt = segment ℝ (0, 3 / 16) (x_a, 3 / 16) := by
                have : edgeOf j.val j.isLt = edgeOf (C.length + 1) (by omega) := by congr 1
                rw [this, hEdgeLast]
              rw [hei] at hqi
              rw [heL] at hqj
              rcases hqj with ⟨u₂, v₂, _, _, huv₂, hq₂⟩
              have hqy : q.2 = 3 / 16 := by
                have := congrArg Prod.snd hq₂
                dsimp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at this
                nlinarith
              have hkL := ((hChainSegProps hC k (by omega) q hqi).2.2.2.2 hqy).1
              omega
            · 
              let k₁ := i.val - 2
              let k₂ := j.val - 2
              have hei : edgeOf i.val i.isLt =
                  segment ℝ (C[k₁]'(by omega)) (C[k₁ + 1]'(by omega)) := by
                have : edgeOf i.val i.isLt = edgeOf (k₁ + 2) (by omega) := by congr 1 <;> omega
                rw [this, hEdgeC k₁ (by omega) (by omega)]
              have hej : edgeOf j.val j.isLt =
                  segment ℝ (C[k₂]'(by omega)) (C[k₂ + 1]'(by omega)) := by
                have : edgeOf j.val j.isLt = edgeOf (k₂ + 2) (by omega) := by congr 1 <;> omega
                rw [this, hEdgeC k₂ (by omega) (by omega)]
              rw [hei] at hqi
              rw [hej] at hqj
              exact Set.disjoint_left.mp (hC_disj k₁ k₂ (by omega) (by omega) (by omega)) hqi hqj
      intro i j hij hi1 hj1
      change Disjoint (edgeOf i.val i.isLt) (edgeOf j.val j.isLt)
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · apply hDisjLt i j
        · have hm : (i.val + 1) % Q.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          rw [hm] at hi1; omega
        · rintro ⟨hi0, hjL⟩
          apply hj1
          rw [hjL, hi0, show C.length + 1 + 1 = Q.length by omega, Nat.mod_self]
      · refine (hDisjLt j i ?_ ?_).symm
        · have hm : (j.val + 1) % Q.length = j.val + 1 := Nat.mod_eq_of_lt (by omega)
          rw [hm] at hj1; omega
        · rintro ⟨hj0, hiL⟩
          apply hi1
          rw [hiL, hj0, show C.length + 1 + 1 = Q.length by omega, Nat.mod_self]

  
  have hSegNeg : ∀ (a b q : ℝ × ℝ), q ∈ segment ℝ (-a) (-b) ↔ -q ∈ segment ℝ a b := by
    intro a b q
    constructor
    · rintro ⟨u, v, hu, hv, huv, rfl⟩
      refine ⟨u, v, hu, hv, huv, ?_⟩
      ext <;> simp <;> ring
    · rintro ⟨u, v, hu, hv, huv, hEq⟩
      refine ⟨u, v, hu, hv, huv, ?_⟩
      have hNeg := congrArg Neg.neg hEq
      rw [neg_neg] at hNeg
      rw [← hNeg]
      ext <;> simp <;> ring

  have hMapNegSimple : ∀ (Q : List (ℝ × ℝ)),
      IsSimplePoly2D Q → IsSimplePoly2D (Q.map (fun p => -p)) := by
    rintro Q ⟨hLen, hNeq, hAdj, hDisj⟩
    refine ⟨by simp [hLen], ?_, ?_, ?_⟩
    · intro i
      let i' : Fin Q.length := ⟨i.val, by simpa using i.isLt⟩
      simp only [List.length_map, List.getElem_map]
      intro hEq
      exact hNeq i' (neg_inj.mp hEq)
    · intro i q hq
      let i' : Fin Q.length := ⟨i.val, by simpa using i.isLt⟩
      simp only [List.length_map, List.getElem_map] at hq ⊢
      rw [Set.mem_inter_iff, hSegNeg, hSegNeg] at hq
      have hMem := Set.mem_singleton_iff.mp (hAdj i' hq)
      rw [Set.mem_singleton_iff, ← hMem, neg_neg]
    · intro i j hij hi1 hj1
      let i' : Fin Q.length := ⟨i.val, by simpa using i.isLt⟩
      let j' : Fin Q.length := ⟨j.val, by simpa using j.isLt⟩
      simp only [List.length_map] at hi1 hj1
      simp only [List.length_map, List.getElem_map]
      rw [Set.disjoint_left]
      intro q hqi hqj
      rw [hSegNeg] at hqi hqj
      exact Set.disjoint_left.mp (hDisj i' j' hij hi1 hj1) hqi hqj

  have hSpanNeg : ∀ {x_a x_b : ℝ} {C : List (ℝ × ℝ)},
      SpanChain x_a x_b C → SpanChain (-x_b) (-x_a) (C.reverse.map (fun p => -p)) := by
    rintro x_a x_b C ⟨hxa, hxb, hC_len, hC0, hCL, hC_box, hC_int, hC_neq, hC_adj, hC_disj⟩
    set C' := C.reverse.map (fun p => -p)
    have hC'_len : C'.length = C.length := by simp [C']
    have hC'_get : ∀ (s : ℕ) (hs : s < C'.length),
        C'[s]'hs = -(C[C.length - 1 - s]'(by omega)) := by
      intro s hs
      simp only [C', List.getElem_map, List.getElem_reverse]
    refine ⟨by linarith, by linarith, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h0
      rw [hC'_get 0 h0]
      have hIdx : C[C.length - 1 - 0]'(by omega) = C[C.length - 1]'(by omega) := by congr 1
      rw [hIdx, hCL (by omega)]
      ext <;> simp
    · intro hL
      rw [hC'_get (C'.length - 1) hL]
      have hIdx : C[C.length - 1 - (C'.length - 1)]'(by omega) = C[0]'(by omega) := by
        congr 1 <;> omega
      rw [hIdx, hC0 (by omega)]
      ext <;> simp
    · intro p' hp'
      rcases List.mem_map.mp hp' with ⟨p, hp_rev, rfl⟩
      have hp : p ∈ C := List.mem_reverse.mp hp_rev
      obtain ⟨h1, h2, h3⟩ := hC_box p hp
      refine ⟨by simp; linarith, by simp; linarith, ?_⟩
      simpa only [Prod.snd_neg, abs_neg] using h3
    · intro s hs hs0 hsL
      rw [hC'_get s hs, Prod.snd_neg, abs_neg]
      exact hC_int (C.length - 1 - s) (by omega) (by omega) (by omega)
    · intro s hs hEq
      rw [hC'_get s (Nat.lt_of_succ_lt hs), hC'_get (s + 1) hs] at hEq
      have hEq' := neg_inj.mp hEq
      have hIdx1 : C[C.length - 1 - (s + 1)]'(by omega) = C[C.length - 2 - s]'(by omega) := by
        congr 1 <;> omega
      have hIdx2 : C[C.length - 1 - s]'(by omega) = C[(C.length - 2 - s) + 1]'(by omega) := by
        congr 1 <;> omega
      rw [hIdx1, hIdx2] at hEq'
      exact hC_neq (C.length - 2 - s) (by omega) hEq'.symm
    · rintro s hs q ⟨hq1, hq2⟩
      rw [hC'_get s (by omega), hC'_get (s + 1) (by omega), hSegNeg] at hq1
      rw [hC'_get (s + 1) (by omega), hC'_get (s + 2) hs, hSegNeg] at hq2
      let k := C.length - 3 - s
      have hk2 : k + 2 < C.length := by omega
      have hp0 : C[C.length - 1 - (s + 2)]'(by omega) = C[k]'(by omega) := by congr 1 <;> omega
      have hp1 : C[C.length - 1 - (s + 1)]'(by omega) = C[k + 1]'(by omega) := by congr 1 <;> omega
      have hp2 : C[C.length - 1 - s]'(by omega) = C[k + 2]'hk2 := by congr 1 <;> omega
      rw [hp2, hp1, segment_symm] at hq1
      rw [hp1, hp0, segment_symm] at hq2
      have hMem := Set.mem_singleton_iff.mp (hC_adj k hk2 ⟨hq2, hq1⟩)
      rw [Set.mem_singleton_iff, hC'_get (s + 1) (by omega), hp1, ← hMem, neg_neg]
    · intro s₁ s₂ hs₁ hs₂ hs12
      rw [Set.disjoint_left]
      intro q hq₁ hq₂
      rw [hC'_get s₁ (Nat.lt_of_succ_lt hs₁), hC'_get (s₁ + 1) hs₁] at hq₁
      rw [hC'_get s₂ (Nat.lt_of_succ_lt hs₂), hC'_get (s₂ + 1) hs₂] at hq₂
      rw [hSegNeg, segment_symm] at hq₁ hq₂
      let j := C.length - 2 - s₂
      let k := C.length - 2 - s₁
      have hj0 : C[C.length - 1 - (s₂ + 1)]'(by omega) = C[j]'(by omega) := by congr 1 <;> omega
      have hj1 : C[C.length - 1 - s₂]'(by omega) = C[j + 1]'(by omega) := by congr 1 <;> omega
      have hk0 : C[C.length - 1 - (s₁ + 1)]'(by omega) = C[k]'(by omega) := by congr 1 <;> omega
      have hk1 : C[C.length - 1 - s₁]'(by omega) = C[k + 1]'(by omega) := by congr 1 <;> omega
      rw [hj0, hj1] at hq₂
      rw [hk0, hk1] at hq₁
      exact Set.disjoint_left.mp (hC_disj j k (by omega) (by omega) (by omega)) hq₂ hq₁

  have hRightSimple : ∀ {x_a x_b : ℝ} {C : List (ℝ × ℝ)},
      SpanChain x_a x_b C → IsSimplePoly2D (zcsRightPoly2D x_b C) := by
    intro x_a x_b C hC
    have hLeft' := hLeftSimple (hSpanNeg hC)
    have hMapped := hMapNegSimple _ hLeft'
    have hEqPoly :
        (zcsLeftPoly2D (-x_b) (C.reverse.map (fun p => -p))).map (fun p => -p) =
          zcsRightPoly2D x_b C := by
      unfold zcsLeftPoly2D zcsRightPoly2D
      simp only [List.map_append, List.map_cons, List.map_nil, List.map_map]
      have hHead1 : -(-x_b, (3 / 16 : ℝ)) = (x_b, -(3 / 16)) := by ext <;> simp
      have hHead2 : -(-x_b, -(3 / 16 : ℝ)) = (x_b, 3 / 16) := by ext <;> simp
      have hInv : ((fun p : ℝ × ℝ => -p) ∘ (fun p : ℝ × ℝ => -p)) = id := by
        funext p; exact neg_neg p
      rw [hHead1, hHead2, hInv, List.map_id]
    rwa [hEqPoly] at hMapped

  
  
  
  have hHorizCross : ∀ (a b x : ℝ × ℝ), a.2 = b.2 → edgeCrossInt a b x = 0 := by
    intro a b x hab
    unfold edgeCrossInt
    have h1 : ¬ (a.2 ≤ x.2 ∧ x.2 < b.2) := by rw [hab]; intro h; linarith [h.1, h.2]
    have h2 : ¬ (b.2 ≤ x.2 ∧ x.2 < a.2) := by rw [hab]; intro h; linarith [h.1, h.2]
    rw [if_neg h1, if_neg h2]

  have hVertCrossL : ∀ (x_a : ℝ) (x : ℝ × ℝ),
      edgeCrossInt (x_a, 3 / 16) (x_a, -(3 / 16)) x =
        if -(3 / 16 : ℝ) ≤ x.2 ∧ x.2 < 3 / 16 then (if x.1 < x_a then -1 else 0) else 0 := by
    intro x_a x
    unfold edgeCrossInt
    have h1 : ¬ ((3 / 16 : ℝ) ≤ x.2 ∧ x.2 < -(3 / 16)) := by intro h; linarith [h.1, h.2]
    dsimp only
    simp only [if_neg h1]
    by_cases hy : -(3 / 16 : ℝ) ≤ x.2 ∧ x.2 < 3 / 16
    · simp only [if_pos hy]
      have hIff : ((x.1 - x_a) * (3 / 16 - -(3 / 16)) < (x_a - x_a) * (x.2 - -(3 / 16))) ↔
          x.1 < x_a := by
        constructor <;> intro h <;> linarith
      by_cases hx : x.1 < x_a
      · simp only [if_pos (hIff.mpr hx), if_pos hx]
      · simp only [if_neg (mt hIff.mp hx), if_neg hx]
    · simp only [if_neg hy]

  have hVertCrossR : ∀ (x_b : ℝ) (x : ℝ × ℝ),
      edgeCrossInt (x_b, -(3 / 16)) (x_b, 3 / 16) x =
        if -(3 / 16 : ℝ) ≤ x.2 ∧ x.2 < 3 / 16 then (if x.1 < x_b then 1 else 0) else 0 := by
    intro x_b x
    unfold edgeCrossInt
    dsimp only
    by_cases hy : -(3 / 16 : ℝ) ≤ x.2 ∧ x.2 < 3 / 16
    · simp only [if_pos hy]
      have hIff : ((x.1 - x_b) * (3 / 16 - -(3 / 16)) < (x_b - x_b) * (x.2 - -(3 / 16))) ↔
          x.1 < x_b := by
        constructor <;> intro h <;> linarith
      by_cases hx : x.1 < x_b
      · simp only [if_pos (hIff.mpr hx), if_pos hx]
      · simp only [if_neg (mt hIff.mp hx), if_neg hx]
    · have h2 : ¬ ((3 / 16 : ℝ) ≤ x.2 ∧ x.2 < -(3 / 16)) := by intro h; linarith [h.1, h.2]
      simp only [if_neg hy, if_neg h2]

  have hSplitCore : ∀ (C : List (ℝ × ℝ)),
      SpanChain x_L x_R C →
      IsSimplePoly2D (zcsLeftPoly2D x_L C) →
      IsSimplePoly2D (zcsRightPoly2D x_R C) →
      ∃ tris_L tris_R : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        let Q_L := zcsLeftPoly2D x_L C
        let Q_R := zcsRightPoly2D x_R C
        PolyTriangulationData Q_L 1 tris_L ∧
        PolyTriangulationData Q_R 1 tris_R ∧
        IsClosed (filledPoly2D Q_L) ∧
        IsClosed (filledPoly2D Q_R) ∧
        filledPoly2D Q_L ∪ filledPoly2D Q_R = zcsRect2D x_L x_R ∧
        filledPoly2D Q_L ∩ filledPoly2D Q_R = polyChainSet2D C := by
    intro C hC hSimp_L hSimp_R
    have ⟨_, _, hC_len, hC0, hCL, hC_box, _, _, _, _⟩ := hC
    let Q_L := zcsLeftPoly2D x_L C
    let Q_R := zcsRightPoly2D x_R C
    let m : ℕ := C.length - 1
    have hm_pos : 1 ≤ m := by omega
    have hLenL : Q_L.length = m + 3 := by
      simp only [Q_L, zcsLeftPoly2D, List.length_append, List.length_cons, List.length_nil]
      omega
    have hLenR : Q_R.length = m + 3 := by
      simp only [Q_R, zcsRightPoly2D, List.length_append, List.length_reverse,
        List.length_cons, List.length_nil]
      omega

    
    have hQL_c : ∀ (r : ℕ) (hr : r < Q_L.length), 2 ≤ r →
        Q_L[r]'hr = C[r - 2]'(by omega) := by
      intro r hr hr2
      simp only [Q_L, zcsLeftPoly2D]
      rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_cons, List.length_nil]
    have hQR_c : ∀ (r : ℕ) (hr : r < Q_R.length), 2 ≤ r →
        Q_R[r]'hr = C[m - (r - 2)]'(by omega) := by
      intro r hr hr2
      simp only [Q_R, zcsRightPoly2D]
      rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_cons, List.length_nil, List.getElem_reverse]
      congr 1

    
    have hwRay_L : ∀ x : ℝ × ℝ,
        wRay Q_L x = edgeCrossInt (x_L, 3 / 16) (x_L, -(3 / 16)) x +
          ∑ k : Fin m, edgeCrossInt (C[k.val]'(by omega)) (C[k.val + 1]'(by omega)) x := by
      intro x
      rw [wRay, ← Fin.sum_univ_def, ← Equiv.sum_comp (finCongr hLenL.symm)]
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
      have ht0 : edgeCrossInt
          (Q_L[(finCongr hLenL.symm 0).val]'(finCongr hLenL.symm 0).isLt)
          (Q_L[((finCongr hLenL.symm 0).val + 1) % Q_L.length]'(Nat.mod_lt _ (by omega))) x =
          edgeCrossInt (x_L, 3 / 16) (x_L, -(3 / 16)) x := by
        have hm1 : (0 + 1) % Q_L.length = 1 := Nat.mod_eq_of_lt (by omega)
        have hp1 : Q_L[(finCongr hLenL.symm 0).val]'(finCongr hLenL.symm 0).isLt =
            (x_L, 3 / 16) := rfl
        have hp2 : Q_L[((finCongr hLenL.symm 0).val + 1) % Q_L.length]'(Nat.mod_lt _ (by omega)) =
            Q_L[1]'(by omega) := by congr 1
        rw [hp1, hp2]; rfl
      have ht1 : edgeCrossInt
          (Q_L[(finCongr hLenL.symm (Fin.succ 0)).val]'(finCongr hLenL.symm (Fin.succ 0)).isLt)
          (Q_L[((finCongr hLenL.symm (Fin.succ 0)).val + 1) % Q_L.length]'(Nat.mod_lt _ (by omega))) x = 0 := by
        apply hHorizCross
        have hm2 : (1 + 1) % Q_L.length = 2 := Nat.mod_eq_of_lt (by omega)
        have hp1 : Q_L[(finCongr hLenL.symm (Fin.succ 0)).val]'(finCongr hLenL.symm (Fin.succ 0)).isLt =
            (x_L, -(3 / 16)) := rfl
        have hp2 : Q_L[((finCongr hLenL.symm (Fin.succ 0)).val + 1) % Q_L.length]'(Nat.mod_lt _ (by omega)) =
            (0, -(3 / 16)) := by
          have hN : Q_L[((finCongr hLenL.symm (Fin.succ 0)).val + 1) % Q_L.length]'(Nat.mod_lt _ (by omega)) =
              Q_L[2]'(by omega) := by congr 1
          rw [hN, hQL_c 2 (by omega) (by omega), hC0 (by omega)]
        rw [hp1, hp2]
      have htLast : edgeCrossInt
          (Q_L[(finCongr hLenL.symm (Fin.succ (Fin.succ (Fin.last m)))).val]'(finCongr hLenL.symm (Fin.succ (Fin.succ (Fin.last m)))).isLt)
          (Q_L[((finCongr hLenL.symm (Fin.succ (Fin.succ (Fin.last m)))).val + 1) % Q_L.length]'(Nat.mod_lt _ (by omega)))
          x = 0 := by
        apply hHorizCross
        have hv : (finCongr hLenL.symm (Fin.succ (Fin.succ (Fin.last m)))).val = m + 2 := rfl
        have hm0 : (m + 2 + 1) % Q_L.length = 0 := by rw [hLenL, Nat.mod_self]
        have hp1 : Q_L[(finCongr hLenL.symm (Fin.succ (Fin.succ (Fin.last m)))).val]'(finCongr hLenL.symm (Fin.succ (Fin.succ (Fin.last m)))).isLt =
            (0, 3 / 16) := by
          rw [hQL_c _ _ (by rw [hv]; omega)]
          have hIdx : C[(finCongr hLenL.symm (Fin.succ (Fin.succ (Fin.last m)))).val - 2]'(by rw [hv]; omega) =
              C[C.length - 1]'(by omega) := by congr 1 <;> (rw [hv] <;> omega)
          rw [hIdx, hCL (by omega)]
        have hp2 : Q_L[((finCongr hLenL.symm (Fin.succ (Fin.succ (Fin.last m)))).val + 1) %
            Q_L.length]'(Nat.mod_lt _ (by omega)) = (x_L, 3 / 16) := by
          have hN : Q_L[((finCongr hLenL.symm (Fin.succ (Fin.succ (Fin.last m)))).val + 1) %
              Q_L.length]'(Nat.mod_lt _ (by omega)) = Q_L[0]'(by omega) := by congr 1 <;> rw [hv, hm0]
          rw [hN]; rfl
        rw [hp1, hp2]
      have htMid : (∑ k : Fin m, edgeCrossInt
          (Q_L[(finCongr hLenL.symm (Fin.succ (Fin.succ k.castSucc))).val]'(finCongr hLenL.symm (Fin.succ (Fin.succ k.castSucc))).isLt)
          (Q_L[((finCongr hLenL.symm (Fin.succ (Fin.succ k.castSucc))).val + 1) % Q_L.length]'(Nat.mod_lt _ (by omega)))
          x) = ∑ k : Fin m, edgeCrossInt (C[k.val]'(by omega)) (C[k.val + 1]'(by omega)) x := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have hv : (finCongr hLenL.symm (Fin.succ (Fin.succ k.castSucc))).val = k.val + 2 := rfl
        have hmNext : (k.val + 2 + 1) % Q_L.length = k.val + 3 := Nat.mod_eq_of_lt (by omega)
        have hp1 : Q_L[(finCongr hLenL.symm (Fin.succ (Fin.succ k.castSucc))).val]'(finCongr hLenL.symm (Fin.succ (Fin.succ k.castSucc))).isLt =
            C[k.val]'(by omega) := by
          rw [hQL_c _ _ (by rw [hv]; omega)]; congr 1
        have hp2 : Q_L[((finCongr hLenL.symm (Fin.succ (Fin.succ k.castSucc))).val + 1) %
            Q_L.length]'(Nat.mod_lt _ (by omega)) = C[k.val + 1]'(by omega) := by
          have hN : Q_L[((finCongr hLenL.symm (Fin.succ (Fin.succ k.castSucc))).val + 1) %
              Q_L.length]'(Nat.mod_lt _ (by omega)) = Q_L[k.val + 3]'(by omega) := by congr 1 <;> rw [hv, hmNext]
          rw [hN, hQL_c (k.val + 3) (by omega) (by omega)]; congr 1
        rw [hp1, hp2]
      rw [ht0, ht1, htMid, htLast]
      ring

    have hwRay_R : ∀ x : ℝ × ℝ,
        wRay Q_R x = edgeCrossInt (x_R, -(3 / 16)) (x_R, 3 / 16) x +
          ∑ k : Fin m, edgeCrossInt (C[k.val + 1]'(by omega)) (C[k.val]'(by omega)) x := by
      intro x
      rw [wRay, ← Fin.sum_univ_def, ← Equiv.sum_comp (finCongr hLenR.symm)]
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
      have ht0 : edgeCrossInt
          (Q_R[(finCongr hLenR.symm 0).val]'(finCongr hLenR.symm 0).isLt)
          (Q_R[((finCongr hLenR.symm 0).val + 1) % Q_R.length]'(Nat.mod_lt _ (by omega))) x =
          edgeCrossInt (x_R, -(3 / 16)) (x_R, 3 / 16) x := by
        have hm1 : (0 + 1) % Q_R.length = 1 := Nat.mod_eq_of_lt (by omega)
        have hp1 : Q_R[(finCongr hLenR.symm 0).val]'(finCongr hLenR.symm 0).isLt =
            (x_R, -(3 / 16)) := rfl
        have hp2 : Q_R[((finCongr hLenR.symm 0).val + 1) % Q_R.length]'(Nat.mod_lt _ (by omega)) =
            Q_R[1]'(by omega) := by congr 1
        rw [hp1, hp2]; rfl
      have ht1 : edgeCrossInt
          (Q_R[(finCongr hLenR.symm (Fin.succ 0)).val]'(finCongr hLenR.symm (Fin.succ 0)).isLt)
          (Q_R[((finCongr hLenR.symm (Fin.succ 0)).val + 1) % Q_R.length]'(Nat.mod_lt _ (by omega))) x = 0 := by
        apply hHorizCross
        have hm2 : (1 + 1) % Q_R.length = 2 := Nat.mod_eq_of_lt (by omega)
        have hp1 : Q_R[(finCongr hLenR.symm (Fin.succ 0)).val]'(finCongr hLenR.symm (Fin.succ 0)).isLt =
            (x_R, 3 / 16) := rfl
        have hp2 : Q_R[((finCongr hLenR.symm (Fin.succ 0)).val + 1) % Q_R.length]'(Nat.mod_lt _ (by omega)) =
            (0, 3 / 16) := by
          have hN : Q_R[((finCongr hLenR.symm (Fin.succ 0)).val + 1) % Q_R.length]'(Nat.mod_lt _ (by omega)) =
              Q_R[2]'(by omega) := by congr 1
          rw [hN, hQR_c 2 (by omega) (by omega)]
          have hIdx : C[m - (2 - 2)]'(by omega) = C[C.length - 1]'(by omega) := by congr 1
          rw [hIdx, hCL (by omega)]
        rw [hp1, hp2]
      have htLast : edgeCrossInt
          (Q_R[(finCongr hLenR.symm (Fin.succ (Fin.succ (Fin.last m)))).val]'(finCongr hLenR.symm (Fin.succ (Fin.succ (Fin.last m)))).isLt)
          (Q_R[((finCongr hLenR.symm (Fin.succ (Fin.succ (Fin.last m)))).val + 1) % Q_R.length]'(Nat.mod_lt _ (by omega)))
          x = 0 := by
        apply hHorizCross
        have hv : (finCongr hLenR.symm (Fin.succ (Fin.succ (Fin.last m)))).val = m + 2 := rfl
        have hm0 : (m + 2 + 1) % Q_R.length = 0 := by rw [hLenR, Nat.mod_self]
        have hp1 : Q_R[(finCongr hLenR.symm (Fin.succ (Fin.succ (Fin.last m)))).val]'(finCongr hLenR.symm (Fin.succ (Fin.succ (Fin.last m)))).isLt =
            (0, -(3 / 16)) := by
          rw [hQR_c _ _ (by rw [hv]; omega)]
          have hIdx : C[m - ((finCongr hLenR.symm (Fin.succ (Fin.succ (Fin.last m)))).val - 2)]'(by rw [hv]; omega) =
              C[0]'(by omega) := by congr 1; rw [hv]; omega
          rw [hIdx, hC0 (by omega)]
        have hp2 : Q_R[((finCongr hLenR.symm (Fin.succ (Fin.succ (Fin.last m)))).val + 1) %
            Q_R.length]'(Nat.mod_lt _ (by omega)) = (x_R, -(3 / 16)) := by
          have hN : Q_R[((finCongr hLenR.symm (Fin.succ (Fin.succ (Fin.last m)))).val + 1) %
              Q_R.length]'(Nat.mod_lt _ (by omega)) = Q_R[0]'(by omega) := by congr 1 <;> rw [hv, hm0]
          rw [hN]; rfl
        rw [hp1, hp2]
      have htMid : (∑ s : Fin m, edgeCrossInt
          (Q_R[(finCongr hLenR.symm (Fin.succ (Fin.succ s.castSucc))).val]'(finCongr hLenR.symm (Fin.succ (Fin.succ s.castSucc))).isLt)
          (Q_R[((finCongr hLenR.symm (Fin.succ (Fin.succ s.castSucc))).val + 1) % Q_R.length]'(Nat.mod_lt _ (by omega)))
          x) = ∑ k : Fin m, edgeCrossInt (C[k.val + 1]'(by omega)) (C[k.val]'(by omega)) x := by
        have hStep1 : (∑ s : Fin m, edgeCrossInt
            (Q_R[(finCongr hLenR.symm (Fin.succ (Fin.succ s.castSucc))).val]'(finCongr hLenR.symm (Fin.succ (Fin.succ s.castSucc))).isLt)
            (Q_R[((finCongr hLenR.symm (Fin.succ (Fin.succ s.castSucc))).val + 1) % Q_R.length]'(Nat.mod_lt _ (by omega)))
            x) = ∑ s : Fin m, edgeCrossInt (C[m - s.val]'(by omega))
              (C[m - (s.val + 1)]'(by omega)) x := by
          refine Finset.sum_congr rfl fun s _ => ?_
          have hv : (finCongr hLenR.symm (Fin.succ (Fin.succ s.castSucc))).val = s.val + 2 := rfl
          have hmNext : (s.val + 2 + 1) % Q_R.length = s.val + 3 := Nat.mod_eq_of_lt (by omega)
          have hp1 : Q_R[(finCongr hLenR.symm (Fin.succ (Fin.succ s.castSucc))).val]'(finCongr hLenR.symm (Fin.succ (Fin.succ s.castSucc))).isLt =
              C[m - s.val]'(by omega) := by
            rw [hQR_c _ _ (by rw [hv]; omega)]; congr 1
          have hp2 : Q_R[((finCongr hLenR.symm (Fin.succ (Fin.succ s.castSucc))).val + 1) %
              Q_R.length]'(Nat.mod_lt _ (by omega)) = C[m - (s.val + 1)]'(by omega) := by
            have hN : Q_R[((finCongr hLenR.symm (Fin.succ (Fin.succ s.castSucc))).val + 1) %
                Q_R.length]'(Nat.mod_lt _ (by omega)) = Q_R[s.val + 3]'(by omega) := by congr 1 <;> rw [hv, hmNext]
            rw [hN, hQR_c (s.val + 3) (by omega) (by omega)]; congr 1
          rw [hp1, hp2]
        rw [hStep1, ← Equiv.sum_comp Fin.revPerm]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hrev : (Fin.revPerm k).val = m - (k.val + 1) := Fin.val_rev k
        have hi1 : C[m - (Fin.revPerm k).val]'(by omega) = C[k.val + 1]'(by omega) := by
          congr 1; omega
        have hi2 : C[m - ((Fin.revPerm k).val + 1)]'(by omega) = C[k.val]'(by omega) := by
          congr 1; omega
        rw [hi1, hi2]
      rw [ht0, ht1, htMid, htLast]
      ring

    have hwRaySum : ∀ x : ℝ × ℝ,
        wRay Q_L x + wRay Q_R x =
          if x_L ≤ x.1 ∧ x.1 < x_R ∧ -(3 / 16 : ℝ) ≤ x.2 ∧ x.2 < 3 / 16 then 1 else 0 := by
      intro x
      rw [hwRay_L x, hwRay_R x]
      have hCancel : (∑ k : Fin m, edgeCrossInt (C[k.val]'(by omega)) (C[k.val + 1]'(by omega)) x) +
          (∑ k : Fin m, edgeCrossInt (C[k.val + 1]'(by omega)) (C[k.val]'(by omega)) x) = 0 := by
        rw [← Finset.sum_add_distrib]
        have hZeroTerms : ∀ k : Fin m,
            edgeCrossInt (C[k.val]'(by omega)) (C[k.val + 1]'(by omega)) x +
            edgeCrossInt (C[k.val + 1]'(by omega)) (C[k.val]'(by omega)) x = 0 := by
          intro k
          rw [hW_skew (C[k.val]'(by omega)) (C[k.val + 1]'(by omega)) x]
          ring
        simp only [hZeroTerms, Finset.sum_const_zero]
      have hRearr :
          (edgeCrossInt (x_L, 3 / 16) (x_L, -(3 / 16)) x +
            ∑ k : Fin m, edgeCrossInt (C[k.val]'(by omega)) (C[k.val + 1]'(by omega)) x) +
          (edgeCrossInt (x_R, -(3 / 16)) (x_R, 3 / 16) x +
            ∑ k : Fin m, edgeCrossInt (C[k.val + 1]'(by omega)) (C[k.val]'(by omega)) x) =
          edgeCrossInt (x_L, 3 / 16) (x_L, -(3 / 16)) x +
          edgeCrossInt (x_R, -(3 / 16)) (x_R, 3 / 16) x := by linarith [hCancel]
      rw [hRearr, hVertCrossL x_L x, hVertCrossR x_R x]
      by_cases hy : -(3 / 16 : ℝ) ≤ x.2 ∧ x.2 < 3 / 16
      · rw [if_pos hy, if_pos hy]
        by_cases hx1 : x.1 < x_L
        · have hx2 : x.1 < x_R := by linarith
          have hBox : ¬ (x_L ≤ x.1 ∧ x.1 < x_R ∧ -(3 / 16 : ℝ) ≤ x.2 ∧ x.2 < 3 / 16) := by
            intro h; linarith [h.1, hx1]
          rw [if_pos hx1, if_pos hx2, if_neg hBox]; norm_num
        · by_cases hx2 : x.1 < x_R
          · have hBox : x_L ≤ x.1 ∧ x.1 < x_R ∧ -(3 / 16 : ℝ) ≤ x.2 ∧ x.2 < 3 / 16 :=
              ⟨not_lt.mp hx1, hx2, hy.1, hy.2⟩
            rw [if_neg hx1, if_pos hx2, if_pos hBox]; norm_num
          · have hBox : ¬ (x_L ≤ x.1 ∧ x.1 < x_R ∧ -(3 / 16 : ℝ) ≤ x.2 ∧ x.2 < 3 / 16) := by
              intro h; exact hx2 h.2.1
            rw [if_neg hx1, if_neg hx2, if_neg hBox]; norm_num
      · have hBox : ¬ (x_L ≤ x.1 ∧ x.1 < x_R ∧ -(3 / 16 : ℝ) ≤ x.2 ∧ x.2 < 3 / 16) := by
          intro h; exact hy ⟨h.2.2.1, h.2.2.2⟩
        rw [if_neg hy, if_neg hy, if_neg hBox]; norm_num

    
    obtain ⟨ε_L, tris_L, hPT_L, _⟩ := hMeisters Q_L hSimp_L
    obtain ⟨ε_R, tris_R, hPT_R, _⟩ := hMeisters Q_R hSimp_R

    have hQL_rect : ∀ v ∈ Q_L, v ∈ zcsRect2D x_L x_R := by
      intro v hv
      simp only [Q_L, zcsLeftPoly2D, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with (rfl | rfl) | hvC
      · exact ⟨le_rfl, by linarith, by norm_num⟩
      · exact ⟨le_rfl, by linarith, by norm_num⟩
      · obtain ⟨h1, h2, h3⟩ := hC_box v hvC
        exact ⟨le_of_lt h1, le_of_lt h2, h3⟩

    have hQR_rect : ∀ v ∈ Q_R, v ∈ zcsRect2D x_L x_R := by
      intro v hv
      simp only [Q_R, zcsRightPoly2D, List.mem_append, List.mem_reverse, List.mem_cons,
        List.not_mem_nil, or_false] at hv
      rcases hv with (rfl | rfl) | hvC
      · exact ⟨by linarith, le_rfl, by norm_num⟩
      · exact ⟨by linarith, le_rfl, by norm_num⟩
      · obtain ⟨h1, h2, h3⟩ := hC_box v hvC
        exact ⟨le_of_lt h1, le_of_lt h2, h3⟩

    have hRect_convex : Convex ℝ (zcsRect2D x_L x_R) := by
      intro u hu v hv a b ha hb hab
      obtain ⟨hu1, hu2, hu3⟩ := hu
      obtain ⟨hv1, hv2, hv3⟩ := hv
      rcases abs_le.mp hu3 with ⟨hu3_lo, hu3_hi⟩
      rcases abs_le.mp hv3 with ⟨hv3_lo, hv3_hi⟩
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; nlinarith
      · dsimp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; nlinarith
      · rw [abs_le]
        dsimp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        constructor <;> nlinarith

    have hDL_rect : (⋃ t ∈ tris_L, triHull2D t) ⊆ zcsRect2D x_L x_R := by
      intro q hq
      rcases Set.mem_iUnion₂.mp hq with ⟨t, ht, hqt⟩
      obtain ⟨hv1, hv2, hv3, _⟩ := hPT_L.2.1 t ht
      refine convexHull_min ?_ hRect_convex hqt
      intro w hw
      rcases hw with rfl | rfl | rfl
      · exact hQL_rect _ hv1
      · exact hQL_rect _ hv2
      · exact hQL_rect _ hv3

    have hDR_rect : (⋃ t ∈ tris_R, triHull2D t) ⊆ zcsRect2D x_L x_R := by
      intro q hq
      rcases Set.mem_iUnion₂.mp hq with ⟨t, ht, hqt⟩
      obtain ⟨hv1, hv2, hv3, _⟩ := hPT_R.2.1 t ht
      refine convexHull_min ?_ hRect_convex hqt
      intro w hw
      rcases hw with rfl | rfl | rfl
      · exact hQR_rect _ hv1
      · exact hQR_rect _ hv2
      · exact hQR_rect _ hv3

    have hεL_eq1 : ε_L = 1 := by
      obtain ⟨δ₀, hδ₀, hJump⟩ := hW_jump Q_L hSimp_L ⟨0, by omega⟩
      obtain ⟨hp_pos_ne, hp_neg_ne, hDiff⟩ := hJump (δ₀ / 2) (by linarith) (by linarith)
      let a := Q_L[0]'(by omega)
      let b := Q_L[(0 + 1) % Q_L.length]'(Nat.mod_lt _ (by omega))
      have ha : a = (x_L, 3 / 16) := rfl
      have hb : b = (x_L, -(3 / 16)) := by
        have hm1 : (0 + 1) % Q_L.length = 1 := Nat.mod_eq_of_lt (by omega)
        dsimp only [b]
        have : Q_L[(0 + 1) % Q_L.length]'(Nat.mod_lt _ (by omega)) = Q_L[1]'(by omega) := by congr 1
        rw [this]; rfl
      let mid := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
      let nL := (-(b.2 - a.2), b.1 - a.1)
      have hp_neg_x : (mid - (δ₀ / 2) • nL).1 < x_L := by
        dsimp only [mid, nL]; rw [ha, hb]
        dsimp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        linarith
      have hp_neg_notD : mid - (δ₀ / 2) • nL ∉ ⋃ t ∈ tris_L, triHull2D t := by
        intro hMem
        linarith [(hDL_rect hMem).1]
      obtain ⟨hIff_neg, hOr_neg⟩ := hPT_L.2.2.2.2.1 _ hp_neg_ne
      have hw_neg_ne : wRay Q_L (mid - (δ₀ / 2) • nL) ≠ ε_L := mt hIff_neg.mpr hp_neg_notD
      have hw_neg0 : wRay Q_L (mid - (δ₀ / 2) • nL) = 0 :=
        hOr_neg.resolve_right hw_neg_ne
      change wRay Q_L (mid + (δ₀ / 2) • nL) - wRay Q_L (mid - (δ₀ / 2) • nL) = 1 at hDiff
      have hw_pos1 : wRay Q_L (mid + (δ₀ / 2) • nL) = 1 := by omega
      obtain ⟨_, hOr_pos⟩ := hPT_L.2.2.2.2.1 _ hp_pos_ne
      change wRay Q_L (mid + (δ₀ / 2) • nL) = 0 ∨ wRay Q_L (mid + (δ₀ / 2) • nL) = ε_L at hOr_pos
      rcases hOr_pos with h0 | hε
      · omega
      · omega

    have hεR_eq1 : ε_R = 1 := by
      obtain ⟨δ₀, hδ₀, hJump⟩ := hW_jump Q_R hSimp_R ⟨0, by omega⟩
      obtain ⟨hp_pos_ne, hp_neg_ne, hDiff⟩ := hJump (δ₀ / 2) (by linarith) (by linarith)
      let a := Q_R[0]'(by omega)
      let b := Q_R[(0 + 1) % Q_R.length]'(Nat.mod_lt _ (by omega))
      have ha : a = (x_R, -(3 / 16)) := rfl
      have hb : b = (x_R, 3 / 16) := by
        have hm1 : (0 + 1) % Q_R.length = 1 := Nat.mod_eq_of_lt (by omega)
        dsimp only [b]
        have : Q_R[(0 + 1) % Q_R.length]'(Nat.mod_lt _ (by omega)) = Q_R[1]'(by omega) := by congr 1
        rw [this]; rfl
      let mid := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
      let nL := (-(b.2 - a.2), b.1 - a.1)
      have hp_neg_x : x_R < (mid - (δ₀ / 2) • nL).1 := by
        dsimp only [mid, nL]; rw [ha, hb]
        dsimp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        linarith
      have hp_neg_notD : mid - (δ₀ / 2) • nL ∉ ⋃ t ∈ tris_R, triHull2D t := by
        intro hMem
        linarith [(hDR_rect hMem).2.1]
      obtain ⟨hIff_neg, hOr_neg⟩ := hPT_R.2.2.2.2.1 _ hp_neg_ne
      have hw_neg_ne : wRay Q_R (mid - (δ₀ / 2) • nL) ≠ ε_R := mt hIff_neg.mpr hp_neg_notD
      have hw_neg0 : wRay Q_R (mid - (δ₀ / 2) • nL) = 0 :=
        hOr_neg.resolve_right hw_neg_ne
      change wRay Q_R (mid + (δ₀ / 2) • nL) - wRay Q_R (mid - (δ₀ / 2) • nL) = 1 at hDiff
      have hw_pos1 : wRay Q_R (mid + (δ₀ / 2) • nL) = 1 := by omega
      obtain ⟨_, hOr_pos⟩ := hPT_R.2.2.2.2.1 _ hp_pos_ne
      change wRay Q_R (mid + (δ₀ / 2) • nL) = 0 ∨ wRay Q_R (mid + (δ₀ / 2) • nL) = ε_R at hOr_pos
      rcases hOr_pos with h0 | hε
      · omega
      · omega

    subst hεL_eq1
    subst hεR_eq1

    have hHullEqFilled : ∀ {Q : List (ℝ × ℝ)} {tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))},
        PolyTriangulationData Q 1 tris →
        (⋃ t ∈ tris, triHull2D t) = filledPoly2D Q ∧ IsClosed (filledPoly2D Q) := by
      intro Q tris hPT
      have hEq : (⋃ t ∈ tris, triHull2D t) = filledPoly2D Q := by
        ext x
        by_cases hx : x ∈ polyEdgeSet2D Q
        · exact ⟨fun _ => Or.inl hx, fun _ => hPT.2.2.2.1 hx⟩
        · obtain ⟨hIff, _⟩ := hPT.2.2.2.2.1 x hx
          simp only [filledPoly2D, Set.mem_setOf_eq, hx, false_or]
          exact hIff
      refine ⟨hEq, ?_⟩
      rw [← hEq]
      have hSubEq : (⋃ t ∈ tris, triHull2D t) = ⋃ t ∈ tris.toFinset, triHull2D t := by
        ext x; simp
      rw [hSubEq]
      refine (tris.toFinset.finite_toSet.isCompact_biUnion fun t _ => ?_).isClosed
      let f : ℝ × ℝ → ℝ × ℝ := fun uv =>
        (1 - uv.1) • t.1 + uv.1 • ((1 - uv.2) • t.2.1 + uv.2 • t.2.2)
      let S : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
      have hf_eq : triHull2D t = f '' S := by
        apply Set.Subset.antisymm
        · refine convexHull_min ?_ ?_
          · intro w hw
            rcases hw with rfl | rfl | rfl
            · refine ⟨(0, 0), ⟨⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩⟩, ?_⟩
              ext <;> dsimp only [f, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
                smul_eq_mul] <;> ring
            · refine ⟨(1, 0), ⟨⟨by norm_num, le_rfl⟩, ⟨le_rfl, by norm_num⟩⟩, ?_⟩
              ext <;> dsimp only [f, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
                smul_eq_mul] <;> ring
            · refine ⟨(1, 1), ⟨⟨by norm_num, le_rfl⟩, ⟨by norm_num, le_rfl⟩⟩, ?_⟩
              ext <;> dsimp only [f, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
                smul_eq_mul] <;> ring
          · rintro _ ⟨⟨u₁, v₁⟩, ⟨hu₁, hv₁⟩, rfl⟩ _ ⟨⟨u₂, v₂⟩, ⟨hu₂, hv₂⟩, rfl⟩ α β hα hβ hαβ
            let u : ℝ := α * u₁ + β * u₂
            have hu_lo : 0 ≤ u := add_nonneg (mul_nonneg hα hu₁.1) (mul_nonneg hβ hu₂.1)
            have hu_hi : u ≤ 1 := by
              have h1 : α * u₁ ≤ α * 1 := mul_le_mul_of_nonneg_left hu₁.2 hα
              have h2 : β * u₂ ≤ β * 1 := mul_le_mul_of_nonneg_left hu₂.2 hβ
              dsimp only [u]; linarith
            rcases eq_or_lt_of_le hu_lo with hu0 | hu_pos
            · have hαu₁ : α * u₁ = 0 := by
                have := mul_nonneg hα hu₁.1; have := mul_nonneg hβ hu₂.1
                dsimp only [u] at hu0; linarith
              have hβu₂ : β * u₂ = 0 := by
                have := mul_nonneg hα hu₁.1; have := mul_nonneg hβ hu₂.1
                dsimp only [u] at hu0; linarith
              refine ⟨(0, 0), ⟨⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩⟩, ?_⟩
              ext
              · dsimp only [f, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
                calc
                  (1 - 0) * t.1.1 + 0 * ((1 - 0) * t.2.1.1 + 0 * t.2.2.1)
                    = (α + β) * t.1.1 -
                        (α * u₁) * (t.1.1 - ((1 - v₁) * t.2.1.1 + v₁ * t.2.2.1)) -
                        (β * u₂) * (t.1.1 - ((1 - v₂) * t.2.1.1 + v₂ * t.2.2.1)) := by
                      rw [hαu₁, hβu₂, hαβ]; ring
                  _ = α * ((1 - u₁) * t.1.1 + u₁ * ((1 - v₁) * t.2.1.1 + v₁ * t.2.2.1)) +
                        β * ((1 - u₂) * t.1.1 + u₂ * ((1 - v₂) * t.2.1.1 + v₂ * t.2.2.1)) := by
                      ring
              · dsimp only [f, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
                calc
                  (1 - 0) * t.1.2 + 0 * ((1 - 0) * t.2.1.2 + 0 * t.2.2.2)
                    = (α + β) * t.1.2 -
                        (α * u₁) * (t.1.2 - ((1 - v₁) * t.2.1.2 + v₁ * t.2.2.2)) -
                        (β * u₂) * (t.1.2 - ((1 - v₂) * t.2.1.2 + v₂ * t.2.2.2)) := by
                      rw [hαu₁, hβu₂, hαβ]; ring
                  _ = α * ((1 - u₁) * t.1.2 + u₁ * ((1 - v₁) * t.2.1.2 + v₁ * t.2.2.2)) +
                        β * ((1 - u₂) * t.1.2 + u₂ * ((1 - v₂) * t.2.1.2 + v₂ * t.2.2.2)) := by
                      ring
            · let v : ℝ := (α * u₁ * v₁ + β * u₂ * v₂) / u
              have hv_lo : 0 ≤ v := div_nonneg
                (add_nonneg (mul_nonneg (mul_nonneg hα hu₁.1) hv₁.1)
                  (mul_nonneg (mul_nonneg hβ hu₂.1) hv₂.1)) (le_of_lt hu_pos)
              have hv_hi : v ≤ 1 := by
                dsimp only [v]
                rw [div_le_one hu_pos]
                have h1 : (α * u₁) * v₁ ≤ (α * u₁) * 1 :=
                  mul_le_mul_of_nonneg_left hv₁.2 (mul_nonneg hα hu₁.1)
                have h2 : (β * u₂) * v₂ ≤ (β * u₂) * 1 :=
                  mul_le_mul_of_nonneg_left hv₂.2 (mul_nonneg hβ hu₂.1)
                dsimp only [u]; linarith
              refine ⟨(u, v), ⟨⟨hu_lo, hu_hi⟩, ⟨hv_lo, hv_hi⟩⟩, ?_⟩
              have hu_ne : α * u₁ + β * u₂ ≠ 0 := by
                dsimp only [u] at hu_pos; exact ne_of_gt hu_pos
              have huv_prod : u * v = α * u₁ * v₁ + β * u₂ * v₂ := by
                dsimp only [v, u]; field_simp [hu_ne]
              have hα_eq : α = 1 - β := by linarith
              ext
              · dsimp only [f, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
                calc
                  (1 - u) * t.1.1 + u * ((1 - v) * t.2.1.1 + v * t.2.2.1)
                    = (1 - u) * t.1.1 + (u - u * v) * t.2.1.1 + (u * v) * t.2.2.1 := by ring
                  _ = α * ((1 - u₁) * t.1.1 + u₁ * ((1 - v₁) * t.2.1.1 + v₁ * t.2.2.1)) +
                        β * ((1 - u₂) * t.1.1 + u₂ * ((1 - v₂) * t.2.1.1 + v₂ * t.2.2.1)) := by
                      rw [huv_prod]; dsimp only [u]; rw [hα_eq]; ring
              · dsimp only [f, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
                calc
                  (1 - u) * t.1.2 + u * ((1 - v) * t.2.1.2 + v * t.2.2.2)
                    = (1 - u) * t.1.2 + (u - u * v) * t.2.1.2 + (u * v) * t.2.2.2 := by ring
                  _ = α * ((1 - u₁) * t.1.2 + u₁ * ((1 - v₁) * t.2.1.2 + v₁ * t.2.2.2)) +
                        β * ((1 - u₂) * t.1.2 + u₂ * ((1 - v₂) * t.2.1.2 + v₂ * t.2.2.2)) := by
                      rw [huv_prod]; dsimp only [u]; rw [hα_eq]; ring
        · rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
          dsimp only [triHull2D]
          have hc_conv := convex_convexHull ℝ ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ))
          have ht1 : t.1 ∈ convexHull ℝ ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) :=
            subset_convexHull ℝ _ (by simp)
          have ht2 : t.2.1 ∈ convexHull ℝ ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) :=
            subset_convexHull ℝ _ (by simp)
          have ht3 : t.2.2 ∈ convexHull ℝ ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) :=
            subset_convexHull ℝ _ (by simp)
          have h23 : (1 - v) • t.2.1 + v • t.2.2 ∈
              convexHull ℝ ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) :=
            hc_conv ht2 ht3 (sub_nonneg.mpr hv.2) hv.1 (sub_add_cancel 1 v)
          exact hc_conv ht1 h23 (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel 1 u)
      rw [hf_eq]
      exact (isCompact_Icc.prod isCompact_Icc).image (by dsimp only [f]; fun_prop)

    obtain ⟨hDL_eq, hCl_L⟩ := hHullEqFilled hPT_L
    obtain ⟨hDR_eq, hCl_R⟩ := hHullEqFilled hPT_R
    have hwL_01 : ∀ x : ℝ × ℝ, wRay Q_L x = 0 ∨ wRay Q_L x = 1 := hPT_L.2.2.2.2.2 rfl
    have hwR_01 : ∀ x : ℝ × ℝ, wRay Q_R x = 0 ∨ wRay Q_R x = 1 := hPT_R.2.2.2.2.2 rfl

    
    have hUnion : filledPoly2D Q_L ∪ filledPoly2D Q_R = zcsRect2D x_L x_R := by
      apply Set.Subset.antisymm
      · rintro x (hxL | hxR)
        · rw [← hDL_eq] at hxL; exact hDL_rect hxL
        · rw [← hDR_eq] at hxR; exact hDR_rect hxR
      · rintro x ⟨hx_lo, hx_hi, hx_y⟩
        rcases abs_le.mp hx_y with ⟨hy_lo, hy_hi⟩
        rcases lt_or_eq_of_le hx_hi with hx_lt_R | hx_eq_R
        · rcases lt_or_eq_of_le hy_hi with hy_lt_top | hy_eq_top
          · 
            have hSum1 : wRay Q_L x + wRay Q_R x = 1 := by
              rw [hwRaySum x, if_pos ⟨hx_lo, hx_lt_R, hy_lo, hy_lt_top⟩]
            rcases hwL_01 x with hwL0 | hwL1
            · right; right; omega
            · left; right; exact hwL1
          · 
            rcases le_or_gt x.1 0 with hx_le0 | hx_gt0
            · 
              left; left
              rw [polyEdgeSet2D, Set.mem_iUnion]
              refine ⟨⟨m + 2, by omega⟩, ?_⟩
              have hm0 : (m + 2 + 1) % Q_L.length = 0 := by rw [hLenL, Nat.mod_self]
              have hp1 : Q_L[m + 2]'(by omega) = (0, 3 / 16) := by
                rw [hQL_c (m + 2) (by omega) (by omega)]
                have hIdx : C[m + 2 - 2]'(by omega) = C[C.length - 1]'(by omega) := by congr 1
                rw [hIdx, hCL (by omega)]
              have hp2 : Q_L[(m + 2 + 1) % Q_L.length]'(Nat.mod_lt _ (by omega)) =
                  (x_L, 3 / 16) := by
                have hN : Q_L[(m + 2 + 1) % Q_L.length]'(Nat.mod_lt _ (by omega)) =
                    Q_L[0]'(by omega) := by congr 1
                rw [hN]; rfl
              rw [hp1, hp2]
              let α : ℝ := x.1 / x_L
              have hden : x_L < 0 := hxL_neg
              have hα0 : 0 ≤ α := div_nonneg_of_nonpos hx_le0 (le_of_lt hden)
              have hα1 : α ≤ 1 := by
                dsimp only [α]
                rw [div_le_one_of_neg hden]
                exact hx_lo
              refine ⟨1 - α, α, sub_nonneg.mpr hα1, hα0, sub_add_cancel 1 α, ?_⟩
              ext
              · dsimp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, α]
                have hne : x_L ≠ 0 := ne_of_lt hden
                field_simp [hne]; ring
              · dsimp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
                linarith [hy_eq_top]
            · 
              right; left
              rw [polyEdgeSet2D, Set.mem_iUnion]
              refine ⟨⟨1, by omega⟩, ?_⟩
              have hm2 : (1 + 1) % Q_R.length = 2 := Nat.mod_eq_of_lt (by omega)
              have hp1 : Q_R[1]'(by omega) = (x_R, 3 / 16) := rfl
              have hp2 : Q_R[(1 + 1) % Q_R.length]'(Nat.mod_lt _ (by omega)) = (0, 3 / 16) := by
                have hN : Q_R[(1 + 1) % Q_R.length]'(Nat.mod_lt _ (by omega)) =
                    Q_R[2]'(by omega) := by congr 1
                rw [hN, hQR_c 2 (by omega) (by omega)]
                have hIdx : C[m - (2 - 2)]'(by omega) = C[C.length - 1]'(by omega) := by congr 1
                rw [hIdx, hCL (by omega)]
              rw [hp1, hp2]
              let α : ℝ := (x_R - x.1) / x_R
              have hα0 : 0 ≤ α := div_nonneg (by linarith) (le_of_lt hxR_pos)
              have hα1 : α ≤ 1 := (div_le_one hxR_pos).mpr (by linarith)
              refine ⟨1 - α, α, sub_nonneg.mpr hα1, hα0, sub_add_cancel 1 α, ?_⟩
              ext
              · dsimp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, α]
                have hne : x_R ≠ 0 := ne_of_gt hxR_pos
                field_simp [hne]; ring
              · dsimp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
                linarith [hy_eq_top]
        · 
          right; left
          rw [polyEdgeSet2D, Set.mem_iUnion]
          refine ⟨⟨0, by omega⟩, ?_⟩
          have hm1 : (0 + 1) % Q_R.length = 1 := Nat.mod_eq_of_lt (by omega)
          have hp1 : Q_R[0]'(by omega) = (x_R, -(3 / 16)) := rfl
          have hp2 : Q_R[(0 + 1) % Q_R.length]'(Nat.mod_lt _ (by omega)) = (x_R, 3 / 16) := by
            have hN : Q_R[(0 + 1) % Q_R.length]'(Nat.mod_lt _ (by omega)) =
                Q_R[1]'(by omega) := by congr 1
            rw [hN]; rfl
          rw [hp1, hp2]
          let α : ℝ := (x.2 + 3 / 16) / (3 / 8)
          refine ⟨1 - α, α, ?_, ?_, sub_add_cancel 1 α, ?_⟩
          · dsimp only [α]; linarith
          · dsimp only [α]; linarith
          · ext
            · dsimp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; linarith [hx_eq_R]
            · dsimp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, α]; ring

    
    have hBot_in_chain : ((0 : ℝ), -(3 / 16 : ℝ)) ∈ polyChainSet2D C := by
      rw [polyChainSet2D, Set.mem_iUnion]
      refine ⟨⟨0, by omega⟩, ?_⟩
      rw [← hC0 (by omega)]
      exact left_mem_segment ℝ _ _

    have hTop_in_chain : ((0 : ℝ), (3 / 16 : ℝ)) ∈ polyChainSet2D C := by
      rw [polyChainSet2D, Set.mem_iUnion]
      refine ⟨⟨m - 1, by omega⟩, ?_⟩
      have hIdx : C[(m - 1) + 1]'(by omega) = (0, 3 / 16) := by
        have : C[(m - 1) + 1]'(by omega) = C[C.length - 1]'(by omega) := by congr 1; omega
        rw [this, hCL (by omega)]
      rw [← hIdx]
      exact right_mem_segment ℝ _ _

    have hInter : filledPoly2D Q_L ∩ filledPoly2D Q_R = polyChainSet2D C := by
      apply Set.Subset.antisymm
      · rintro x ⟨hxL, hxR⟩
        by_contra hxNotC
        have hx_ne_bot : x ≠ (0, -(3 / 16)) := fun hEq => hxNotC (hEq ▸ hBot_in_chain)
        have hx_ne_top : x ≠ (0, 3 / 16) := fun hEq => hxNotC (hEq ▸ hTop_in_chain)
        by_cases hxEdgeL : x ∈ polyEdgeSet2D Q_L
        · 
          let A₁ : Set (ℝ × ℝ) := (fun t : ℝ => (t, (3 / 16 : ℝ))) '' Set.Ico x_L 0
          let A₂ : Set (ℝ × ℝ) := (fun s : ℝ => (x_L, s)) '' Set.Icc (-(3 / 16 : ℝ)) (3 / 16)
          let A₃ : Set (ℝ × ℝ) := (fun t : ℝ => (t, -(3 / 16 : ℝ))) '' Set.Ico x_L 0
          let F_L : Set (ℝ × ℝ) := (A₁ ∪ A₂) ∪ A₃
          have hx_FL : x ∈ F_L := by
            rw [polyEdgeSet2D, Set.mem_iUnion] at hxEdgeL
            rcases hxEdgeL with ⟨i, hxi⟩
            rcases eq_or_ne i.val 0 with hi0 | hi0
            · have hm1 : (i.val + 1) % Q_L.length = 1 := by
                rw [hi0]; exact Nat.mod_eq_of_lt (by omega)
              have hp1 : Q_L[i.val]'i.isLt = (x_L, 3 / 16) := by
                have : Q_L[i.val]'i.isLt = Q_L[0]'(by omega) := by congr 1
                rw [this]; rfl
              have hp2 : Q_L[(i.val + 1) % Q_L.length]'(Nat.mod_lt (i.val + 1) (by omega)) = (x_L, -(3 / 16)) := by
                have : Q_L[(i.val + 1) % Q_L.length]'(Nat.mod_lt (i.val + 1) (by omega)) = Q_L[1]'(by omega) := by congr 1
                rw [this]; rfl
              rw [hp1, hp2] at hxi
              rcases hxi with ⟨u, v, hu, hv, huv, rfl⟩
              left; right
              refine ⟨u * (3 / 16) + v * (-(3 / 16)), ⟨by nlinarith, by nlinarith⟩, ?_⟩
              ext <;> dsimp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
                smul_eq_mul] <;> nlinarith
            · rcases eq_or_ne i.val 1 with hi1 | hi1
              · have hm2 : (i.val + 1) % Q_L.length = 2 := by
                  rw [hi1]; exact Nat.mod_eq_of_lt (by omega)
                have hp1 : Q_L[i.val]'i.isLt = (x_L, -(3 / 16)) := by
                  have : Q_L[i.val]'i.isLt = Q_L[1]'(by omega) := by congr 1
                  rw [this]; rfl
                have hp2 : Q_L[(i.val + 1) % Q_L.length]'(Nat.mod_lt (i.val + 1) (by omega)) = (0, -(3 / 16)) := by
                  have : Q_L[(i.val + 1) % Q_L.length]'(Nat.mod_lt (i.val + 1) (by omega)) = Q_L[2]'(by omega) := by congr 1
                  rw [this, hQL_c 2 (by omega) (by omega), hC0 (by omega)]
                rw [hp1, hp2] at hxi
                rcases hxi with ⟨u, v, hu, hv, huv, hq⟩
                have hx1_le0 : x.1 ≤ 0 := by
                  have := congrArg Prod.fst hq
                  dsimp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at this
                  nlinarith
                have hx1_ge : x_L ≤ x.1 := by
                  have := congrArg Prod.fst hq
                  dsimp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at this
                  nlinarith
                have hx2_eq : x.2 = -(3 / 16) := by
                  have := congrArg Prod.snd hq
                  dsimp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at this
                  nlinarith
                have hx1_lt0 : x.1 < 0 := lt_of_le_of_ne hx1_le0 (fun h0 =>
                  hx_ne_bot (Prod.ext h0 hx2_eq))
                right
                exact ⟨x.1, ⟨hx1_ge, hx1_lt0⟩, Prod.ext rfl hx2_eq.symm⟩
              · rcases eq_or_ne i.val (m + 2) with hiL | hiL
                · have hm0 : (i.val + 1) % Q_L.length = 0 := by
                    rw [hiL, hLenL, Nat.mod_self]
                  have hp1 : Q_L[i.val]'i.isLt = (0, 3 / 16) := by
                    rw [hQL_c i.val i.isLt (by omega)]
                    have hIdx : C[i.val - 2]'(by omega) = C[C.length - 1]'(by omega) := by
                      congr 1; omega
                    rw [hIdx, hCL (by omega)]
                  have hp2 : Q_L[(i.val + 1) % Q_L.length]'(Nat.mod_lt (i.val + 1) (by omega)) = (x_L, 3 / 16) := by
                    have : Q_L[(i.val + 1) % Q_L.length]'(Nat.mod_lt (i.val + 1) (by omega)) = Q_L[0]'(by omega) := by congr 1
                    rw [this]; rfl
                  rw [hp1, hp2] at hxi
                  rcases hxi with ⟨u, v, hu, hv, huv, hq⟩
                  have hx1_le0 : x.1 ≤ 0 := by
                    have := congrArg Prod.fst hq
                    dsimp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at this
                    nlinarith
                  have hx1_ge : x_L ≤ x.1 := by
                    have := congrArg Prod.fst hq
                    dsimp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at this
                    nlinarith
                  have hx2_eq : x.2 = 3 / 16 := by
                    have := congrArg Prod.snd hq
                    dsimp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at this
                    nlinarith
                  have hx1_lt0 : x.1 < 0 := lt_of_le_of_ne hx1_le0 (fun h0 =>
                    hx_ne_top (Prod.ext h0 hx2_eq))
                  left; left
                  exact ⟨x.1, ⟨hx1_ge, hx1_lt0⟩, Prod.ext rfl hx2_eq.symm⟩
                · 
                  exfalso; apply hxNotC
                  rw [polyChainSet2D, Set.mem_iUnion]
                  let k := i.val - 2
                  refine ⟨⟨k, by omega⟩, ?_⟩
                  have hmNext : (i.val + 1) % Q_L.length = i.val + 1 :=
                    Nat.mod_eq_of_lt (by omega)
                  have hp1 : Q_L[i.val]'i.isLt = C[k]'(by omega) := hQL_c i.val i.isLt (by omega)
                  have hp2 : Q_L[(i.val + 1) % Q_L.length]'(Nat.mod_lt (i.val + 1) (by omega)) = C[k + 1]'(by omega) := by
                    have hN : Q_L[(i.val + 1) % Q_L.length]'(Nat.mod_lt (i.val + 1) (by omega)) = Q_L[i.val + 1]'(by omega) := by
                      congr 1
                    rw [hN, hQL_c (i.val + 1) (by omega) (by omega)]; congr 1; omega
                  rwa [hp1, hp2] at hxi
          have hPre_A1 : IsPreconnected A₁ :=
            isPreconnected_Ico.image _ (by fun_prop)
          have hPre_A2 : IsPreconnected A₂ :=
            isPreconnected_Icc.image _ (by fun_prop)
          have hPre_A3 : IsPreconnected A₃ :=
            isPreconnected_Ico.image _ (by fun_prop)
          have hPre_A12 : IsPreconnected (A₁ ∪ A₂) :=
            hPre_A1.union (x_L, 3 / 16) ⟨x_L, ⟨le_rfl, hxL_neg⟩, rfl⟩
              ⟨3 / 16, ⟨by norm_num, le_rfl⟩, rfl⟩ hPre_A2
          have hPre_FL : IsPreconnected F_L :=
            hPre_A12.union (x_L, -(3 / 16))
              (Or.inr ⟨-(3 / 16), ⟨le_rfl, by norm_num⟩, rfl⟩)
              ⟨x_L, ⟨le_rfl, hxL_neg⟩, rfl⟩ hPre_A3
          have hFL_coords : ∀ q ∈ F_L,
              q.1 < 0 ∧ (q.1 = x_L ∨ q.2 = 3 / 16 ∨ q.2 = -(3 / 16)) := by
            rintro q ((⟨t, ht, rfl⟩ | ⟨s, _, rfl⟩) | ⟨t, ht, rfl⟩)
            · exact ⟨ht.2, Or.inr (Or.inl rfl)⟩
            · exact ⟨hxL_neg, Or.inl rfl⟩
            · exact ⟨ht.2, Or.inr (Or.inr rfl)⟩
          have hDisj_FL : Disjoint F_L (polyEdgeSet2D Q_R) := by
            rw [Set.disjoint_left]
            intro q hqF hqR
            obtain ⟨hq_neg, hq_cases⟩ := hFL_coords q hqF
            rw [polyEdgeSet2D, Set.mem_iUnion] at hqR
            rcases hqR with ⟨j, hqj⟩
            rcases eq_or_ne j.val 0 with hj0 | hj0
            · have hm1 : (j.val + 1) % Q_R.length = 1 := by
                rw [hj0]; exact Nat.mod_eq_of_lt (by omega)
              have hp1 : Q_R[j.val]'j.isLt = (x_R, -(3 / 16)) := by
                have : Q_R[j.val]'j.isLt = Q_R[0]'(by omega) := by congr 1
                rw [this]; rfl
              have hp2 : Q_R[(j.val + 1) % Q_R.length]'(Nat.mod_lt (j.val + 1) (by omega)) = (x_R, 3 / 16) := by
                have : Q_R[(j.val + 1) % Q_R.length]'(Nat.mod_lt (j.val + 1) (by omega)) = Q_R[1]'(by omega) := by congr 1
                rw [this]; rfl
              rw [hp1, hp2] at hqj
              rcases hqj with ⟨u, v, _, _, huv, hEq⟩
              have := congrArg Prod.fst hEq
              dsimp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at this
              nlinarith
            · rcases eq_or_ne j.val 1 with hj1 | hj1
              · have hm2 : (j.val + 1) % Q_R.length = 2 := by
                  rw [hj1]; exact Nat.mod_eq_of_lt (by omega)
                have hp1 : Q_R[j.val]'j.isLt = (x_R, 3 / 16) := by
                  have : Q_R[j.val]'j.isLt = Q_R[1]'(by omega) := by congr 1
                  rw [this]; rfl
                have hp2 : Q_R[(j.val + 1) % Q_R.length]'(Nat.mod_lt (j.val + 1) (by omega)) = (0, 3 / 16) := by
                  have : Q_R[(j.val + 1) % Q_R.length]'(Nat.mod_lt (j.val + 1) (by omega)) = Q_R[2]'(by omega) := by congr 1
                  rw [this, hQR_c 2 (by omega) (by omega)]
                  have hIdx : C[m - (2 - 2)]'(by omega) = C[C.length - 1]'(by omega) := by congr 1
                  rw [hIdx, hCL (by omega)]
                rw [hp1, hp2] at hqj
                rcases hqj with ⟨u, v, hu, hv, huv, hEq⟩
                have := congrArg Prod.fst hEq
                dsimp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at this
                nlinarith
              · rcases eq_or_ne j.val (m + 2) with hjL | hjL
                · have hm0 : (j.val + 1) % Q_R.length = 0 := by
                    rw [hjL, hLenR, Nat.mod_self]
                  have hp1 : Q_R[j.val]'j.isLt = (0, -(3 / 16)) := by
                    rw [hQR_c j.val j.isLt (by omega)]
                    have hIdx : C[m - (j.val - 2)]'(by omega) = C[0]'(by omega) := by
                      congr 1; omega
                    rw [hIdx, hC0 (by omega)]
                  have hp2 : Q_R[(j.val + 1) % Q_R.length]'(Nat.mod_lt (j.val + 1) (by omega)) = (x_R, -(3 / 16)) := by
                    have : Q_R[(j.val + 1) % Q_R.length]'(Nat.mod_lt (j.val + 1) (by omega)) = Q_R[0]'(by omega) := by congr 1
                    rw [this]; rfl
                  rw [hp1, hp2] at hqj
                  rcases hqj with ⟨u, v, hu, hv, huv, hEq⟩
                  have := congrArg Prod.fst hEq
                  dsimp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at this
                  nlinarith
                · 
                  let s := j.val - 2
                  have hmNext : (j.val + 1) % Q_R.length = j.val + 1 :=
                    Nat.mod_eq_of_lt (by omega)
                  have hp1 : Q_R[j.val]'j.isLt = C[m - s]'(by omega) :=
                    hQR_c j.val j.isLt (by omega)
                  have hp2 : Q_R[(j.val + 1) % Q_R.length]'(Nat.mod_lt (j.val + 1) (by omega)) = C[m - 1 - s]'(by omega) := by
                    have hN : Q_R[(j.val + 1) % Q_R.length]'(Nat.mod_lt (j.val + 1) (by omega)) = Q_R[j.val + 1]'(by omega) := by
                      congr 1
                    rw [hN, hQR_c (j.val + 1) (by omega) (by omega)]; congr 1; omega
                  rw [hp1, hp2, segment_symm] at hqj
                  have hk_idx : (m - 1 - s) + 1 < C.length := by omega
                  have hp_idx : C[m - s]'(by omega) = C[(m - 1 - s) + 1]'hk_idx := by
                    congr 1; omega
                  rw [hp_idx] at hqj
                  obtain ⟨hq_gtL, _, _, hq_bot, hq_top⟩ :=
                    hChainSegProps hC (m - 1 - s) hk_idx q hqj
                  rcases hq_cases with hEqL | hEqTop | hEqBot
                  · linarith
                  · have h0 := (hq_top hEqTop).2
                    rw [h0] at hq_neg; norm_num at hq_neg
                  · have h0 := (hq_bot hEqBot).2
                    rw [h0] at hq_neg; norm_num at hq_neg
          let q₀ : ℝ × ℝ := (x_L, 3 / 16)
          have hq₀_FL : q₀ ∈ F_L := Or.inl (Or.inl ⟨x_L, ⟨le_rfl, hxL_neg⟩, rfl⟩)
          have hSum_q₀ : wRay Q_L q₀ + wRay Q_R q₀ = 0 := by
            rw [hwRaySum q₀, if_neg]
            intro h; dsimp only [q₀] at h; linarith [h.2.2.2]
          have hwR_q₀ : wRay Q_R q₀ = 0 := by
            rcases hwL_01 q₀ with h1 | h1 <;> rcases hwR_01 q₀ with h2 | h2 <;> omega
          have hwR_x : wRay Q_R x = 0 := by
            rw [hW_const Q_R hSimp_R.1 F_L hPre_FL hDisj_FL x hx_FL q₀ hq₀_FL, hwR_q₀]
          have hxNotEdgeR : x ∉ polyEdgeSet2D Q_R :=
            Set.disjoint_left.mp hDisj_FL hx_FL
          rcases hxR with hxEdgeR | hwRx1
          · exact hxNotEdgeR hxEdgeR
          · omega
        · by_cases hxEdgeR : x ∈ polyEdgeSet2D Q_R
          · 
            let B₁ : Set (ℝ × ℝ) := (fun t : ℝ => (t, (3 / 16 : ℝ))) '' Set.Ioc 0 x_R
            let B₂ : Set (ℝ × ℝ) := (fun s : ℝ => (x_R, s)) '' Set.Icc (-(3 / 16 : ℝ)) (3 / 16)
            let B₃ : Set (ℝ × ℝ) := (fun t : ℝ => (t, -(3 / 16 : ℝ))) '' Set.Ioc 0 x_R
            let F_R : Set (ℝ × ℝ) := (B₁ ∪ B₂) ∪ B₃
            have hx_FR : x ∈ F_R := by
              rw [polyEdgeSet2D, Set.mem_iUnion] at hxEdgeR
              rcases hxEdgeR with ⟨j, hxj⟩
              rcases eq_or_ne j.val 0 with hj0 | hj0
              · have hm1 : (j.val + 1) % Q_R.length = 1 := by
                  rw [hj0]; exact Nat.mod_eq_of_lt (by omega)
                have hp1 : Q_R[j.val]'j.isLt = (x_R, -(3 / 16)) := by
                  have : Q_R[j.val]'j.isLt = Q_R[0]'(by omega) := by congr 1
                  rw [this]; rfl
                have hp2 : Q_R[(j.val + 1) % Q_R.length]'(Nat.mod_lt (j.val + 1) (by omega)) = (x_R, 3 / 16) := by
                  have : Q_R[(j.val + 1) % Q_R.length]'(Nat.mod_lt (j.val + 1) (by omega)) = Q_R[1]'(by omega) := by congr 1
                  rw [this]; rfl
                rw [hp1, hp2] at hxj
                rcases hxj with ⟨u, v, hu, hv, huv, rfl⟩
                left; right
                refine ⟨u * (-(3 / 16)) + v * (3 / 16), ⟨by nlinarith, by nlinarith⟩, ?_⟩
                ext <;> dsimp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
                  smul_eq_mul] <;> nlinarith
              · rcases eq_or_ne j.val 1 with hj1 | hj1
                · have hm2 : (j.val + 1) % Q_R.length = 2 := by
                    rw [hj1]; exact Nat.mod_eq_of_lt (by omega)
                  have hp1 : Q_R[j.val]'j.isLt = (x_R, 3 / 16) := by
                    have : Q_R[j.val]'j.isLt = Q_R[1]'(by omega) := by congr 1
                    rw [this]; rfl
                  have hp2 : Q_R[(j.val + 1) % Q_R.length]'(Nat.mod_lt (j.val + 1) (by omega)) = (0, 3 / 16) := by
                    have : Q_R[(j.val + 1) % Q_R.length]'(Nat.mod_lt (j.val + 1) (by omega)) = Q_R[2]'(by omega) := by congr 1
                    rw [this, hQR_c 2 (by omega) (by omega)]
                    have hIdx : C[m - (2 - 2)]'(by omega) = C[C.length - 1]'(by omega) := by
                      congr 1
                    rw [hIdx, hCL (by omega)]
                  rw [hp1, hp2] at hxj
                  rcases hxj with ⟨u, v, hu, hv, huv, hq⟩
                  have hx1_ge0 : 0 ≤ x.1 := by
                    have := congrArg Prod.fst hq
                    dsimp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at this
                    nlinarith
                  have hx1_le : x.1 ≤ x_R := by
                    have := congrArg Prod.fst hq
                    dsimp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at this
                    nlinarith
                  have hx2_eq : x.2 = 3 / 16 := by
                    have := congrArg Prod.snd hq
                    dsimp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at this
                    nlinarith
                  have hx1_gt0 : 0 < x.1 := lt_of_le_of_ne hx1_ge0 (fun h0 =>
                    hx_ne_top (Prod.ext h0.symm hx2_eq))
                  left; left
                  exact ⟨x.1, ⟨hx1_gt0, hx1_le⟩, Prod.ext rfl hx2_eq.symm⟩
                · rcases eq_or_ne j.val (m + 2) with hjL | hjL
                  · have hm0 : (j.val + 1) % Q_R.length = 0 := by
                      rw [hjL, hLenR, Nat.mod_self]
                    have hp1 : Q_R[j.val]'j.isLt = (0, -(3 / 16)) := by
                      rw [hQR_c j.val j.isLt (by omega)]
                      have hIdx : C[m - (j.val - 2)]'(by omega) = C[0]'(by omega) := by
                        congr 1; omega
                      rw [hIdx, hC0 (by omega)]
                    have hp2 : Q_R[(j.val + 1) % Q_R.length]'(Nat.mod_lt (j.val + 1) (by omega)) = (x_R, -(3 / 16)) := by
                      have : Q_R[(j.val + 1) % Q_R.length]'(Nat.mod_lt (j.val + 1) (by omega)) = Q_R[0]'(by omega) := by congr 1
                      rw [this]; rfl
                    rw [hp1, hp2] at hxj
                    rcases hxj with ⟨u, v, hu, hv, huv, hq⟩
                    have hx1_ge0 : 0 ≤ x.1 := by
                      have := congrArg Prod.fst hq
                      dsimp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at this
                      nlinarith
                    have hx1_le : x.1 ≤ x_R := by
                      have := congrArg Prod.fst hq
                      dsimp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at this
                      nlinarith
                    have hx2_eq : x.2 = -(3 / 16) := by
                      have := congrArg Prod.snd hq
                      dsimp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at this
                      nlinarith
                    have hx1_gt0 : 0 < x.1 := lt_of_le_of_ne hx1_ge0 (fun h0 =>
                      hx_ne_bot (Prod.ext h0.symm hx2_eq))
                    right
                    exact ⟨x.1, ⟨hx1_gt0, hx1_le⟩, Prod.ext rfl hx2_eq.symm⟩
                  · exfalso; apply hxNotC
                    rw [polyChainSet2D, Set.mem_iUnion]
                    let s := j.val - 2
                    refine ⟨⟨m - 1 - s, by omega⟩, ?_⟩
                    have hmNext : (j.val + 1) % Q_R.length = j.val + 1 :=
                      Nat.mod_eq_of_lt (by omega)
                    have hp1 : Q_R[j.val]'j.isLt = C[(m - 1 - s) + 1]'(by omega) := by
                      rw [hQR_c j.val j.isLt (by omega)]; congr 1; omega
                    have hp2 : Q_R[(j.val + 1) % Q_R.length]'(Nat.mod_lt (j.val + 1) (by omega)) = C[m - 1 - s]'(by omega) := by
                      have hN : Q_R[(j.val + 1) % Q_R.length]'(Nat.mod_lt (j.val + 1) (by omega)) = Q_R[j.val + 1]'(by omega) := by
                        congr 1
                      rw [hN, hQR_c (j.val + 1) (by omega) (by omega)]; congr 1; omega
                    rw [hp1, hp2, segment_symm] at hxj
                    exact hxj
            have hPre_B1 : IsPreconnected B₁ :=
              isPreconnected_Ioc.image _ (by fun_prop)
            have hPre_B2 : IsPreconnected B₂ :=
              isPreconnected_Icc.image _ (by fun_prop)
            have hPre_B3 : IsPreconnected B₃ :=
              isPreconnected_Ioc.image _ (by fun_prop)
            have hPre_B12 : IsPreconnected (B₁ ∪ B₂) :=
              hPre_B1.union (x_R, 3 / 16) ⟨x_R, ⟨hxR_pos, le_rfl⟩, rfl⟩
                ⟨3 / 16, ⟨by norm_num, le_rfl⟩, rfl⟩ hPre_B2
            have hPre_FR : IsPreconnected F_R :=
              hPre_B12.union (x_R, -(3 / 16))
                (Or.inr ⟨-(3 / 16), ⟨le_rfl, by norm_num⟩, rfl⟩)
                ⟨x_R, ⟨hxR_pos, le_rfl⟩, rfl⟩ hPre_B3
            have hFR_coords : ∀ q ∈ F_R,
                0 < q.1 ∧ (q.1 = x_R ∨ q.2 = 3 / 16 ∨ q.2 = -(3 / 16)) := by
              rintro q ((⟨t, ht, rfl⟩ | ⟨s, _, rfl⟩) | ⟨t, ht, rfl⟩)
              · exact ⟨ht.1, Or.inr (Or.inl rfl)⟩
              · exact ⟨hxR_pos, Or.inl rfl⟩
              · exact ⟨ht.1, Or.inr (Or.inr rfl)⟩
            have hDisj_FR : Disjoint F_R (polyEdgeSet2D Q_L) := by
              rw [Set.disjoint_left]
              intro q hqF hqL
              obtain ⟨hq_pos, hq_cases⟩ := hFR_coords q hqF
              rw [polyEdgeSet2D, Set.mem_iUnion] at hqL
              rcases hqL with ⟨i, hqi⟩
              rcases eq_or_ne i.val 0 with hi0 | hi0
              · have hm1 : (i.val + 1) % Q_L.length = 1 := by
                  rw [hi0]; exact Nat.mod_eq_of_lt (by omega)
                have hp1 : Q_L[i.val]'i.isLt = (x_L, 3 / 16) := by
                  have : Q_L[i.val]'i.isLt = Q_L[0]'(by omega) := by congr 1
                  rw [this]; rfl
                have hp2 : Q_L[(i.val + 1) % Q_L.length]'(Nat.mod_lt (i.val + 1) (by omega)) = (x_L, -(3 / 16)) := by
                  have : Q_L[(i.val + 1) % Q_L.length]'(Nat.mod_lt (i.val + 1) (by omega)) = Q_L[1]'(by omega) := by congr 1
                  rw [this]; rfl
                rw [hp1, hp2] at hqi
                rcases hqi with ⟨u, v, _, _, huv, hEq⟩
                have := congrArg Prod.fst hEq
                dsimp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at this
                nlinarith
              · rcases eq_or_ne i.val 1 with hi1 | hi1
                · have hm2 : (i.val + 1) % Q_L.length = 2 := by
                    rw [hi1]; exact Nat.mod_eq_of_lt (by omega)
                  have hp1 : Q_L[i.val]'i.isLt = (x_L, -(3 / 16)) := by
                    have : Q_L[i.val]'i.isLt = Q_L[1]'(by omega) := by congr 1
                    rw [this]; rfl
                  have hp2 : Q_L[(i.val + 1) % Q_L.length]'(Nat.mod_lt (i.val + 1) (by omega)) = (0, -(3 / 16)) := by
                    have : Q_L[(i.val + 1) % Q_L.length]'(Nat.mod_lt (i.val + 1) (by omega)) = Q_L[2]'(by omega) := by congr 1
                    rw [this, hQL_c 2 (by omega) (by omega), hC0 (by omega)]
                  rw [hp1, hp2] at hqi
                  rcases hqi with ⟨u, v, hu, hv, huv, hEq⟩
                  have := congrArg Prod.fst hEq
                  dsimp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at this
                  nlinarith
                · rcases eq_or_ne i.val (m + 2) with hiL | hiL
                  · have hm0 : (i.val + 1) % Q_L.length = 0 := by
                      rw [hiL, hLenL, Nat.mod_self]
                    have hp1 : Q_L[i.val]'i.isLt = (0, 3 / 16) := by
                      rw [hQL_c i.val i.isLt (by omega)]
                      have hIdx : C[i.val - 2]'(by omega) = C[C.length - 1]'(by omega) := by
                        congr 1; omega
                      rw [hIdx, hCL (by omega)]
                    have hp2 : Q_L[(i.val + 1) % Q_L.length]'(Nat.mod_lt (i.val + 1) (by omega)) = (x_L, 3 / 16) := by
                      have : Q_L[(i.val + 1) % Q_L.length]'(Nat.mod_lt (i.val + 1) (by omega)) = Q_L[0]'(by omega) := by congr 1
                      rw [this]; rfl
                    rw [hp1, hp2] at hqi
                    rcases hqi with ⟨u, v, hu, hv, huv, hEq⟩
                    have := congrArg Prod.fst hEq
                    dsimp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at this
                    nlinarith
                  · let k := i.val - 2
                    have hmNext : (i.val + 1) % Q_L.length = i.val + 1 :=
                      Nat.mod_eq_of_lt (by omega)
                    have hp1 : Q_L[i.val]'i.isLt = C[k]'(by omega) :=
                      hQL_c i.val i.isLt (by omega)
                    have hp2 : Q_L[(i.val + 1) % Q_L.length]'(Nat.mod_lt (i.val + 1) (by omega)) = C[k + 1]'(by omega) := by
                      have hN : Q_L[(i.val + 1) % Q_L.length]'(Nat.mod_lt (i.val + 1) (by omega)) = Q_L[i.val + 1]'(by omega) := by
                        congr 1
                      rw [hN, hQL_c (i.val + 1) (by omega) (by omega)]; congr 1; omega
                    rw [hp1, hp2] at hqi
                    obtain ⟨_, hq_ltR, _, hq_bot, hq_top⟩ :=
                      hChainSegProps hC k (by omega) q hqi
                    rcases hq_cases with hEqR | hEqTop | hEqBot
                    · linarith
                    · have h0 := (hq_top hEqTop).2
                      rw [h0] at hq_pos; norm_num at hq_pos
                    · have h0 := (hq_bot hEqBot).2
                      rw [h0] at hq_pos; norm_num at hq_pos
            let q₁ : ℝ × ℝ := (x_R, 3 / 16)
            have hq₁_FR : q₁ ∈ F_R := Or.inl (Or.inl ⟨x_R, ⟨hxR_pos, le_rfl⟩, rfl⟩)
            have hSum_q₁ : wRay Q_L q₁ + wRay Q_R q₁ = 0 := by
              rw [hwRaySum q₁, if_neg]
              intro h; dsimp only [q₁] at h; linarith [h.2.1]
            have hwL_q₁ : wRay Q_L q₁ = 0 := by
              rcases hwL_01 q₁ with h1 | h1 <;> rcases hwR_01 q₁ with h2 | h2 <;> omega
            have hwL_x : wRay Q_L x = 0 := by
              rw [hW_const Q_L hSimp_L.1 F_R hPre_FR hDisj_FR x hx_FR q₁ hq₁_FR, hwL_q₁]
            rcases hxL with hxEdgeL' | hwLx1
            · exact hxEdgeL hxEdgeL'
            · omega
          · 
            have hw1 : wRay Q_L x = 1 := hxL.resolve_left hxEdgeL
            have hw2 : wRay Q_R x = 1 := hxR.resolve_left hxEdgeR
            have hSumLe1 : wRay Q_L x + wRay Q_R x ≤ 1 := by
              rw [hwRaySum x]; split_ifs <;> norm_num
            omega
      · 
        intro x hxC
        rw [polyChainSet2D, Set.mem_iUnion] at hxC
        rcases hxC with ⟨k, hxk⟩
        refine ⟨Or.inl ?_, Or.inl ?_⟩
        · rw [polyEdgeSet2D, Set.mem_iUnion]
          refine ⟨⟨k.val + 2, by omega⟩, ?_⟩
          have hmNext : (k.val + 2 + 1) % Q_L.length = k.val + 3 := Nat.mod_eq_of_lt (by omega)
          have hp1 : Q_L[k.val + 2]'(by omega) = C[k.val]'(by omega) := by
            rw [hQL_c (k.val + 2) (by omega) (by omega)]; congr 1
          have hp2 : Q_L[(k.val + 2 + 1) % Q_L.length]'(Nat.mod_lt _ (by omega)) =
              C[k.val + 1]'(by omega) := by
            have hN : Q_L[(k.val + 2 + 1) % Q_L.length]'(Nat.mod_lt _ (by omega)) =
                Q_L[k.val + 3]'(by omega) := by congr 1
            rw [hN, hQL_c (k.val + 3) (by omega) (by omega)]; congr 1
          rwa [hp1, hp2]
        · rw [polyEdgeSet2D, Set.mem_iUnion]
          let s := m - 1 - k.val
          refine ⟨⟨s + 2, by omega⟩, ?_⟩
          have hmNext : (s + 2 + 1) % Q_R.length = s + 3 := Nat.mod_eq_of_lt (by omega)
          have hp1 : Q_R[s + 2]'(by omega) = C[k.val + 1]'(by omega) := by
            rw [hQR_c (s + 2) (by omega) (by omega)]; congr 1; omega
          have hp2 : Q_R[(s + 2 + 1) % Q_R.length]'(Nat.mod_lt _ (by omega)) =
              C[k.val]'(by omega) := by
            have hN : Q_R[(s + 2 + 1) % Q_R.length]'(Nat.mod_lt _ (by omega)) =
                Q_R[s + 3]'(by omega) := by congr 1
            rw [hN, hQR_c (s + 3) (by omega) (by omega)]; congr 1; omega
          rw [hp1, hp2, segment_symm]
          exact hxk

    exact ⟨tris_L, tris_R, hPT_L, hPT_R, hCl_L, hCl_R, hUnion, hInter⟩

  
  
  
  refine ⟨x_L, x_R, hxL_lo, hxL_neg, hxR_pos, hxR_hi, ?_⟩
  dsimp only
  intro C hC_mem
  have hSpan_C : SpanChain x_L x_R C := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC_mem
    rcases hC_mem with rfl | rfl
    · exact hSpan_V
    · exact hSpan_Z
  have hSimp_L : IsSimplePoly2D (zcsLeftPoly2D x_L C) := hLeftSimple hSpan_C
  have hSimp_R : IsSimplePoly2D (zcsRightPoly2D x_R C) := hRightSimple hSpan_C
  obtain ⟨tris_L, tris_R, hPT_L, hPT_R, hCl_L, hCl_R, hUnion, hInter⟩ :=
    hSplitCore C hSpan_C hSimp_L hSimp_R
  exact ⟨tris_L, tris_R, hSimp_L, hSimp_R, hPT_L, hPT_R, hCl_L, hCl_R, hUnion, hInter⟩


theorem parabola_prism_pair_and_rect_align_homeo : PAOpenAndSubPartitionProp →
    MeistersParabolaProp →
    ∀ (x_L x_R : ℝ) (C₁ C₂ : List (ℝ × ℝ))
      (tris_L1 tris_R1 tris_L2 tris_R2 : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
      x_L < 0 →
      0 < x_R →
      2 ≤ C₁.length →
      C₁.length = C₂.length →
      (∀ (h10 : 0 < C₁.length) (h1L : C₁.length - 1 < C₁.length)
         (h20 : 0 < C₂.length) (h2L : C₂.length - 1 < C₂.length),
        C₁[0]'h10 = (0, -(3 / 16)) ∧
        C₁[C₁.length - 1]'h1L = (0, 3 / 16) ∧
        C₂[0]'h20 = (0, -(3 / 16)) ∧
        C₂[C₂.length - 1]'h2L = (0, 3 / 16)) →
      IsSimplePoly2D (zcsLeftPoly2D x_L C₁) →
      IsSimplePoly2D (zcsRightPoly2D x_R C₁) →
      IsSimplePoly2D (zcsLeftPoly2D x_L C₂) →
      IsSimplePoly2D (zcsRightPoly2D x_R C₂) →
      PolyTriangulationData (zcsLeftPoly2D x_L C₁) 1 tris_L1 →
      PolyTriangulationData (zcsRightPoly2D x_R C₁) 1 tris_R1 →
      PolyTriangulationData (zcsLeftPoly2D x_L C₂) 1 tris_L2 →
      PolyTriangulationData (zcsRightPoly2D x_R C₂) 1 tris_R2 →
      IsClosed (filledPoly2D (zcsLeftPoly2D x_L C₁)) →
      IsClosed (filledPoly2D (zcsRightPoly2D x_R C₁)) →
      IsClosed (filledPoly2D (zcsLeftPoly2D x_L C₂)) →
      IsClosed (filledPoly2D (zcsRightPoly2D x_R C₂)) →
      filledPoly2D (zcsLeftPoly2D x_L C₁) ∪ filledPoly2D (zcsRightPoly2D x_R C₁) =
        zcsRect2D x_L x_R →
      filledPoly2D (zcsLeftPoly2D x_L C₂) ∪ filledPoly2D (zcsRightPoly2D x_R C₂) =
        zcsRect2D x_L x_R →
      filledPoly2D (zcsLeftPoly2D x_L C₁) ∩ filledPoly2D (zcsRightPoly2D x_R C₁) =
        polyChainSet2D C₁ →
      filledPoly2D (zcsLeftPoly2D x_L C₂) ∩ filledPoly2D (zcsRightPoly2D x_R C₂) =
        polyChainSet2D C₂ →
      ∃ ψ_align ψ_align_inv : ℝ × ℝ → ℝ × ℝ,
        IsPLHomeoOn (stripSlab3 x_L x_R) (stripSlab3 x_L x_R)
          (liftStrip2D ψ_align) (liftStrip2D ψ_align_inv) ∧
        (∀ u ∈ zcsRectBdry2D x_L x_R, ψ_align u = u ∧ ψ_align_inv u = u) ∧
        (∀ (k : ℕ) (hk₁ : k + 1 < C₁.length) (hk₂ : k + 1 < C₂.length),
          ∀ α ∈ Set.Icc (0 : ℝ) 1,
            ψ_align ((1 - α) • (C₁[k]'(Nat.lt_of_succ_lt hk₁)) + α • (C₁[k + 1]'hk₁)) =
              (1 - α) • (C₂[k]'(Nat.lt_of_succ_lt hk₂)) + α • (C₂[k + 1]'hk₂)) :=
by
  classical
  intro hPAOpen hMeisters x_L x_R C₁ C₂ tris_L1 tris_R1 tris_L2 tris_R2
    hxL hxR hLen2 hLenEq hEnds
    hSimp_L1 hSimp_R1 hSimp_L2 hSimp_R2
    hTri_L1 hTri_R1 hTri_L2 hTri_R2
    hCl_L1 hCl_R1 hCl_L2 hCl_R2
    hUnion1 hUnion2 hInter1 hInter2

  let edgeAffProp : List (ℝ × ℝ) → List (ℝ × ℝ) → (ℝ × ℝ → ℝ × ℝ) → Prop :=
    fun P₁ P₂ ψ =>
      ∀ (i : Fin P₁.length) (hi₂ : i.val < P₂.length) (hj₂ : (i.val + 1) % P₁.length < P₂.length),
        ∀ α ∈ Set.Icc (0 : ℝ) 1,
          ψ ((1 - α) • (P₁[i.val]'i.isLt) +
              α • (P₁[(i.val + 1) % P₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) =
            (1 - α) • (P₂[i.val]'hi₂) + α • (P₂[(i.val + 1) % P₁.length]'hj₂)

  have hR3_ext : ∀ {x y : R3}, x 0 = y 0 → x 1 = y 1 → x 2 = y 2 → x = y := by
    intro x y h0 h1 h2
    ext i; fin_cases i <;> assumption
  have hInner3 : ∀ n x : R3, inner ℝ n x = n 0 * x 0 + n 1 * x 1 + n 2 * x 2 := by
    intro n x
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial]
    change x 0 * n 0 + x 1 * n 1 + x 2 * n 2 = n 0 * x 0 + n 1 * x 1 + n 2 * x 2
    ring
  have hContCoord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hContSlice : ∀ z : ℝ, Continuous (fun q : ℝ × ℝ => BraidClosure.mkR3 q.1 q.2 z) := by
    intro z
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> dsimp [BraidClosure.mkR3]
    · exact continuous_fst
    · exact continuous_snd
    · exact continuous_const
  have hGetCongr : ∀ (L : List (ℝ × ℝ)) {a b : ℕ} (ha : a < L.length) (hb : b < L.length),
      a = b → L[a]'ha = L[b]'hb := by
    intro L a b ha hb h
    subst h
    rfl

  
  
  
  have hTriPrism : ∀ u : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      0 < det2D (u.2.1 - u.1) (u.2.2 - u.1) →
      interior (triHull2D u) = triInt2D u ∧
      polyCellSet (zcsTriPrismCell3 u) = zcsPrism3D (triHull2D u) ∧
      (interior (polyCellSet (zcsTriPrismCell3 u))).Nonempty ∧
      (∀ x ∈ interior (polyCellSet (zcsTriPrismCell3 u)), (x 0, x 1) ∈ triInt2D u) ∧
      ((1 / 3 : ℝ) • u.1 + (1 / 3 : ℝ) • u.2.1 + (1 / 3 : ℝ) • u.2.2) ∈ triInt2D u := by
    intro u hD
    let a := u.1
    let b := u.2.1
    let c := u.2.2
    let D := det2D (b - a) (c - a)
    have hD_pos : 0 < D := hD
    have hD_ne : D ≠ 0 := ne_of_gt hD_pos
    let β_u : ℝ × ℝ → ℝ := fun q => det2D (q - a) (c - a) / D
    let γ_u : ℝ × ℝ → ℝ := fun q => det2D (b - a) (q - a) / D
    let α_u : ℝ × ℝ → ℝ := fun q => 1 - β_u q - γ_u q
    have hRecons : ∀ q : ℝ × ℝ, α_u q • a + β_u q • b + γ_u q • c = q := by
      intro q
      refine Prod.ext ?_ ?_
      · dsimp only [α_u, β_u, γ_u, Prod.smul_fst, Prod.fst_add, smul_eq_mul]
        field_simp [hD_ne]
        dsimp only [D, det2D, a, b, c, Prod.fst_sub, Prod.snd_sub]
        ring
      · dsimp only [α_u, β_u, γ_u, Prod.smul_snd, Prod.snd_add, smul_eq_mul]
        field_simp [hD_ne]
        dsimp only [D, det2D, a, b, c, Prod.fst_sub, Prod.snd_sub]
        ring
    have hUniq : ∀ (w₀ w₁ w₂ : ℝ), w₀ + w₁ + w₂ = 1 →
        let p := w₀ • a + w₁ • b + w₂ • c
        α_u p = w₀ ∧ β_u p = w₁ ∧ γ_u p = w₂ := by
      intro w₀ w₁ w₂ hw p
      have hw₀ : w₀ = 1 - w₁ - w₂ := by linarith
      have hβ : β_u p = w₁ := by
        dsimp only [β_u, p]
        field_simp [hD_ne]
        dsimp only [D, det2D, a, b, c, Prod.smul_fst, Prod.smul_snd,
          Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
        rw [hw₀]
        ring
      have hγ : γ_u p = w₂ := by
        dsimp only [γ_u, p]
        field_simp [hD_ne]
        dsimp only [D, det2D, a, b, c, Prod.smul_fst, Prod.smul_snd,
          Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
        rw [hw₀]
        ring
      exact ⟨by dsimp only [α_u]; rw [hβ, hγ]; linarith, hβ, hγ⟩
    have hHullIff : ∀ q : ℝ × ℝ,
        q ∈ triHull2D u ↔ 0 ≤ α_u q ∧ 0 ≤ β_u q ∧ 0 ≤ γ_u q := by
      have hConvBary : Convex ℝ {q : ℝ × ℝ | 0 ≤ α_u q ∧ 0 ≤ β_u q ∧ 0 ≤ γ_u q} := by
        intro x hx y hy s t hs ht hst
        have hs_eq : s = 1 - t := by linarith
        have hβ_aff : β_u (s • x + t • y) = s * β_u x + t * β_u y := by
          dsimp only [β_u, det2D, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
            Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
          rw [hs_eq]
          field_simp [hD_ne]
          ring
        have hγ_aff : γ_u (s • x + t • y) = s * γ_u x + t * γ_u y := by
          dsimp only [γ_u, det2D, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
            Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
          rw [hs_eq]
          field_simp [hD_ne]
          ring
        have hα_aff : α_u (s • x + t • y) = s * α_u x + t * α_u y := by
          dsimp only [α_u]
          rw [hβ_aff, hγ_aff, hs_eq]
          ring
        refine ⟨?_, ?_, ?_⟩
        · rw [hα_aff]; exact add_nonneg (mul_nonneg hs hx.1) (mul_nonneg ht hy.1)
        · rw [hβ_aff]; exact add_nonneg (mul_nonneg hs hx.2.1) (mul_nonneg ht hy.2.1)
        · rw [hγ_aff]; exact add_nonneg (mul_nonneg hs hx.2.2) (mul_nonneg ht hy.2.2)
      have hSubBary : triHull2D u ⊆ {q : ℝ × ℝ | 0 ≤ α_u q ∧ 0 ≤ β_u q ∧ 0 ≤ γ_u q} := by
        refine convexHull_min ?_ hConvBary
        rintro q (rfl | rfl | rfl)
        · have h := hUniq 1 0 0 (by norm_num)
          have hp : (1 : ℝ) • a + (0 : ℝ) • b + (0 : ℝ) • c = a := by simp
          rw [hp] at h
          exact ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2]⟩
        · have h := hUniq 0 1 0 (by norm_num)
          have hp : (0 : ℝ) • a + (1 : ℝ) • b + (0 : ℝ) • c = b := by simp
          rw [hp] at h
          exact ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2]⟩
        · have h := hUniq 0 0 1 (by norm_num)
          have hp : (0 : ℝ) • a + (0 : ℝ) • b + (1 : ℝ) • c = c := by simp
          rw [hp] at h
          exact ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2]⟩
      intro q
      constructor
      · exact fun hq => hSubBary hq
      · rintro ⟨hw₀, hw₁, hw₂⟩
        have ha_mem : a ∈ triHull2D u := subset_convexHull ℝ _ (by simp [a])
        have hb_mem : b ∈ triHull2D u := subset_convexHull ℝ _ (by simp [b])
        have hc_mem : c ∈ triHull2D u := subset_convexHull ℝ _ (by simp [c])
        have hConvHull : Convex ℝ (triHull2D u) := convex_convexHull ℝ _
        have hsum1 : α_u q + (β_u q + γ_u q) = 1 := by dsimp only [α_u]; ring
        by_cases h0 : β_u q + γ_u q = 0
        · have hβ0 : β_u q = 0 := by linarith
          have hγ0 : γ_u q = 0 := by linarith
          have hα1 : α_u q = 1 := by linarith
          have hq_eq : q = a := by
            rw [← hRecons q, hα1, hβ0, hγ0]
            simp
          rwa [hq_eq]
        · have hpos : 0 < β_u q + γ_u q := lt_of_le_of_ne (by linarith) (Ne.symm h0)
          have hne : β_u q + γ_u q ≠ 0 := ne_of_gt hpos
          let p₂₃ : ℝ × ℝ := (β_u q / (β_u q + γ_u q)) • b + (γ_u q / (β_u q + γ_u q)) • c
          have hp₂₃ : p₂₃ ∈ triHull2D u :=
            hConvHull hb_mem hc_mem (div_nonneg hw₁ (le_of_lt hpos))
              (div_nonneg hw₂ (le_of_lt hpos)) (by field_simp [hne])
          have hq_eq : q = α_u q • a + (β_u q + γ_u q) • p₂₃ := by
            nth_rw 1 [← hRecons q]
            refine Prod.ext ?_ ?_
            · dsimp only [p₂₃, Prod.smul_fst, Prod.fst_add, smul_eq_mul]
              field_simp [hne]
              ring
            · dsimp only [p₂₃, Prod.smul_snd, Prod.snd_add, smul_eq_mul]
              field_simp [hne]
              ring
          rw [hq_eq]
          exact hConvHull ha_mem hp₂₃ hw₀ (le_of_lt hpos) hsum1
    have hIntIff : ∀ q : ℝ × ℝ,
        q ∈ triInt2D u ↔ 0 < α_u q ∧ 0 < β_u q ∧ 0 < γ_u q := by
      intro q
      constructor
      · rintro ⟨hq_hull, hq_nedge⟩
        obtain ⟨hα, hβ, hγ⟩ := (hHullIff q).mp hq_hull
        refine ⟨?_, ?_, ?_⟩
        · rcases lt_or_eq_of_le hα with hlt | heq
          · exact hlt
          · exfalso
            apply hq_nedge
            left; right
            refine ⟨β_u q, γ_u q, hβ, hγ, by dsimp [α_u] at heq; linarith, ?_⟩
            have hr := hRecons q
            rw [← heq] at hr
            simpa using hr
        · rcases lt_or_eq_of_le hβ with hlt | heq
          · exact hlt
          · exfalso
            apply hq_nedge
            right
            refine ⟨γ_u q, α_u q, hγ, hα, by dsimp [α_u]; linarith, ?_⟩
            have hr := hRecons q
            rw [← heq] at hr
            refine Prod.ext ?_ ?_
            · have h1 := congrArg Prod.fst hr
              dsimp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul] at h1 ⊢
              linarith
            · have h2 := congrArg Prod.snd hr
              dsimp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul] at h2 ⊢
              linarith
        · rcases lt_or_eq_of_le hγ with hlt | heq
          · exact hlt
          · exfalso
            apply hq_nedge
            left; left
            refine ⟨α_u q, β_u q, hα, hβ, by dsimp [α_u]; linarith, ?_⟩
            have hr := hRecons q
            rw [← heq] at hr
            simpa using hr
      · rintro ⟨hα, hβ, hγ⟩
        refine ⟨(hHullIff q).mpr ⟨le_of_lt hα, le_of_lt hβ, le_of_lt hγ⟩, ?_⟩
        rintro ((⟨s, t, _, _, hst, hq⟩ | ⟨s, t, _, _, hst, hq⟩) | ⟨s, t, _, _, hst, hq⟩)
        · have hp : s • a + t • b + (0 : ℝ) • c = q := by simpa using hq
          have hu := hUniq s t 0 (by linarith)
          dsimp only at hu
          rw [hp] at hu
          linarith [hu.2.2]
        · have hp : (0 : ℝ) • a + s • b + t • c = q := by simpa using hq
          have hu := hUniq 0 s t (by linarith)
          dsimp only at hu
          rw [hp] at hu
          linarith [hu.1]
        · have hp : t • a + (0 : ℝ) • b + s • c = q := by
            rw [← hq]
            ext <;> dsimp <;> ring
          have hu := hUniq t 0 s (by linarith)
          dsimp only at hu
          rw [hp] at hu
          linarith [hu.2.1]
    have hContβ : Continuous β_u := by
      dsimp only [β_u, det2D]
      exact ((((continuous_fst.sub continuous_const).mul continuous_const).sub
        ((continuous_snd.sub continuous_const).mul continuous_const))).div_const D
    have hContγ : Continuous γ_u := by
      dsimp only [γ_u, det2D]
      exact (((continuous_const.mul (continuous_snd.sub continuous_const)).sub
        (continuous_const.mul (continuous_fst.sub continuous_const)))).div_const D
    have hContα : Continuous α_u :=
      (continuous_const.sub hContβ).sub hContγ
    have hOpenTriInt : IsOpen (triInt2D u) := by
      have hEq : triInt2D u =
          {q | 0 < α_u q} ∩ ({q | 0 < β_u q} ∩ {q | 0 < γ_u q}) := by
        ext q
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hIntIff]
      rw [hEq]
      exact (isOpen_lt continuous_const hContα).inter
        ((isOpen_lt continuous_const hContβ).inter (isOpen_lt continuous_const hContγ))
    have hInteriorEq : interior (triHull2D u) = triInt2D u := by
      refine Set.Subset.antisymm ?_ (interior_maximal (fun _ h => h.1) hOpenTriInt)
      intro q hq
      have hStep : ∀ v : ℝ × ℝ, ∃ t : ℝ, 0 < t ∧ q + t • v ∈ triHull2D u := by
        intro v
        let g : ℝ → ℝ × ℝ := fun t => q + t • v
        have hg0 : g 0 = q := by simp [g]
        have hContG : Continuous g :=
          continuous_const.add (continuous_id.smul continuous_const)
        have hNhds : g ⁻¹' interior (triHull2D u) ∈ nhds (0 : ℝ) :=
          hContG.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds (hg0.symm ▸ hq))
        obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp hNhds
        refine ⟨ε / 2, by linarith, interior_subset (hBall ?_)⟩
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith : 0 < ε / 2)]
        linarith
      rw [hIntIff]
      refine ⟨?_, ?_, ?_⟩
      · obtain ⟨t, ht, hmem⟩ := hStep (b - a)
        have hp : (α_u q - t) • a + (β_u q + t) • b + γ_u q • c = q + t • (b - a) := by
          conv_rhs => rw [← hRecons q]
          ext <;> dsimp <;> ring
        have hu := hUniq (α_u q - t) (β_u q + t) (γ_u q) (by dsimp [α_u]; ring)
        dsimp only at hu
        rw [hp] at hu
        have hge := ((hHullIff _).mp hmem).1
        linarith [hu.1]
      · obtain ⟨t, ht, hmem⟩ := hStep (a - b)
        have hp : (α_u q + t) • a + (β_u q - t) • b + γ_u q • c = q + t • (a - b) := by
          conv_rhs => rw [← hRecons q]
          ext <;> dsimp <;> ring
        have hu := hUniq (α_u q + t) (β_u q - t) (γ_u q) (by dsimp [α_u]; ring)
        dsimp only at hu
        rw [hp] at hu
        have hge := ((hHullIff _).mp hmem).2.1
        linarith [hu.2.1]
      · obtain ⟨t, ht, hmem⟩ := hStep (a - c)
        have hp : (α_u q + t) • a + β_u q • b + (γ_u q - t) • c = q + t • (a - c) := by
          conv_rhs => rw [← hRecons q]
          ext <;> dsimp <;> ring
        have hu := hUniq (α_u q + t) (β_u q) (γ_u q - t) (by dsimp [α_u]; ring)
        dsimp only at hu
        rw [hp] at hu
        have hge := ((hHullIff _).mp hmem).2.2
        linarith [hu.2.2]
    have hCellEq : polyCellSet (zcsTriPrismCell3 u) = zcsPrism3D (triHull2D u) := by
      ext x
      let q : ℝ × ℝ := (x 0, x 1)
      let n₁ : R3 := BraidClosure.mkR3 (-(c.2 - a.2)) (c.1 - a.1) 0
      let r₁ : ℝ := -(c.2 - a.2) * a.1 + (c.1 - a.1) * a.2
      let n₂ : R3 := BraidClosure.mkR3 (b.2 - a.2) (-(b.1 - a.1)) 0
      let r₂ : ℝ := (b.2 - a.2) * a.1 - (b.1 - a.1) * a.2
      have hn₁ : inner ℝ n₁ x ≤ r₁ ↔ 0 ≤ β_u q := by
        rw [hInner3]
        change (-(c.2 - a.2)) * x 0 + (c.1 - a.1) * x 1 + 0 * x 2 ≤ r₁ ↔
          0 ≤ det2D (q - a) (c - a) / D
        rw [div_nonneg_iff]
        constructor
        · intro h
          left
          refine ⟨?_, le_of_lt hD_pos⟩
          dsimp only [r₁, det2D, q, Prod.fst_sub, Prod.snd_sub] at h ⊢
          linarith
        · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
          · dsimp only [r₁, det2D, q, Prod.fst_sub, Prod.snd_sub] at h1 ⊢
            linarith
          · linarith
      have hn₂ : inner ℝ n₂ x ≤ r₂ ↔ 0 ≤ γ_u q := by
        rw [hInner3]
        change (b.2 - a.2) * x 0 + (-(b.1 - a.1)) * x 1 + 0 * x 2 ≤ r₂ ↔
          0 ≤ det2D (b - a) (q - a) / D
        rw [div_nonneg_iff]
        constructor
        · intro h
          left
          refine ⟨?_, le_of_lt hD_pos⟩
          dsimp only [r₂, det2D, q, Prod.fst_sub, Prod.snd_sub] at h ⊢
          linarith
        · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
          · dsimp only [r₂, det2D, q, Prod.fst_sub, Prod.snd_sub] at h1 ⊢
            linarith
          · linarith
      have hn₃ : inner ℝ (-n₁ - n₂) x ≤ D - r₁ - r₂ ↔ 0 ≤ α_u q := by
        rw [inner_sub_left, inner_neg_left, hInner3 n₁ x, hInner3 n₂ x]
        change -((-(c.2 - a.2)) * x 0 + (c.1 - a.1) * x 1 + 0 * x 2) -
            ((b.2 - a.2) * x 0 + (-(b.1 - a.1)) * x 1 + 0 * x 2) ≤ D - r₁ - r₂ ↔
          0 ≤ 1 - det2D (q - a) (c - a) / D - det2D (b - a) (q - a) / D
        have hAlg : r₁ - ((-(c.2 - a.2)) * x 0 + (c.1 - a.1) * x 1 + 0 * x 2) +
            (r₂ - ((b.2 - a.2) * x 0 + (-(b.1 - a.1)) * x 1 + 0 * x 2)) =
            det2D (q - a) (c - a) + det2D (b - a) (q - a) := by
          dsimp only [r₁, r₂, det2D, q, Prod.fst_sub, Prod.snd_sub]
          ring
        have hRhs : 0 ≤ 1 - det2D (q - a) (c - a) / D - det2D (b - a) (q - a) / D ↔
            det2D (q - a) (c - a) + det2D (b - a) (q - a) ≤ D := by
          have hsub : 1 - det2D (q - a) (c - a) / D - det2D (b - a) (q - a) / D =
              (D - (det2D (q - a) (c - a) + det2D (b - a) (q - a))) / D := by
            field_simp [hD_ne]
            ring
          rw [hsub, div_nonneg_iff]
          constructor
          · rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> linarith
          · intro hle; exact Or.inl ⟨by linarith, le_of_lt hD_pos⟩
        rw [hRhs]
        constructor <;> intro h <;> linarith [hAlg]
      have hn₄ : inner ℝ (BraidClosure.mkR3 0 0 (-1)) x ≤ 0 ↔ 0 ≤ x 2 := by
        rw [hInner3]
        change 0 * x 0 + 0 * x 1 + (-1) * x 2 ≤ 0 ↔ 0 ≤ x 2
        constructor <;> intro h <;> linarith
      have hn₅ : inner ℝ (BraidClosure.mkR3 0 0 1) x ≤ 1 ↔ x 2 ≤ 1 := by
        rw [hInner3]
        change 0 * x 0 + 0 * x 1 + 1 * x 2 ≤ 1 ↔ x 2 ≤ 1
        constructor <;> intro h <;> linarith
      simp only [polyCellSet, zcsTriPrismCell3, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, zcsPrism3D, Set.mem_Icc, Set.mem_ofPred_eq]
      change (inner ℝ n₁ x ≤ r₁ ∧ inner ℝ n₂ x ≤ r₂ ∧
          inner ℝ (-n₁ - n₂) x ≤ D - r₁ - r₂ ∧
          inner ℝ (BraidClosure.mkR3 0 0 (-1)) x ≤ 0 ∧
          inner ℝ (BraidClosure.mkR3 0 0 1) x ≤ 1) ↔
        q ∈ triHull2D u ∧ 0 ≤ x 2 ∧ x 2 ≤ 1
      rw [hn₁, hn₂, hn₃, hn₄, hn₅, hHullIff q]
      tauto
    let c₂ : ℝ × ℝ := (1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • c
    have hc₂_int : c₂ ∈ triInt2D u := by
      have hu := hUniq (1 / 3) (1 / 3) (1 / 3) (by norm_num)
      dsimp only at hu
      rw [hIntIff]
      exact ⟨by linarith [hu.1], by linarith [hu.2.1], by linarith [hu.2.2]⟩
    have hNonemptyInt : (interior (polyCellSet (zcsTriPrismCell3 u))).Nonempty := by
      rw [hCellEq]
      let U : Set R3 := {x : R3 | (x 0, x 1) ∈ triInt2D u ∧ 0 < x 2 ∧ x 2 < 1}
      have hOpenU : IsOpen U :=
        (hOpenTriInt.preimage ((hContCoord 0).prodMk (hContCoord 1))).inter
          ((isOpen_lt continuous_const (hContCoord 2)).inter
            (isOpen_lt (hContCoord 2) continuous_const))
      have hSubU : U ⊆ zcsPrism3D (triHull2D u) :=
        fun x hx => ⟨hx.1.1, le_of_lt hx.2.1, le_of_lt hx.2.2⟩
      refine ⟨BraidClosure.mkR3 c₂.1 c₂.2 (1 / 2), interior_maximal hSubU hOpenU ?_⟩
      change (c₂.1, c₂.2) ∈ triInt2D u ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1
      rw [Prod.mk.eta]
      exact ⟨hc₂_int, by norm_num, by norm_num⟩
    have hProjInt : ∀ x ∈ interior (polyCellSet (zcsTriPrismCell3 u)),
        (x 0, x 1) ∈ triInt2D u := by
      intro x hx
      rw [hCellEq] at hx
      let V : Set (ℝ × ℝ) := (fun q : ℝ × ℝ => BraidClosure.mkR3 q.1 q.2 (x 2)) ⁻¹'
        interior (zcsPrism3D (triHull2D u))
      have hOpenV : IsOpen V := isOpen_interior.preimage (hContSlice (x 2))
      have hSubV : V ⊆ triHull2D u := fun q hq => (interior_subset hq).1
      have hx_in_V : (x 0, x 1) ∈ V := by
        change BraidClosure.mkR3 (x 0) (x 1) (x 2) ∈ interior (zcsPrism3D (triHull2D u))
        have hmk : BraidClosure.mkR3 (x 0) (x 1) (x 2) = x := hR3_ext rfl rfl rfl
        rwa [hmk]
      rw [← hInteriorEq]
      exact interior_maximal hSubV hOpenV hx_in_V
    exact ⟨hInteriorEq, hCellEq, hNonemptyInt, hProjInt, hc₂_int⟩

  have hSegClEmpty : ∀ a b : ℝ × ℝ,
      IsClosed (segment ℝ a b) ∧ interior (segment ℝ a b) = ∅ := by
    intro a b
    have hSegImg : segment ℝ a b =
        (fun t : ℝ => (1 - t) • a + t • b) '' Set.Icc (0 : ℝ) 1 := by
      ext q
      simp only [segment, Set.mem_ofPred_eq, Set.mem_image, Set.mem_Icc]
      constructor
      · rintro ⟨s, t, hs, ht, hst, rfl⟩
        exact ⟨t, ⟨ht, by linarith⟩, by rw [show 1 - t = s by linarith]⟩
      · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
        exact ⟨1 - t, t, by linarith, ht0, by ring, rfl⟩
    have hClosed : IsClosed (segment ℝ a b) := by
      rw [hSegImg]
      refine (isCompact_Icc.image ?_).isClosed
      exact (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))
    have hCollin : ∀ p ∈ segment ℝ a b,
        (p.1 - a.1) * (b.2 - a.2) = (p.2 - a.2) * (b.1 - a.1) := by
      rintro p ⟨s, t, _, _, hst, rfl⟩
      have hs : s = 1 - t := by linarith
      dsimp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
      rw [hs]
      ring
    refine ⟨hClosed, Set.eq_empty_iff_forall_notMem.mpr ?_⟩
    intro q hq
    have h1 : ∃ δ₁ : ℝ, 0 < δ₁ ∧ (q.1 + δ₁, q.2) ∈ segment ℝ a b := by
      let g₁ : ℝ → ℝ × ℝ := fun t => (q.1 + t, q.2)
      have hg0 : g₁ 0 = q := by simp [g₁]
      have hCont : Continuous g₁ := (continuous_const.add continuous_id).prodMk continuous_const
      have hNhds := hCont.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds (hg0.symm ▸ hq))
      obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp hNhds
      refine ⟨ε / 2, by linarith, interior_subset (hBall ?_)⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith : 0 < ε / 2)]
      linarith
    have h2 : ∃ δ₂ : ℝ, 0 < δ₂ ∧ (q.1, q.2 + δ₂) ∈ segment ℝ a b := by
      let g₂ : ℝ → ℝ × ℝ := fun t => (q.1, q.2 + t)
      have hg0 : g₂ 0 = q := by simp [g₂]
      have hCont : Continuous g₂ := continuous_const.prodMk (continuous_const.add continuous_id)
      have hNhds := hCont.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds (hg0.symm ▸ hq))
      obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp hNhds
      refine ⟨ε / 2, by linarith, interior_subset (hBall ?_)⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith : 0 < ε / 2)]
      linarith
    obtain ⟨δ₁, hδ₁, hq₁⟩ := h1
    obtain ⟨δ₂, hδ₂, hq₂⟩ := h2
    have hq_mem : q ∈ segment ℝ a b := interior_subset hq
    have hc0 := hCollin q hq_mem
    have hc1 := hCollin (q.1 + δ₁, q.2) hq₁
    have hc2 := hCollin (q.1, q.2 + δ₂) hq₂
    dsimp only at hc1 hc2
    have hmul1 : δ₁ * (b.2 - a.2) = 0 := by linarith
    have hmul2 : δ₂ * (b.1 - a.1) = 0 := by linarith
    have hb2 : b.2 = a.2 := by
      rcases mul_eq_zero.mp hmul1 with h0 | h0 <;> linarith
    have hb1 : b.1 = a.1 := by
      rcases mul_eq_zero.mp hmul2 with h0 | h0 <;> linarith
    have hba : b = a := Prod.ext hb1 hb2
    rw [hba] at hq_mem hq₁
    rcases hq_mem with ⟨s₀, t₀, _, _, hst₀, hEq₀⟩
    rcases hq₁ with ⟨s₁, t₁, _, _, hst₁, hEq₁⟩
    have hqa : q.1 = a.1 := by
      have hf := congrArg Prod.fst hEq₀
      dsimp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul] at hf
      calc q.1 = (s₀ + t₀) * a.1 := by linarith
        _ = a.1 := by rw [hst₀, one_mul]
    have hq1a : q.1 + δ₁ = a.1 := by
      have hf := congrArg Prod.fst hEq₁
      dsimp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul] at hf
      calc q.1 + δ₁ = (s₁ + t₁) * a.1 := by linarith
        _ = a.1 := by rw [hst₁, one_mul]
    linarith

  have hFinSegUnionEmpty : ∀ (N : ℕ) (f g : Fin N → ℝ × ℝ),
      IsClosed (⋃ i : Fin N, segment ℝ (f i) (g i)) ∧
      interior (⋃ i : Fin N, segment ℝ (f i) (g i)) = ∅ := by
    intro N
    induction N with
    | zero =>
      intro f g
      have hEmpty : (⋃ i : Fin 0, segment ℝ (f i) (g i)) = ∅ := by simp
      rw [hEmpty]
      exact ⟨isClosed_empty, interior_empty⟩
    | succ N ih =>
      intro f g
      have hSplit : (⋃ i : Fin (N + 1), segment ℝ (f i) (g i)) =
          segment ℝ (f 0) (g 0) ∪ ⋃ j : Fin N, segment ℝ (f j.succ) (g j.succ) := by
        ext x
        simp only [Set.mem_iUnion, Set.mem_union]
        constructor
        · rintro ⟨i, hi⟩
          exact Fin.cases (fun h0 => Or.inl h0) (fun j hj => Or.inr ⟨j, hj⟩) i hi
        · rintro (h0 | ⟨j, hj⟩)
          · exact ⟨0, h0⟩
          · exact ⟨j.succ, hj⟩
      rw [hSplit]
      obtain ⟨hClA, hIntA⟩ := hSegClEmpty (f 0) (g 0)
      obtain ⟨hClB, hIntB⟩ := ih (fun j => f j.succ) (fun j => g j.succ)
      refine ⟨hClA.union hClB, ?_⟩
      let A := segment ℝ (f 0) (g 0)
      let B := ⋃ j : Fin N, segment ℝ (f j.succ) (g j.succ)
      have hDiffSub : interior (A ∪ B) \ A ⊆ interior B := by
        refine interior_maximal ?_ (isOpen_interior.sdiff hClA)
        rintro x ⟨hx_int, hx_nA⟩
        rcases interior_subset hx_int with hxA | hxB
        · exact absurd hxA hx_nA
        · exact hxB
      rw [hIntB, Set.subset_empty_iff] at hDiffSub
      have hSubA : interior (A ∪ B) ⊆ A := by
        intro x hx
        by_contra hxnA
        have hx_mem : x ∈ interior (A ∪ B) \ A := ⟨hx, hxnA⟩
        rw [hDiffSub] at hx_mem
        exact hx_mem
      have hSubIntA : interior (A ∪ B) ⊆ interior A :=
        interior_maximal hSubA isOpen_interior
      rwa [hIntA, Set.subset_empty_iff] at hSubIntA

  have hWitGen : ∀ (P : List (ℝ × ℝ)) (tris₀ : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
      IsSimplePoly2D P → PolyTriangulationData P 1 tris₀ →
      ∃ z₀ ∉ polyEdgeSet2D P, wRay P z₀ = 1 := by
    intro P tris₀ hSimpP hTri₀
    have h0P : 0 < P.length := by linarith [hSimpP.1]
    have hp0_edge : P[0]'h0P ∈ polyEdgeSet2D P := by
      rw [polyEdgeSet2D, Set.mem_iUnion]
      exact ⟨⟨0, h0P⟩, left_mem_segment ℝ _ _⟩
    have hp0_D : P[0]'h0P ∈ ⋃ t ∈ tris₀, triHull2D t := hTri₀.2.2.2.1 hp0_edge
    rw [Set.mem_iUnion₂] at hp0_D
    obtain ⟨t₀, ht₀, _⟩ := hp0_D
    have hDet₀ : 0 < det2D (t₀.2.1 - t₀.1) (t₀.2.2 - t₀.1) := by
      have h := (hTri₀.2.1 t₀ ht₀).2.2.2
      norm_num at h
      exact h
    obtain ⟨hIntEq₀, _, _, _, hc₀_int⟩ := hTriPrism t₀ hDet₀
    have hOpenInt₀ : IsOpen (triInt2D t₀) := hIntEq₀ ▸ isOpen_interior
    have hIntEdgeEmpty : interior (polyEdgeSet2D P) = ∅ :=
      (hFinSegUnionEmpty P.length (fun i => P[i.val]'i.isLt)
        (fun i => P[(i.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))).2
    have hNotSub : ¬ (triInt2D t₀ ⊆ polyEdgeSet2D P) := by
      intro hSub
      have hc₀_in_int : ((1 / 3 : ℝ) • t₀.1 + (1 / 3 : ℝ) • t₀.2.1 + (1 / 3 : ℝ) • t₀.2.2) ∈
          interior (polyEdgeSet2D P) :=
        interior_maximal hSub hOpenInt₀ hc₀_int
      rw [hIntEdgeEmpty] at hc₀_in_int
      exact hc₀_in_int
    obtain ⟨z₀, hz₀_int, hz₀_nedge⟩ := Set.not_subset.mp hNotSub
    have hz₀_D : z₀ ∈ ⋃ t ∈ tris₀, triHull2D t :=
      Set.mem_iUnion₂.mpr ⟨t₀, ht₀, hz₀_int.1⟩
    exact ⟨z₀, hz₀_nedge, ((hTri₀.2.2.2.2.1 z₀ hz₀_nedge).1).mp hz₀_D⟩

  have hDisjPrism : ∀ (D_L D_R : Set (ℝ × ℝ)) (C : List (ℝ × ℝ)),
      D_L ∩ D_R = polyChainSet2D C →
      Disjoint (interior (zcsPrism3D D_L)) (interior (zcsPrism3D D_R)) := by
    intro D_L D_R C hInter
    have hIntChainEmpty : interior (polyChainSet2D C) = ∅ :=
      (hFinSegUnionEmpty (C.length - 1)
        (fun i => C[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)))
        (fun i => C[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt))).2
    rw [Set.disjoint_left]
    intro x hxL hxR
    let W : Set (ℝ × ℝ) := (fun q : ℝ × ℝ => BraidClosure.mkR3 q.1 q.2 (x 2)) ⁻¹'
      (interior (zcsPrism3D D_L) ∩ interior (zcsPrism3D D_R))
    have hOpenW : IsOpen W :=
      (isOpen_interior.inter isOpen_interior).preimage (hContSlice (x 2))
    have hSubW : W ⊆ polyChainSet2D C := by
      rw [← hInter]
      exact fun q ⟨hqL, hqR⟩ => ⟨(interior_subset hqL).1, (interior_subset hqR).1⟩
    have hx_in_W : (x 0, x 1) ∈ W := by
      have hmk : BraidClosure.mkR3 (x 0) (x 1) (x 2) = x := hR3_ext rfl rfl rfl
      change BraidClosure.mkR3 (x 0) (x 1) (x 2) ∈
        interior (zcsPrism3D D_L) ∩ interior (zcsPrism3D D_R)
      rw [hmk]
      exact ⟨hxL, hxR⟩
    have hx_int : (x 0, x 1) ∈ interior (polyChainSet2D C) :=
      interior_maximal hSubW hOpenW hx_in_W
    rw [hIntChainEmpty] at hx_int
    exact hx_int

  
  
  
  have hClosedCell : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
    intro H
    induction H with
    | nil =>
      have hEq : polyCellSet [] = Set.univ := by ext x; simp [polyCellSet]
      rw [hEq]
      exact isClosed_univ
    | cons p ps ih =>
      have hEq : polyCellSet (p :: ps) =
          {x : R3 | inner ℝ p.1 x ≤ p.2} ∩ polyCellSet ps := by
        ext x; simp [polyCellSet]
      rw [hEq]
      exact (isClosed_le (continuous_const.inner continuous_id) continuous_const).inter ih

  have hContCells : ∀ (L : List PolyCell3) (F : R3 → R3),
      (∀ H ∈ L, ContinuousOn F (polyCellSet H)) →
      IsClosed {x : R3 | ∃ H ∈ L, x ∈ polyCellSet H} ∧
      ContinuousOn F {x : R3 | ∃ H ∈ L, x ∈ polyCellSet H} := by
    intro L F
    induction L with
    | nil =>
      intro _
      have hEq : {x : R3 | ∃ H ∈ ([] : List PolyCell3), x ∈ polyCellSet H} = ∅ := by simp
      rw [hEq]
      exact ⟨isClosed_empty, continuousOn_empty F⟩
    | cons H rest ih =>
      intro hF
      obtain ⟨hClR, hContR⟩ := ih (fun K hK => hF K (List.mem_cons_of_mem H hK))
      have hEq : {x : R3 | ∃ K ∈ H :: rest, x ∈ polyCellSet K} =
          polyCellSet H ∪ {x : R3 | ∃ K ∈ rest, x ∈ polyCellSet K} := by
        ext x; simp
      rw [hEq]
      exact ⟨(hClosedCell H).union hClR,
        (hF H List.mem_cons_self).union_of_isClosed hContR (hClosedCell H) hClR⟩

  have hPAEqOn : ∀ {X : Set R3} {F G : R3 → R3},
      IsPiecewiseAffineMapOn X G → Set.EqOn F G X → IsPiecewiseAffineMapOn X F := by
    intro X F G ⟨hContG, cells, hPart, hAffG⟩ hEq
    refine ⟨hContG.congr hEq, cells, hPart, ?_⟩
    intro H hH
    obtain ⟨A, hA⟩ := hAffG H hH
    refine ⟨A, (hEq.mono ?_).trans hA⟩
    intro x hx
    rw [hPart.2.2]
    exact ⟨H, hH, hx⟩

  have hParabolaPrismPair : ∀ (P₁ P₂ : List (ℝ × ℝ)),
      P₁.length = P₂.length →
      IsSimplePoly2D P₁ →
      IsSimplePoly2D P₂ →
      (∃ z₁ ∉ polyEdgeSet2D P₁, wRay P₁ z₁ = 1) →
      (∃ z₂ ∉ polyEdgeSet2D P₂, wRay P₂ z₂ = 1) →
      ∃ ψ ψ_inv : ℝ × ℝ → ℝ × ℝ,
        IsPLHomeoOn (zcsPrism3D (filledPoly2D P₁)) (zcsPrism3D (filledPoly2D P₂))
          (liftStrip2D ψ) (liftStrip2D ψ_inv) ∧
        edgeAffProp P₁ P₂ ψ ∧
        edgeAffProp P₂ P₁ ψ_inv := by
    intro P₁ P₂ hLenP12 hSimp₁ hSimp₂ hWit₁ hWit₂
    let M : ℕ := P₁.length
    let C_par : List (ℝ × ℝ) := parabolaPoly M
    let convC : Set (ℝ × ℝ) := convexHull ℝ {p | p ∈ C_par}
    have hComp_convC : IsCompact convC :=
      Set.Finite.isCompact_convexHull ℝ (List.finite_toSet C_par)
    have hCont_mk : Continuous (fun q : (ℝ × ℝ) × ℝ => BraidClosure.mkR3 q.1.1 q.1.2 q.2) := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      fin_cases i <;> dsimp [BraidClosure.mkR3]
      · exact continuous_fst.fst
      · exact continuous_fst.snd
      · exact continuous_snd
    have hPrismImg : zcsPrism3D convC =
        (fun q : (ℝ × ℝ) × ℝ => BraidClosure.mkR3 q.1.1 q.1.2 q.2) '' (convC ×ˢ Set.Icc (0 : ℝ) 1) := by
      ext x
      constructor
      · intro hx
        refine ⟨((x 0, x 1), x 2), ⟨hx.1, hx.2⟩, hR3_ext rfl rfl rfl⟩
      · rintro ⟨⟨p, z⟩, ⟨hp, hz⟩, rfl⟩
        exact ⟨hp, hz⟩
    have hComp_prismC : IsCompact (zcsPrism3D convC) := by
      rw [hPrismImg]
      exact (hComp_convC.prod isCompact_Icc).image hCont_mk

    have hLiftPoly : ∀ (P : List (ℝ × ℝ)),
        P.length = M →
        IsSimplePoly2D P →
        (∃ z ∉ polyEdgeSet2D P, wRay P z = 1) →
        ∃ Φ : ℝ × ℝ → ℝ × ℝ,
          Set.BijOn Φ convC (filledPoly2D P) ∧
          (∀ (i : Fin M) (hiP : i.val < P.length) (hjP : (i.val + 1) % M < P.length),
            ∀ α ∈ Set.Icc (0 : ℝ) 1,
              let ci : ℝ × ℝ := ((i.val : ℝ), (i.val : ℝ) ^ 2)
              let j : ℕ := (i.val + 1) % M
              let ci1 : ℝ × ℝ := ((j : ℝ), (j : ℝ) ^ 2)
              Φ ((1 - α) • ci + α • ci1) = (1 - α) • (P[i.val]'hiP) + α • (P[j]'hjP)) ∧
          IsPiecewiseAffineMapOn (zcsPrism3D convC) (liftStrip2D Φ) ∧
          Set.InjOn (liftStrip2D Φ) (zcsPrism3D convC) ∧
          (liftStrip2D Φ) '' zcsPrism3D convC = zcsPrism3D (filledPoly2D P) := by
      intro P hLenP hSimpP ⟨z_P, hz_nedge, hz_w⟩
      obtain ⟨ε_P, tris_P, hTri_P, hPara_P⟩ := hMeisters P hSimpP
      have hε1 : ε_P = 1 := by
        rcases (hTri_P.2.2.2.2.1 z_P hz_nedge).2 with h0 | hε <;> omega
      obtain ⟨uTris_P, Φ, hPH⟩ := hPara_P hε1
      obtain ⟨huLen, huUnion, htPos, huPos, hBijD, _, hTriAff, hChordAff⟩ := hPH
      have hConvEq : convexHull ℝ {p | p ∈ parabolaPoly P.length} = convC := by
        dsimp only [convC, C_par]
        rw [hLenP]
      have hDEq : (⋃ t ∈ tris_P, triHull2D t) = filledPoly2D P := by
        ext q
        by_cases hqe : q ∈ polyEdgeSet2D P
        · exact ⟨fun _ => Or.inl hqe, fun _ => hTri_P.2.2.2.1 hqe⟩
        · have hiff := (hTri_P.2.2.2.2.1 q hqe).1
          rw [hε1] at hiff
          simp only [filledPoly2D, Set.mem_ofPred_eq, hqe, false_or, hiff]
      have hBij : Set.BijOn Φ convC (filledPoly2D P) := by
        rwa [hConvEq, hDEq] at hBijD
      have huUnionC : (⋃ u ∈ uTris_P, triHull2D u) = convC := by
        rwa [hConvEq] at huUnion
      have hImgTriInt : ∀ (k : Fin tris_P.length) (hk : k.val < uTris_P.length),
          Φ '' triInt2D (uTris_P[k.val]'hk) = triInt2D (tris_P[k.val]'k.isLt) := by
        intro k hk
        let u := uTris_P[k.val]'hk
        let t := tris_P[k.val]'k.isLt
        obtain ⟨hImgHull, m00, m01, m10, m11, b0, b1, hd_pos, hAffU⟩ := hTriAff k hk
        let d := m00 * m11 - m01 * m10
        have hd_ne : d ≠ 0 := ne_of_gt hd_pos
        let fwd : ℝ × ℝ → ℝ × ℝ := fun p => (m00 * p.1 + m01 * p.2 + b0, m10 * p.1 + m11 * p.2 + b1)
        let bwd : ℝ × ℝ → ℝ × ℝ := fun q =>
          ((m11 * (q.1 - b0) - m01 * (q.2 - b1)) / d,
           (-m10 * (q.1 - b0) + m00 * (q.2 - b1)) / d)
        let hHomeo : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := {
          toFun := fwd
          invFun := bwd
          left_inv := fun p => by
            refine Prod.ext ?_ ?_ <;> dsimp only [fwd, bwd] <;> field_simp [hd_ne] <;> dsimp only [d] <;> ring
          right_inv := fun q => by
            refine Prod.ext ?_ ?_ <;> dsimp only [fwd, bwd] <;> field_simp [hd_ne] <;> dsimp only [d] <;> ring
          continuous_toFun :=
            (((continuous_const.mul continuous_fst).add
              (continuous_const.mul continuous_snd)).add continuous_const).prodMk
            ((((continuous_const.mul continuous_fst).add
              (continuous_const.mul continuous_snd)).add continuous_const))
          continuous_invFun :=
            ((((continuous_const.mul (continuous_fst.sub continuous_const)).sub
              (continuous_const.mul (continuous_snd.sub continuous_const)))).div_const d).prodMk
            ((((continuous_const.mul (continuous_fst.sub continuous_const)).add
              (continuous_const.mul (continuous_snd.sub continuous_const)))).div_const d)
        }
        have hEqHull : Set.EqOn Φ hHomeo (triHull2D u) := fun p hp => hAffU p hp
        have hEqInt : Set.EqOn Φ hHomeo (triInt2D u) := hEqHull.mono (fun _ hp => hp.1)
        have hIntU : interior (triHull2D u) = triInt2D u :=
          (hTriPrism u (huPos u (List.getElem_mem hk))).1
        have hIntT : interior (triHull2D t) = triInt2D t :=
          (hTriPrism t (htPos t (List.getElem_mem k.isLt)).2.2.2).1
        calc Φ '' triInt2D u
            = hHomeo '' triInt2D u := hEqInt.image_eq
          _ = hHomeo '' interior (triHull2D u) := by rw [← hIntU]
          _ = interior (hHomeo '' triHull2D u) := hHomeo.image_interior (triHull2D u)
          _ = interior (Φ '' triHull2D u) := by rw [← hEqHull.image_eq]
          _ = interior (triHull2D t) := by rw [hImgHull]
          _ = triInt2D t := hIntT
      let cells := uTris_P.map zcsTriPrismCell3
      have hPart : IsPolyCellPartition (zcsPrism3D convC) cells := by
        refine ⟨?_, ?_, ?_⟩
        · intro H hH
          rcases List.mem_map.mp hH with ⟨u, hu, rfl⟩
          exact (hTriPrism u (huPos u hu)).2.2.1
        · intro i j hij
          have hi_u : i.val < uTris_P.length := by simpa [cells] using i.isLt
          have hj_u : j.val < uTris_P.length := by simpa [cells] using j.isLt
          have hi_t : i.val < tris_P.length := huLen ▸ hi_u
          have hj_t : j.val < tris_P.length := huLen ▸ hj_u
          have hne_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
          have hDisjT : Disjoint (triInt2D (tris_P[i.val]'hi_t)) (triInt2D (tris_P[j.val]'hj_t)) := by
            have hPW := List.pairwise_iff_getElem.mp hTri_P.2.2.1
            rcases Nat.lt_or_gt_of_ne hne_val with hlt | hgt
            · exact hPW i.val j.val hi_t hj_t hlt
            · exact (hPW j.val i.val hj_t hi_t hgt).symm
          rw [Set.disjoint_left]
          intro x hx_i hx_j
          change x ∈ interior (polyCellSet ((uTris_P.map zcsTriPrismCell3)[i.val]'i.isLt)) at hx_i
          change x ∈ interior (polyCellSet ((uTris_P.map zcsTriPrismCell3)[j.val]'j.isLt)) at hx_j
          rw [List.getElem_map] at hx_i hx_j
          have hqi : (x 0, x 1) ∈ triInt2D (uTris_P[i.val]'hi_u) :=
            (hTriPrism _ (huPos _ (List.getElem_mem hi_u))).2.2.2.1 x hx_i
          have hqj : (x 0, x 1) ∈ triInt2D (uTris_P[j.val]'hj_u) :=
            (hTriPrism _ (huPos _ (List.getElem_mem hj_u))).2.2.2.1 x hx_j
          have hΦi : Φ (x 0, x 1) ∈ triInt2D (tris_P[i.val]'hi_t) := by
            rw [← hImgTriInt ⟨i.val, hi_t⟩ hi_u]
            exact Set.mem_image_of_mem Φ hqi
          have hΦj : Φ (x 0, x 1) ∈ triInt2D (tris_P[j.val]'hj_t) := by
            rw [← hImgTriInt ⟨j.val, hj_t⟩ hj_u]
            exact Set.mem_image_of_mem Φ hqj
          exact Set.disjoint_left.mp hDisjT hΦi hΦj
        · ext x
          simp only [zcsPrism3D, Set.mem_ofPred_eq, cells, List.mem_map]
          rw [← huUnionC, Set.mem_iUnion₂]
          constructor
          · rintro ⟨⟨u, hu, hxu⟩, hx2⟩
            refine ⟨zcsTriPrismCell3 u, ⟨u, hu, rfl⟩, ?_⟩
            rw [(hTriPrism u (huPos u hu)).2.1]
            exact ⟨hxu, hx2⟩
          · rintro ⟨_, ⟨u, hu, rfl⟩, hx⟩
            rw [(hTriPrism u (huPos u hu)).2.1] at hx
            exact ⟨⟨u, hu, hx.1⟩, hx.2⟩
      have hCellAff : ∀ H ∈ cells, ∃ A : R3 →ᵃ[ℝ] R3,
          Set.EqOn (liftStrip2D Φ) A (polyCellSet H) := by
        intro H hH
        rcases List.mem_map.mp hH with ⟨u, hu, rfl⟩
        rcases List.mem_iff_getElem.mp hu with ⟨k_idx, hk_u, rfl⟩
        have hk_t : k_idx < tris_P.length := huLen ▸ hk_u
        obtain ⟨_, m00, m01, m10, m11, b0, b1, _, hAffU⟩ := hTriAff ⟨k_idx, hk_t⟩ hk_u
        let L_lin : R3 →ₗ[ℝ] R3 := {
          toFun := fun x => BraidClosure.mkR3 (m00 * x 0 + m01 * x 1) (m10 * x 0 + m11 * x 1) (x 2)
          map_add' := fun x y => by
            apply hR3_ext
            · change m00 * (x 0 + y 0) + m01 * (x 1 + y 1) =
                (m00 * x 0 + m01 * x 1) + (m00 * y 0 + m01 * y 1); ring
            · change m10 * (x 0 + y 0) + m11 * (x 1 + y 1) =
                (m10 * x 0 + m11 * x 1) + (m10 * y 0 + m11 * y 1); ring
            · rfl
          map_smul' := fun r x => by
            apply hR3_ext
            · change m00 * (r * x 0) + m01 * (r * x 1) = r * (m00 * x 0 + m01 * x 1); ring
            · change m10 * (r * x 0) + m11 * (r * x 1) = r * (m10 * x 0 + m11 * x 1); ring
            · change r * x 2 = r * x 2; rfl
        }
        let A : R3 →ᵃ[ℝ] R3 := L_lin.toAffineMap + AffineMap.const ℝ R3 (BraidClosure.mkR3 b0 b1 0)
        refine ⟨A, ?_⟩
        intro x hx
        rw [(hTriPrism _ (huPos _ (List.getElem_mem hk_u))).2.1] at hx
        have hΦx := hAffU (x 0, x 1) hx.1
        unfold liftStrip2D
        rw [hΦx]
        apply hR3_ext
        · change m00 * x 0 + m01 * x 1 + b0 = (m00 * x 0 + m01 * x 1) + b0; ring
        · change m10 * x 0 + m11 * x 1 + b1 = (m10 * x 0 + m11 * x 1) + b1; ring
        · change x 2 = x 2 + 0; ring
      have hContLift : ContinuousOn (liftStrip2D Φ) (zcsPrism3D convC) := by
        rw [hPart.2.2]
        refine (hContCells cells (liftStrip2D Φ) ?_).2
        intro H hH
        obtain ⟨A, hA⟩ := hCellAff H hH
        exact A.continuous_of_finiteDimensional.continuousOn.congr hA
      have hPALift : IsPiecewiseAffineMapOn (zcsPrism3D convC) (liftStrip2D Φ) :=
        ⟨hContLift, cells, hPart, hCellAff⟩
      have hInjLift : Set.InjOn (liftStrip2D Φ) (zcsPrism3D convC) := by
        intro x₁ hx₁ x₂ hx₂ hEq
        have h0 : (Φ (x₁ 0, x₁ 1)).1 = (Φ (x₂ 0, x₂ 1)).1 := congrArg (fun p : R3 => p 0) hEq
        have h1 : (Φ (x₁ 0, x₁ 1)).2 = (Φ (x₂ 0, x₂ 1)).2 := congrArg (fun p : R3 => p 1) hEq
        have h2 : (liftStrip2D Φ x₁) 2 = (liftStrip2D Φ x₂) 2 := congrArg (fun p : R3 => p 2) hEq
        have hq : (x₁ 0, x₁ 1) = (x₂ 0, x₂ 1) :=
          hBij.injOn hx₁.1 hx₂.1 (Prod.ext h0 h1)
        exact hR3_ext (congrArg Prod.fst hq) (congrArg Prod.snd hq) h2
      have hImgLift : (liftStrip2D Φ) '' zcsPrism3D convC = zcsPrism3D (filledPoly2D P) := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨hBij.mapsTo hx.1, hx.2⟩
        · intro hy
          obtain ⟨q, hq_in, hq_eq⟩ := hBij.surjOn hy.1
          refine ⟨BraidClosure.mkR3 q.1 q.2 (y 2), ⟨hq_in, hy.2⟩, ?_⟩
          unfold liftStrip2D
          change BraidClosure.mkR3 (Φ (q.1, q.2)).1 (Φ (q.1, q.2)).2 (y 2) = y
          rw [Prod.mk.eta, hq_eq]
          exact hR3_ext rfl rfl rfl
      refine ⟨Φ, hBij, ?_, hPALift, hInjLift, hImgLift⟩
      intro i hiP hjP α hα
      have hch := hChordAff ⟨i.val, hiP⟩ α hα
      dsimp only at hch ⊢
      simpa only [hLenP] using hch

    obtain ⟨Φ₁, hBij₁, hEdge₁, hPA₁, hInj₁, hImg₁⟩ := hLiftPoly P₁ rfl hSimp₁ hWit₁
    obtain ⟨Φ₂, hBij₂, hEdge₂, hPA₂, hInj₂, hImg₂⟩ := hLiftPoly P₂ hLenP12.symm hSimp₂ hWit₂
    obtain ⟨_, F₁_inv, hPL₁_raw⟩ := hPAOpen.1 (zcsPrism3D convC) (liftStrip2D Φ₁) hComp_prismC hPA₁ hInj₁
    obtain ⟨_, F₂_inv, hPL₂_raw⟩ := hPAOpen.1 (zcsPrism3D convC) (liftStrip2D Φ₂) hComp_prismC hPA₂ hInj₂
    have hPL₁ : IsPLHomeoOn (zcsPrism3D convC) (zcsPrism3D (filledPoly2D P₁)) (liftStrip2D Φ₁) F₁_inv := by
      rwa [hImg₁] at hPL₁_raw
    have hPL₂ : IsPLHomeoOn (zcsPrism3D convC) (zcsPrism3D (filledPoly2D P₂)) (liftStrip2D Φ₂) F₂_inv := by
      rwa [hImg₂] at hPL₂_raw
    have hComp₁ : IsCompact (zcsPrism3D (filledPoly2D P₁)) :=
      hImg₁ ▸ hComp_prismC.image_of_continuousOn hPA₁.1
    have hComp₂ : IsCompact (zcsPrism3D (filledPoly2D P₂)) :=
      hImg₂ ▸ hComp_prismC.image_of_continuousOn hPA₂.1
    have hPAComp₁₂ : IsPiecewiseAffineMapOn (zcsPrism3D (filledPoly2D P₁))
        (fun y => liftStrip2D Φ₂ (F₁_inv y)) :=
      hPAOpen.2.1 _ _ F₁_inv (liftStrip2D Φ₂) hComp₁ hComp_prismC hPL₁.2.2.2.1 hPL₁.2.1 hPA₂
    have hPAComp₂₁ : IsPiecewiseAffineMapOn (zcsPrism3D (filledPoly2D P₂))
        (fun z => liftStrip2D Φ₁ (F₂_inv z)) :=
      hPAOpen.2.1 _ _ F₂_inv (liftStrip2D Φ₁) hComp₂ hComp_prismC hPL₂.2.2.2.1 hPL₂.2.1 hPA₁

    let ψ : ℝ × ℝ → ℝ × ℝ := fun q =>
      let w := F₁_inv (BraidClosure.mkR3 q.1 q.2 0)
      Φ₂ (w 0, w 1)
    let ψ_inv : ℝ × ℝ → ℝ × ℝ := fun r =>
      let w := F₂_inv (BraidClosure.mkR3 r.1 r.2 0)
      Φ₁ (w 0, w 1)

    have hFiber₁ : Set.EqOn (liftStrip2D ψ) (fun y => liftStrip2D Φ₂ (F₁_inv y))
        (zcsPrism3D (filledPoly2D P₁)) := by
      intro y hy
      let y₀ : R3 := BraidClosure.mkR3 (y 0) (y 1) 0
      have hy₀ : y₀ ∈ zcsPrism3D (filledPoly2D P₁) := by
        refine ⟨hy.1, ?_, ?_⟩
        · change (0 : ℝ) ≤ 0; norm_num
        · change (0 : ℝ) ≤ 1; norm_num
      let w₀ : R3 := F₁_inv y₀
      have hw₀ : w₀ ∈ zcsPrism3D convC := hPL₁.2.2.2.1 hy₀
      have hly₀ : liftStrip2D Φ₁ w₀ = y₀ := hPL₁.2.2.2.2.2 y₀ hy₀
      have hΦw₀ : Φ₁ (w₀ 0, w₀ 1) = (y 0, y 1) :=
        Prod.ext (congrArg (fun p : R3 => p 0) hly₀) (congrArg (fun p : R3 => p 1) hly₀)
      let w_s : R3 := BraidClosure.mkR3 (w₀ 0) (w₀ 1) (y 2)
      have hw_s : w_s ∈ zcsPrism3D convC := ⟨hw₀.1, hy.2⟩
      have hlw_s : liftStrip2D Φ₁ w_s = y := by
        unfold liftStrip2D
        change BraidClosure.mkR3 (Φ₁ (w₀ 0, w₀ 1)).1 (Φ₁ (w₀ 0, w₀ 1)).2 (y 2) = y
        rw [hΦw₀]
        exact hR3_ext rfl rfl rfl
      have hFinv_y : F₁_inv y = w_s := by
        rw [← hlw_s]
        exact hPL₁.2.2.2.2.1 w_s hw_s
      dsimp only [liftStrip2D, ψ]
      rw [hFinv_y]
      rfl

    have hFiber₂ : Set.EqOn (liftStrip2D ψ_inv) (fun z => liftStrip2D Φ₁ (F₂_inv z))
        (zcsPrism3D (filledPoly2D P₂)) := by
      intro z hz
      let z₀ : R3 := BraidClosure.mkR3 (z 0) (z 1) 0
      have hz₀ : z₀ ∈ zcsPrism3D (filledPoly2D P₂) := by
        refine ⟨hz.1, ?_, ?_⟩
        · change (0 : ℝ) ≤ 0; norm_num
        · change (0 : ℝ) ≤ 1; norm_num
      let w₀ : R3 := F₂_inv z₀
      have hw₀ : w₀ ∈ zcsPrism3D convC := hPL₂.2.2.2.1 hz₀
      have hlz₀ : liftStrip2D Φ₂ w₀ = z₀ := hPL₂.2.2.2.2.2 z₀ hz₀
      have hΦw₀ : Φ₂ (w₀ 0, w₀ 1) = (z 0, z 1) :=
        Prod.ext (congrArg (fun p : R3 => p 0) hlz₀) (congrArg (fun p : R3 => p 1) hlz₀)
      let w_s : R3 := BraidClosure.mkR3 (w₀ 0) (w₀ 1) (z 2)
      have hw_s : w_s ∈ zcsPrism3D convC := ⟨hw₀.1, hz.2⟩
      have hlw_s : liftStrip2D Φ₂ w_s = z := by
        unfold liftStrip2D
        change BraidClosure.mkR3 (Φ₂ (w₀ 0, w₀ 1)).1 (Φ₂ (w₀ 0, w₀ 1)).2 (z 2) = z
        rw [hΦw₀]
        exact hR3_ext rfl rfl rfl
      have hFinv_z : F₂_inv z = w_s := by
        rw [← hlw_s]
        exact hPL₂.2.2.2.2.1 w_s hw_s
      dsimp only [liftStrip2D, ψ_inv]
      rw [hFinv_z]
      rfl

    have hψ_on_Φ₁ : ∀ p ∈ convC, ψ (Φ₁ p) = Φ₂ p := by
      intro p hp
      have hx : BraidClosure.mkR3 p.1 p.2 0 ∈ zcsPrism3D convC := by
        refine ⟨?_, ?_, ?_⟩
        · change (p.1, p.2) ∈ convC; rwa [Prod.mk.eta]
        · change (0 : ℝ) ≤ 0; norm_num
        · change (0 : ℝ) ≤ 1; norm_num
      have hleft := hPL₁.2.2.2.2.1 (BraidClosure.mkR3 p.1 p.2 0) hx
      unfold liftStrip2D at hleft
      change F₁_inv (BraidClosure.mkR3 (Φ₁ (p.1, p.2)).1 (Φ₁ (p.1, p.2)).2 0) =
        BraidClosure.mkR3 p.1 p.2 0 at hleft
      rw [Prod.mk.eta] at hleft
      dsimp only [ψ]
      rw [hleft]
      change Φ₂ (p.1, p.2) = Φ₂ p
      rw [Prod.mk.eta]

    have hψinv_on_Φ₂ : ∀ p ∈ convC, ψ_inv (Φ₂ p) = Φ₁ p := by
      intro p hp
      have hx : BraidClosure.mkR3 p.1 p.2 0 ∈ zcsPrism3D convC := by
        refine ⟨?_, ?_, ?_⟩
        · change (p.1, p.2) ∈ convC; rwa [Prod.mk.eta]
        · change (0 : ℝ) ≤ 0; norm_num
        · change (0 : ℝ) ≤ 1; norm_num
      have hleft := hPL₂.2.2.2.2.1 (BraidClosure.mkR3 p.1 p.2 0) hx
      unfold liftStrip2D at hleft
      change F₂_inv (BraidClosure.mkR3 (Φ₂ (p.1, p.2)).1 (Φ₂ (p.1, p.2)).2 0) =
        BraidClosure.mkR3 p.1 p.2 0 at hleft
      rw [Prod.mk.eta] at hleft
      dsimp only [ψ_inv]
      rw [hleft]
      change Φ₁ (p.1, p.2) = Φ₁ p
      rw [Prod.mk.eta]

    have hChordMem : ∀ (i : Fin M), ∀ α ∈ Set.Icc (0 : ℝ) 1,
        let ci : ℝ × ℝ := ((i.val : ℝ), (i.val : ℝ) ^ 2)
        let j : ℕ := (i.val + 1) % M
        let ci1 : ℝ × ℝ := ((j : ℝ), (j : ℝ) ^ 2)
        (1 - α) • ci + α • ci1 ∈ convC := by
      intro i α hα ci j ci1
      have hci : ci ∈ convC := by
        refine subset_convexHull ℝ {p | p ∈ C_par} ?_
        change ci ∈ parabolaPoly M
        exact List.mem_ofFn.mpr ⟨i, rfl⟩
      have hci1 : ci1 ∈ convC := by
        refine subset_convexHull ℝ {p | p ∈ C_par} ?_
        change ci1 ∈ parabolaPoly M
        exact List.mem_ofFn.mpr ⟨⟨j, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩, rfl⟩
      exact (convex_convexHull ℝ _) hci hci1 (sub_nonneg.mpr hα.2) hα.1 (sub_add_cancel 1 α)

    refine ⟨ψ, ψ_inv, ⟨hPAEqOn hPAComp₁₂ hFiber₁, hPAEqOn hPAComp₂₁ hFiber₂, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro y hy
      obtain ⟨p, hp, hΦ₁p⟩ := hBij₁.surjOn hy.1
      refine ⟨?_, hy.2⟩
      change ψ (y 0, y 1) ∈ filledPoly2D P₂
      rw [← hΦ₁p, hψ_on_Φ₁ p hp]
      exact hBij₂.mapsTo hp
    · intro z hz
      obtain ⟨p, hp, hΦ₂p⟩ := hBij₂.surjOn hz.1
      refine ⟨?_, hz.2⟩
      change ψ_inv (z 0, z 1) ∈ filledPoly2D P₁
      rw [← hΦ₂p, hψinv_on_Φ₂ p hp]
      exact hBij₁.mapsTo hp
    · intro y hy
      obtain ⟨p, hp, hΦ₁p⟩ := hBij₁.surjOn hy.1
      unfold liftStrip2D
      change BraidClosure.mkR3 (ψ_inv (ψ (y 0, y 1))).1 (ψ_inv (ψ (y 0, y 1))).2 (y 2) = y
      rw [← hΦ₁p, hψ_on_Φ₁ p hp, hψinv_on_Φ₂ p hp, hΦ₁p]
      exact hR3_ext rfl rfl rfl
    · intro z hz
      obtain ⟨p, hp, hΦ₂p⟩ := hBij₂.surjOn hz.1
      unfold liftStrip2D
      change BraidClosure.mkR3 (ψ (ψ_inv (z 0, z 1))).1 (ψ (ψ_inv (z 0, z 1))).2 (z 2) = z
      rw [← hΦ₂p, hψinv_on_Φ₂ p hp, hψ_on_Φ₁ p hp, hΦ₂p]
      exact hR3_ext rfl rfl rfl
    · intro i hi₂ hj₂ α hα
      have h1 := hEdge₁ i i.isLt (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) α hα
      have h2 := hEdge₂ i hi₂ hj₂ α hα
      dsimp only at h1 h2
      rw [← h1, hψ_on_Φ₁ _ (hChordMem i α hα), h2]
    · intro i hi₁ hj₁ α hα
      have hi_M : i.val < M := by dsimp [M]; omega
      let i_M : Fin M := ⟨i.val, hi_M⟩
      have hj_eq : (i.val + 1) % P₂.length = (i.val + 1) % M := by
        dsimp only [M]
        rw [hLenP12]
      have hj₂ : (i.val + 1) % M < P₂.length := by
        rw [← hj_eq]
        exact Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)
      have hj₁' : (i.val + 1) % M < P₁.length := by
        rw [← hj_eq]
        exact hj₁
      have h2 := hEdge₂ i_M i.isLt hj₂ α hα
      have h1 := hEdge₁ i_M hi₁ hj₁' α hα
      dsimp only [i_M] at h1 h2
      have h2' : Φ₂ ((1 - α) • ((i.val : ℝ), (i.val : ℝ) ^ 2) +
          α • ((((i.val + 1) % M : ℕ) : ℝ), (((i.val + 1) % M : ℕ) : ℝ) ^ 2)) =
          (1 - α) • (P₂[i.val]'i.isLt) +
            α • (P₂[(i.val + 1) % P₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) := by
        rw [h2, hGetCongr P₂ hj₂ _ hj_eq.symm]
      have h1' : Φ₁ ((1 - α) • ((i.val : ℝ), (i.val : ℝ) ^ 2) +
          α • ((((i.val + 1) % M : ℕ) : ℝ), (((i.val + 1) % M : ℕ) : ℝ) ^ 2)) =
          (1 - α) • (P₁[i.val]'hi₁) + α • (P₁[(i.val + 1) % P₂.length]'hj₁) := by
        rw [h1, hGetCongr P₁ hj₁' hj₁ hj_eq.symm]
      rw [← h2', hψinv_on_Φ₂ _ (hChordMem i_M α hα), h1']

  
  
  
  have hSeamAndBdry : ∀ (C_a C_b : List (ℝ × ℝ)),
      2 ≤ C_a.length →
      C_a.length = C_b.length →
      (∀ (ha0 : 0 < C_a.length) (haL : C_a.length - 1 < C_a.length)
         (hb0 : 0 < C_b.length) (hbL : C_b.length - 1 < C_b.length),
        C_a[0]'ha0 = (0, -(3 / 16)) ∧
        C_a[C_a.length - 1]'haL = (0, 3 / 16) ∧
        C_b[0]'hb0 = (0, -(3 / 16)) ∧
        C_b[C_b.length - 1]'hbL = (0, 3 / 16)) →
      let Q_La := zcsLeftPoly2D x_L C_a
      let Q_Ra := zcsRightPoly2D x_R C_a
      let Q_Lb := zcsLeftPoly2D x_L C_b
      let Q_Rb := zcsRightPoly2D x_R C_b
      Q_La.length = Q_Lb.length ∧
      Q_Ra.length = Q_Rb.length ∧
      ∀ (ψ_L ψ_R : ℝ × ℝ → ℝ × ℝ),
        edgeAffProp Q_La Q_Lb ψ_L →
        edgeAffProp Q_Ra Q_Rb ψ_R →
        (∀ (k : ℕ) (hka : k + 1 < C_a.length) (hkb : k + 1 < C_b.length),
          ∀ α ∈ Set.Icc (0 : ℝ) 1,
            let p := (1 - α) • (C_a[k]'(Nat.lt_of_succ_lt hka)) + α • (C_a[k + 1]'hka)
            let q := (1 - α) • (C_b[k]'(Nat.lt_of_succ_lt hkb)) + α • (C_b[k + 1]'hkb)
            p ∈ filledPoly2D Q_La ∧ ψ_L p = q ∧ ψ_R p = q) ∧
        (∀ u ∈ polyChainSet2D C_a, ψ_L u = ψ_R u) ∧
        (∀ u ∈ zcsRectBdry2D x_L x_R,
          (u ∈ filledPoly2D Q_La ∧ ψ_L u = u) ∨ (u ∈ filledPoly2D Q_Ra ∧ ψ_R u = u)) := by
    intro C_a C_b hLen2_ab hLenEq_ab hEnds_ab Q_La Q_Ra Q_Lb Q_Rb
    have hLenQL : ∀ (x_0 : ℝ) (C : List (ℝ × ℝ)), (zcsLeftPoly2D x_0 C).length = 2 + C.length := by
      intro x_0 C
      simp only [zcsLeftPoly2D, List.length_append, List.length_cons, List.length_nil]
    have hLenQR : ∀ (x_0 : ℝ) (C : List (ℝ × ℝ)), (zcsRightPoly2D x_0 C).length = 2 + C.length := by
      intro x_0 C
      simp only [zcsRightPoly2D, List.length_append, List.length_reverse, List.length_cons,
        List.length_nil]
    have hGetQL0 : ∀ (x_0 : ℝ) (C : List (ℝ × ℝ)) (h : 0 < (zcsLeftPoly2D x_0 C).length),
        (zcsLeftPoly2D x_0 C)[0]'h = (x_0, 3 / 16) := by
      intro x_0 C h; simp [zcsLeftPoly2D]
    have hGetQL1 : ∀ (x_0 : ℝ) (C : List (ℝ × ℝ)) (h : 1 < (zcsLeftPoly2D x_0 C).length),
        (zcsLeftPoly2D x_0 C)[1]'h = (x_0, -(3 / 16)) := by
      intro x_0 C h; simp [zcsLeftPoly2D]
    have hGetQL2 : ∀ (x_0 : ℝ) (C : List (ℝ × ℝ)) (k : ℕ) (hk : k < C.length)
        (h : 2 + k < (zcsLeftPoly2D x_0 C).length),
        (zcsLeftPoly2D x_0 C)[2 + k]'h = C[k]'hk := by
      intro x_0 C k hk h
      have h' : 2 + k < ([(x_0, 3 / 16), (x_0, -(3 / 16))] ++ C).length := h
      change ([(x_0, 3 / 16), (x_0, -(3 / 16))] ++ C)[2 + k]'h' = C[k]'hk
      rw [List.getElem_append_right (by simp)]
      exact hGetCongr C _ hk (by simp)
    have hGetQR0 : ∀ (x_0 : ℝ) (C : List (ℝ × ℝ)) (h : 0 < (zcsRightPoly2D x_0 C).length),
        (zcsRightPoly2D x_0 C)[0]'h = (x_0, -(3 / 16)) := by
      intro x_0 C h; simp [zcsRightPoly2D]
    have hGetQR1 : ∀ (x_0 : ℝ) (C : List (ℝ × ℝ)) (h : 1 < (zcsRightPoly2D x_0 C).length),
        (zcsRightPoly2D x_0 C)[1]'h = (x_0, 3 / 16) := by
      intro x_0 C h; simp [zcsRightPoly2D]
    have hGetQR2 : ∀ (x_0 : ℝ) (C : List (ℝ × ℝ)) (s : ℕ) (hs : s < C.length)
        (h : 2 + s < (zcsRightPoly2D x_0 C).length) (hrev : C.length - 1 - s < C.length),
        (zcsRightPoly2D x_0 C)[2 + s]'h = C[C.length - 1 - s]'hrev := by
      intro x_0 C s hs h hrev
      have h' : 2 + s < ([(x_0, -(3 / 16)), (x_0, 3 / 16)] ++ C.reverse).length := h
      change ([(x_0, -(3 / 16)), (x_0, 3 / 16)] ++ C.reverse)[2 + s]'h' = C[C.length - 1 - s]'hrev
      rw [List.getElem_append_right (by simp), List.getElem_reverse]
      exact hGetCongr C _ hrev (by simp)
    have hEdgeInFilled : ∀ (Q : List (ℝ × ℝ)) (i : Fin Q.length),
        ∀ α ∈ Set.Icc (0 : ℝ) 1,
        (1 - α) • (Q[i.val]'i.isLt) +
          α • (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ∈
          filledPoly2D Q := by
      intro Q i α hα
      left
      rw [polyEdgeSet2D, Set.mem_iUnion]
      exact ⟨i, 1 - α, α, sub_nonneg.mpr hα.2, hα.1, sub_add_cancel 1 α, rfl⟩
    have hLenL : Q_La.length = Q_Lb.length := by
      dsimp only [Q_La, Q_Lb]; rw [hLenQL, hLenQL, hLenEq_ab]
    have hLenR : Q_Ra.length = Q_Rb.length := by
      dsimp only [Q_Ra, Q_Rb]; rw [hLenQR, hLenQR, hLenEq_ab]
    have ha0 : 0 < C_a.length := by omega
    have haL : C_a.length - 1 < C_a.length := by omega
    have hb0 : 0 < C_b.length := by omega
    have hbL : C_b.length - 1 < C_b.length := by omega
    obtain ⟨hCa_0, hCa_L, hCb_0, hCb_L⟩ := hEnds_ab ha0 haL hb0 hbL
    refine ⟨hLenL, hLenR, ?_⟩
    intro ψ_L ψ_R hAffL hAffR
    have hSegEval : ∀ (k : ℕ) (hka : k + 1 < C_a.length) (hkb : k + 1 < C_b.length),
        ∀ α ∈ Set.Icc (0 : ℝ) 1,
          let p := (1 - α) • (C_a[k]'(Nat.lt_of_succ_lt hka)) + α • (C_a[k + 1]'hka)
          let q := (1 - α) • (C_b[k]'(Nat.lt_of_succ_lt hkb)) + α • (C_b[k + 1]'hkb)
          p ∈ filledPoly2D Q_La ∧ ψ_L p = q ∧ ψ_R p = q := by
      intro k hka hkb α hα p q
      have hka_0 : k < C_a.length := Nat.lt_of_succ_lt hka
      have hkb_0 : k < C_b.length := Nat.lt_of_succ_lt hkb
      have hiLa : 2 + k < Q_La.length := by dsimp [Q_La]; rw [hLenQL]; omega
      have hiLb : 2 + k < Q_Lb.length := hLenL ▸ hiLa
      have hjL_mod : (2 + k + 1) % Q_La.length = 2 + (k + 1) := by
        have hlt : 2 + k + 1 < Q_La.length := by dsimp [Q_La]; rw [hLenQL]; omega
        rw [Nat.mod_eq_of_lt hlt]
        omega
      have hjLb : (2 + k + 1) % Q_La.length < Q_Lb.length := by
        rw [hjL_mod]; dsimp [Q_Lb]; rw [hLenQL]; omega
      have hp_eq_L : (1 - α) • (Q_La[2 + k]'hiLa) +
          α • (Q_La[(2 + k + 1) % Q_La.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hiLa))) = p := by
        have h0 : Q_La[2 + k]'hiLa = C_a[k]'hka_0 := hGetQL2 x_L C_a k hka_0 hiLa
        have h1 : Q_La[(2 + k + 1) % Q_La.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hiLa)) =
            C_a[k + 1]'hka := by
          have hidx : Q_La[(2 + k + 1) % Q_La.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hiLa)) =
              Q_La[2 + (k + 1)]'(by dsimp [Q_La]; rw [hLenQL]; omega) :=
            hGetCongr Q_La _ _ hjL_mod
          rw [hidx]
          exact hGetQL2 x_L C_a (k + 1) hka _
        rw [h0, h1]
      have hq_eq_L : (1 - α) • (Q_Lb[2 + k]'hiLb) +
          α • (Q_Lb[(2 + k + 1) % Q_La.length]'hjLb) = q := by
        have h0 : Q_Lb[2 + k]'hiLb = C_b[k]'hkb_0 := hGetQL2 x_L C_b k hkb_0 hiLb
        have h1 : Q_Lb[(2 + k + 1) % Q_La.length]'hjLb = C_b[k + 1]'hkb := by
          have hidx : Q_Lb[(2 + k + 1) % Q_La.length]'hjLb =
              Q_Lb[2 + (k + 1)]'(by dsimp [Q_Lb]; rw [hLenQL]; omega) :=
            hGetCongr Q_Lb _ _ hjL_mod
          rw [hidx]
          exact hGetQL2 x_L C_b (k + 1) hkb _
        rw [h0, h1]
      have hp_mem : p ∈ filledPoly2D Q_La := by
        rw [← hp_eq_L]
        exact hEdgeInFilled Q_La ⟨2 + k, hiLa⟩ α hα
      have hψL_p : ψ_L p = q := by
        have h := hAffL ⟨2 + k, hiLa⟩ hiLb hjLb α hα
        dsimp only at h
        rwa [hp_eq_L, hq_eq_L] at h
      let s : ℕ := C_a.length - 2 - k
      have hs1_lt : s + 1 < C_a.length := by dsimp [s]; omega
      have hs_lta : s < C_a.length := Nat.lt_of_succ_lt hs1_lt
      have hs_ltb : s < C_b.length := hLenEq_ab ▸ hs_lta
      have hs1_ltb : s + 1 < C_b.length := hLenEq_ab ▸ hs1_lt
      have hiRa : 2 + s < Q_Ra.length := by dsimp [Q_Ra]; rw [hLenQR]; omega
      have hiRb : 2 + s < Q_Rb.length := hLenR ▸ hiRa
      have hjR_mod : (2 + s + 1) % Q_Ra.length = 2 + (s + 1) := by
        have hlt : 2 + s + 1 < Q_Ra.length := by dsimp [Q_Ra]; rw [hLenQR]; omega
        rw [Nat.mod_eq_of_lt hlt]
        omega
      have hjRb : (2 + s + 1) % Q_Ra.length < Q_Rb.length := by
        rw [hjR_mod]; dsimp [Q_Rb]; rw [hLenQR]; omega
      let β : ℝ := 1 - α
      have hβ : β ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [β]; linarith [hα.2], by dsimp [β]; linarith [hα.1]⟩
      have hp_eq_R : (1 - β) • (Q_Ra[2 + s]'hiRa) +
          β • (Q_Ra[(2 + s + 1) % Q_Ra.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hiRa))) = p := by
        have h0 : Q_Ra[2 + s]'hiRa = C_a[k + 1]'hka := by
          rw [hGetQR2 x_R C_a s hs_lta hiRa (by omega)]
          exact hGetCongr C_a _ hka (by dsimp [s]; omega)
        have h1 : Q_Ra[(2 + s + 1) % Q_Ra.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hiRa)) =
            C_a[k]'hka_0 := by
          have hidx : Q_Ra[(2 + s + 1) % Q_Ra.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hiRa)) =
              Q_Ra[2 + (s + 1)]'(by dsimp [Q_Ra]; rw [hLenQR]; omega) :=
            hGetCongr Q_Ra _ _ hjR_mod
          rw [hidx, hGetQR2 x_R C_a (s + 1) hs1_lt _ (by omega)]
          exact hGetCongr C_a _ hka_0 (by dsimp [s]; omega)
        rw [h0, h1]
        dsimp only [β, p]
        ext <;> dsimp <;> ring
      have hq_eq_R : (1 - β) • (Q_Rb[2 + s]'hiRb) +
          β • (Q_Rb[(2 + s + 1) % Q_Ra.length]'hjRb) = q := by
        have h0 : Q_Rb[2 + s]'hiRb = C_b[k + 1]'hkb := by
          rw [hGetQR2 x_R C_b s hs_ltb hiRb (by omega)]
          exact hGetCongr C_b _ hkb (by dsimp [s]; omega)
        have h1 : Q_Rb[(2 + s + 1) % Q_Ra.length]'hjRb = C_b[k]'hkb_0 := by
          have hidx : Q_Rb[(2 + s + 1) % Q_Ra.length]'hjRb =
              Q_Rb[2 + (s + 1)]'(by dsimp [Q_Rb]; rw [hLenQR]; omega) :=
            hGetCongr Q_Rb _ _ hjR_mod
          rw [hidx, hGetQR2 x_R C_b (s + 1) hs1_ltb _ (by omega)]
          exact hGetCongr C_b _ hkb_0 (by dsimp [s]; omega)
        rw [h0, h1]
        dsimp only [β, q]
        ext <;> dsimp <;> ring
      have hψR_p : ψ_R p = q := by
        have h := hAffR ⟨2 + s, hiRa⟩ hiRb hjRb β hβ
        dsimp only at h
        rwa [hp_eq_R, hq_eq_R] at h
      exact ⟨hp_mem, hψL_p, hψR_p⟩

    refine ⟨hSegEval, ?_, ?_⟩
    · intro u hu
      rw [polyChainSet2D, Set.mem_iUnion] at hu
      rcases hu with ⟨⟨k, hk_sub⟩, s, t, hs, ht, hst, rfl⟩
      have hka : k + 1 < C_a.length := Nat.add_lt_of_lt_sub hk_sub
      have hkb : k + 1 < C_b.length := hLenEq_ab ▸ hka
      have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht, by linarith⟩
      have hs_eq : s = 1 - t := by linarith
      rw [hs_eq]
      obtain ⟨_, hL, hR⟩ := hSegEval k hka hkb t ht_mem
      exact hL.trans hR.symm
    · intro u ⟨⟨hx_lo, hx_hi, hy_abs⟩, hcases⟩
      rcases abs_le.mp hy_abs with ⟨hy_lo, hy_hi⟩
      have hFixedEdgeL : ∀ (i : ℕ) (hi1 : i < Q_La.length) (p₀ p₁ : ℝ × ℝ) (α : ℝ),
          α ∈ Set.Icc (0 : ℝ) 1 →
          Q_La[i]'hi1 = p₀ →
          Q_Lb[i]'(hLenL ▸ hi1) = p₀ →
          Q_La[(i + 1) % Q_La.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi1)) = p₁ →
          Q_Lb[(i + 1) % Q_La.length]'(hLenL ▸ Nat.mod_lt _ (Nat.zero_lt_of_lt hi1)) = p₁ →
          (1 - α) • p₀ + α • p₁ = u →
          u ∈ filledPoly2D Q_La ∧ ψ_L u = u := by
        intro i hi1 p₀ p₁ α hα he10 he20 he11 he21 hu_eq
        have hi2 : i < Q_Lb.length := hLenL ▸ hi1
        have hj2 : (i + 1) % Q_La.length < Q_Lb.length :=
          hLenL ▸ Nat.mod_lt _ (Nat.zero_lt_of_lt hi1)
        have hsrc : (1 - α) • (Q_La[i]'hi1) +
            α • (Q_La[(i + 1) % Q_La.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi1))) = u := by
          rw [he10, he11, hu_eq]
        have htgt : (1 - α) • (Q_Lb[i]'hi2) +
            α • (Q_Lb[(i + 1) % Q_La.length]'hj2) = u := by
          rw [he20, he21, hu_eq]
        refine ⟨hsrc ▸ hEdgeInFilled Q_La ⟨i, hi1⟩ α hα, ?_⟩
        have h := hAffL ⟨i, hi1⟩ hi2 hj2 α hα
        dsimp only at h
        rwa [hsrc, htgt] at h
      have hFixedEdgeR : ∀ (i : ℕ) (hi1 : i < Q_Ra.length) (p₀ p₁ : ℝ × ℝ) (α : ℝ),
          α ∈ Set.Icc (0 : ℝ) 1 →
          Q_Ra[i]'hi1 = p₀ →
          Q_Rb[i]'(hLenR ▸ hi1) = p₀ →
          Q_Ra[(i + 1) % Q_Ra.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi1)) = p₁ →
          Q_Rb[(i + 1) % Q_Ra.length]'(hLenR ▸ Nat.mod_lt _ (Nat.zero_lt_of_lt hi1)) = p₁ →
          (1 - α) • p₀ + α • p₁ = u →
          u ∈ filledPoly2D Q_Ra ∧ ψ_R u = u := by
        intro i hi1 p₀ p₁ α hα he10 he20 he11 he21 hu_eq
        have hi2 : i < Q_Rb.length := hLenR ▸ hi1
        have hj2 : (i + 1) % Q_Ra.length < Q_Rb.length :=
          hLenR ▸ Nat.mod_lt _ (Nat.zero_lt_of_lt hi1)
        have hsrc : (1 - α) • (Q_Ra[i]'hi1) +
            α • (Q_Ra[(i + 1) % Q_Ra.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi1))) = u := by
          rw [he10, he11, hu_eq]
        have htgt : (1 - α) • (Q_Rb[i]'hi2) +
            α • (Q_Rb[(i + 1) % Q_Ra.length]'hj2) = u := by
          rw [he20, he21, hu_eq]
        refine ⟨hsrc ▸ hEdgeInFilled Q_Ra ⟨i, hi1⟩ α hα, ?_⟩
        have h := hAffR ⟨i, hi1⟩ hi2 hj2 α hα
        dsimp only at h
        rwa [hsrc, htgt] at h
      have h0La : 0 < Q_La.length := by dsimp [Q_La]; rw [hLenQL]; omega
      have h1La : 1 < Q_La.length := by dsimp [Q_La]; rw [hLenQL]; omega
      have h2La : 2 < Q_La.length := by dsimp [Q_La]; rw [hLenQL]; omega
      have hLastLa : C_a.length + 1 < Q_La.length := by dsimp [Q_La]; rw [hLenQL]; omega
      have h0Ra : 0 < Q_Ra.length := by dsimp [Q_Ra]; rw [hLenQR]; omega
      have h1Ra : 1 < Q_Ra.length := by dsimp [Q_Ra]; rw [hLenQR]; omega
      have h2Ra : 2 < Q_Ra.length := by dsimp [Q_Ra]; rw [hLenQR]; omega
      have hLastRa : C_a.length + 1 < Q_Ra.length := by dsimp [Q_Ra]; rw [hLenQR]; omega
      rcases hcases with hu_xL | hu_xR | hu_yabs
      · left
        let α : ℝ := (3 / 16 - u.2) / (3 / 8)
        have hmod : (0 + 1) % Q_La.length = 1 := Nat.mod_eq_of_lt h1La
        refine hFixedEdgeL 0 h0La (x_L, 3 / 16) (x_L, -(3 / 16)) α
          ⟨by dsimp [α]; linarith, by dsimp [α]; linarith⟩
          (hGetQL0 x_L C_a _) (hGetQL0 x_L C_b _)
          ((hGetCongr Q_La _ h1La hmod).trans (hGetQL1 x_L C_a h1La))
          ((hGetCongr Q_Lb _ (hLenL ▸ h1La) hmod).trans (hGetQL1 x_L C_b _)) ?_
        refine Prod.ext ?_ ?_ <;> dsimp only [α, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
          Prod.snd_add, smul_eq_mul] <;> linarith
      · right
        let α : ℝ := (u.2 + 3 / 16) / (3 / 8)
        have hmod : (0 + 1) % Q_Ra.length = 1 := Nat.mod_eq_of_lt h1Ra
        refine hFixedEdgeR 0 h0Ra (x_R, -(3 / 16)) (x_R, 3 / 16) α
          ⟨by dsimp [α]; linarith, by dsimp [α]; linarith⟩
          (hGetQR0 x_R C_a _) (hGetQR0 x_R C_b _)
          ((hGetCongr Q_Ra _ h1Ra hmod).trans (hGetQR1 x_R C_a h1Ra))
          ((hGetCongr Q_Rb _ (hLenR ▸ h1Ra) hmod).trans (hGetQR1 x_R C_b _)) ?_
        refine Prod.ext ?_ ?_ <;> dsimp only [α, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
          Prod.snd_add, smul_eq_mul] <;> linarith
      · have hy_or : u.2 = 3 / 16 ∨ u.2 = -(3 / 16) := by
          rcases le_or_gt 0 u.2 with h0 | h0
          · left; linarith [abs_of_nonneg h0]
          · right; linarith [abs_of_neg h0]
        have hnxL_pos : 0 < -x_L := neg_pos.mpr hxL
        have hxL_ne : x_L ≠ 0 := ne_of_lt hxL
        have hxR_ne : x_R ≠ 0 := ne_of_gt hxR
        rcases hy_or with hy_top | hy_bot
        · rcases le_total u.1 0 with hux_le0 | hux_ge0
          · left
            let α : ℝ := (-u.1) / (-x_L)
            have hα : α ∈ Set.Icc (0 : ℝ) 1 :=
              ⟨div_nonneg (by linarith) (le_of_lt hnxL_pos),
               (div_le_one hnxL_pos).mpr (by linarith)⟩
            have hmod : (C_a.length + 1 + 1) % Q_La.length = 0 := by
              have hEqLen : C_a.length + 1 + 1 = Q_La.length := by dsimp [Q_La]; rw [hLenQL]; omega
              rw [hEqLen, Nat.mod_self]
            have hCL1 : Q_La[C_a.length + 1]'hLastLa = (0, 3 / 16) := by
              have hidx : Q_La[C_a.length + 1]'hLastLa =
                  Q_La[2 + (C_a.length - 1)]'(by dsimp [Q_La]; rw [hLenQL]; omega) :=
                hGetCongr Q_La _ _ (by omega)
              rw [hidx, hGetQL2 x_L C_a (C_a.length - 1) haL _, hCa_L]
            have hCL2 : Q_Lb[C_a.length + 1]'(hLenL ▸ hLastLa) = (0, 3 / 16) := by
              have hidx : Q_Lb[C_a.length + 1]'(hLenL ▸ hLastLa) =
                  Q_Lb[2 + (C_b.length - 1)]'(by dsimp [Q_Lb]; rw [hLenQL]; omega) :=
                hGetCongr Q_Lb _ _ (by omega)
              rw [hidx, hGetQL2 x_L C_b (C_b.length - 1) hbL _, hCb_L]
            refine hFixedEdgeL (C_a.length + 1) hLastLa (0, 3 / 16) (x_L, 3 / 16) α hα
              hCL1 hCL2
              ((hGetCongr Q_La _ h0La hmod).trans (hGetQL0 x_L C_a h0La))
              ((hGetCongr Q_Lb _ (hLenL ▸ h0La) hmod).trans (hGetQL0 x_L C_b _)) ?_
            refine Prod.ext ?_ ?_
            · dsimp only [α, Prod.smul_fst, Prod.fst_add, smul_eq_mul]
              field_simp [hxL_ne]
              ring
            · dsimp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
              linarith [hy_top]
          · right
            let α : ℝ := (x_R - u.1) / x_R
            have hα : α ∈ Set.Icc (0 : ℝ) 1 :=
              ⟨div_nonneg (by linarith) (le_of_lt hxR),
               (div_le_one hxR).mpr (by linarith)⟩
            have hmod : (1 + 1) % Q_Ra.length = 2 := Nat.mod_eq_of_lt h2Ra
            have hCR1 : Q_Ra[2]'h2Ra = (0, 3 / 16) := by
              have hidx : Q_Ra[2]'h2Ra = Q_Ra[2 + 0]'h2Ra := rfl
              rw [hidx, hGetQR2 x_R C_a 0 ha0 h2Ra (by omega)]
              exact (hGetCongr C_a _ haL (by omega)).trans hCa_L
            have hCR2 : Q_Rb[2]'(hLenR ▸ h2Ra) = (0, 3 / 16) := by
              have hidx : Q_Rb[2]'(hLenR ▸ h2Ra) = Q_Rb[2 + 0]'(hLenR ▸ h2Ra) := rfl
              rw [hidx, hGetQR2 x_R C_b 0 hb0 (hLenR ▸ h2Ra) (by omega)]
              exact (hGetCongr C_b _ hbL (by omega)).trans hCb_L
            refine hFixedEdgeR 1 h1Ra (x_R, 3 / 16) (0, 3 / 16) α hα
              (hGetQR1 x_R C_a h1Ra) (hGetQR1 x_R C_b _)
              ((hGetCongr Q_Ra _ h2Ra hmod).trans hCR1)
              ((hGetCongr Q_Rb _ (hLenR ▸ h2Ra) hmod).trans hCR2) ?_
            refine Prod.ext ?_ ?_
            · dsimp only [α, Prod.smul_fst, Prod.fst_add, smul_eq_mul]
              field_simp [hxR_ne]
              ring
            · dsimp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
              linarith [hy_top]
        · rcases le_total u.1 0 with hux_le0 | hux_ge0
          · left
            let α : ℝ := (u.1 - x_L) / (-x_L)
            have hα : α ∈ Set.Icc (0 : ℝ) 1 :=
              ⟨div_nonneg (by linarith) (le_of_lt hnxL_pos),
               (div_le_one hnxL_pos).mpr (by linarith)⟩
            have hmod : (1 + 1) % Q_La.length = 2 := Nat.mod_eq_of_lt h2La
            have hCL1 : Q_La[2]'h2La = (0, -(3 / 16)) := by
              have hidx : Q_La[2]'h2La = Q_La[2 + 0]'h2La := rfl
              rw [hidx, hGetQL2 x_L C_a 0 ha0 h2La, hCa_0]
            have hCL2 : Q_Lb[2]'(hLenL ▸ h2La) = (0, -(3 / 16)) := by
              have hidx : Q_Lb[2]'(hLenL ▸ h2La) = Q_Lb[2 + 0]'(hLenL ▸ h2La) := rfl
              rw [hidx, hGetQL2 x_L C_b 0 hb0 (hLenL ▸ h2La), hCb_0]
            refine hFixedEdgeL 1 h1La (x_L, -(3 / 16)) (0, -(3 / 16)) α hα
              (hGetQL1 x_L C_a h1La) (hGetQL1 x_L C_b _)
              ((hGetCongr Q_La _ h2La hmod).trans hCL1)
              ((hGetCongr Q_Lb _ (hLenL ▸ h2La) hmod).trans hCL2) ?_
            refine Prod.ext ?_ ?_
            · dsimp only [α, Prod.smul_fst, Prod.fst_add, smul_eq_mul]
              field_simp [hxL_ne]
              ring
            · dsimp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
              linarith [hy_bot]
          · right
            let α : ℝ := u.1 / x_R
            have hα : α ∈ Set.Icc (0 : ℝ) 1 :=
              ⟨div_nonneg hux_ge0 (le_of_lt hxR),
               (div_le_one hxR).mpr hx_hi⟩
            have hmod : (C_a.length + 1 + 1) % Q_Ra.length = 0 := by
              have hEqLen : C_a.length + 1 + 1 = Q_Ra.length := by dsimp [Q_Ra]; rw [hLenQR]; omega
              rw [hEqLen, Nat.mod_self]
            have hCR1 : Q_Ra[C_a.length + 1]'hLastRa = (0, -(3 / 16)) := by
              have hidx : Q_Ra[C_a.length + 1]'hLastRa =
                  Q_Ra[2 + (C_a.length - 1)]'(by dsimp [Q_Ra]; rw [hLenQR]; omega) :=
                hGetCongr Q_Ra _ _ (by omega)
              rw [hidx, hGetQR2 x_R C_a (C_a.length - 1) haL _ (by omega)]
              exact (hGetCongr C_a _ ha0 (by omega)).trans hCa_0
            have hCR2 : Q_Rb[C_a.length + 1]'(hLenR ▸ hLastRa) = (0, -(3 / 16)) := by
              have hidx : Q_Rb[C_a.length + 1]'(hLenR ▸ hLastRa) =
                  Q_Rb[2 + (C_b.length - 1)]'(by dsimp [Q_Rb]; rw [hLenQR]; omega) :=
                hGetCongr Q_Rb _ _ (by omega)
              rw [hidx, hGetQR2 x_R C_b (C_b.length - 1) hbL _ (by omega)]
              exact (hGetCongr C_b _ hb0 (by omega)).trans hCb_0
            refine hFixedEdgeR (C_a.length + 1) hLastRa (0, -(3 / 16)) (x_R, -(3 / 16)) α hα
              hCR1 hCR2
              ((hGetCongr Q_Ra _ h0Ra hmod).trans (hGetQR0 x_R C_a h0Ra))
              ((hGetCongr Q_Rb _ (hLenR ▸ h0Ra) hmod).trans (hGetQR0 x_R C_b _)) ?_
            refine Prod.ext ?_ ?_
            · dsimp only [α, Prod.smul_fst, Prod.fst_add, smul_eq_mul]
              field_simp [hxR_ne]
              ring
            · dsimp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
              linarith [hy_bot]

  
  
  
  let Q_L1 := zcsLeftPoly2D x_L C₁
  let Q_R1 := zcsRightPoly2D x_R C₁
  let Q_L2 := zcsLeftPoly2D x_L C₂
  let Q_R2 := zcsRightPoly2D x_R C₂
  let D_L1 := filledPoly2D Q_L1
  let D_R1 := filledPoly2D Q_R1
  let D_L2 := filledPoly2D Q_L2
  let D_R2 := filledPoly2D Q_R2

  obtain ⟨hLenL, hLenR, hEvalFwd⟩ := hSeamAndBdry C₁ C₂ hLen2 hLenEq hEnds
  have hEnds_symm : ∀ (h20 : 0 < C₂.length) (h2L : C₂.length - 1 < C₂.length)
      (h10 : 0 < C₁.length) (h1L : C₁.length - 1 < C₁.length),
      C₂[0]'h20 = (0, -(3 / 16)) ∧
      C₂[C₂.length - 1]'h2L = (0, 3 / 16) ∧
      C₁[0]'h10 = (0, -(3 / 16)) ∧
      C₁[C₁.length - 1]'h1L = (0, 3 / 16) := by
    intro h20 h2L h10 h1L
    obtain ⟨e10, e1L, e20, e2L⟩ := hEnds h10 h1L h20 h2L
    exact ⟨e20, e2L, e10, e1L⟩
  obtain ⟨_, _, hEvalInv⟩ := hSeamAndBdry C₂ C₁ (hLenEq ▸ hLen2) hLenEq.symm hEnds_symm

  obtain ⟨ψ_L, ψ_L_inv, hPL_L, hAff_L, hAff_Linv⟩ :=
    hParabolaPrismPair Q_L1 Q_L2 hLenL hSimp_L1 hSimp_L2
      (hWitGen Q_L1 tris_L1 hSimp_L1 hTri_L1)
      (hWitGen Q_L2 tris_L2 hSimp_L2 hTri_L2)
  obtain ⟨ψ_R, ψ_R_inv, hPL_R, hAff_R, hAff_Rinv⟩ :=
    hParabolaPrismPair Q_R1 Q_R2 hLenR hSimp_R1 hSimp_R2
      (hWitGen Q_R1 tris_R1 hSimp_R1 hTri_R1)
      (hWitGen Q_R2 tris_R2 hSimp_R2 hTri_R2)

  obtain ⟨hSeg_fwd, hSeam_fwd, hBdry_fwd⟩ := hEvalFwd ψ_L ψ_R hAff_L hAff_R
  have hSeam_inv : ∀ v ∈ polyChainSet2D C₂, ψ_L_inv v = ψ_R_inv v :=
    (hEvalInv ψ_L_inv ψ_R_inv hAff_Linv hAff_Rinv).2.1

  have hDisj1 : Disjoint (interior (zcsPrism3D D_L1)) (interior (zcsPrism3D D_R1)) :=
    hDisjPrism D_L1 D_R1 C₁ hInter1
  have hDisj2 : Disjoint (interior (zcsPrism3D D_L2)) (interior (zcsPrism3D D_R2)) :=
    hDisjPrism D_L2 D_R2 C₂ hInter2

  have hClosedPrism : ∀ {S : Set (ℝ × ℝ)}, IsClosed S → IsClosed (zcsPrism3D S) := by
    intro S hClS
    exact (hClS.preimage ((hContCoord 0).prodMk (hContCoord 1))).inter
      (isClosed_Icc.preimage (hContCoord 2))
  have hAppendPart : ∀ {X₁ X₂ : Set R3} {L₁ L₂ : List PolyCell3},
      IsPolyCellPartition X₁ L₁ →
      IsPolyCellPartition X₂ L₂ →
      Disjoint (interior X₁) (interior X₂) →
      IsPolyCellPartition (X₁ ∪ X₂) (L₁ ++ L₂) := by
    intro X₁ X₂ L₁ L₂ hP₁ hP₂ hDisjInt
    have hSub₁ : ∀ H ∈ L₁, polyCellSet H ⊆ X₁ := by
      intro H hH x hx; rw [hP₁.2.2]; exact ⟨H, hH, hx⟩
    have hSub₂ : ∀ H ∈ L₂, polyCellSet H ⊆ X₂ := by
      intro H hH x hx; rw [hP₂.2.2]; exact ⟨H, hH, hx⟩
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      rcases List.mem_append.mp hH with h1 | h2
      · exact hP₁.1 H h1
      · exact hP₂.1 H h2
    · intro i j hij
      by_cases hi : i.val < L₁.length <;> by_cases hj : j.val < L₁.length
      · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
          (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
        rw [List.getElem_append_left hi, List.getElem_append_left hj]
        exact hP₁.2.1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ (fun h => hij (Fin.ext (Fin.mk.inj h)))
      · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
          (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
        rw [List.getElem_append_left hi, List.getElem_append_right (Nat.le_of_not_lt hj)]
        exact hDisjInt.mono (interior_mono (hSub₁ _ (List.getElem_mem _)))
          (interior_mono (hSub₂ _ (List.getElem_mem _)))
      · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
          (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
        rw [List.getElem_append_right (Nat.le_of_not_lt hi), List.getElem_append_left hj]
        exact hDisjInt.symm.mono (interior_mono (hSub₂ _ (List.getElem_mem _)))
          (interior_mono (hSub₁ _ (List.getElem_mem _)))
      · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
          (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
        have hi_len : i.val < L₁.length + L₂.length := by simpa [List.length_append] using i.isLt
        have hj_len : j.val < L₁.length + L₂.length := by simpa [List.length_append] using j.isLt
        rw [List.getElem_append_right (Nat.le_of_not_lt hi),
          List.getElem_append_right (Nat.le_of_not_lt hj)]
        refine hP₂.2.1 ⟨i.val - L₁.length, by omega⟩ ⟨j.val - L₁.length, by omega⟩ ?_
        intro h
        have hval : i.val - L₁.length = j.val - L₁.length := Fin.mk.inj h
        exact hij (Fin.ext (by omega))
    · ext x
      simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_append, hP₁.2.2, hP₂.2.2]
      constructor
      · rintro (⟨H, hH, hx⟩ | ⟨H, hH, hx⟩)
        · exact ⟨H, Or.inl hH, hx⟩
        · exact ⟨H, Or.inr hH, hx⟩
      · rintro ⟨H, hH | hH, hx⟩
        · exact Or.inl ⟨H, hH, hx⟩
        · exact Or.inr ⟨H, hH, hx⟩
  have hPastePA : ∀ {X₁ X₂ : Set R3} {F F₁ F₂ : R3 → R3},
      IsClosed X₁ → IsClosed X₂ →
      Disjoint (interior X₁) (interior X₂) →
      IsPiecewiseAffineMapOn X₁ F₁ →
      IsPiecewiseAffineMapOn X₂ F₂ →
      Set.EqOn F F₁ X₁ →
      Set.EqOn F F₂ X₂ →
      IsPiecewiseAffineMapOn (X₁ ∪ X₂) F := by
    intro X₁ X₂ F F₁ F₂ hCl₁ hCl₂ hDisj hPA₁ hPA₂ hEq₁ hEq₂
    have hCont : ContinuousOn F (X₁ ∪ X₂) :=
      (hPA₁.1.congr hEq₁).union_of_isClosed (hPA₂.1.congr hEq₂) hCl₁ hCl₂
    obtain ⟨L₁, hP₁, hA₁⟩ := hPA₁.2
    obtain ⟨L₂, hP₂, hA₂⟩ := hPA₂.2
    refine ⟨hCont, L₁ ++ L₂, hAppendPart hP₁ hP₂ hDisj, ?_⟩
    intro H hH
    rcases List.mem_append.mp hH with h1 | h2
    · obtain ⟨A, hA⟩ := hA₁ H h1
      refine ⟨A, (hEq₁.mono ?_).trans hA⟩
      intro x hx; rw [hP₁.2.2]; exact ⟨H, h1, hx⟩
    · obtain ⟨A, hA⟩ := hA₂ H h2
      refine ⟨A, (hEq₂.mono ?_).trans hA⟩
      intro x hx; rw [hP₂.2.2]; exact ⟨H, h2, hx⟩

  have h2DFrom3D : ∀ {A B : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ × ℝ},
      IsPLHomeoOn (zcsPrism3D A) (zcsPrism3D B) (liftStrip2D f) (liftStrip2D g) →
      Set.MapsTo f A B ∧ Set.MapsTo g B A ∧
      (∀ u ∈ A, g (f u) = u) ∧ (∀ v ∈ B, f (g v) = v) := by
    intro A B f g hPL
    have hMem0 : ∀ {S : Set (ℝ × ℝ)} {u : ℝ × ℝ},
        u ∈ S → BraidClosure.mkR3 u.1 u.2 0 ∈ zcsPrism3D S := by
      intro S u hu
      refine ⟨?_, ?_, ?_⟩
      · change (u.1, u.2) ∈ S; rwa [Prod.mk.eta]
      · change (0 : ℝ) ≤ 0; norm_num
      · change (0 : ℝ) ≤ 1; norm_num
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u hu
      have hm := hPL.2.2.1 (hMem0 hu)
      have hxy : ((liftStrip2D f (BraidClosure.mkR3 u.1 u.2 0)) 0,
          (liftStrip2D f (BraidClosure.mkR3 u.1 u.2 0)) 1) = f u := by
        unfold liftStrip2D
        change ((f (u.1, u.2)).1, (f (u.1, u.2)).2) = f u
        rw [Prod.mk.eta, Prod.mk.eta]
      exact hxy ▸ hm.1
    · intro v hv
      have hm := hPL.2.2.2.1 (hMem0 hv)
      have hxy : ((liftStrip2D g (BraidClosure.mkR3 v.1 v.2 0)) 0,
          (liftStrip2D g (BraidClosure.mkR3 v.1 v.2 0)) 1) = g v := by
        unfold liftStrip2D
        change ((g (v.1, v.2)).1, (g (v.1, v.2)).2) = g v
        rw [Prod.mk.eta, Prod.mk.eta]
      exact hxy ▸ hm.1
    · intro u hu
      have hl := hPL.2.2.2.2.1 (BraidClosure.mkR3 u.1 u.2 0) (hMem0 hu)
      have h0 := congrArg (fun p : R3 => p 0) hl
      have h1 := congrArg (fun p : R3 => p 1) hl
      unfold liftStrip2D at h0 h1
      change (g (f (u.1, u.2))).1 = u.1 at h0
      change (g (f (u.1, u.2))).2 = u.2 at h1
      rw [Prod.mk.eta] at h0 h1
      exact Prod.ext h0 h1
    · intro v hv
      have hr := hPL.2.2.2.2.2 (BraidClosure.mkR3 v.1 v.2 0) (hMem0 hv)
      have h0 := congrArg (fun p : R3 => p 0) hr
      have h1 := congrArg (fun p : R3 => p 1) hr
      unfold liftStrip2D at h0 h1
      change (f (g (v.1, v.2))).1 = v.1 at h0
      change (f (g (v.1, v.2))).2 = v.2 at h1
      rw [Prod.mk.eta] at h0 h1
      exact Prod.ext h0 h1

  obtain ⟨hMaps_L, hMaps_Linv, hLeft_L, hRight_L⟩ := h2DFrom3D hPL_L
  obtain ⟨hMaps_R, hMaps_Rinv, hLeft_R, hRight_R⟩ := h2DFrom3D hPL_R

  let ψ_align : ℝ × ℝ → ℝ × ℝ := fun u => if u ∈ D_L1 then ψ_L u else ψ_R u
  let ψ_align_inv : ℝ × ℝ → ℝ × ℝ := fun v => if v ∈ D_L2 then ψ_L_inv v else ψ_R_inv v

  have hEq_fL : Set.EqOn ψ_align ψ_L D_L1 := fun u hu => ite_eq_left hu
  have hEq_fR : Set.EqOn ψ_align ψ_R D_R1 := by
    intro u hu
    dsimp only [ψ_align]
    by_cases huL : u ∈ D_L1
    · rw [ite_eq_left huL]
      have hu_ch : u ∈ polyChainSet2D C₁ := hInter1 ▸ ⟨huL, hu⟩
      exact hSeam_fwd u hu_ch
    · exact ite_eq_right huL
  have hEq_iL : Set.EqOn ψ_align_inv ψ_L_inv D_L2 := fun v hv => ite_eq_left hv
  have hEq_iR : Set.EqOn ψ_align_inv ψ_R_inv D_R2 := by
    intro v hv
    dsimp only [ψ_align_inv]
    by_cases hvL : v ∈ D_L2
    · rw [ite_eq_left hvL]
      have hv_ch : v ∈ polyChainSet2D C₂ := hInter2 ▸ ⟨hvL, hv⟩
      exact hSeam_inv v hv_ch
    · exact ite_eq_right hvL

  have hPrismSlab1 : zcsPrism3D D_L1 ∪ zcsPrism3D D_R1 = stripSlab3 x_L x_R := by
    have h1 : zcsPrism3D D_L1 ∪ zcsPrism3D D_R1 = zcsPrism3D (D_L1 ∪ D_R1) := by
      ext p; simp only [zcsPrism3D, Set.mem_union, Set.mem_ofPred_eq]; tauto
    rw [h1, hUnion1]
    ext p; simp only [zcsPrism3D, zcsRect2D, stripSlab3, Set.mem_Icc, Set.mem_ofPred_eq]; tauto
  have hPrismSlab2 : zcsPrism3D D_L2 ∪ zcsPrism3D D_R2 = stripSlab3 x_L x_R := by
    have h2 : zcsPrism3D D_L2 ∪ zcsPrism3D D_R2 = zcsPrism3D (D_L2 ∪ D_R2) := by
      ext p; simp only [zcsPrism3D, Set.mem_union, Set.mem_ofPred_eq]; tauto
    rw [h2, hUnion2]
    ext p; simp only [zcsPrism3D, zcsRect2D, stripSlab3, Set.mem_Icc, Set.mem_ofPred_eq]; tauto

  have hPA_align : IsPiecewiseAffineMapOn (stripSlab3 x_L x_R) (liftStrip2D ψ_align) := by
    rw [← hPrismSlab1]
    refine hPastePA (hClosedPrism hCl_L1) (hClosedPrism hCl_R1) hDisj1
      hPL_L.1 hPL_R.1 ?_ ?_
    · intro p hp; unfold liftStrip2D; rw [hEq_fL hp.1]
    · intro p hp; unfold liftStrip2D; rw [hEq_fR hp.1]
  have hPA_align_inv : IsPiecewiseAffineMapOn (stripSlab3 x_L x_R) (liftStrip2D ψ_align_inv) := by
    rw [← hPrismSlab2]
    refine hPastePA (hClosedPrism hCl_L2) (hClosedPrism hCl_R2) hDisj2
      hPL_L.2.1 hPL_R.2.1 ?_ ?_
    · intro p hp; unfold liftStrip2D; rw [hEq_iL hp.1]
    · intro p hp; unfold liftStrip2D; rw [hEq_iR hp.1]

  have hMaps2D_fwd : Set.MapsTo ψ_align (zcsRect2D x_L x_R) (zcsRect2D x_L x_R) := by
    intro u hu
    rw [← hUnion1] at hu
    rw [← hUnion2]
    rcases hu with huL | huR
    · rw [hEq_fL huL]; exact Or.inl (hMaps_L huL)
    · rw [hEq_fR huR]; exact Or.inr (hMaps_R huR)
  have hMaps2D_inv : Set.MapsTo ψ_align_inv (zcsRect2D x_L x_R) (zcsRect2D x_L x_R) := by
    intro v hv
    rw [← hUnion2] at hv
    rw [← hUnion1]
    rcases hv with hvL | hvR
    · rw [hEq_iL hvL]; exact Or.inl (hMaps_Linv hvL)
    · rw [hEq_iR hvR]; exact Or.inr (hMaps_Rinv hvR)
  have hLeft2D : ∀ u ∈ zcsRect2D x_L x_R, ψ_align_inv (ψ_align u) = u := by
    intro u hu
    rw [← hUnion1] at hu
    rcases hu with huL | huR
    · rw [hEq_fL huL, hEq_iL (hMaps_L huL), hLeft_L u huL]
    · rw [hEq_fR huR, hEq_iR (hMaps_R huR), hLeft_R u huR]
  have hRight2D : ∀ v ∈ zcsRect2D x_L x_R, ψ_align (ψ_align_inv v) = v := by
    intro v hv
    rw [← hUnion2] at hv
    rcases hv with hvL | hvR
    · rw [hEq_iL hvL, hEq_fL (hMaps_Linv hvL), hRight_L v hvL]
    · rw [hEq_iR hvR, hEq_fR (hMaps_Rinv hvR), hRight_R v hvR]

  refine ⟨ψ_align, ψ_align_inv, ⟨hPA_align, hPA_align_inv, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro p hp
    have hu : (p 0, p 1) ∈ zcsRect2D x_L x_R := ⟨hp.1, hp.2.1, hp.2.2.1⟩
    have hv := hMaps2D_fwd hu
    exact ⟨hv.1, hv.2.1, hv.2.2, hp.2.2.2.1, hp.2.2.2.2⟩
  · intro p hp
    have hv : (p 0, p 1) ∈ zcsRect2D x_L x_R := ⟨hp.1, hp.2.1, hp.2.2.1⟩
    have hu := hMaps2D_inv hv
    exact ⟨hu.1, hu.2.1, hu.2.2, hp.2.2.2.1, hp.2.2.2.2⟩
  · intro p hp
    have hu : (p 0, p 1) ∈ zcsRect2D x_L x_R := ⟨hp.1, hp.2.1, hp.2.2.1⟩
    unfold liftStrip2D
    change BraidClosure.mkR3 (ψ_align_inv (ψ_align (p 0, p 1))).1
      (ψ_align_inv (ψ_align (p 0, p 1))).2 (p 2) = p
    rw [hLeft2D (p 0, p 1) hu]
    exact hR3_ext rfl rfl rfl
  · intro p hp
    have hv : (p 0, p 1) ∈ zcsRect2D x_L x_R := ⟨hp.1, hp.2.1, hp.2.2.1⟩
    unfold liftStrip2D
    change BraidClosure.mkR3 (ψ_align (ψ_align_inv (p 0, p 1))).1
      (ψ_align (ψ_align_inv (p 0, p 1))).2 (p 2) = p
    rw [hRight2D (p 0, p 1) hv]
    exact hR3_ext rfl rfl rfl
  · intro u hu
    have hf : ψ_align u = u := by
      rcases hBdry_fwd u hu with ⟨huL, hL⟩ | ⟨huR, hR⟩
      · rw [hEq_fL huL, hL]
      · rw [hEq_fR huR, hR]
    refine ⟨hf, ?_⟩
    calc ψ_align_inv u
        = ψ_align_inv (ψ_align u) := by rw [hf]
      _ = u := hLeft2D u hu.1
  · intro k hk₁ hk₂ α hα
    obtain ⟨hp_mem, hL_eq, _⟩ := hSeg_fwd k hk₁ hk₂ α hα
    rw [hEq_fL hp_mem, hL_eq]


theorem rect_slab_alexander_cone_homeo : PAOpenAndSubPartitionProp →
    ∀ (x_a x_b : ℝ) (g g_inv : ℝ × ℝ → ℝ × ℝ),
      x_a < x_b →
      IsPLHomeoOn (stripSlab3 x_a x_b) (stripSlab3 x_a x_b)
        (liftStrip2D g) (liftStrip2D g_inv) →
      (∀ u ∈ zcsRectBdry2D x_a x_b, g u = u) →
      ∃ H_R H_R_inv : R3 → R3,
        IsRectSlabConePair x_a x_b g g_inv H_R H_R_inv :=
by
  classical
  intro _hPAOpen x_a x_b g g_inv hxab hHomeo hBdry

  have hR3_ext : ∀ {x y : R3}, x 0 = y 0 → x 1 = y 1 → x 2 = y 2 → x = y := by
    intro x y h0 h1 h2
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

  have hCont_mkR3 : ∀ {α : Type} [TopologicalSpace α] {f₀ f₁ f₂ : α → ℝ},
      Continuous f₀ → Continuous f₁ → Continuous f₂ →
      Continuous (fun a => BraidClosure.mkR3 (f₀ a) (f₁ a) (f₂ a)) := by
    intro α _ f₀ f₁ f₂ hc0 hc1 hc2
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> dsimp [BraidClosure.mkR3]
    · exact hc0
    · exact hc1
    · exact hc2

  have hInner3 : ∀ w p : R3, inner ℝ w p = w 0 * p 0 + w 1 * p 1 + w 2 * p 2 := by
    intro w p
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial]
    ring

  have hCont_inner : ∀ w : R3, Continuous (fun x : R3 => inner ℝ w x) := by
    intro w
    have hEq : (fun x : R3 => inner ℝ w x) =
        fun x : R3 => w 0 * x 0 + w 1 * x 1 + w 2 * x 2 := by
      funext x
      exact hInner3 w x
    rw [hEq]
    exact (((continuous_const.mul (hCont_coord 0)).add
      (continuous_const.mul (hCont_coord 1))).add
      (continuous_const.mul (hCont_coord 2)))

  have hClosedCell : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
    intro H
    induction H with
    | nil =>
      have hEq : polyCellSet [] = Set.univ := by ext x; simp [polyCellSet]
      rw [hEq]
      exact isClosed_univ
    | cons q rest ih =>
      have hEq : polyCellSet (q :: rest) =
          {x : R3 | inner ℝ q.1 x ≤ q.2} ∩ polyCellSet rest := by
        ext x; simp [polyCellSet]
      rw [hEq]
      exact (isClosed_le (hCont_inner q.1) continuous_const).inter ih

  have hCellNhds : ∀ (L : PolyCell3) (p₀ : R3),
      (∀ q ∈ L, {x : R3 | inner ℝ q.1 x ≤ q.2} ∈ nhds p₀) →
      polyCellSet L ∈ nhds p₀ := by
    intro L p₀
    induction L with
    | nil =>
      intro _
      have hEq : polyCellSet [] = Set.univ := by ext x; simp [polyCellSet]
      rw [hEq]
      exact Filter.univ_mem
    | cons q rest ih =>
      intro hAll
      have hEq : polyCellSet (q :: rest) =
          {x : R3 | inner ℝ q.1 x ≤ q.2} ∩ polyCellSet rest := by
        ext x; simp [polyCellSet]
      rw [hEq]
      exact Filter.inter_mem (hAll q List.mem_cons_self)
        (ih fun r hr => hAll r (List.mem_cons_of_mem q hr))

  have hStrictIntCell : ∀ (H : PolyCell3) (p₀ : R3),
      (∀ q ∈ H, inner ℝ q.1 p₀ < q.2) → p₀ ∈ interior (polyCellSet H) := by
    intro H p₀ hLt
    rw [mem_interior_iff_mem_nhds]
    refine hCellNhds H p₀ (fun q hq => ?_)
    exact Filter.mem_of_superset
      ((isOpen_lt (hCont_inner q.1) continuous_const).mem_nhds (hLt q hq))
      (fun x (hx : inner ℝ q.1 x < q.2) => le_of_lt hx)

  have hContOfClosedCover : ∀ (cells : List PolyCell3) (F : R3 → R3),
      (∀ P ∈ cells, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn F A (polyCellSet P)) →
      IsClosed {x : R3 | ∃ P ∈ cells, x ∈ polyCellSet P} ∧
        ContinuousOn F {x : R3 | ∃ P ∈ cells, x ∈ polyCellSet P} := by
    intro cells F
    induction cells with
    | nil =>
      intro _
      have hEq : {x : R3 | ∃ P ∈ ([] : List PolyCell3), x ∈ polyCellSet P} = ∅ := by
        ext x; simp
      rw [hEq]
      exact ⟨isClosed_empty, continuousOn_empty F⟩
    | cons P rest ih =>
      intro hAff
      have hEq : {x : R3 | ∃ Q ∈ P :: rest, x ∈ polyCellSet Q} =
          polyCellSet P ∪ {x : R3 | ∃ Q ∈ rest, x ∈ polyCellSet Q} := by
        ext x; simp
      obtain ⟨A, hA⟩ := hAff P List.mem_cons_self
      obtain ⟨hClRest, hContRest⟩ := ih (fun Q hQ => hAff Q (List.mem_cons_of_mem P hQ))
      rw [hEq]
      exact ⟨(hClosedCell P).union hClRest,
        (A.continuous_of_finiteDimensional.continuousOn.congr hA).union_of_isClosed
          hContRest (hClosedCell P) hClRest⟩

  have hPastePA : ∀ {X₁ X₂ : Set R3} {F : R3 → R3},
      IsClosed X₁ →
      IsClosed X₂ →
      Disjoint (interior X₁) (interior X₂) →
      IsPiecewiseAffineMapOn X₁ F →
      IsPiecewiseAffineMapOn X₂ F →
      IsPiecewiseAffineMapOn (X₁ ∪ X₂) F := by
    intro X₁ X₂ F hCl₁ hCl₂ hDisj hPA₁ hPA₂
    obtain ⟨L₁, hP₁, hA₁⟩ := hPA₁.2
    obtain ⟨L₂, hP₂, hA₂⟩ := hPA₂.2
    have hSub₁ : ∀ H ∈ L₁, polyCellSet H ⊆ X₁ := by
      intro H hH x hx; rw [hP₁.2.2]; exact ⟨H, hH, hx⟩
    have hSub₂ : ∀ H ∈ L₂, polyCellSet H ⊆ X₂ := by
      intro H hH x hx; rw [hP₂.2.2]; exact ⟨H, hH, hx⟩
    refine ⟨hPA₁.1.union_of_isClosed hPA₂.1 hCl₁ hCl₂, L₁ ++ L₂, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro H hH
      rcases List.mem_append.mp hH with h1 | h2
      · exact hP₁.1 H h1
      · exact hP₂.1 H h2
    · intro i j hij
      have hi_len : i.val < L₁.length + L₂.length := by
        simpa only [List.length_append] using i.isLt
      have hj_len : j.val < L₁.length + L₂.length := by
        simpa only [List.length_append] using j.isLt
      by_cases hi : i.val < L₁.length <;> by_cases hj : j.val < L₁.length
      · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
          (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
        rw [List.getElem_append_left hi, List.getElem_append_left hj]
        exact hP₁.2.1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ (fun h => hij (Fin.ext (Fin.mk.inj h)))
      · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
          (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
        rw [List.getElem_append_left hi, List.getElem_append_right (Nat.le_of_not_lt hj)]
        exact hDisj.mono (interior_mono (hSub₁ _ (List.getElem_mem _)))
          (interior_mono (hSub₂ _ (List.getElem_mem _)))
      · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
          (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
        rw [List.getElem_append_right (Nat.le_of_not_lt hi), List.getElem_append_left hj]
        exact hDisj.symm.mono (interior_mono (hSub₂ _ (List.getElem_mem _)))
          (interior_mono (hSub₁ _ (List.getElem_mem _)))
      · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
          (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
        have hi2 : i.val - L₁.length < L₂.length := by omega
        have hj2 : j.val - L₁.length < L₂.length := by omega
        rw [List.getElem_append_right (Nat.le_of_not_lt hi),
          List.getElem_append_right (Nat.le_of_not_lt hj)]
        refine hP₂.2.1 ⟨i.val - L₁.length, hi2⟩ ⟨j.val - L₁.length, hj2⟩ ?_
        intro h
        have hval : i.val - L₁.length = j.val - L₁.length := Fin.mk.inj h
        exact hij (Fin.ext (by omega))
    · ext x
      simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_append, hP₁.2.2, hP₂.2.2]
      constructor
      · rintro (⟨H, hH, hx⟩ | ⟨H, hH, hx⟩)
        · exact ⟨H, Or.inl hH, hx⟩
        · exact ⟨H, Or.inr hH, hx⟩
      · rintro ⟨H, hH | hH, hx⟩
        · exact Or.inl ⟨H, hH, hx⟩
        · exact Or.inr ⟨H, hH, hx⟩
    · intro H hH
      rcases List.mem_append.mp hH with h1 | h2
      · exact hA₁ H h1
      · exact hA₂ H h2

  have hConjPA : ∀ {X Y : Set R3} {F : R3 → R3}
      (L L_inv : R3 →ᵃ[ℝ] R3) (L_adj : R3 → R3),
      (∀ x : R3, L_inv (L x) = x) →
      (∀ y : R3, L (L_inv y) = y) →
      (∀ w x : R3, inner ℝ w (L x) = inner ℝ (L_adj w) x + inner ℝ w (L 0)) →
      X = L ⁻¹' Y →
      IsPiecewiseAffineMapOn Y F →
      IsPiecewiseAffineMapOn X (fun x => L_inv (F (L x))) := by
    intro X Y F L L_inv L_adj hLeft hRight hAdj hX_eq hPA
    obtain ⟨hContF, cells_Y, ⟨hNe_Y, hDisj_Y, hUnion_Y⟩, hAff_Y⟩ := hPA
    let e : R3 ≃ₜ R3 :=
      { toFun := L
        invFun := L_inv
        left_inv := hLeft
        right_inv := hRight
        continuous_toFun := L.continuous_of_finiteDimensional
        continuous_invFun := L_inv.continuous_of_finiteDimensional }
    let pullCell : PolyCell3 → PolyCell3 :=
      fun H => H.map (fun q => (L_adj q.1, q.2 - inner ℝ q.1 (L 0)))
    have hPullSet : ∀ H : PolyCell3, polyCellSet (pullCell H) = e ⁻¹' (polyCellSet H) := by
      intro H
      ext x
      simp only [polyCellSet, pullCell, Set.mem_ofPred_eq, Set.mem_preimage, List.mem_map,
        forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      change (∀ a ∈ H, inner ℝ (L_adj a.1) x ≤ a.2 - inner ℝ a.1 (L 0)) ↔
        (∀ a ∈ H, inner ℝ a.1 (L x) ≤ a.2)
      exact ⟨fun h a ha => by linarith [h a ha, hAdj a.1 x],
        fun h a ha => by linarith [h a ha, hAdj a.1 x]⟩
    have hCont : ContinuousOn (fun x => L_inv (F (L x))) X :=
      L_inv.continuous_of_finiteDimensional.comp_continuousOn
        (hContF.comp L.continuous_of_finiteDimensional.continuousOn
          (fun x hx => by rwa [hX_eq] at hx))
    refine ⟨hCont, cells_Y.map pullCell, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro H' hH'
      rcases List.mem_map.mp hH' with ⟨H, hH, rfl⟩
      obtain ⟨y₀, hy₀⟩ := hNe_Y H hH
      rw [hPullSet H, ← e.preimage_interior]
      refine ⟨L_inv y₀, ?_⟩
      change L (L_inv y₀) ∈ interior (polyCellSet H)
      rwa [hRight y₀]
    · intro i j hij
      have hi : i.val < cells_Y.length := by simpa only [List.length_map] using i.isLt
      have hj : j.val < cells_Y.length := by simpa only [List.length_map] using j.isLt
      have hij' : (⟨i.val, hi⟩ : Fin cells_Y.length) ≠ ⟨j.val, hj⟩ :=
        fun h => hij (Fin.ext (Fin.mk.inj h))
      change Disjoint (interior (polyCellSet ((cells_Y.map pullCell)[i.val]'i.isLt)))
        (interior (polyCellSet ((cells_Y.map pullCell)[j.val]'j.isLt)))
      rw [List.getElem_map, List.getElem_map, hPullSet, hPullSet,
        ← e.preimage_interior, ← e.preimage_interior]
      exact (hDisj_Y ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij').preimage e
    · ext x
      rw [hX_eq, Set.mem_preimage, hUnion_Y]
      simp only [Set.mem_ofPred_eq, List.mem_map]
      constructor
      · rintro ⟨H, hH, hx⟩
        refine ⟨pullCell H, ⟨H, hH, rfl⟩, ?_⟩
        rw [hPullSet]
        exact hx
      · rintro ⟨_, ⟨H, hH, rfl⟩, hx⟩
        rw [hPullSet] at hx
        exact ⟨H, hH, hx⟩
    · intro H' hH'
      rcases List.mem_map.mp hH' with ⟨H, hH, rfl⟩
      obtain ⟨A, hA⟩ := hAff_Y H hH
      refine ⟨(L_inv.comp A).comp L, ?_⟩
      intro x hx
      rw [hPullSet] at hx
      dsimp only [AffineMap.comp_apply]
      exact congrArg L_inv (hA hx)

  let racStdSq2D : Set (ℝ × ℝ) :=
    {v : ℝ × ℝ | |v.1| ≤ 1 ∧ |v.2| ≤ 1}
  let racStdPrism3 : Set R3 :=
    {p : R3 | |p 0| ≤ 1 ∧ |p 1| ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1}
  let racBotCone3 : Set R3 :=
    {p : R3 | 0 ≤ p 2 ∧ p 2 ≤ 1 / 2 ∧ max (|p 0|) (|p 1|) ≤ 1 - 2 * p 2}
  let racExtCollar3 : Set R3 :=
    {p : R3 | p ∈ racStdPrism3 ∧ (1 / 2 ≤ p 2 ∨ 1 - 2 * p 2 ≤ max (|p 0|) (|p 1|))}
  let racConeStdSq : (ℝ × ℝ → ℝ × ℝ) → R3 → R3 := fun f p =>
    if 0 ≤ p 2 ∧ p 2 < 1 / 2 ∧ max (|p 0|) (|p 1|) ≤ 1 - 2 * p 2 then
      let scale := 1 - 2 * p 2
      let r := f (p 0 / scale, p 1 / scale)
      BraidClosure.mkR3 (scale * r.1) (scale * r.2) (p 2)
    else p
  let racPyrBotCell : ℝ → PolyCell3 → PolyCell3 := fun s_star H =>
    [(BraidClosure.mkR3 0 0 (-1), 0), (BraidClosure.mkR3 0 0 1, 1 / 2)] ++
      H.map (fun q =>
        let w := q.1
        let γ := q.2 - w 2 * s_star
        (BraidClosure.mkR3 (w 0) (w 1) (2 * γ), γ))

  let W_E : PolyCell3 :=
    [(BraidClosure.mkR3 0 0 (-1), 0), (BraidClosure.mkR3 0 0 1, 1 / 2),
     (BraidClosure.mkR3 1 0 0, 1), (BraidClosure.mkR3 (-1) 0 (-2), -1),
     (BraidClosure.mkR3 (-1) 1 0, 0), (BraidClosure.mkR3 (-1) (-1) 0, 0)]
  let W_W : PolyCell3 :=
    [(BraidClosure.mkR3 0 0 (-1), 0), (BraidClosure.mkR3 0 0 1, 1 / 2),
     (BraidClosure.mkR3 (-1) 0 0, 1), (BraidClosure.mkR3 1 0 (-2), -1),
     (BraidClosure.mkR3 1 1 0, 0), (BraidClosure.mkR3 1 (-1) 0, 0)]
  let W_N : PolyCell3 :=
    [(BraidClosure.mkR3 0 0 (-1), 0), (BraidClosure.mkR3 0 0 1, 1 / 2),
     (BraidClosure.mkR3 0 1 0, 1), (BraidClosure.mkR3 0 (-1) (-2), -1),
     (BraidClosure.mkR3 1 (-1) 0, 0), (BraidClosure.mkR3 (-1) (-1) 0, 0)]
  let W_S : PolyCell3 :=
    [(BraidClosure.mkR3 0 0 (-1), 0), (BraidClosure.mkR3 0 0 1, 1 / 2),
     (BraidClosure.mkR3 0 (-1) 0, 1), (BraidClosure.mkR3 0 1 (-2), -1),
     (BraidClosure.mkR3 1 1 0, 0), (BraidClosure.mkR3 (-1) 1 0, 0)]
  let B_top : PolyCell3 :=
    [(BraidClosure.mkR3 1 0 0, 1), (BraidClosure.mkR3 (-1) 0 0, 1),
     (BraidClosure.mkR3 0 1 0, 1), (BraidClosure.mkR3 0 (-1) 0, 1),
     (BraidClosure.mkR3 0 0 1, 1), (BraidClosure.mkR3 0 0 (-1), -(1 / 2))]
  let racCollarAndTopCells : List PolyCell3 := [W_E, W_W, W_N, W_S, B_top]

  have hCont_max01 : Continuous (fun p : R3 => max (|p 0|) (|p 1|)) :=
    (hCont_coord 0).abs.max (hCont_coord 1).abs
  have hCont_scale2 : Continuous (fun p : R3 => 1 - 2 * p 2) :=
    continuous_const.sub (continuous_const.mul (hCont_coord 2))

  have hClosed_bot : IsClosed racBotCone3 :=
    (isClosed_le continuous_const (hCont_coord 2)).inter
      ((isClosed_le (hCont_coord 2) continuous_const).inter
        (isClosed_le hCont_max01 hCont_scale2))

  have hClosed_prism : IsClosed racStdPrism3 :=
    (isClosed_le (hCont_coord 0).abs continuous_const).inter
      ((isClosed_le (hCont_coord 1).abs continuous_const).inter
        ((isClosed_le continuous_const (hCont_coord 2)).inter
          (isClosed_le (hCont_coord 2) continuous_const)))

  have hClosed_ext : IsClosed racExtCollar3 :=
    hClosed_prism.inter
      ((isClosed_le continuous_const (hCont_coord 2)).union
        (isClosed_le hCont_scale2 hCont_max01))

  have hUnion_prism : racBotCone3 ∪ racExtCollar3 = racStdPrism3 := by
    ext p
    constructor
    · rintro (hb | he)
      · rcases hb with ⟨hp2_0, hp2_half, hmax⟩
        refine ⟨le_trans (le_max_left _ _) (by linarith),
          le_trans (le_max_right _ _) (by linarith), hp2_0, by linarith⟩
      · exact he.1
    · intro hp
      rcases le_total (1 / 2) (p 2) with hge | hle
      · exact Or.inr ⟨hp, Or.inl hge⟩
      · rcases le_total (max (|p 0|) (|p 1|)) (1 - 2 * p 2) with hm_le | hm_ge
        · exact Or.inl ⟨hp.2.2.1, hle, hm_le⟩
        · exact Or.inr ⟨hp, Or.inr hm_ge⟩

  have hDisj_prism : Disjoint (interior racBotCone3) (interior racExtCollar3) := by
    rw [Set.disjoint_left]
    intro p hp_bot hp_ext
    let ℓ : ℝ → R3 := fun t => BraidClosure.mkR3 (p 0) (p 1) (p 2 + t)
    have hℓ0 : ℓ 0 = p := by
      apply hR3_ext
      · rfl
      · rfl
      · change p 2 + 0 = p 2; ring
    have hCont_ℓ : Continuous ℓ := by
      dsimp only [ℓ]
      exact hCont_mkR3 continuous_const continuous_const (continuous_const.add continuous_id)
    have hNhds : ℓ ⁻¹' (interior racBotCone3) ∈ nhds (0 : ℝ) :=
      hCont_ℓ.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds (hℓ0.symm ▸ hp_bot))
    obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp hNhds
    have hIn : ℓ (ε / 2) ∈ racBotCone3 := by
      refine interior_subset (hBall ?_)
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
      linarith
    have h1 : p 2 + ε / 2 ≤ 1 / 2 := hIn.2.1
    have h2 : max (|p 0|) (|p 1|) ≤ 1 - 2 * (p 2 + ε / 2) := hIn.2.2
    rcases (interior_subset hp_ext).2 with hge | hm_ge <;> linarith

  have hSepDisj : ∀ {X₁ X₂ : Set R3} (w : R3) (c : ℝ),
      0 < w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 →
      (∀ x ∈ X₁, inner ℝ w x ≤ c) →
      (∀ x ∈ X₂, c ≤ inner ℝ w x) →
      Disjoint (interior X₁) (interior X₂) := by
    intro X₁ X₂ w c hw_pos h1 h2
    rw [Set.disjoint_left]
    intro p hp1 hp2
    have hEq_c : inner ℝ w p = c :=
      le_antisymm (h1 p (interior_subset hp1)) (h2 p (interior_subset hp2))
    let γ : ℝ → R3 := fun t =>
      BraidClosure.mkR3 (p 0 + t * w 0) (p 1 + t * w 1) (p 2 + t * w 2)
    have hγ0 : γ 0 = p := by
      apply hR3_ext
      · change p 0 + 0 * w 0 = p 0; ring
      · change p 1 + 0 * w 1 = p 1; ring
      · change p 2 + 0 * w 2 = p 2; ring
    have hCont_γ : Continuous γ := by
      dsimp only [γ]
      exact hCont_mkR3 (continuous_const.add (continuous_id.mul continuous_const))
        (continuous_const.add (continuous_id.mul continuous_const))
        (continuous_const.add (continuous_id.mul continuous_const))
    have hNhds : γ ⁻¹' (interior X₁) ∈ nhds (0 : ℝ) :=
      hCont_γ.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds (hγ0.symm ▸ hp1))
    obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp hNhds
    have hIn : γ (ε / 2) ∈ X₁ := by
      refine interior_subset (hBall ?_)
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
      linarith
    have hLe := h1 (γ (ε / 2)) hIn
    rw [hInner3] at hLe hEq_c
    have hγ_coords : (γ (ε / 2)) 0 = p 0 + (ε / 2) * w 0 ∧
        (γ (ε / 2)) 1 = p 1 + (ε / 2) * w 1 ∧
        (γ (ε / 2)) 2 = p 2 + (ε / 2) * w 2 := ⟨rfl, rfl, rfl⟩
    rw [hγ_coords.1, hγ_coords.2.1, hγ_coords.2.2] at hLe
    nlinarith

  have hMem_WE : ∀ p : R3, p ∈ polyCellSet W_E ↔
      0 ≤ p 2 ∧ p 2 ≤ 1 / 2 ∧ p 0 ≤ 1 ∧ 1 - 2 * p 2 ≤ p 0 ∧
        p 1 ≤ p 0 ∧ -p 0 ≤ p 1 := by
    intro p
    simp only [polyCellSet, W_E, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, hInner3]
    change (0 * p 0 + 0 * p 1 + (-1 : ℝ) * p 2 ≤ 0 ∧
      0 * p 0 + 0 * p 1 + 1 * p 2 ≤ 1 / 2 ∧
      1 * p 0 + 0 * p 1 + 0 * p 2 ≤ 1 ∧
      (-1 : ℝ) * p 0 + 0 * p 1 + (-2 : ℝ) * p 2 ≤ -1 ∧
      (-1 : ℝ) * p 0 + 1 * p 1 + 0 * p 2 ≤ 0 ∧
      (-1 : ℝ) * p 0 + (-1 : ℝ) * p 1 + 0 * p 2 ≤ 0) ↔ _
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

  have hMem_WW : ∀ p : R3, p ∈ polyCellSet W_W ↔
      0 ≤ p 2 ∧ p 2 ≤ 1 / 2 ∧ -1 ≤ p 0 ∧ 1 - 2 * p 2 ≤ -p 0 ∧
        p 1 ≤ -p 0 ∧ p 0 ≤ p 1 := by
    intro p
    simp only [polyCellSet, W_W, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, hInner3]
    change (0 * p 0 + 0 * p 1 + (-1 : ℝ) * p 2 ≤ 0 ∧
      0 * p 0 + 0 * p 1 + 1 * p 2 ≤ 1 / 2 ∧
      (-1 : ℝ) * p 0 + 0 * p 1 + 0 * p 2 ≤ 1 ∧
      1 * p 0 + 0 * p 1 + (-2 : ℝ) * p 2 ≤ -1 ∧
      1 * p 0 + 1 * p 1 + 0 * p 2 ≤ 0 ∧
      1 * p 0 + (-1 : ℝ) * p 1 + 0 * p 2 ≤ 0) ↔ _
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

  have hMem_WN : ∀ p : R3, p ∈ polyCellSet W_N ↔
      0 ≤ p 2 ∧ p 2 ≤ 1 / 2 ∧ p 1 ≤ 1 ∧ 1 - 2 * p 2 ≤ p 1 ∧
        p 0 ≤ p 1 ∧ -p 1 ≤ p 0 := by
    intro p
    simp only [polyCellSet, W_N, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, hInner3]
    change (0 * p 0 + 0 * p 1 + (-1 : ℝ) * p 2 ≤ 0 ∧
      0 * p 0 + 0 * p 1 + 1 * p 2 ≤ 1 / 2 ∧
      0 * p 0 + 1 * p 1 + 0 * p 2 ≤ 1 ∧
      0 * p 0 + (-1 : ℝ) * p 1 + (-2 : ℝ) * p 2 ≤ -1 ∧
      1 * p 0 + (-1 : ℝ) * p 1 + 0 * p 2 ≤ 0 ∧
      (-1 : ℝ) * p 0 + (-1 : ℝ) * p 1 + 0 * p 2 ≤ 0) ↔ _
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

  have hMem_WS : ∀ p : R3, p ∈ polyCellSet W_S ↔
      0 ≤ p 2 ∧ p 2 ≤ 1 / 2 ∧ -1 ≤ p 1 ∧ 1 - 2 * p 2 ≤ -p 1 ∧
        p 0 ≤ -p 1 ∧ p 1 ≤ p 0 := by
    intro p
    simp only [polyCellSet, W_S, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, hInner3]
    change (0 * p 0 + 0 * p 1 + (-1 : ℝ) * p 2 ≤ 0 ∧
      0 * p 0 + 0 * p 1 + 1 * p 2 ≤ 1 / 2 ∧
      0 * p 0 + (-1 : ℝ) * p 1 + 0 * p 2 ≤ 1 ∧
      0 * p 0 + 1 * p 1 + (-2 : ℝ) * p 2 ≤ -1 ∧
      1 * p 0 + 1 * p 1 + 0 * p 2 ≤ 0 ∧
      (-1 : ℝ) * p 0 + 1 * p 1 + 0 * p 2 ≤ 0) ↔ _
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

  have hMem_Btop : ∀ p : R3, p ∈ polyCellSet B_top ↔
      p 0 ≤ 1 ∧ -1 ≤ p 0 ∧ p 1 ≤ 1 ∧ -1 ≤ p 1 ∧ p 2 ≤ 1 ∧ 1 / 2 ≤ p 2 := by
    intro p
    simp only [polyCellSet, B_top, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, hInner3]
    change (1 * p 0 + 0 * p 1 + 0 * p 2 ≤ 1 ∧
      (-1 : ℝ) * p 0 + 0 * p 1 + 0 * p 2 ≤ 1 ∧
      0 * p 0 + 1 * p 1 + 0 * p 2 ≤ 1 ∧
      0 * p 0 + (-1 : ℝ) * p 1 + 0 * p 2 ≤ 1 ∧
      0 * p 0 + 0 * p 1 + 1 * p 2 ≤ 1 ∧
      0 * p 0 + 0 * p 1 + (-1 : ℝ) * p 2 ≤ -(1 / 2)) ↔ _
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

  have hPart_ext : IsPolyCellPartition racExtCollar3 racCollarAndTopCells := by
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      simp only [racCollarAndTopCells, List.mem_cons, List.not_mem_nil, or_false] at hH
      rcases hH with rfl | rfl | rfl | rfl | rfl
      · refine ⟨BraidClosure.mkR3 (3 / 4) 0 (1 / 4), hStrictIntCell W_E _ ?_⟩
        intro q hq
        simp only [W_E, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
          (rw [hInner3]; dsimp [BraidClosure.mkR3]; norm_num)
      · refine ⟨BraidClosure.mkR3 (-(3 / 4)) 0 (1 / 4), hStrictIntCell W_W _ ?_⟩
        intro q hq
        simp only [W_W, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
          (rw [hInner3]; dsimp [BraidClosure.mkR3]; norm_num)
      · refine ⟨BraidClosure.mkR3 0 (3 / 4) (1 / 4), hStrictIntCell W_N _ ?_⟩
        intro q hq
        simp only [W_N, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
          (rw [hInner3]; dsimp [BraidClosure.mkR3]; norm_num)
      · refine ⟨BraidClosure.mkR3 0 (-(3 / 4)) (1 / 4), hStrictIntCell W_S _ ?_⟩
        intro q hq
        simp only [W_S, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
          (rw [hInner3]; dsimp [BraidClosure.mkR3]; norm_num)
      · refine ⟨BraidClosure.mkR3 0 0 (3 / 4), hStrictIntCell B_top _ ?_⟩
        intro q hq
        simp only [B_top, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
          (rw [hInner3]; dsimp [BraidClosure.mkR3]; norm_num)
    · have hLt : ∀ (i j : Fin 5), i.val < j.val →
          Disjoint (interior (polyCellSet (racCollarAndTopCells[i.val]'(by dsimp [racCollarAndTopCells]; exact i.isLt))))
            (interior (polyCellSet (racCollarAndTopCells[j.val]'(by dsimp [racCollarAndTopCells]; exact j.isLt)))) := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> try (exfalso; revert hij; decide)
        · dsimp [racCollarAndTopCells]
          refine hSepDisj (BraidClosure.mkR3 (-1) 0 0) 0
            (by dsimp [BraidClosure.mkR3]; norm_num)
            (fun x hx => ?_) (fun x hx => ?_)
          · rw [hInner3]; have h := (hMem_WE x).mp hx; dsimp [BraidClosure.mkR3]; linarith
          · rw [hInner3]; have h := (hMem_WW x).mp hx; dsimp [BraidClosure.mkR3]; linarith
        · dsimp [racCollarAndTopCells]
          refine hSepDisj (BraidClosure.mkR3 (-1) 1 0) 0
            (by dsimp [BraidClosure.mkR3]; norm_num)
            (fun x hx => ?_) (fun x hx => ?_)
          · rw [hInner3]; have h := (hMem_WE x).mp hx; dsimp [BraidClosure.mkR3]; linarith
          · rw [hInner3]; have h := (hMem_WN x).mp hx; dsimp [BraidClosure.mkR3]; linarith
        · dsimp [racCollarAndTopCells]
          refine hSepDisj (BraidClosure.mkR3 (-1) (-1) 0) 0
            (by dsimp [BraidClosure.mkR3]; norm_num)
            (fun x hx => ?_) (fun x hx => ?_)
          · rw [hInner3]; have h := (hMem_WE x).mp hx; dsimp [BraidClosure.mkR3]; linarith
          · rw [hInner3]; have h := (hMem_WS x).mp hx; dsimp [BraidClosure.mkR3]; linarith
        · dsimp [racCollarAndTopCells]
          refine hSepDisj (BraidClosure.mkR3 0 0 1) (1 / 2)
            (by dsimp [BraidClosure.mkR3]; norm_num)
            (fun x hx => ?_) (fun x hx => ?_)
          · rw [hInner3]; have h := (hMem_WE x).mp hx; dsimp [BraidClosure.mkR3]; linarith
          · rw [hInner3]; have h := (hMem_Btop x).mp hx; dsimp [BraidClosure.mkR3]; linarith
        · dsimp [racCollarAndTopCells]
          refine hSepDisj (BraidClosure.mkR3 1 1 0) 0
            (by dsimp [BraidClosure.mkR3]; norm_num)
            (fun x hx => ?_) (fun x hx => ?_)
          · rw [hInner3]; have h := (hMem_WW x).mp hx; dsimp [BraidClosure.mkR3]; linarith
          · rw [hInner3]; have h := (hMem_WN x).mp hx; dsimp [BraidClosure.mkR3]; linarith
        · dsimp [racCollarAndTopCells]
          refine hSepDisj (BraidClosure.mkR3 1 (-1) 0) 0
            (by dsimp [BraidClosure.mkR3]; norm_num)
            (fun x hx => ?_) (fun x hx => ?_)
          · rw [hInner3]; have h := (hMem_WW x).mp hx; dsimp [BraidClosure.mkR3]; linarith
          · rw [hInner3]; have h := (hMem_WS x).mp hx; dsimp [BraidClosure.mkR3]; linarith
        · dsimp [racCollarAndTopCells]
          refine hSepDisj (BraidClosure.mkR3 0 0 1) (1 / 2)
            (by dsimp [BraidClosure.mkR3]; norm_num)
            (fun x hx => ?_) (fun x hx => ?_)
          · rw [hInner3]; have h := (hMem_WW x).mp hx; dsimp [BraidClosure.mkR3]; linarith
          · rw [hInner3]; have h := (hMem_Btop x).mp hx; dsimp [BraidClosure.mkR3]; linarith
        · dsimp [racCollarAndTopCells]
          refine hSepDisj (BraidClosure.mkR3 0 (-1) 0) 0
            (by dsimp [BraidClosure.mkR3]; norm_num)
            (fun x hx => ?_) (fun x hx => ?_)
          · rw [hInner3]; have h := (hMem_WN x).mp hx; dsimp [BraidClosure.mkR3]; linarith
          · rw [hInner3]; have h := (hMem_WS x).mp hx; dsimp [BraidClosure.mkR3]; linarith
        · dsimp [racCollarAndTopCells]
          refine hSepDisj (BraidClosure.mkR3 0 0 1) (1 / 2)
            (by dsimp [BraidClosure.mkR3]; norm_num)
            (fun x hx => ?_) (fun x hx => ?_)
          · rw [hInner3]; have h := (hMem_WN x).mp hx; dsimp [BraidClosure.mkR3]; linarith
          · rw [hInner3]; have h := (hMem_Btop x).mp hx; dsimp [BraidClosure.mkR3]; linarith
        · dsimp [racCollarAndTopCells]
          refine hSepDisj (BraidClosure.mkR3 0 0 1) (1 / 2)
            (by dsimp [BraidClosure.mkR3]; norm_num)
            (fun x hx => ?_) (fun x hx => ?_)
          · rw [hInner3]; have h := (hMem_WS x).mp hx; dsimp [BraidClosure.mkR3]; linarith
          · rw [hInner3]; have h := (hMem_Btop x).mp hx; dsimp [BraidClosure.mkR3]; linarith
      intro i j hij
      have hi5 : i.val < 5 := i.isLt
      have hj5 : j.val < 5 := j.isLt
      rcases lt_trichotomy i.val j.val with hlt | heq | hgt
      · exact hLt ⟨i.val, hi5⟩ ⟨j.val, hj5⟩ hlt
      · exact absurd (Fin.ext heq) hij
      · exact (hLt ⟨j.val, hj5⟩ ⟨i.val, hi5⟩ hgt).symm
    · ext p
      simp only [racCollarAndTopCells, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil,
        or_false, exists_eq_or_imp, exists_eq_left, hMem_WE, hMem_WW, hMem_WN, hMem_WS, hMem_Btop]
      constructor
      · rintro ⟨⟨hp0, hp1, hp2_0, hp2_1⟩, htop | hlat⟩
        · rcases abs_le.mp hp0 with ⟨hp0_lo, hp0_hi⟩
          rcases abs_le.mp hp1 with ⟨hp1_lo, hp1_hi⟩
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hp0_hi, hp0_lo, hp1_hi, hp1_lo, hp2_1, htop⟩)))
        · rcases le_or_gt (1 / 2) (p 2) with htop | hbot
          · rcases abs_le.mp hp0 with ⟨hp0_lo, hp0_hi⟩
            rcases abs_le.mp hp1 with ⟨hp1_lo, hp1_hi⟩
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hp0_hi, hp0_lo, hp1_hi, hp1_lo, hp2_1, htop⟩)))
          · rcases abs_le.mp hp0 with ⟨hp0_lo, hp0_hi⟩
            rcases abs_le.mp hp1 with ⟨hp1_lo, hp1_hi⟩
            rcases max_choice (|p 0|) (|p 1|) with hm0 | hm1
            · have ha0 : 1 - 2 * p 2 ≤ |p 0| := by linarith
              have ha10 : |p 1| ≤ |p 0| := by linarith [le_max_right (|p 0|) (|p 1|)]
              rcases le_or_gt 0 (p 0) with hs0 | hs0
              · rw [abs_of_nonneg hs0] at ha0 ha10
                rcases abs_le.mp ha10 with ⟨h1a, h1b⟩
                exact Or.inl ⟨hp2_0, le_of_lt hbot, hp0_hi, ha0, h1b, h1a⟩
              · rw [abs_of_neg hs0] at ha0 ha10
                rcases abs_le.mp ha10 with ⟨h1a, h1b⟩
                exact Or.inr (Or.inl ⟨hp2_0, le_of_lt hbot, hp0_lo, ha0, h1b, by linarith⟩)
            · have ha1 : 1 - 2 * p 2 ≤ |p 1| := by linarith
              have ha01 : |p 0| ≤ |p 1| := by linarith [le_max_left (|p 0|) (|p 1|)]
              rcases le_or_gt 0 (p 1) with hs1 | hs1
              · rw [abs_of_nonneg hs1] at ha1 ha01
                rcases abs_le.mp ha01 with ⟨h0a, h0b⟩
                exact Or.inr (Or.inr (Or.inl ⟨hp2_0, le_of_lt hbot, hp1_hi, ha1, h0b, h0a⟩))
              · rw [abs_of_neg hs1] at ha1 ha01
                rcases abs_le.mp ha01 with ⟨h0a, h0b⟩
                exact Or.inr (Or.inr (Or.inr (Or.inl
                  ⟨hp2_0, le_of_lt hbot, hp1_lo, ha1, h0b, by linarith⟩)))
      · rintro (hE | hW | hN | hS | hT)
        · rcases hE with ⟨h1, h2, h3, h4, h5, h6⟩
          have hp0_nonneg : 0 ≤ p 0 := by linarith
          refine ⟨⟨abs_le.mpr ⟨by linarith, h3⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
            h1, by linarith⟩, Or.inr ?_⟩
          exact le_trans (by linarith [le_abs_self (p 0)]) (le_max_left _ _)
        · rcases hW with ⟨h1, h2, h3, h4, h5, h6⟩
          refine ⟨⟨abs_le.mpr ⟨h3, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
            h1, by linarith⟩, Or.inr ?_⟩
          exact le_trans (by linarith [neg_le_abs (p 0)]) (le_max_left _ _)
        · rcases hN with ⟨h1, h2, h3, h4, h5, h6⟩
          refine ⟨⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, h3⟩,
            h1, by linarith⟩, Or.inr ?_⟩
          exact le_trans (by linarith [le_abs_self (p 1)]) (le_max_right _ _)
        · rcases hS with ⟨h1, h2, h3, h4, h5, h6⟩
          refine ⟨⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨h3, by linarith⟩,
            h1, by linarith⟩, Or.inr ?_⟩
          exact le_trans (by linarith [neg_le_abs (p 1)]) (le_max_right _ _)
        · rcases hT with ⟨h1, h2, h3, h4, h5, h6⟩
          exact ⟨⟨abs_le.mpr ⟨h2, h1⟩, abs_le.mpr ⟨h4, h3⟩, by linarith, h5⟩, Or.inl h6⟩

  let mkXY0 : R3 →ₗ[ℝ] R3 :=
    { toFun := fun p => BraidClosure.mkR3 (p 0) (p 1) 0
      map_add' := fun x y => by
        apply hR3_ext
        · rfl
        · rfl
        · change (0 : ℝ) = 0 + 0; ring
      map_smul' := fun r x => by
        apply hR3_ext
        · rfl
        · rfl
        · change (0 : ℝ) = r * 0; ring }

  have hBoundedRay : ∀ a d : ℝ, (∀ t : ℝ, 0 ≤ t → |a + t * d| ≤ 1) → d = 0 := by
    intro a d hRay
    have ha : |a| ≤ 1 := by simpa using hRay 0 le_rfl
    rcases abs_le.mp ha with ⟨ha_lo, ha_hi⟩
    by_contra hd
    rcases lt_or_gt_of_ne hd with hneg | hpos
    · have ht : 0 ≤ 3 / (-d) := div_nonneg (by norm_num) (by linarith)
      have hb := (abs_le.mp (hRay (3 / (-d)) ht)).1
      have hmul : (3 / (-d)) * d = -3 := by
        have hne : -d ≠ 0 := by linarith
        field_simp [hne]
      linarith
    · have ht : 0 ≤ 3 / d := div_nonneg (by norm_num) (le_of_lt hpos)
      have hb := (abs_le.mp (hRay (3 / d) ht)).2
      have hmul : (3 / d) * d = 3 := div_mul_cancel₀ 3 (ne_of_gt hpos)
      linarith

  have hEmptyIntClosedList : ∀ {α : Type} (L : List α) (S : α → Set (ℝ × ℝ)),
      (∀ a ∈ L, IsClosed (S a) ∧ interior (S a) = ∅) →
      interior {v : ℝ × ℝ | ∃ a ∈ L, v ∈ S a} = ∅ := by
    intro α L S
    induction L with
    | nil =>
      intro _
      have hEq : {v : ℝ × ℝ | ∃ a ∈ ([] : List α), v ∈ S a} = ∅ := by ext v; simp
      rw [hEq, interior_empty]
    | cons a rest ih =>
      intro hAll
      obtain ⟨hClA, hIntA⟩ := hAll a List.mem_cons_self
      have hIntU : interior {v : ℝ × ℝ | ∃ b ∈ rest, v ∈ S b} = ∅ :=
        ih (fun b hb => hAll b (List.mem_cons_of_mem a hb))
      have hEq : {v : ℝ × ℝ | ∃ b ∈ a :: rest, v ∈ S b} =
          S a ∪ {v : ℝ × ℝ | ∃ b ∈ rest, v ∈ S b} := by
        ext v; simp
      rw [hEq]
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hx
      let W : Set (ℝ × ℝ) := interior (S a ∪ {v : ℝ × ℝ | ∃ b ∈ rest, v ∈ S b})
      have hNotSub : ¬ (W ⊆ S a) := by
        intro hSub
        have hxA : x ∈ interior (S a) :=
          mem_interior.mpr ⟨W, hSub, isOpen_interior, hx⟩
        rw [hIntA] at hxA
        exact hxA
      obtain ⟨y, hyW, hyNotA⟩ := Set.not_subset.mp hNotSub
      have hyU : y ∈ interior {v : ℝ × ℝ | ∃ b ∈ rest, v ∈ S b} := by
        refine mem_interior.mpr ⟨W ∩ (S a)ᶜ, ?_, isOpen_interior.inter hClA.isOpen_compl,
          ⟨hyW, hyNotA⟩⟩
        intro z hz
        rcases interior_subset hz.1 with hzA | hzRest
        · exact absurd hzA hz.2
        · exact hzRest
      rw [hIntU] at hyU
      exact hyU

  have hClosedList2D : ∀ {α : Type} (L : List α) (S : α → Set (ℝ × ℝ)),
      (∀ a ∈ L, IsClosed (S a)) →
      IsClosed {v : ℝ × ℝ | ∃ a ∈ L, v ∈ S a} := by
    intro α L S
    induction L with
    | nil =>
      intro _
      have hEq : {v : ℝ × ℝ | ∃ a ∈ ([] : List α), v ∈ S a} = ∅ := by ext v; simp
      rw [hEq]
      exact isClosed_empty
    | cons a rest ih =>
      intro hAll
      have hEq : {v : ℝ × ℝ | ∃ b ∈ a :: rest, v ∈ S b} =
          S a ∪ {v : ℝ × ℝ | ∃ b ∈ rest, v ∈ S b} := by
        ext v; simp
      rw [hEq]
      exact (hAll a List.mem_cons_self).union
        (ih fun b hb => hAll b (List.mem_cons_of_mem a hb))

  have hConeStdPA : ∀ (f : ℝ × ℝ → ℝ × ℝ),
      IsPiecewiseAffineMapOn racStdPrism3 (liftStrip2D f) →
      (∀ v : ℝ × ℝ, max (|v.1|) (|v.2|) = 1 → f v = v) →
      IsPiecewiseAffineMapOn racStdPrism3 (racConeStdSq f) := by
    intro f hPA_f hFix_f
    have hEq_ext : Set.EqOn (racConeStdSq f) (fun p => p) racExtCollar3 := by
      intro p hp
      dsimp only [racConeStdSq]
      split_ifs with h
      · rcases h with ⟨_, hp2_lt, hm_le⟩
        have hm_ge : 1 - 2 * p 2 ≤ max (|p 0|) (|p 1|) := by
          rcases hp.2 with htop | hlat
          · linarith
          · exact hlat
        have hm_eq : max (|p 0|) (|p 1|) = 1 - 2 * p 2 := le_antisymm hm_le hm_ge
        let σ : ℝ := 1 - 2 * p 2
        have hσ_pos : 0 < σ := by dsimp only [σ]; linarith
        have hσ_ne : σ ≠ 0 := ne_of_gt hσ_pos
        have hv_max : max (|p 0 / σ|) (|p 1 / σ|) = 1 := by
          rw [abs_div, abs_div, abs_of_pos hσ_pos, div_eq_inv_mul, div_eq_inv_mul,
            ← mul_max_of_nonneg _ _ (inv_nonneg.mpr (le_of_lt hσ_pos)), hm_eq]
          exact inv_mul_cancel₀ hσ_ne
        have hfv : f (p 0 / σ, p 1 / σ) = (p 0 / σ, p 1 / σ) := hFix_f _ hv_max
        change BraidClosure.mkR3 (σ * (f (p 0 / σ, p 1 / σ)).1)
          (σ * (f (p 0 / σ, p 1 / σ)).2) (p 2) = p
        rw [hfv]
        apply hR3_ext
        · change σ * (p 0 / σ) = p 0; exact mul_div_cancel₀ _ hσ_ne
        · change σ * (p 1 / σ) = p 1; exact mul_div_cancel₀ _ hσ_ne
        · rfl
      · rfl

    have hPA_ext : IsPiecewiseAffineMapOn racExtCollar3 (racConeStdSq f) :=
      ⟨continuousOn_id.congr hEq_ext, racCollarAndTopCells, hPart_ext,
        fun H hH => ⟨AffineMap.id ℝ R3, fun x hx =>
          hEq_ext (by rw [hPart_ext.2.2]; exact ⟨H, hH, hx⟩)⟩⟩

    obtain ⟨_, cells_f, ⟨_, hDisj_f, hUnion_f⟩, hAff_f⟩ := hPA_f
    let B : Finset ℝ := ((cells_f.flatten).map (fun q => q.2 / (q.1 2))).toFinset
    let N : ℕ := B.card
    let g_cand : ℕ → ℝ := fun m => ((m : ℝ) + 1) / ((N : ℝ) + 2)
    have hDen_pos : (0 : ℝ) < (N : ℝ) + 2 := by positivity
    have hDen_ne : ((N : ℝ) + 2) ≠ 0 := ne_of_gt hDen_pos
    have hInj_cand : Function.Injective g_cand := by
      intro m₁ m₂ hEq
      dsimp only [g_cand] at hEq
      have h1 : (m₁ : ℝ) + 1 = (m₂ : ℝ) + 1 := (div_left_inj' hDen_ne).mp hEq
      have h2 : (m₁ : ℝ) = (m₂ : ℝ) := by linarith
      exact Nat.cast_inj.mp h2
    have hCard_lt : B.card < ((Finset.range (N + 1)).image g_cand).card := by
      rw [Finset.card_image_of_injective _ hInj_cand, Finset.card_range]
      dsimp only [N]
      omega
    obtain ⟨s_star, hs_cand, hs_notB⟩ := Finset.exists_mem_notMem_of_card_lt_card hCard_lt
    rcases Finset.mem_image.mp hs_cand with ⟨m_star, hm_range, rfl⟩
    have hm_lt : m_star < N + 1 := Finset.mem_range.mp hm_range
    have hm_real : (m_star : ℝ) + 1 < (N : ℝ) + 2 := by exact_mod_cast Nat.succ_lt_succ hm_lt
    have hs_pos : 0 < g_cand m_star := div_pos (by positivity) hDen_pos
    have hs_lt1 : g_cand m_star < 1 := (div_lt_one hDen_pos).mpr hm_real
    let s₀ : ℝ := g_cand m_star

    let ι_s : ℝ × ℝ → R3 := fun v => BraidClosure.mkR3 v.1 v.2 s₀
    have hCont_ι : Continuous ι_s := by
      dsimp only [ι_s]
      exact hCont_mkR3 continuous_fst continuous_snd continuous_const
    let C_of : PolyCell3 → Set (ℝ × ℝ) := fun H => {v : ℝ × ℝ | ι_s v ∈ polyCellSet H}
    have hClosed_C : ∀ H : PolyCell3, IsClosed (C_of H) :=
      fun H => (hClosedCell H).preimage hCont_ι
    have hSub_C : ∀ H ∈ cells_f, C_of H ⊆ racStdSq2D := by
      intro H hH v hv
      have hp : ι_s v ∈ racStdPrism3 := by
        rw [hUnion_f]
        exact ⟨H, hH, hv⟩
      exact ⟨hp.1, hp.2.1⟩

    have hLiftInt2D : ∀ H ∈ cells_f, ∀ v₀ ∈ interior (C_of H),
        ι_s v₀ ∈ interior (polyCellSet H) := by
      intro H hH v₀ hv₀
      have hv₀_C : v₀ ∈ C_of H := interior_subset hv₀
      rw [mem_interior_iff_mem_nhds]
      refine hCellNhds H (ι_s v₀) (fun q hq => ?_)
      let w : R3 := q.1
      let r : ℝ := q.2
      have hBase : w 0 * v₀.1 + w 1 * v₀.2 + w 2 * s₀ ≤ r := by
        have h := hv₀_C q hq
        rw [hInner3] at h
        exact h
      by_cases hw0_ne : w 0 ≠ 0
      · let γ : ℝ → ℝ × ℝ := fun t => (v₀.1 + t * w 0, v₀.2)
        have hγ0 : γ 0 = v₀ := Prod.ext (by dsimp [γ]; ring) rfl
        have hCont_γ : Continuous γ :=
          (continuous_const.add (continuous_id.mul continuous_const)).prodMk continuous_const
        have hNhds : γ ⁻¹' (interior (C_of H)) ∈ nhds (0 : ℝ) :=
          hCont_γ.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds (hγ0.symm ▸ hv₀))
        obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp hNhds
        have hIn : γ (ε / 2) ∈ C_of H := by
          refine interior_subset (hBall ?_)
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
          linarith
        have hPert : w 0 * (v₀.1 + (ε / 2) * w 0) + w 1 * v₀.2 + w 2 * s₀ ≤ r := by
          have h := hIn q hq
          rw [hInner3] at h
          exact h
        have hw0_sq : 0 < w 0 ^ 2 := sq_pos_of_ne_zero hw0_ne
        have hStrict : inner ℝ w (ι_s v₀) < r := by
          rw [hInner3]
          dsimp [ι_s, BraidClosure.mkR3]
          nlinarith
        exact Filter.mem_of_superset
          ((isOpen_lt (hCont_inner w) continuous_const).mem_nhds hStrict)
          (fun x (hx : inner ℝ w x < r) => le_of_lt hx)
      · have hw0 : w 0 = 0 := Classical.not_not.mp hw0_ne
        by_cases hw1_ne : w 1 ≠ 0
        · let γ : ℝ → ℝ × ℝ := fun t => (v₀.1, v₀.2 + t * w 1)
          have hγ0 : γ 0 = v₀ := Prod.ext rfl (by dsimp [γ]; ring)
          have hCont_γ : Continuous γ :=
            continuous_const.prodMk (continuous_const.add (continuous_id.mul continuous_const))
          have hNhds : γ ⁻¹' (interior (C_of H)) ∈ nhds (0 : ℝ) :=
            hCont_γ.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds (hγ0.symm ▸ hv₀))
          obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp hNhds
          have hIn : γ (ε / 2) ∈ C_of H := by
            refine interior_subset (hBall ?_)
            rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
            linarith
          have hPert : w 0 * v₀.1 + w 1 * (v₀.2 + (ε / 2) * w 1) + w 2 * s₀ ≤ r := by
            have h := hIn q hq
            rw [hInner3] at h
            exact h
          have hw1_sq : 0 < w 1 ^ 2 := sq_pos_of_ne_zero hw1_ne
          have hStrict : inner ℝ w (ι_s v₀) < r := by
            rw [hInner3]
            dsimp [ι_s, BraidClosure.mkR3]
            nlinarith
          exact Filter.mem_of_superset
            ((isOpen_lt (hCont_inner w) continuous_const).mem_nhds hStrict)
            (fun x (hx : inner ℝ w x < r) => le_of_lt hx)
        · have hw1 : w 1 = 0 := Classical.not_not.mp hw1_ne
          rw [hw0, hw1] at hBase
          by_cases hw2_ne : w 2 ≠ 0
          · have hle2 : w 2 * s₀ ≤ r := by linarith
            have hne2 : w 2 * s₀ ≠ r := by
              intro hEq2
              have hs_eq : g_cand m_star = r / w 2 := by
                change s₀ = r / w 2
                field_simp [hw2_ne]
                linarith
              have hq_flat : q ∈ cells_f.flatten := List.mem_flatten.mpr ⟨H, hH, hq⟩
              have hInB : r / w 2 ∈ B :=
                List.mem_toFinset.mpr (List.mem_map.mpr ⟨q, hq_flat, rfl⟩)
              rw [← hs_eq] at hInB
              exact hs_notB hInB
            have hlt2 : w 2 * s₀ < r := lt_of_le_of_ne hle2 hne2
            have hStrict : inner ℝ w (ι_s v₀) < r := by
              rw [hInner3, hw0, hw1]
              change 0 * v₀.1 + 0 * v₀.2 + w 2 * s₀ < r
              linarith
            exact Filter.mem_of_superset
              ((isOpen_lt (hCont_inner w) continuous_const).mem_nhds hStrict)
              (fun x (hx : inner ℝ w x < r) => le_of_lt hx)
          · have hw2 : w 2 = 0 := Classical.not_not.mp hw2_ne
            rw [hw2] at hBase
            have hr0 : 0 ≤ r := by linarith
            have hUniv : {x : R3 | inner ℝ w x ≤ r} = Set.univ := by
              ext x
              simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
              rw [hInner3, hw0, hw1, hw2]
              linarith
            rw [hUniv]
            exact Filter.univ_mem

    let idx_pos : List (Fin cells_f.length) :=
      (List.finRange cells_f.length).filter
        (fun i => decide (interior (C_of cells_f[i.val])).Nonempty)
    let idx_neg : List (Fin cells_f.length) :=
      (List.finRange cells_f.length).filter
        (fun i => !decide (interior (C_of cells_f[i.val])).Nonempty)
    let sliceCells : List PolyCell3 := idx_pos.map (fun i => cells_f[i.val])

    have hSliceSub : ∀ H ∈ sliceCells, H ∈ cells_f ∧ (interior (C_of H)).Nonempty := by
      intro H hH
      rcases List.mem_map.mp hH with ⟨i, hi, rfl⟩
      have hi_filt := List.mem_filter.mp hi
      exact ⟨List.getElem_mem _, of_decide_eq_true hi_filt.2⟩

    let U_pos : Set (ℝ × ℝ) := {v : ℝ × ℝ | ∃ H ∈ sliceCells, v ∈ C_of H}
    let U_neg : Set (ℝ × ℝ) := {v : ℝ × ℝ | ∃ i ∈ idx_neg, v ∈ C_of cells_f[i.val]}
    have hCl_Upos : IsClosed U_pos := hClosedList2D sliceCells C_of (fun H _ => hClosed_C H)
    have hInt_Uneg : interior U_neg = ∅ := by
      refine hEmptyIntClosedList idx_neg (fun i => C_of cells_f[i.val]) (fun i hi => ?_)
      have hi_filt := List.mem_filter.mp hi
      have hNotNe : ¬ (interior (C_of cells_f[i.val])).Nonempty := by
        simpa using hi_filt.2
      exact ⟨hClosed_C _, Set.not_nonempty_iff_eq_empty.mp hNotNe⟩

    have hSqSubUnion : racStdSq2D ⊆ U_pos ∪ U_neg := by
      intro v hv
      have hp : ι_s v ∈ racStdPrism3 :=
        ⟨hv.1, hv.2, le_of_lt hs_pos, le_of_lt hs_lt1⟩
      rw [hUnion_f] at hp
      rcases hp with ⟨H, hH, hvH⟩
      rcases List.mem_iff_getElem.mp hH with ⟨k, hk, rfl⟩
      let ik : Fin cells_f.length := ⟨k, hk⟩
      have hik_fr : ik ∈ List.finRange cells_f.length := List.mem_finRange ik
      by_cases hne : (interior (C_of cells_f[ik.val])).Nonempty
      · left
        refine ⟨cells_f[ik.val], List.mem_map.mpr ⟨ik, ?_, rfl⟩, hvH⟩
        exact List.mem_filter.mpr ⟨hik_fr, decide_eq_true hne⟩
      · right
        refine ⟨ik, List.mem_filter.mpr ⟨hik_fr, ?_⟩, hvH⟩
        simpa using hne

    let O_sq : Set (ℝ × ℝ) := {v : ℝ × ℝ | |v.1| < 1 ∧ |v.2| < 1}
    have hOpen_Osq : IsOpen O_sq :=
      (isOpen_lt continuous_fst.abs continuous_const).inter
        (isOpen_lt continuous_snd.abs continuous_const)
    have hOsq_sub : O_sq ⊆ U_pos := by
      intro v hv
      by_contra hv_not
      have hv_int : v ∈ interior U_neg := by
        refine mem_interior.mpr ⟨O_sq ∩ U_posᶜ, ?_,
          hOpen_Osq.inter hCl_Upos.isOpen_compl, ⟨hv, hv_not⟩⟩
        intro u hu
        have hu_sq : u ∈ racStdSq2D := ⟨le_of_lt hu.1.1, le_of_lt hu.1.2⟩
        rcases hSqSubUnion hu_sq with hu_p | hu_n
        · exact absurd hu_p hu.2
        · exact hu_n
      rw [hInt_Uneg] at hv_int
      exact hv_int

    have hCov2D : racStdSq2D = U_pos := by
      refine Set.Subset.antisymm ?_ ?_
      · intro v hv
        rw [← hCl_Upos.closure_eq, mem_closure_iff]
        intro V hOpenV hvV
        let σ_v : ℝ → ℝ × ℝ := fun t => (t * v.1, t * v.2)
        have hσ1 : σ_v 1 = v := Prod.ext (by dsimp [σ_v]; ring) (by dsimp [σ_v]; ring)
        have hCont_σ : Continuous σ_v :=
          (continuous_id.mul continuous_const).prodMk (continuous_id.mul continuous_const)
        have hNhds : σ_v ⁻¹' V ∈ nhds (1 : ℝ) :=
          hCont_σ.continuousAt.preimage_mem_nhds (hOpenV.mem_nhds (hσ1.symm ▸ hvV))
        obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp hNhds
        let δ : ℝ := min (ε / 2) (1 / 2)
        have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
        have hδ_le1 : δ ≤ ε / 2 := min_le_left _ _
        have hδ_le2 : δ ≤ 1 / 2 := min_le_right _ _
        let t₀ : ℝ := 1 - δ
        have ht₀_pos : 0 < t₀ := by dsimp [t₀]; linarith
        have ht₀_lt1 : t₀ < 1 := by dsimp [t₀]; linarith
        have hInV : σ_v t₀ ∈ V := by
          refine hBall ?_
          rw [Metric.mem_ball, Real.dist_eq, show t₀ - 1 = -δ by dsimp [t₀]; ring,
            abs_neg, abs_of_pos hδ_pos]
          linarith
        have hInOsq : σ_v t₀ ∈ O_sq := by
          refine ⟨?_, ?_⟩
          · dsimp [σ_v]
            rw [abs_mul, abs_of_pos ht₀_pos]
            nlinarith [hv.1, abs_nonneg v.1]
          · dsimp [σ_v]
            rw [abs_mul, abs_of_pos ht₀_pos]
            nlinarith [hv.2, abs_nonneg v.2]
        exact ⟨σ_v t₀, hInV, hOsq_sub hInOsq⟩
      · rintro v ⟨H, hH, hvH⟩
        exact hSub_C H (hSliceSub H hH).1 hvH

    have hZero_in_Upos : ((0 : ℝ), (0 : ℝ)) ∈ U_pos := by
      rw [← hCov2D]
      exact ⟨by norm_num, by norm_num⟩
    obtain ⟨H₀_wit, hH₀_wit, _⟩ := hZero_in_Upos

    have hNodup_pos : idx_pos.Nodup := (List.nodup_finRange cells_f.length).filter _
    have hDisj2D : ∀ i j : Fin sliceCells.length, i ≠ j →
        Disjoint (interior (C_of sliceCells[i])) (interior (C_of sliceCells[j])) := by
      intro i j hij
      have hi_pos : i.val < idx_pos.length := by simpa only [sliceCells, List.length_map] using i.isLt
      have hj_pos : j.val < idx_pos.length := by simpa only [sliceCells, List.length_map] using j.isLt
      have hIdxNe : idx_pos[i.val]'hi_pos ≠ idx_pos[j.val]'hj_pos := by
        intro hEqIdx
        have hValEq : i.val = j.val := (hNodup_pos.getElem_inj_iff).mp hEqIdx
        exact hij (Fin.ext hValEq)
      rw [Set.disjoint_left]
      intro v hvi hvj
      have h1 : sliceCells[i] = cells_f[(idx_pos[i.val]'hi_pos).val] := by
        change (idx_pos.map (fun k => cells_f[k.val]))[i.val]'i.isLt = _
        rw [List.getElem_map]
      have h2 : sliceCells[j] = cells_f[(idx_pos[j.val]'hj_pos).val] := by
        change (idx_pos.map (fun k => cells_f[k.val]))[j.val]'j.isLt = _
        rw [List.getElem_map]
      rw [h1] at hvi
      rw [h2] at hvj
      have hp_i := hLiftInt2D _ (List.getElem_mem _) v hvi
      have hp_j := hLiftInt2D _ (List.getElem_mem _) v hvj
      exact Set.disjoint_left.mp (hDisj_f _ _ hIdxNe) hp_i hp_j

    let pyrCells : List PolyCell3 := sliceCells.map (racPyrBotCell s₀)

    have hPyrChar : ∀ (H : PolyCell3) (p : R3),
        p ∈ polyCellSet (racPyrBotCell s₀ H) ↔
          0 ≤ p 2 ∧ p 2 ≤ 1 / 2 ∧
            ∀ q ∈ H, q.1 0 * p 0 + q.1 1 * p 1 ≤ (1 - 2 * p 2) * (q.2 - q.1 2 * s₀) := by
      intro H p
      simp only [polyCellSet, racPyrBotCell, Set.mem_ofPred_eq, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false, List.mem_map, hInner3]
      constructor
      · intro hAll
        have h0 : 0 * p 0 + 0 * p 1 + (-1 : ℝ) * p 2 ≤ 0 :=
          hAll _ (Or.inl (Or.inl rfl))
        have h1 : 0 * p 0 + 0 * p 1 + 1 * p 2 ≤ 1 / 2 :=
          hAll _ (Or.inl (Or.inr rfl))
        refine ⟨by linarith, by linarith, fun q hq => ?_⟩
        have hq' := hAll _ (Or.inr ⟨q, hq, rfl⟩)
        dsimp [BraidClosure.mkR3] at hq'
        linarith
      · rintro ⟨hp0, hp1, hH_ineq⟩
        rintro item ((rfl | rfl) | ⟨q, hq, rfl⟩)
        · dsimp [BraidClosure.mkR3]; linarith
        · dsimp [BraidClosure.mkR3]; linarith
        · dsimp [BraidClosure.mkR3]; linarith [hH_ineq q hq]

    have hPyrBelow : ∀ (H : PolyCell3) (p : R3),
        0 ≤ p 2 → p 2 < 1 / 2 →
        (p ∈ polyCellSet (racPyrBotCell s₀ H) ↔
          (p 0 / (1 - 2 * p 2), p 1 / (1 - 2 * p 2)) ∈ C_of H) := by
      intro H p hp0 hp_lt
      rw [hPyrChar H p]
      let σ : ℝ := 1 - 2 * p 2
      have hσ_pos : 0 < σ := by dsimp [σ]; linarith
      have hσ_ne : σ ≠ 0 := ne_of_gt hσ_pos
      constructor
      · rintro ⟨_, _, hIneq⟩ q hq
        rw [hInner3]
        dsimp [ι_s, BraidClosure.mkR3]
        have h1 := hIneq q hq
        have h2 : (q.1 0 * p 0 + q.1 1 * p 1) / σ ≤ q.2 - q.1 2 * s₀ :=
          (div_le_iff₀ hσ_pos).mpr (by dsimp [σ]; linarith)
        have h3 : (q.1 0 * p 0 + q.1 1 * p 1) / σ =
            q.1 0 * (p 0 / σ) + q.1 1 * (p 1 / σ) := by
          field_simp [hσ_ne]
        linarith
      · intro hvC
        refine ⟨hp0, le_of_lt hp_lt, fun q hq => ?_⟩
        have h1 := hvC q hq
        rw [hInner3] at h1
        dsimp [ι_s, BraidClosure.mkR3] at h1
        have h2 : q.1 0 * (p 0 / σ) + q.1 1 * (p 1 / σ) ≤ q.2 - q.1 2 * s₀ := by linarith
        have h3 : (q.1 0 * p 0 + q.1 1 * p 1) / σ =
            q.1 0 * (p 0 / σ) + q.1 1 * (p 1 / σ) := by
          field_simp [hσ_ne]
        have h4 : q.1 0 * p 0 + q.1 1 * p 1 ≤ σ * (q.2 - q.1 2 * s₀) := by
          have hle : (q.1 0 * p 0 + q.1 1 * p 1) / σ ≤ q.2 - q.1 2 * s₀ := by linarith
          have hm := mul_le_mul_of_nonneg_left hle (le_of_lt hσ_pos)
          rwa [mul_div_cancel₀ _ hσ_ne] at hm
        dsimp [σ] at h4
        linarith

    have hApexMem : ∀ H : PolyCell3,
        BraidClosure.mkR3 0 0 (1 / 2) ∈ polyCellSet (racPyrBotCell s₀ H) := by
      intro H
      rw [hPyrChar]
      refine ⟨by dsimp [BraidClosure.mkR3]; norm_num,
        by dsimp [BraidClosure.mkR3]; norm_num, fun q _ => ?_⟩
      dsimp [BraidClosure.mkR3]
      linarith

    have hPyrApexUnique : ∀ H ∈ sliceCells, ∀ p ∈ polyCellSet (racPyrBotCell s₀ H),
        p 2 = 1 / 2 → p = BraidClosure.mkR3 0 0 (1 / 2) := by
      intro H hH p hp hp2
      obtain ⟨hHf, ⟨v₀, hv₀_int⟩⟩ := hSliceSub H hH
      have hv₀_C : v₀ ∈ C_of H := interior_subset hv₀_int
      have hChar := (hPyrChar H p).mp hp
      have hRayInC : ∀ t : ℝ, 0 ≤ t → (v₀.1 + t * p 0, v₀.2 + t * p 1) ∈ racStdSq2D := by
        intro t ht
        apply hSub_C H hHf
        intro q hq
        rw [hInner3]
        dsimp [ι_s, BraidClosure.mkR3]
        have hBase := hv₀_C q hq
        rw [hInner3] at hBase
        dsimp [ι_s, BraidClosure.mkR3] at hBase
        have hRec := hChar.2.2 q hq
        rw [hp2] at hRec
        have hRec0 : q.1 0 * p 0 + q.1 1 * p 1 ≤ 0 := by linarith
        nlinarith
      have hp0_zero : p 0 = 0 := hBoundedRay v₀.1 (p 0) (fun t ht => (hRayInC t ht).1)
      have hp1_zero : p 1 = 0 := hBoundedRay v₀.2 (p 1) (fun t ht => (hRayInC t ht).2)
      exact hR3_ext hp0_zero hp1_zero hp2

    have hPyrSubBot : ∀ H ∈ sliceCells, polyCellSet (racPyrBotCell s₀ H) ⊆ racBotCone3 := by
      intro H hH p hp
      obtain ⟨hHf, _⟩ := hSliceSub H hH
      obtain ⟨hp0, hp_half, _⟩ := (hPyrChar H p).mp hp
      rcases lt_or_eq_of_le hp_half with hlt | heq
      · have hv_sq : (p 0 / (1 - 2 * p 2), p 1 / (1 - 2 * p 2)) ∈ racStdSq2D :=
          hSub_C H hHf ((hPyrBelow H p hp0 hlt).mp hp)
        let σ : ℝ := 1 - 2 * p 2
        have hσ_pos : 0 < σ := by dsimp [σ]; linarith
        have ha0 : |p 0| ≤ σ := by
          have h := hv_sq.1
          dsimp only at h
          rw [abs_div, abs_of_pos hσ_pos] at h
          exact (div_le_one hσ_pos).mp h
        have ha1 : |p 1| ≤ σ := by
          have h := hv_sq.2
          dsimp only at h
          rw [abs_div, abs_of_pos hσ_pos] at h
          exact (div_le_one hσ_pos).mp h
        exact ⟨hp0, hp_half, max_le ha0 ha1⟩
      · rw [hPyrApexUnique H hH p hp heq]
        refine ⟨by dsimp [BraidClosure.mkR3]; norm_num,
          by dsimp [BraidClosure.mkR3]; norm_num, ?_⟩
        dsimp [BraidClosure.mkR3]
        norm_num

    have hPart_bot : IsPolyCellPartition racBotCone3 pyrCells := by
      refine ⟨?_, ?_, ?_⟩
      · intro P hP
        rcases List.mem_map.mp hP with ⟨H, hH, rfl⟩
        obtain ⟨_, ⟨v₀, hv₀_int⟩⟩ := hSliceSub H hH
        let U_slab : Set R3 := {p : R3 | 0 < p 2 ∧ p 2 < 1 / 2}
        have hOpen_U : IsOpen U_slab :=
          (isOpen_lt continuous_const (hCont_coord 2)).inter
            (isOpen_lt (hCont_coord 2) continuous_const)
        let Φ : R3 → ℝ × ℝ := fun p => (p 0 / (1 - 2 * p 2), p 1 / (1 - 2 * p 2))
        have hCont_Φ : ContinuousOn Φ U_slab := by
          refine ContinuousOn.prodMk ?_ ?_
          · exact (hCont_coord 0).continuousOn.div hCont_scale2.continuousOn
              (fun p hp => by linarith [hp.2])
          · exact (hCont_coord 1).continuousOn.div hCont_scale2.continuousOn
              (fun p hp => by linarith [hp.2])
        let W : Set R3 := U_slab ∩ Φ ⁻¹' (interior (C_of H))
        have hOpen_W : IsOpen W := hCont_Φ.isOpen_inter_preimage hOpen_U isOpen_interior
        let p_wit : R3 := BraidClosure.mkR3 (v₀.1 / 2) (v₀.2 / 2) (1 / 4)
        have hp_in_W : p_wit ∈ W := by
          refine ⟨⟨by dsimp [p_wit, BraidClosure.mkR3]; norm_num,
            by dsimp [p_wit, BraidClosure.mkR3]; norm_num⟩, ?_⟩
          have hΦ_eq : Φ p_wit = v₀ :=
            Prod.ext (by dsimp [Φ, p_wit, BraidClosure.mkR3]; ring)
              (by dsimp [Φ, p_wit, BraidClosure.mkR3]; ring)
          change Φ p_wit ∈ interior (C_of H)
          rwa [hΦ_eq]
        have hW_sub : W ⊆ polyCellSet (racPyrBotCell s₀ H) := by
          intro p hpW
          rw [hPyrBelow H p (le_of_lt hpW.1.1) hpW.1.2]
          exact interior_subset hpW.2
        exact ⟨p_wit, mem_interior.mpr ⟨W, hW_sub, hOpen_W, hp_in_W⟩⟩
      · intro i j hij
        have hi_s : i.val < sliceCells.length := by simpa only [pyrCells, List.length_map] using i.isLt
        have hj_s : j.val < sliceCells.length := by simpa only [pyrCells, List.length_map] using j.isLt
        have hij_s : (⟨i.val, hi_s⟩ : Fin sliceCells.length) ≠ ⟨j.val, hj_s⟩ :=
          fun h => hij (Fin.ext (Fin.mk.inj h))
        rw [Set.disjoint_left]
        intro p hpi hpj
        have hEq_i : pyrCells[i] = racPyrBotCell s₀ (sliceCells[i.val]'hi_s) := by
          change (sliceCells.map (racPyrBotCell s₀))[i.val]'i.isLt = _
          rw [List.getElem_map]
        have hEq_j : pyrCells[j] = racPyrBotCell s₀ (sliceCells[j.val]'hj_s) := by
          change (sliceCells.map (racPyrBotCell s₀))[j.val]'j.isLt = _
          rw [List.getElem_map]
        rw [hEq_i] at hpi
        rw [hEq_j] at hpj
        let ℓ : ℝ → R3 := fun t => BraidClosure.mkR3 (p 0) (p 1) (p 2 + t)
        have hℓ0 : ℓ 0 = p := by
          apply hR3_ext
          · rfl
          · rfl
          · change p 2 + 0 = p 2; ring
        have hCont_ℓ : Continuous ℓ := by
          dsimp only [ℓ]
          exact hCont_mkR3 continuous_const continuous_const (continuous_const.add continuous_id)
        have hNhds_ℓ : ℓ ⁻¹' (interior (polyCellSet (racPyrBotCell s₀ (sliceCells[i.val]'hi_s)))) ∈
            nhds (0 : ℝ) :=
          hCont_ℓ.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds (hℓ0.symm ▸ hpi))
        obtain ⟨ε, hε, hBall_ℓ⟩ := Metric.mem_nhds_iff.mp hNhds_ℓ
        have hIn_pos : ℓ (ε / 2) ∈ racBotCone3 := by
          apply hPyrSubBot _ (List.getElem_mem _)
          refine interior_subset (hBall_ℓ ?_)
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
          linarith
        have hIn_neg : ℓ (-(ε / 2)) ∈ racBotCone3 := by
          apply hPyrSubBot _ (List.getElem_mem _)
          refine interior_subset (hBall_ℓ ?_)
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by linarith)]
          linarith
        have hp2_pos : 0 < p 2 := by
          have h := hIn_neg.1
          dsimp [ℓ, BraidClosure.mkR3] at h
          linarith
        have hp2_lt : p 2 < 1 / 2 := by
          have h := hIn_pos.2.1
          dsimp [ℓ, BraidClosure.mkR3] at h
          linarith
        let σ : ℝ := 1 - 2 * p 2
        have hσ_pos : 0 < σ := by dsimp [σ]; linarith
        have hσ_ne : σ ≠ 0 := ne_of_gt hσ_pos
        let v_star : ℝ × ℝ := (p 0 / σ, p 1 / σ)
        let ψ : ℝ × ℝ → R3 := fun v => BraidClosure.mkR3 (σ * v.1) (σ * v.2) (p 2)
        have hψ_star : ψ v_star = p := by
          apply hR3_ext
          · change σ * (p 0 / σ) = p 0; exact mul_div_cancel₀ _ hσ_ne
          · change σ * (p 1 / σ) = p 1; exact mul_div_cancel₀ _ hσ_ne
          · rfl
        have hCont_ψ : Continuous ψ := by
          dsimp only [ψ]
          exact hCont_mkR3 (continuous_const.mul continuous_fst)
            (continuous_const.mul continuous_snd) continuous_const
        have hPre_eq : ∀ H : PolyCell3,
            ψ ⁻¹' (polyCellSet (racPyrBotCell s₀ H)) = C_of H := by
          intro H
          ext v
          change ψ v ∈ polyCellSet (racPyrBotCell s₀ H) ↔ v ∈ C_of H
          rw [hPyrBelow H (ψ v) (le_of_lt hp2_pos) hp2_lt]
          have hRound : ((ψ v) 0 / (1 - 2 * (ψ v) 2), (ψ v) 1 / (1 - 2 * (ψ v) 2)) = v := by
            ext
            · change (σ * v.1) / σ = v.1; exact mul_div_cancel_left₀ _ hσ_ne
            · change (σ * v.2) / σ = v.2; exact mul_div_cancel_left₀ _ hσ_ne
          rw [hRound]
        have hv_i : v_star ∈ interior (C_of (sliceCells[i.val]'hi_s)) := by
          refine mem_interior.mpr
            ⟨ψ ⁻¹' (interior (polyCellSet (racPyrBotCell s₀ (sliceCells[i.val]'hi_s)))),
              ?_, isOpen_interior.preimage hCont_ψ, ?_⟩
          · rw [← hPre_eq]
            exact Set.preimage_mono interior_subset
          · rw [Set.mem_preimage, hψ_star]
            exact hpi
        have hv_j : v_star ∈ interior (C_of (sliceCells[j.val]'hj_s)) := by
          refine mem_interior.mpr
            ⟨ψ ⁻¹' (interior (polyCellSet (racPyrBotCell s₀ (sliceCells[j.val]'hj_s)))),
              ?_, isOpen_interior.preimage hCont_ψ, ?_⟩
          · rw [← hPre_eq]
            exact Set.preimage_mono interior_subset
          · rw [Set.mem_preimage, hψ_star]
            exact hpj
        exact Set.disjoint_left.mp (hDisj2D ⟨i.val, hi_s⟩ ⟨j.val, hj_s⟩ hij_s) hv_i hv_j
      · ext p
        simp only [pyrCells, Set.mem_ofPred_eq, List.mem_map]
        constructor
        · intro hp
          rcases lt_or_eq_of_le hp.2.1 with hlt | heq
          · let σ : ℝ := 1 - 2 * p 2
            have hσ_pos : 0 < σ := by dsimp [σ]; linarith
            have ha0 : |p 0 / σ| ≤ 1 := by
              rw [abs_div, abs_of_pos hσ_pos, div_le_one hσ_pos]
              exact le_trans (le_max_left _ _) hp.2.2
            have ha1 : |p 1 / σ| ≤ 1 := by
              rw [abs_div, abs_of_pos hσ_pos, div_le_one hσ_pos]
              exact le_trans (le_max_right _ _) hp.2.2
            have hv_in : (p 0 / σ, p 1 / σ) ∈ U_pos := by
              rw [← hCov2D]
              exact ⟨ha0, ha1⟩
            rcases hv_in with ⟨H, hH, hvH⟩
            refine ⟨racPyrBotCell s₀ H, ⟨H, hH, rfl⟩, ?_⟩
            rwa [hPyrBelow H p hp.1 hlt]
          · have hm_le0 : max (|p 0|) (|p 1|) ≤ 0 := by linarith [hp.2.2]
            have hp0_eq : p 0 = 0 :=
              abs_eq_zero.mp (le_antisymm (le_trans (le_max_left _ _) hm_le0) (abs_nonneg _))
            have hp1_eq : p 1 = 0 :=
              abs_eq_zero.mp (le_antisymm (le_trans (le_max_right _ _) hm_le0) (abs_nonneg _))
            have hp_apex : p = BraidClosure.mkR3 0 0 (1 / 2) := hR3_ext hp0_eq hp1_eq heq
            rw [hp_apex]
            exact ⟨racPyrBotCell s₀ H₀_wit, ⟨H₀_wit, hH₀_wit, rfl⟩, hApexMem H₀_wit⟩
        · rintro ⟨_, ⟨H, hH, rfl⟩, hp⟩
          exact hPyrSubBot H hH hp

    have hPyrAff : ∀ P ∈ pyrCells, ∃ A : R3 →ᵃ[ℝ] R3,
        Set.EqOn (racConeStdSq f) A (polyCellSet P) := by
      intro P hP
      rcases List.mem_map.mp hP with ⟨H, hH, rfl⟩
      obtain ⟨hHf, _⟩ := hSliceSub H hH
      obtain ⟨A_H, hA_H⟩ := hAff_f H hHf
      let L_H : R3 →ₗ[ℝ] R3 := A_H.linear
      let c_H : R3 := A_H (BraidClosure.mkR3 0 0 s₀)
      let L_til : R3 →ₗ[ℝ] R3 :=
        { toFun := fun p =>
            BraidClosure.mkR3
              ((L_H (mkXY0 p)) 0 - 2 * c_H 0 * p 2)
              ((L_H (mkXY0 p)) 1 - 2 * c_H 1 * p 2)
              (p 2)
          map_add' := fun x y => by
            have hLadd : L_H (mkXY0 (x + y)) = L_H (mkXY0 x) + L_H (mkXY0 y) := by
              rw [map_add, map_add]
            apply hR3_ext
            · change (L_H (mkXY0 (x + y))) 0 - 2 * c_H 0 * (x 2 + y 2) =
                ((L_H (mkXY0 x)) 0 - 2 * c_H 0 * x 2) + ((L_H (mkXY0 y)) 0 - 2 * c_H 0 * y 2)
              rw [hLadd, PiLp.add_apply]
              ring
            · change (L_H (mkXY0 (x + y))) 1 - 2 * c_H 1 * (x 2 + y 2) =
                ((L_H (mkXY0 x)) 1 - 2 * c_H 1 * x 2) + ((L_H (mkXY0 y)) 1 - 2 * c_H 1 * y 2)
              rw [hLadd, PiLp.add_apply]
              ring
            · rfl
          map_smul' := fun r x => by
            have hLsmul : L_H (mkXY0 (r • x)) = r • L_H (mkXY0 x) := by
              rw [map_smul, map_smul]
            apply hR3_ext
            · change (L_H (mkXY0 (r • x))) 0 - 2 * c_H 0 * (r * x 2) =
                r * ((L_H (mkXY0 x)) 0 - 2 * c_H 0 * x 2)
              rw [hLsmul, PiLp.smul_apply, smul_eq_mul]
              ring
            · change (L_H (mkXY0 (r • x))) 1 - 2 * c_H 1 * (r * x 2) =
                r * ((L_H (mkXY0 x)) 1 - 2 * c_H 1 * x 2)
              rw [hLsmul, PiLp.smul_apply, smul_eq_mul]
              ring
            · rfl }
      let A_til : R3 →ᵃ[ℝ] R3 :=
        L_til.toAffineMap + AffineMap.const ℝ R3 (BraidClosure.mkR3 (c_H 0) (c_H 1) 0)
      refine ⟨A_til, ?_⟩
      intro p hp
      have hp_bot : p ∈ racBotCone3 := hPyrSubBot H hH hp
      rcases lt_or_eq_of_le hp_bot.2.1 with hlt | heq
      · let σ : ℝ := 1 - 2 * p 2
        have hσ_pos : 0 < σ := by dsimp [σ]; linarith
        have hσ_ne : σ ≠ 0 := ne_of_gt hσ_pos
        let v : ℝ × ℝ := (p 0 / σ, p 1 / σ)
        have hv_H : ι_s v ∈ polyCellSet H := (hPyrBelow H p hp_bot.1 hlt).mp hp
        have hSplit_v : ι_s v = BraidClosure.mkR3 v.1 v.2 0 +ᵥ BraidClosure.mkR3 0 0 s₀ := by
          rw [vadd_eq_add]
          apply hR3_ext
          · change v.1 = v.1 + 0; ring
          · change v.2 = v.2 + 0; ring
          · change s₀ = 0 + s₀; ring
        have hEval_H : liftStrip2D f (ι_s v) = L_H (BraidClosure.mkR3 v.1 v.2 0) + c_H := by
          calc liftStrip2D f (ι_s v)
              = A_H (ι_s v) := hA_H hv_H
            _ = A_H (BraidClosure.mkR3 v.1 v.2 0 +ᵥ BraidClosure.mkR3 0 0 s₀) := by rw [hSplit_v]
            _ = L_H (BraidClosure.mkR3 v.1 v.2 0) + c_H := by
                simpa only [vadd_eq_add] using
                  A_H.map_vadd (BraidClosure.mkR3 0 0 s₀) (BraidClosure.mkR3 v.1 v.2 0)
        have hfv0 : (f v).1 = (L_H (BraidClosure.mkR3 v.1 v.2 0)) 0 + c_H 0 := by
          simpa [liftStrip2D, ι_s, BraidClosure.mkR3, PiLp.add_apply] using
            congrArg (fun x : R3 => x 0) hEval_H
        have hfv1 : (f v).2 = (L_H (BraidClosure.mkR3 v.1 v.2 0)) 1 + c_H 1 := by
          simpa [liftStrip2D, ι_s, BraidClosure.mkR3, PiLp.add_apply] using
            congrArg (fun x : R3 => x 1) hEval_H
        have hSmul_v : BraidClosure.mkR3 v.1 v.2 0 = σ⁻¹ • mkXY0 p := by
          apply hR3_ext
          · change p 0 / σ = σ⁻¹ * p 0; rw [div_eq_inv_mul]
          · change p 1 / σ = σ⁻¹ * p 1; rw [div_eq_inv_mul]
          · change (0 : ℝ) = σ⁻¹ * 0; ring
        have hLv : L_H (BraidClosure.mkR3 v.1 v.2 0) = σ⁻¹ • L_H (mkXY0 p) := by
          rw [hSmul_v, map_smul]
        have hCond : 0 ≤ p 2 ∧ p 2 < 1 / 2 ∧ max (|p 0|) (|p 1|) ≤ 1 - 2 * p 2 :=
          ⟨hp_bot.1, hlt, hp_bot.2.2⟩
        dsimp only [racConeStdSq]
        rw [ite_eq_left hCond]
        change BraidClosure.mkR3 (σ * (f v).1) (σ * (f v).2) (p 2) = A_til p
        rw [hfv0, hfv1, hLv]
        apply hR3_ext
        · change σ * (σ⁻¹ * (L_H (mkXY0 p)) 0 + c_H 0) =
            ((L_H (mkXY0 p)) 0 - 2 * c_H 0 * p 2) + c_H 0
          have hmul : σ * (σ⁻¹ * (L_H (mkXY0 p)) 0) = (L_H (mkXY0 p)) 0 := by
            rw [← mul_assoc, mul_inv_cancel₀ hσ_ne, one_mul]
          dsimp only [σ] at hmul ⊢
          linarith
        · change σ * (σ⁻¹ * (L_H (mkXY0 p)) 1 + c_H 1) =
            ((L_H (mkXY0 p)) 1 - 2 * c_H 1 * p 2) + c_H 1
          have hmul : σ * (σ⁻¹ * (L_H (mkXY0 p)) 1) = (L_H (mkXY0 p)) 1 := by
            rw [← mul_assoc, mul_inv_cancel₀ hσ_ne, one_mul]
          dsimp only [σ] at hmul ⊢
          linarith
        · change p 2 = p 2 + 0; ring
      · have hp_apex : p = BraidClosure.mkR3 0 0 (1 / 2) := hPyrApexUnique H hH p hp heq
        rw [hp_apex]
        have hNot : ¬ (0 ≤ (BraidClosure.mkR3 0 0 (1 / 2)) 2 ∧
            (BraidClosure.mkR3 0 0 (1 / 2)) 2 < 1 / 2 ∧
            max (|(BraidClosure.mkR3 0 0 (1 / 2)) 0|) (|(BraidClosure.mkR3 0 0 (1 / 2)) 1|) ≤
              1 - 2 * (BraidClosure.mkR3 0 0 (1 / 2)) 2) := by
          rintro ⟨_, hlt_bad, _⟩
          dsimp [BraidClosure.mkR3] at hlt_bad
          linarith
        dsimp only [racConeStdSq]
        rw [ite_eq_right hNot]
        have hXY_zero : mkXY0 (BraidClosure.mkR3 0 0 (1 / 2)) = 0 := by
          apply hR3_ext <;> rfl
        have hL_zero : L_H (mkXY0 (BraidClosure.mkR3 0 0 (1 / 2))) = 0 := by
          rw [hXY_zero, map_zero]
        apply hR3_ext
        · change (0 : ℝ) = ((L_H (mkXY0 (BraidClosure.mkR3 0 0 (1 / 2)))) 0 - 2 * c_H 0 * (1 / 2)) + c_H 0
          rw [hL_zero]; change (0 : ℝ) = (0 - 2 * c_H 0 * (1 / 2)) + c_H 0; ring
        · change (0 : ℝ) = ((L_H (mkXY0 (BraidClosure.mkR3 0 0 (1 / 2)))) 1 - 2 * c_H 1 * (1 / 2)) + c_H 1
          rw [hL_zero]; change (0 : ℝ) = (0 - 2 * c_H 1 * (1 / 2)) + c_H 1; ring
        · change (1 / 2 : ℝ) = 1 / 2 + 0; ring

    have hCont_bot : ContinuousOn (racConeStdSq f) racBotCone3 := by
      rw [hPart_bot.2.2]
      exact (hContOfClosedCover pyrCells (racConeStdSq f) hPyrAff).2
    have hPA_bot : IsPiecewiseAffineMapOn racBotCone3 (racConeStdSq f) :=
      ⟨hCont_bot, pyrCells, hPart_bot, hPyrAff⟩
    rw [← hUnion_prism]
    exact hPastePA hClosed_bot hClosed_ext hDisj_prism hPA_bot hPA_ext

  have hBdry_inv : ∀ u ∈ zcsRectBdry2D x_a x_b, g_inv u = u := by
    intro u hu
    let q : R3 := BraidClosure.mkR3 u.1 u.2 0
    have hq_mem : q ∈ stripSlab3 x_a x_b :=
      ⟨hu.1.1, hu.1.2.1, hu.1.2.2,
        by change (0 : ℝ) ≤ 0; norm_num, by change (0 : ℝ) ≤ 1; norm_num⟩
    have hg_q : liftStrip2D g q = q := by
      unfold liftStrip2D
      have h01 : (q 0, q 1) = u := Prod.ext rfl rfl
      rw [h01, hBdry u hu]
      exact hR3_ext rfl rfl rfl
    have hgi_q : liftStrip2D g_inv q = q := by
      calc liftStrip2D g_inv q
          = liftStrip2D g_inv (liftStrip2D g q) := by rw [hg_q]
        _ = q := hHomeo.2.2.2.2.1 q hq_mem
    have h0 : (g_inv u).1 = u.1 := congrArg (fun x : R3 => x 0) hgi_q
    have h1 : (g_inv u).2 = u.2 := congrArg (fun x : R3 => x 1) hgi_q
    exact Prod.ext h0 h1

  let c_x : ℝ := (x_a + x_b) / 2
  let w_x : ℝ := (x_b - x_a) / 2
  have hw_pos : 0 < w_x := by dsimp [w_x]; linarith
  have hw_ne : w_x ≠ 0 := ne_of_gt hw_pos

  let S_lin : R3 →ₗ[ℝ] R3 :=
    { toFun := fun p => BraidClosure.mkR3 (w_x * p 0) ((3 / 16 : ℝ) * p 1) (p 2)
      map_add' := fun x y => by
        apply hR3_ext
        · change w_x * (x 0 + y 0) = w_x * x 0 + w_x * y 0; ring
        · change (3 / 16 : ℝ) * (x 1 + y 1) = (3 / 16) * x 1 + (3 / 16) * y 1; ring
        · rfl
      map_smul' := fun r x => by
        apply hR3_ext
        · change w_x * (r * x 0) = r * (w_x * x 0); ring
        · change (3 / 16 : ℝ) * (r * x 1) = r * ((3 / 16) * x 1); ring
        · rfl }
  let S_inv_lin : R3 →ₗ[ℝ] R3 :=
    { toFun := fun q => BraidClosure.mkR3 (w_x⁻¹ * q 0) ((16 / 3 : ℝ) * q 1) (q 2)
      map_add' := fun x y => by
        apply hR3_ext
        · change w_x⁻¹ * (x 0 + y 0) = w_x⁻¹ * x 0 + w_x⁻¹ * y 0; ring
        · change (16 / 3 : ℝ) * (x 1 + y 1) = (16 / 3) * x 1 + (16 / 3) * y 1; ring
        · rfl
      map_smul' := fun r x => by
        apply hR3_ext
        · change w_x⁻¹ * (r * x 0) = r * (w_x⁻¹ * x 0); ring
        · change (16 / 3 : ℝ) * (r * x 1) = r * ((16 / 3) * x 1); ring
        · rfl }
  let S : R3 →ᵃ[ℝ] R3 :=
    S_lin.toAffineMap + AffineMap.const ℝ R3 (BraidClosure.mkR3 c_x 0 0)
  let S_inv : R3 →ᵃ[ℝ] R3 :=
    S_inv_lin.toAffineMap + AffineMap.const ℝ R3 (BraidClosure.mkR3 (-(w_x⁻¹ * c_x)) 0 0)

  have hS_coords : ∀ p : R3,
      (S p) 0 = w_x * p 0 + c_x ∧ (S p) 1 = (3 / 16 : ℝ) * p 1 ∧ (S p) 2 = p 2 := by
    intro p
    refine ⟨rfl, ?_, ?_⟩
    · change (3 / 16 : ℝ) * p 1 + 0 = (3 / 16) * p 1; ring
    · change p 2 + 0 = p 2; ring

  have hSinv_coords : ∀ q : R3,
      (S_inv q) 0 = w_x⁻¹ * (q 0 - c_x) ∧
        (S_inv q) 1 = (16 / 3 : ℝ) * q 1 ∧ (S_inv q) 2 = q 2 := by
    intro q
    refine ⟨?_, ?_, ?_⟩
    · change w_x⁻¹ * q 0 + -(w_x⁻¹ * c_x) = w_x⁻¹ * (q 0 - c_x); ring
    · change (16 / 3 : ℝ) * q 1 + 0 = (16 / 3) * q 1; ring
    · change q 2 + 0 = q 2; ring

  have hS_left : ∀ p : R3, S_inv (S p) = p := by
    intro p
    apply hR3_ext
    · rw [(hSinv_coords (S p)).1, (hS_coords p).1]
      field_simp [hw_ne]; ring
    · rw [(hSinv_coords (S p)).2.1, (hS_coords p).2.1]; ring
    · rw [(hSinv_coords (S p)).2.2, (hS_coords p).2.2]

  have hS_right : ∀ q : R3, S (S_inv q) = q := by
    intro q
    apply hR3_ext
    · rw [(hS_coords (S_inv q)).1, (hSinv_coords q).1]
      field_simp [hw_ne]; ring
    · rw [(hS_coords (S_inv q)).2.1, (hSinv_coords q).2.1]; ring
    · rw [(hS_coords (S_inv q)).2.2, (hSinv_coords q).2.2]

  have hS_adj : ∀ w x : R3, inner ℝ w (S x) = inner ℝ (S_lin w) x + inner ℝ w (S 0) := by
    intro w x
    rw [hInner3, hInner3, hInner3]
    rw [(hS_coords x).1, (hS_coords x).2.1, (hS_coords x).2.2,
      (hS_coords 0).1, (hS_coords 0).2.1, (hS_coords 0).2.2]
    change w 0 * (w_x * x 0 + c_x) + w 1 * (3 / 16 * x 1) + w 2 * x 2 =
      (w_x * w 0 * x 0 + 3 / 16 * w 1 * x 1 + w 2 * x 2) +
        (w 0 * (w_x * 0 + c_x) + w 1 * (3 / 16 * 0) + w 2 * 0)
    ring

  have hSinv_adj : ∀ w y : R3,
      inner ℝ w (S_inv y) = inner ℝ (S_inv_lin w) y + inner ℝ w (S_inv 0) := by
    intro w y
    rw [hInner3, hInner3, hInner3]
    rw [(hSinv_coords y).1, (hSinv_coords y).2.1, (hSinv_coords y).2.2,
      (hSinv_coords 0).1, (hSinv_coords 0).2.1, (hSinv_coords 0).2.2]
    change w 0 * (w_x⁻¹ * (y 0 - c_x)) + w 1 * (16 / 3 * y 1) + w 2 * y 2 =
      (w_x⁻¹ * w 0 * y 0 + 16 / 3 * w 1 * y 1 + w 2 * y 2) +
        (w 0 * (w_x⁻¹ * (0 - c_x)) + w 1 * (16 / 3 * 0) + w 2 * 0)
    ring

  have hPrism_eq_pre : racStdPrism3 = S ⁻¹' (stripSlab3 x_a x_b) := by
    ext p
    simp only [racStdPrism3, stripSlab3, Set.mem_ofPred_eq, Set.mem_preimage,
      (hS_coords p).1, (hS_coords p).2.1, (hS_coords p).2.2]
    constructor
    · rintro ⟨hp0, hp1, hp2_0, hp2_1⟩
      rcases abs_le.mp hp0 with ⟨hp0_lo, hp0_hi⟩
      rcases abs_le.mp hp1 with ⟨hp1_lo, hp1_hi⟩
      refine ⟨by dsimp [w_x, c_x]; nlinarith, by dsimp [w_x, c_x]; nlinarith,
        abs_le.mpr ⟨by linarith, by linarith⟩, hp2_0, hp2_1⟩
    · rintro ⟨hxa, hxb, hp1, hp2_0, hp2_1⟩
      rcases abs_le.mp hp1 with ⟨hp1_lo, hp1_hi⟩
      refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨by linarith, by linarith⟩, hp2_0, hp2_1⟩
      · have h : w_x * (-1 : ℝ) ≤ w_x * p 0 := by dsimp [w_x, c_x] at hxa ⊢; linarith
        exact le_of_mul_le_mul_left h hw_pos
      · have h : w_x * p 0 ≤ w_x * 1 := by dsimp [w_x, c_x] at hxb ⊢; linarith
        exact le_of_mul_le_mul_left h hw_pos

  have hSlab_eq_pre : stripSlab3 x_a x_b = S_inv ⁻¹' racStdPrism3 := by
    ext q
    rw [hPrism_eq_pre, Set.mem_preimage, Set.mem_preimage, hS_right q]

  let s2D : ℝ × ℝ → ℝ × ℝ := fun v => (w_x * v.1 + c_x, (3 / 16 : ℝ) * v.2)
  let s2D_inv : ℝ × ℝ → ℝ × ℝ := fun u => (w_x⁻¹ * (u.1 - c_x), (16 / 3 : ℝ) * u.2)
  let g_hat : ℝ × ℝ → ℝ × ℝ := fun v => s2D_inv (g (s2D v))
  let g_hat_inv : ℝ × ℝ → ℝ × ℝ := fun v => s2D_inv (g_inv (s2D v))

  have hs2D_left : ∀ v : ℝ × ℝ, s2D_inv (s2D v) = v := by
    intro v
    ext
    · dsimp [s2D, s2D_inv]; field_simp [hw_ne]; ring
    · dsimp [s2D, s2D_inv]; ring

  have hLiftConj : ∀ (h2 : ℝ × ℝ → ℝ × ℝ),
      liftStrip2D (fun v => s2D_inv (h2 (s2D v))) =
        fun p : R3 => S_inv (liftStrip2D h2 (S p)) := by
    intro h2
    funext p
    have hSp01 : ((S p) 0, (S p) 1) = s2D (p 0, p 1) :=
      Prod.ext (hS_coords p).1 (hS_coords p).2.1
    apply hR3_ext
    · rw [(hSinv_coords _).1]
      unfold liftStrip2D
      rw [hSp01]
      rfl
    · rw [(hSinv_coords _).2.1]
      unfold liftStrip2D
      rw [hSp01]
      rfl
    · rw [(hSinv_coords _).2.2]
      unfold liftStrip2D
      exact (hS_coords p).2.2.symm

  have hPA_gh : IsPiecewiseAffineMapOn racStdPrism3 (liftStrip2D g_hat) := by
    change IsPiecewiseAffineMapOn racStdPrism3 (liftStrip2D (fun v => s2D_inv (g (s2D v))))
    rw [hLiftConj g]
    exact hConjPA S S_inv S_lin hS_left hS_right hS_adj hPrism_eq_pre hHomeo.1

  have hPA_ghi : IsPiecewiseAffineMapOn racStdPrism3 (liftStrip2D g_hat_inv) := by
    change IsPiecewiseAffineMapOn racStdPrism3 (liftStrip2D (fun v => s2D_inv (g_inv (s2D v))))
    rw [hLiftConj g_inv]
    exact hConjPA S S_inv S_lin hS_left hS_right hS_adj hPrism_eq_pre hHomeo.2.1

  have hFix_gh : ∀ v : ℝ × ℝ, max (|v.1|) (|v.2|) = 1 →
      g_hat v = v ∧ g_hat_inv v = v := by
    intro v hv
    have hv1 : |v.1| ≤ 1 := le_trans (le_max_left _ _) (le_of_eq hv)
    have hv2 : |v.2| ≤ 1 := le_trans (le_max_right _ _) (le_of_eq hv)
    rcases abs_le.mp hv1 with ⟨hv1_lo, hv1_hi⟩
    rcases abs_le.mp hv2 with ⟨hv2_lo, hv2_hi⟩
    have hu_bdry : s2D v ∈ zcsRectBdry2D x_a x_b := by
      refine ⟨⟨by dsimp [s2D, w_x, c_x]; nlinarith,
        by dsimp [s2D, w_x, c_x]; nlinarith,
        abs_le.mpr ⟨by dsimp [s2D]; linarith, by dsimp [s2D]; linarith⟩⟩, ?_⟩
      rcases max_choice (|v.1|) (|v.2|) with hm1 | hm2
      · have ha1 : |v.1| = 1 := by linarith
        rcases le_or_gt 0 v.1 with hs | hs
        · have hv1_eq : v.1 = 1 := by linarith [abs_of_nonneg hs]
          exact Or.inr (Or.inl (by dsimp [s2D, w_x, c_x]; rw [hv1_eq]; ring))
        · have hv1_eq : v.1 = -1 := by linarith [abs_of_neg hs]
          exact Or.inl (by dsimp [s2D, w_x, c_x]; rw [hv1_eq]; ring)
      · have ha2 : |v.2| = 1 := by linarith
        refine Or.inr (Or.inr ?_)
        dsimp [s2D]
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 16), ha2, mul_one]
    exact ⟨by dsimp [g_hat]; rw [hBdry _ hu_bdry, hs2D_left],
      by dsimp [g_hat_inv]; rw [hBdry_inv _ hu_bdry, hs2D_left]⟩

  have hPA_cone : IsPiecewiseAffineMapOn racStdPrism3 (racConeStdSq g_hat) :=
    hConeStdPA g_hat hPA_gh (fun v hv => (hFix_gh v hv).1)
  have hPA_cone_inv : IsPiecewiseAffineMapOn racStdPrism3 (racConeStdSq g_hat_inv) :=
    hConeStdPA g_hat_inv hPA_ghi (fun v hv => (hFix_gh v hv).2)

  have hMaps_gh2D : Set.MapsTo g_hat racStdSq2D racStdSq2D := by
    intro v hv
    let p : R3 := BraidClosure.mkR3 v.1 v.2 0
    have hp : p ∈ racStdPrism3 :=
      ⟨hv.1, hv.2, by change (0 : ℝ) ≤ 0; norm_num, by change (0 : ℝ) ≤ 1; norm_num⟩
    have hSp : S p ∈ stripSlab3 x_a x_b := by rwa [hPrism_eq_pre] at hp
    have hImg : S_inv (liftStrip2D g (S p)) ∈ racStdPrism3 := by
      rw [hPrism_eq_pre, Set.mem_preimage, hS_right]
      exact hHomeo.2.2.1 hSp
    have hEq : liftStrip2D g_hat p = S_inv (liftStrip2D g (S p)) :=
      congrFun (hLiftConj g) p
    rw [← hEq] at hImg
    exact ⟨hImg.1, hImg.2.1⟩

  have hMaps_ghi2D : Set.MapsTo g_hat_inv racStdSq2D racStdSq2D := by
    intro v hv
    let p : R3 := BraidClosure.mkR3 v.1 v.2 0
    have hp : p ∈ racStdPrism3 :=
      ⟨hv.1, hv.2, by change (0 : ℝ) ≤ 0; norm_num, by change (0 : ℝ) ≤ 1; norm_num⟩
    have hSp : S p ∈ stripSlab3 x_a x_b := by rwa [hPrism_eq_pre] at hp
    have hImg : S_inv (liftStrip2D g_inv (S p)) ∈ racStdPrism3 := by
      rw [hPrism_eq_pre, Set.mem_preimage, hS_right]
      exact hHomeo.2.2.2.1 hSp
    have hEq : liftStrip2D g_hat_inv p = S_inv (liftStrip2D g_inv (S p)) :=
      congrFun (hLiftConj g_inv) p
    rw [← hEq] at hImg
    exact ⟨hImg.1, hImg.2.1⟩

  have hRound_gh_left : ∀ v ∈ racStdSq2D, g_hat_inv (g_hat v) = v := by
    intro v hv
    let p : R3 := BraidClosure.mkR3 v.1 v.2 0
    have hp : p ∈ racStdPrism3 :=
      ⟨hv.1, hv.2, by change (0 : ℝ) ≤ 0; norm_num, by change (0 : ℝ) ≤ 1; norm_num⟩
    have hSp : S p ∈ stripSlab3 x_a x_b := by rwa [hPrism_eq_pre] at hp
    have h1 : liftStrip2D g_hat_inv (liftStrip2D g_hat p) = p := by
      have he1 := congrFun (hLiftConj g) p
      have he2 := congrFun (hLiftConj g_inv) (liftStrip2D g_hat p)
      change _ = _ at he1 he2
      rw [he2, he1, hS_right, hHomeo.2.2.2.2.1 (S p) hSp, hS_left]
    exact Prod.ext (congrArg (fun x : R3 => x 0) h1) (congrArg (fun x : R3 => x 1) h1)

  have hRound_gh_right : ∀ v ∈ racStdSq2D, g_hat (g_hat_inv v) = v := by
    intro v hv
    let p : R3 := BraidClosure.mkR3 v.1 v.2 0
    have hp : p ∈ racStdPrism3 :=
      ⟨hv.1, hv.2, by change (0 : ℝ) ≤ 0; norm_num, by change (0 : ℝ) ≤ 1; norm_num⟩
    have hSp : S p ∈ stripSlab3 x_a x_b := by rwa [hPrism_eq_pre] at hp
    have h1 : liftStrip2D g_hat (liftStrip2D g_hat_inv p) = p := by
      have he1 := congrFun (hLiftConj g_inv) p
      have he2 := congrFun (hLiftConj g) (liftStrip2D g_hat_inv p)
      change _ = _ at he1 he2
      rw [he2, he1, hS_right, hHomeo.2.2.2.2.2 (S p) hSp, hS_left]
    exact Prod.ext (congrArg (fun x : R3 => x 0) h1) (congrArg (fun x : R3 => x 1) h1)

  have hConeRound : ∀ (f₁ f₂ : ℝ × ℝ → ℝ × ℝ),
      Set.MapsTo f₁ racStdSq2D racStdSq2D →
      (∀ v ∈ racStdSq2D, f₂ (f₁ v) = v) →
      ∀ p ∈ racStdPrism3,
        racConeStdSq f₁ p ∈ racStdPrism3 ∧
        (racConeStdSq f₁ p) 2 = p 2 ∧
        racConeStdSq f₂ (racConeStdSq f₁ p) = p := by
    intro f₁ f₂ hMaps₁ hRound₁ p hp
    by_cases h : 0 ≤ p 2 ∧ p 2 < 1 / 2 ∧ max (|p 0|) (|p 1|) ≤ 1 - 2 * p 2
    · let σ : ℝ := 1 - 2 * p 2
      have hσ_pos : 0 < σ := by dsimp [σ]; linarith [h.2.1]
      have hσ_ne : σ ≠ 0 := ne_of_gt hσ_pos
      have hv_sq : (p 0 / σ, p 1 / σ) ∈ racStdSq2D := by
        refine ⟨?_, ?_⟩
        · dsimp only; rw [abs_div, abs_of_pos hσ_pos, div_le_one hσ_pos]
          exact le_trans (le_max_left _ _) h.2.2
        · dsimp only; rw [abs_div, abs_of_pos hσ_pos, div_le_one hσ_pos]
          exact le_trans (le_max_right _ _) h.2.2
      have hr_sq : f₁ (p 0 / σ, p 1 / σ) ∈ racStdSq2D := hMaps₁ hv_sq
      let q : R3 := racConeStdSq f₁ p
      have hq_def : q =
          BraidClosure.mkR3 (σ * (f₁ (p 0 / σ, p 1 / σ)).1)
            (σ * (f₁ (p 0 / σ, p 1 / σ)).2) (p 2) := by
        dsimp only [q, racConeStdSq]
        rw [ite_eq_left h]
      have hq0_le : |q 0| ≤ σ := by
        rw [hq_def]
        change |σ * (f₁ (p 0 / σ, p 1 / σ)).1| ≤ σ
        rw [abs_mul, abs_of_pos hσ_pos]
        nlinarith [hr_sq.1]
      have hq1_le : |q 1| ≤ σ := by
        rw [hq_def]
        change |σ * (f₁ (p 0 / σ, p 1 / σ)).2| ≤ σ
        rw [abs_mul, abs_of_pos hσ_pos]
        nlinarith [hr_sq.2]
      have hq2 : q 2 = p 2 := by rw [hq_def]; rfl
      have hσ_le1 : σ ≤ 1 := by dsimp [σ]; linarith [h.1]
      have hq_prism : q ∈ racStdPrism3 :=
        ⟨le_trans hq0_le hσ_le1, le_trans hq1_le hσ_le1, hq2 ▸ h.1, hq2 ▸ hp.2.2.2⟩
      have hq_cond : 0 ≤ q 2 ∧ q 2 < 1 / 2 ∧ max (|q 0|) (|q 1|) ≤ 1 - 2 * q 2 :=
        ⟨hq2 ▸ h.1, hq2 ▸ h.2.1, hq2 ▸ max_le hq0_le hq1_le⟩
      refine ⟨hq_prism, hq2, ?_⟩
      change racConeStdSq f₂ q = p
      dsimp only [racConeStdSq]
      rw [ite_eq_left hq_cond]
      have hScale_q : 1 - 2 * q 2 = σ := by rw [hq2]
      have hDiv_q : (q 0 / (1 - 2 * q 2), q 1 / (1 - 2 * q 2)) = f₁ (p 0 / σ, p 1 / σ) := by
        rw [hScale_q, hq_def]
        ext
        · change (σ * (f₁ (p 0 / σ, p 1 / σ)).1) / σ = _; exact mul_div_cancel_left₀ _ hσ_ne
        · change (σ * (f₁ (p 0 / σ, p 1 / σ)).2) / σ = _; exact mul_div_cancel_left₀ _ hσ_ne
      change BraidClosure.mkR3
        ((1 - 2 * q 2) * (f₂ (q 0 / (1 - 2 * q 2), q 1 / (1 - 2 * q 2))).1)
        ((1 - 2 * q 2) * (f₂ (q 0 / (1 - 2 * q 2), q 1 / (1 - 2 * q 2))).2) (q 2) = p
      rw [hDiv_q, hRound₁ _ hv_sq, hScale_q, hq2]
      apply hR3_ext
      · change σ * (p 0 / σ) = p 0; exact mul_div_cancel₀ _ hσ_ne
      · change σ * (p 1 / σ) = p 1; exact mul_div_cancel₀ _ hσ_ne
      · rfl
    · have hq_eq : racConeStdSq f₁ p = p := by dsimp only [racConeStdSq]; rw [ite_eq_right h]
      refine ⟨by rwa [hq_eq], by rw [hq_eq], ?_⟩
      rw [hq_eq]
      dsimp only [racConeStdSq]
      rw [ite_eq_right h]

  let H_R : R3 → R3 := fun q => S (racConeStdSq g_hat (S_inv q))
  let H_R_inv : R3 → R3 := fun q => S (racConeStdSq g_hat_inv (S_inv q))

  have hPA_HR : IsPiecewiseAffineMapOn (stripSlab3 x_a x_b) H_R :=
    hConjPA S_inv S S_inv_lin hS_right hS_left hSinv_adj hSlab_eq_pre hPA_cone
  have hPA_HR_inv : IsPiecewiseAffineMapOn (stripSlab3 x_a x_b) H_R_inv :=
    hConjPA S_inv S S_inv_lin hS_right hS_left hSinv_adj hSlab_eq_pre hPA_cone_inv

  refine ⟨H_R, H_R_inv, ⟨hPA_HR, hPA_HR_inv, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro q hq
    have hp : S_inv q ∈ racStdPrism3 := by rwa [hSlab_eq_pre] at hq
    have hc := (hConeRound g_hat g_hat_inv hMaps_gh2D hRound_gh_left (S_inv q) hp).1
    rw [hSlab_eq_pre, Set.mem_preimage]
    dsimp only [H_R]
    rwa [hS_left]
  · intro q hq
    have hp : S_inv q ∈ racStdPrism3 := by rwa [hSlab_eq_pre] at hq
    have hc := (hConeRound g_hat_inv g_hat hMaps_ghi2D hRound_gh_right (S_inv q) hp).1
    rw [hSlab_eq_pre, Set.mem_preimage]
    dsimp only [H_R_inv]
    rwa [hS_left]
  · intro q hq
    have hp : S_inv q ∈ racStdPrism3 := by rwa [hSlab_eq_pre] at hq
    dsimp only [H_R, H_R_inv]
    rw [hS_left, (hConeRound g_hat g_hat_inv hMaps_gh2D hRound_gh_left (S_inv q) hp).2.2,
      hS_right]
  · intro q hq
    have hp : S_inv q ∈ racStdPrism3 := by rwa [hSlab_eq_pre] at hq
    dsimp only [H_R, H_R_inv]
    rw [hS_left, (hConeRound g_hat_inv g_hat hMaps_ghi2D hRound_gh_right (S_inv q) hp).2.2,
      hS_right]
  · intro q hq
    have hp : S_inv q ∈ racStdPrism3 := by rwa [hSlab_eq_pre] at hq
    refine ⟨?_, ?_⟩
    · dsimp only [H_R]
      rw [(hS_coords _).2.2,
        (hConeRound g_hat g_hat_inv hMaps_gh2D hRound_gh_left (S_inv q) hp).2.1,
        (hSinv_coords q).2.2]
    · dsimp only [H_R_inv]
      rw [(hS_coords _).2.2,
        (hConeRound g_hat_inv g_hat hMaps_ghi2D hRound_gh_right (S_inv q) hp).2.1,
        (hSinv_coords q).2.2]
  · intro q hq hq_bdry
    have hp : S_inv q ∈ racStdPrism3 := by rwa [hSlab_eq_pre] at hq
    have hp_max1 : max (|(S_inv q) 0|) (|(S_inv q) 1|) = 1 := by
      refine le_antisymm (max_le hp.1 hp.2.1) ?_
      rcases hq_bdry.2 with hxa | hxb | hy
      · have h0 : (S_inv q) 0 = -1 := by
          rw [(hSinv_coords q).1]
          have hq0 : q 0 = x_a := hxa
          rw [hq0]; dsimp [w_x, c_x]; field_simp [hw_ne]; ring
        exact le_trans (by rw [h0]; norm_num) (le_max_left _ _)
      · have h0 : (S_inv q) 0 = 1 := by
          rw [(hSinv_coords q).1]
          have hq0 : q 0 = x_b := hxb
          rw [hq0]; dsimp [w_x, c_x]; field_simp [hw_ne]; ring
        exact le_trans (by rw [h0]; norm_num) (le_max_left _ _)
      · have h1 : |(S_inv q) 1| = 1 := by
          rw [(hSinv_coords q).2.1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16 / 3)]
          have hq1 : |q 1| = 3 / 16 := hy
          rw [hq1]; norm_num
        exact le_trans (le_of_eq h1.symm) (le_max_right _ _)
    have hFixCone : ∀ (f : ℝ × ℝ → ℝ × ℝ),
        (∀ v : ℝ × ℝ, max (|v.1|) (|v.2|) = 1 → f v = v) →
        racConeStdSq f (S_inv q) = S_inv q := by
      intro f hFix
      dsimp only [racConeStdSq]
      split_ifs with h
      · have hp2_zero : (S_inv q) 2 = 0 := by linarith [hp.2.2.1, h.2.2, hp_max1]
        have hσ1 : 1 - 2 * (S_inv q) 2 = 1 := by linarith
        have hfv : f ((S_inv q) 0 / 1, (S_inv q) 1 / 1) = ((S_inv q) 0, (S_inv q) 1) := by
          simp only [div_one]
          exact hFix _ hp_max1
        change BraidClosure.mkR3
          ((1 - 2 * (S_inv q) 2) * (f ((S_inv q) 0 / (1 - 2 * (S_inv q) 2),
            (S_inv q) 1 / (1 - 2 * (S_inv q) 2))).1)
          ((1 - 2 * (S_inv q) 2) * (f ((S_inv q) 0 / (1 - 2 * (S_inv q) 2),
            (S_inv q) 1 / (1 - 2 * (S_inv q) 2))).2) ((S_inv q) 2) = S_inv q
        rw [hσ1, hfv]
        apply hR3_ext
        · change 1 * (S_inv q) 0 = (S_inv q) 0; ring
        · change 1 * (S_inv q) 1 = (S_inv q) 1; ring
        · rfl
      · rfl
    exact ⟨by dsimp only [H_R]; rw [hFixCone g_hat (fun v hv => (hFix_gh v hv).1), hS_right],
      by dsimp only [H_R_inv]; rw [hFixCone g_hat_inv (fun v hv => (hFix_gh v hv).2), hS_right]⟩
  · intro u hu
    let q0 : R3 := BraidClosure.mkR3 u.1 u.2 0
    let q1 : R3 := BraidClosure.mkR3 u.1 u.2 1
    have hq0_slab : q0 ∈ stripSlab3 x_a x_b :=
      ⟨hu.1, hu.2.1, hu.2.2,
        by change (0 : ℝ) ≤ 0; norm_num, by change (0 : ℝ) ≤ 1; norm_num⟩
    have hp0_prism : S_inv q0 ∈ racStdPrism3 := by rwa [hSlab_eq_pre] at hq0_slab
    have hp0_z : (S_inv q0) 2 = 0 := (hSinv_coords q0).2.2
    have hp0_cond : 0 ≤ (S_inv q0) 2 ∧ (S_inv q0) 2 < 1 / 2 ∧
        max (|(S_inv q0) 0|) (|(S_inv q0) 1|) ≤ 1 - 2 * (S_inv q0) 2 := by
      rw [hp0_z]
      exact ⟨by norm_num, by norm_num, by simpa using max_le hp0_prism.1 hp0_prism.2.1⟩
    have hEval0 : ∀ (h2 : ℝ × ℝ → ℝ × ℝ),
        S (racConeStdSq (fun v => s2D_inv (h2 (s2D v))) (S_inv q0)) = liftStrip2D h2 q0 := by
      intro h2
      let fh := fun v => s2D_inv (h2 (s2D v))
      have hCone0 : racConeStdSq fh (S_inv q0) = liftStrip2D fh (S_inv q0) := by
        dsimp only [racConeStdSq]
        rw [ite_eq_left hp0_cond]
        have hσ1 : 1 - 2 * (S_inv q0) 2 = 1 := by rw [hp0_z]; ring
        change BraidClosure.mkR3
          ((1 - 2 * (S_inv q0) 2) * (fh ((S_inv q0) 0 / (1 - 2 * (S_inv q0) 2),
            (S_inv q0) 1 / (1 - 2 * (S_inv q0) 2))).1)
          ((1 - 2 * (S_inv q0) 2) * (fh ((S_inv q0) 0 / (1 - 2 * (S_inv q0) 2),
            (S_inv q0) 1 / (1 - 2 * (S_inv q0) 2))).2) ((S_inv q0) 2) =
          liftStrip2D fh (S_inv q0)
        rw [hσ1]
        simp only [div_one, one_mul]
        rfl
      rw [hCone0, congrFun (hLiftConj h2) (S_inv q0), hS_right, hS_right]
    have hp1_not : ¬ (0 ≤ (S_inv q1) 2 ∧ (S_inv q1) 2 < 1 / 2 ∧
        max (|(S_inv q1) 0|) (|(S_inv q1) 1|) ≤ 1 - 2 * (S_inv q1) 2) := by
      rintro ⟨_, hlt1, _⟩
      have hz1 : (S_inv q1) 2 = 1 := (hSinv_coords q1).2.2
      linarith
    refine ⟨hEval0 g, hEval0 g_inv, ?_, ?_⟩
    · dsimp only [H_R, racConeStdSq]
      rw [ite_eq_right hp1_not, hS_right]
    · dsimp only [H_R_inv, racConeStdSq]
      rw [ite_eq_right hp1_not, hS_right]

