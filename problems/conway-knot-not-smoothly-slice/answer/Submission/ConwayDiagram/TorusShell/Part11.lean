import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.TorusShell.Part10

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem convex_square_data_to_pos_conforming_and_s_pts : ∀ (N : ℕ) (fTris : List (Finset (Fin N))) (cyc : List (Fin N))
      (uTris : List Tri2D) (Φ : ℝ × ℝ → (Fin N → ℝ)),
      4 ≤ cyc.length →
      ConvexDiskParamData N fTris cyc (squareBdryPoly cyc.length) uTris Φ →
      ∃ (s_pts : List ℝ) (hLen_s : s_pts.length = cyc.length + 1),
        IsPosConformingTri2D (closedSquare2 1) uTris ∧
        ContinuousOn Φ (closedSquare2 1) ∧
        Set.BijOn Φ (closedSquare2 1) (surf2Carrier N fTris) ∧
        (∀ T ∈ uTris, ∃ A : (ℝ × ℝ) →ᵃ[ℝ] (Fin N → ℝ), Set.EqOn Φ A (triHull2D T)) ∧
        s_pts.head? = some 0 ∧
        s_pts.getLast? = some 8 ∧
        StrictMono (fun i : Fin s_pts.length => s_pts[i.val]'i.isLt) ∧
        (cyc.length = 4 → s_pts = [0, 2, 4, 6, 8]) ∧
        (∀ j : Fin cyc.length, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
          let s := (1 - lam) * (s_pts[j.val]'(by have hj := j.isLt; omega)) +
                   lam * (s_pts[j.val + 1]'(by have hj := j.isLt; omega))
          let v₀ := cyc[j.val]'j.isLt
          let v₁ := cyc[(j.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))
          Φ (sqPerimParam 1 s) =
            (1 - lam) • Pi.single v₀ (1 : ℝ) + lam • Pi.single v₁ (1 : ℝ)) :=
by
  have hIntSub : ∀ (T : Tri2D),
      0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
      triInt2D T ⊆ interior (triHull2D T) := by
    intro T hDet
    let a : ℝ × ℝ := T.1
    let b : ℝ × ℝ := T.2.1
    let c : ℝ × ℝ := T.2.2
    let Δ : ℝ := det2D (b - a) (c - a)
    have hΔ_ne : Δ ≠ 0 := ne_of_gt hDet
    let lam1 : ℝ × ℝ → ℝ := fun q => det2D (q - a) (c - a) / Δ
    let lam2 : ℝ × ℝ → ℝ := fun q => det2D (b - a) (q - a) / Δ
    let lam0 : ℝ × ℝ → ℝ := fun q => 1 - lam1 q - lam2 q
    have hRecon : ∀ q : ℝ × ℝ, lam0 q • a + lam1 q • b + lam2 q • c = q := by
      intro q
      ext <;>
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul, lam0, lam1, lam2] <;>
        field_simp [hΔ_ne] <;>
        dsimp only [Δ, det2D, Prod.fst_sub, Prod.snd_sub] <;>
        ring
    have hAff1 : ∀ (x y : ℝ × ℝ) (u v : ℝ), u + v = 1 →
        lam1 (u • x + v • y) = u * lam1 x + v * lam1 y := by
      intro x y u v huv
      have hu : u = 1 - v := by linarith
      subst hu
      simp only [lam1, det2D, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
      field_simp [hΔ_ne]
      ring
    have hAff2 : ∀ (x y : ℝ × ℝ) (u v : ℝ), u + v = 1 →
        lam2 (u • x + v • y) = u * lam2 x + v * lam2 y := by
      intro x y u v huv
      have hu : u = 1 - v := by linarith
      subst hu
      simp only [lam2, det2D, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
      field_simp [hΔ_ne]
      ring
    have hAff0 : ∀ (x y : ℝ × ℝ) (u v : ℝ), u + v = 1 →
        lam0 (u • x + v • y) = u * lam0 x + v * lam0 y := by
      intro x y u v huv
      dsimp only [lam0]
      rw [hAff1 x y u v huv, hAff2 x y u v huv]
      linarith
    let H : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 ≤ lam0 q ∧ 0 ≤ lam1 q ∧ 0 ≤ lam2 q}
    have hConvH : Convex ℝ H := by
      intro x hx y hy u v hu hv huv
      refine ⟨?_, ?_, ?_⟩
      · rw [hAff0 x y u v huv]; exact add_nonneg (mul_nonneg hu hx.1) (mul_nonneg hv hy.1)
      · rw [hAff1 x y u v huv]; exact add_nonneg (mul_nonneg hu hx.2.1) (mul_nonneg hv hy.2.1)
      · rw [hAff2 x y u v huv]; exact add_nonneg (mul_nonneg hu hx.2.2) (mul_nonneg hv hy.2.2)
    have hVertsH : ({a, b, c} : Set (ℝ × ℝ)) ⊆ H := by
      rintro q (rfl | rfl | rfl)
      · have h1 : lam1 a = 0 := by simp [lam1, det2D]
        have h2 : lam2 a = 0 := by simp [lam2, det2D]
        refine ⟨by dsimp [lam0]; linarith, le_of_eq h1.symm, le_of_eq h2.symm⟩
      · have h1 : lam1 b = 1 := div_self hΔ_ne
        have h2 : lam2 b = 0 := by simp [lam2, det2D]; ring_nf; simp
        refine ⟨by dsimp [lam0]; linarith, by linarith, le_of_eq h2.symm⟩
      · have h1 : lam1 c = 0 := by simp [lam1, det2D]; ring_nf; simp
        have h2 : lam2 c = 1 := div_self hΔ_ne
        refine ⟨by dsimp [lam0]; linarith, le_of_eq h1.symm, by linarith⟩
    have hHullSubH : triHull2D T ⊆ H := convexHull_min hVertsH hConvH
    have hCont1 : Continuous lam1 := by
      dsimp only [lam1, det2D]
      exact (((continuous_fst.sub continuous_const).mul continuous_const).sub
        ((continuous_snd.sub continuous_const).mul continuous_const)).div_const Δ
    have hCont2 : Continuous lam2 := by
      dsimp only [lam2, det2D]
      exact ((continuous_const.mul (continuous_snd.sub continuous_const)).sub
        (continuous_const.mul (continuous_fst.sub continuous_const))).div_const Δ
    have hCont0 : Continuous lam0 := (continuous_const.sub hCont1).sub hCont2
    let U_T : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 < lam0 q ∧ 0 < lam1 q ∧ 0 < lam2 q}
    have hOpenU : IsOpen U_T :=
      (isOpen_lt continuous_const hCont0).inter
        ((isOpen_lt continuous_const hCont1).inter (isOpen_lt continuous_const hCont2))
    have hUSubHull : U_T ⊆ triHull2D T := by
      rintro q ⟨hq0, hq1, hq2⟩
      have ha_mem : a ∈ triHull2D T := subset_convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) (by simp)
      have hb_mem : b ∈ triHull2D T := subset_convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) (by simp)
      have hc_mem : c ∈ triHull2D T := subset_convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) (by simp)
      let s : ℝ := lam1 q + lam2 q
      have hs_pos : 0 < s := by dsimp [s]; linarith
      have hs_ne : s ≠ 0 := ne_of_gt hs_pos
      have hm_mem : (lam1 q / s) • b + (lam2 q / s) • c ∈ triHull2D T :=
        (convex_convexHull ℝ ({a, b, c} : Set (ℝ × ℝ))) hb_mem hc_mem
          (div_nonneg (le_of_lt hq1) (le_of_lt hs_pos))
          (div_nonneg (le_of_lt hq2) (le_of_lt hs_pos))
          (by dsimp [s]; field_simp [hs_ne])
      have hq_mem : lam0 q • a + s • ((lam1 q / s) • b + (lam2 q / s) • c) ∈ triHull2D T :=
        (convex_convexHull ℝ ({a, b, c} : Set (ℝ × ℝ))) ha_mem hm_mem
          (le_of_lt hq0) (le_of_lt hs_pos) (by dsimp [s, lam0]; ring)
      have hq_eq : lam0 q • a + s • ((lam1 q / s) • b + (lam2 q / s) • c) = q := by
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hs_ne,
          mul_div_cancel₀ _ hs_ne, ← add_assoc]
        exact hRecon q
      rwa [hq_eq] at hq_mem
    intro p hp
    rcases hp with ⟨hpHull, hpNotEdge⟩
    obtain ⟨hp0_ge, hp1_ge, hp2_ge⟩ := hHullSubH hpHull
    have hp_in_U : p ∈ U_T := by
      refine ⟨?_, ?_, ?_⟩
      · rcases lt_or_eq_of_le hp0_ge with hpos | hzero
        · exact hpos
        · exfalso
          refine hpNotEdge (Or.inl (Or.inr ⟨lam1 p, lam2 p, hp1_ge, hp2_ge,
            by dsimp [lam0] at hzero; linarith, ?_⟩))
          calc lam1 p • b + lam2 p • c
              = lam0 p • a + lam1 p • b + lam2 p • c := by rw [← hzero, zero_smul, zero_add]
            _ = p := hRecon p
      · rcases lt_or_eq_of_le hp1_ge with hpos | hzero
        · exact hpos
        · exfalso
          refine hpNotEdge (Or.inr ⟨lam2 p, lam0 p, hp2_ge, hp0_ge,
            by dsimp [lam0]; linarith, ?_⟩)
          calc lam2 p • c + lam0 p • a
              = lam0 p • a + lam1 p • b + lam2 p • c := by
                  rw [← hzero, zero_smul, add_zero, add_comm]
            _ = p := hRecon p
      · rcases lt_or_eq_of_le hp2_ge with hpos | hzero
        · exact hpos
        · exfalso
          refine hpNotEdge (Or.inl (Or.inl ⟨lam0 p, lam1 p, hp0_ge, hp1_ge,
            by dsimp [lam0]; linarith, ?_⟩))
          calc lam0 p • a + lam1 p • b
              = lam0 p • a + lam1 p • b + lam2 p • c := by rw [← hzero, zero_smul, add_zero]
            _ = p := hRecon p
    exact mem_interior.mpr ⟨U_T, hUSubHull, hOpenU, hp_in_U⟩
  have hPerimSpec : ∀ (M : ℕ), 4 ≤ M →
      ∃ (s_pts : List ℝ) (hLen_s : s_pts.length = M + 1),
        s_pts.head? = some 0 ∧
        s_pts.getLast? = some 8 ∧
        StrictMono (fun i : Fin s_pts.length => s_pts[i.val]'i.isLt) ∧
        (M = 4 → s_pts = [0, 2, 4, 6, 8]) ∧
        (∀ j : Fin M, ∀ (hj0 : j.val < (squareBdryPoly M).length)
           (hj1 : (j.val + 1) % M < (squareBdryPoly M).length),
           ∀ lam ∈ Set.Icc (0 : ℝ) 1,
             let s := (1 - lam) * (s_pts[j.val]'(by have _ := j.isLt; omega)) +
                      lam * (s_pts[j.val + 1]'(by have _ := j.isLt; omega))
             sqPerimParam 1 s =
               (1 - lam) • ((squareBdryPoly M)[j.val]'hj0) +
               lam • ((squareBdryPoly M)[(j.val + 1) % M]'hj1)) := by
    intro M hM4
    let K : ℝ := ((M - 3 : ℕ) : ℝ)
    have hK_pos : 0 < K := by
      dsimp [K]
      exact Nat.cast_pos.mpr (by omega)
    have hK_ne : K ≠ 0 := ne_of_gt hK_pos
    let sFn : ℕ → ℝ := fun k =>
      if k ≤ 3 then 2 * (k : ℝ) else 6 + 2 * (((k - 3 : ℕ) : ℝ) / K)
    let s_pts : List ℝ := List.ofFn (fun i : Fin (M + 1) => sFn i.val)
    have hLen_s : s_pts.length = M + 1 := List.length_ofFn
    have hs_get : ∀ (k : ℕ) (hk : k < s_pts.length), s_pts[k]'hk = sFn k := by
      intro k hk
      simp only [s_pts, List.getElem_ofFn]
    have hsFn_ge3 : ∀ {k : ℕ}, 3 ≤ k → sFn k = 6 + 2 * (((k - 3 : ℕ) : ℝ) / K) := by
      intro k hk
      dsimp [sFn]
      by_cases hk3 : k ≤ 3
      · have hkeq : k = 3 := by omega
        subst hkeq
        norm_num
      · simp only [hk3, ↓reduceIte]
    have hsFn_M : sFn M = 8 := by
      rw [hsFn_ge3 (by omega)]
      change 6 + 2 * (K / K) = 8
      rw [div_self hK_ne]
      norm_num
    have hHead : s_pts.head? = some 0 := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), hs_get]
      norm_num [sFn]
    have hLast : s_pts.getLast? = some 8 := by
      rw [List.getLast?_eq_getElem?]
      have hidx : s_pts.length - 1 = M := by omega
      rw [hidx, List.getElem?_eq_getElem (by omega), hs_get, hsFn_M]
    have hsFn_strict : ∀ {a b : ℕ}, a < b → sFn a < sFn b := by
      intro a b hab
      have hLe3 : ∀ {x y : ℕ}, x < y → y ≤ 3 → sFn x < sFn y := by
        intro x y hxy hy3
        have hx3 : x ≤ 3 := by omega
        dsimp [sFn]
        simp only [hx3, hy3, ↓reduceIte]
        have hcast : (x : ℝ) < (y : ℝ) := Nat.cast_lt.mpr hxy
        linarith
      have hGe3 : ∀ {x y : ℕ}, 3 ≤ x → x < y → sFn x < sFn y := by
        intro x y hx3 hxy
        rw [hsFn_ge3 hx3, hsFn_ge3 (by omega)]
        have hsub : x - 3 < y - 3 := by omega
        have hcast : ((x - 3 : ℕ) : ℝ) < ((y - 3 : ℕ) : ℝ) := Nat.cast_lt.mpr hsub
        have hdiv : ((x - 3 : ℕ) : ℝ) / K < ((y - 3 : ℕ) : ℝ) / K :=
          div_lt_div_of_pos_right hcast hK_pos
        linarith
      by_cases hb3 : b ≤ 3
      · exact hLe3 hab hb3
      · by_cases ha3 : 3 ≤ a
        · exact hGe3 ha3 hab
        · exact lt_trans (hLe3 (by omega : a < 3) le_rfl) (hGe3 le_rfl (by omega : 3 < b))
    have hMono : StrictMono (fun i : Fin s_pts.length => s_pts[i.val]'i.isLt) := by
      intro i₁ i₂ hlt
      dsimp only
      rw [hs_get, hs_get]
      exact hsFn_strict hlt
    have hEq4 : M = 4 → s_pts = [0, 2, 4, 6, 8] := by
      intro h4
      refine List.ext_getElem (by simp [hLen_s, h4]) (fun i hi1 hi2 => ?_)
      rw [hs_get]
      have hi_lt : i < 5 := by simpa using hi2
      have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
      rcases hi_cases with rfl | rfl | rfl | rfl | rfl
      · norm_num [sFn]
      · norm_num [sFn]
      · norm_num [sFn]
      · norm_num [sFn]
      · subst h4
        simpa using hsFn_M
    have hPerim_lt8 : ∀ s : ℝ, 0 ≤ s → s < 8 →
        sqPerimParam 1 s =
          if s < 2 then (1, -1 + s)
          else if s < 4 then (3 - s, 1)
          else if s < 6 then (-1, 5 - s)
          else (-7 + s, -1) := by
      intro s hs0 hs8
      have hr : ¬ ((1 : ℝ) ≤ 0) := by norm_num
      have hfl : Int.floor (s / 8) = 0 := by
        rw [Int.floor_eq_iff]
        norm_num
        exact ⟨by linarith, by linarith⟩
      unfold sqPerimParam
      simp only [hr, ↓reduceIte, mul_one, hfl, Int.cast_zero, mul_zero, sub_zero]
    have hEast : ∀ s : ℝ, 0 ≤ s → s ≤ 2 → sqPerimParam 1 s = (1, -1 + s) := by
      intro s hs0 hs2
      rw [hPerim_lt8 s hs0 (by linarith)]
      rcases lt_or_eq_of_le hs2 with hlt | rfl
      · simp only [hlt, ↓reduceIte]
      · norm_num
    have hNorth : ∀ s : ℝ, 2 ≤ s → s ≤ 4 → sqPerimParam 1 s = (3 - s, 1) := by
      intro s hs2 hs4
      rw [hPerim_lt8 s (by linarith) (by linarith)]
      have hn2 : ¬ (s < 2) := not_lt.mpr hs2
      simp only [hn2, ↓reduceIte]
      rcases lt_or_eq_of_le hs4 with hlt | rfl
      · simp only [hlt, ↓reduceIte]
      · norm_num
    have hWest : ∀ s : ℝ, 4 ≤ s → s ≤ 6 → sqPerimParam 1 s = (-1, 5 - s) := by
      intro s hs4 hs6
      rw [hPerim_lt8 s (by linarith) (by linarith)]
      have hn2 : ¬ (s < 2) := by linarith
      have hn4 : ¬ (s < 4) := not_lt.mpr hs4
      simp only [hn2, hn4, ↓reduceIte]
      rcases lt_or_eq_of_le hs6 with hlt | rfl
      · simp only [hlt, ↓reduceIte]
      · norm_num
    have hSouth : ∀ s : ℝ, 6 ≤ s → s ≤ 8 → sqPerimParam 1 s = (-7 + s, -1) := by
      intro s hs6 hs8
      rcases lt_or_eq_of_le hs8 with hlt | rfl
      · rw [hPerim_lt8 s (by linarith) hlt]
        have hn2 : ¬ (s < 2) := by linarith
        have hn4 : ¬ (s < 4) := by linarith
        have hn6 : ¬ (s < 6) := not_lt.mpr hs6
        simp only [hn2, hn4, hn6, ↓reduceIte]
      · unfold sqPerimParam
        have hr : ¬ ((1 : ℝ) ≤ 0) := by norm_num
        have hfl : Int.floor ((8 : ℝ) / (8 * (1 : ℝ))) = 1 := by norm_num
        simp only [hr, ↓reduceIte, hfl]
        norm_num
    have hQLen : (squareBdryPoly M).length = M := by
      simp only [squareBdryPoly, List.length_append, List.length_cons,
        List.length_nil, List.length_map, List.length_range]
      omega
    have hIdxQ : ∀ (a b : ℕ) (ha : a < (squareBdryPoly M).length)
        (hb : b < (squareBdryPoly M).length),
        a = b → (squareBdryPoly M)[a]'ha = (squareBdryPoly M)[b]'hb := by
      rintro _ _ _ _ rfl; rfl
    have hQ0 : ∀ h : 0 < (squareBdryPoly M).length, (squareBdryPoly M)[0]'h = (1, -1) :=
      fun _ => rfl
    have hQ1 : ∀ h : 1 < (squareBdryPoly M).length, (squareBdryPoly M)[1]'h = (1, 1) :=
      fun _ => rfl
    have hQ2 : ∀ h : 2 < (squareBdryPoly M).length, (squareBdryPoly M)[2]'h = (-1, 1) :=
      fun _ => rfl
    have hQ3 : ∀ h : 3 < (squareBdryPoly M).length, (squareBdryPoly M)[3]'h = (-1, -1) :=
      fun _ => rfl
    have hQ_ge3 : ∀ (k : ℕ) (hk3 : 3 ≤ k) (hkQ : k < (squareBdryPoly M).length),
        (squareBdryPoly M)[k]'hkQ = (-7 + sFn k, -1) := by
      intro k hk3 hkQ
      by_cases hk4 : k = 3
      · subst hk4
        rw [hQ3 hkQ, hsFn_ge3 le_rfl]
        norm_num
      · unfold squareBdryPoly at hkQ ⊢
        rw [List.getElem_append_right (by simp only [List.length_cons, List.length_nil]; omega)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd,
          List.getElem_map, List.getElem_range]
        rw [hsFn_ge3 hk3]
        have hsub : k - 4 + 1 = k - 3 := by omega
        rw [hsub]
        ext
        · dsimp [K]; ring
        · rfl
    refine ⟨s_pts, hLen_s, hHead, hLast, hMono, hEq4, ?_⟩
    intro j hj0 hj1 lam hlam
    rcases hlam with ⟨hlam0, hlam1⟩
    have h1lam0 : 0 ≤ 1 - lam := by linarith
    dsimp only
    rw [hs_get, hs_get]
    have hj_le : sFn j.val ≤ sFn (j.val + 1) := le_of_lt (hsFn_strict (Nat.lt_succ_self j.val))
    let s : ℝ := (1 - lam) * sFn j.val + lam * sFn (j.val + 1)
    have hs_lo : sFn j.val ≤ s := by
      calc sFn j.val = (1 - lam) * sFn j.val + lam * sFn j.val := by ring
        _ ≤ (1 - lam) * sFn j.val + lam * sFn (j.val + 1) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hj_le hlam0)
    have hs_hi : s ≤ sFn (j.val + 1) := by
      calc (1 - lam) * sFn j.val + lam * sFn (j.val + 1)
          ≤ (1 - lam) * sFn (j.val + 1) + lam * sFn (j.val + 1) :=
            add_le_add (mul_le_mul_of_nonneg_left hj_le h1lam0) le_rfl
        _ = sFn (j.val + 1) := by ring
    by_cases hj_lt3 : j.val < 3
    · have hj_cases : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
      rcases hj_cases with hj | hj | hj
      · have hmod : (j.val + 1) % M = 1 := by
          rw [hj]; exact Nat.mod_eq_of_lt (by omega)
        have hs0 : sFn j.val = 0 := by rw [hj]; norm_num [sFn]
        have hs1 : sFn (j.val + 1) = 2 := by rw [hj]; norm_num [sFn]
        change sqPerimParam 1 s =
          (1 - lam) • ((squareBdryPoly M)[j.val]'hj0) +
          lam • ((squareBdryPoly M)[(j.val + 1) % M]'hj1)
        rw [hEast s (by linarith) (by linarith),
            hIdxQ j.val 0 hj0 (by omega) hj,
            hIdxQ ((j.val + 1) % M) 1 hj1 (by omega) hmod,
            hQ0, hQ1]
        ext <;> simp only [s, hs0, hs1, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
      · have hmod : (j.val + 1) % M = 2 := by
          rw [hj]; exact Nat.mod_eq_of_lt (by omega)
        have hs0 : sFn j.val = 2 := by rw [hj]; norm_num [sFn]
        have hs1 : sFn (j.val + 1) = 4 := by rw [hj]; norm_num [sFn]
        change sqPerimParam 1 s =
          (1 - lam) • ((squareBdryPoly M)[j.val]'hj0) +
          lam • ((squareBdryPoly M)[(j.val + 1) % M]'hj1)
        rw [hNorth s (by linarith) (by linarith),
            hIdxQ j.val 1 hj0 (by omega) hj,
            hIdxQ ((j.val + 1) % M) 2 hj1 (by omega) hmod,
            hQ1, hQ2]
        ext <;> simp only [s, hs0, hs1, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
      · have hmod : (j.val + 1) % M = 3 := by
          rw [hj]; exact Nat.mod_eq_of_lt (by omega)
        have hs0 : sFn j.val = 4 := by rw [hj]; norm_num [sFn]
        have hs1 : sFn (j.val + 1) = 6 := by rw [hj]; norm_num [sFn]
        change sqPerimParam 1 s =
          (1 - lam) • ((squareBdryPoly M)[j.val]'hj0) +
          lam • ((squareBdryPoly M)[(j.val + 1) % M]'hj1)
        rw [hWest s (by linarith) (by linarith),
            hIdxQ j.val 2 hj0 (by omega) hj,
            hIdxQ ((j.val + 1) % M) 3 hj1 (by omega) hmod,
            hQ2, hQ3]
        ext <;> simp only [s, hs0, hs1, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
    · have hj3 : 3 ≤ j.val := by omega
      have hs3_le : 6 ≤ sFn j.val := by
        have hs3 : sFn 3 = 6 := by norm_num [sFn]
        rcases eq_or_lt_of_le hj3 with hjeq | hjgt
        · linarith [congr_arg sFn hjeq]
        · linarith [hsFn_strict hjgt]
      have hsM_ge : sFn (j.val + 1) ≤ 8 := by
        have hj1_le : j.val + 1 ≤ M := j.isLt
        rcases eq_or_lt_of_le hj1_le with hjeq | hjlt
        · rw [hjeq, hsFn_M]
        · exact le_of_lt (hsFn_M ▸ hsFn_strict hjlt)
      have hQj1 : (squareBdryPoly M)[(j.val + 1) % M]'hj1 = (-7 + sFn (j.val + 1), -1) := by
        by_cases hj1_lt : j.val + 1 < M
        · have hmod : (j.val + 1) % M = j.val + 1 := Nat.mod_eq_of_lt hj1_lt
          rw [hIdxQ ((j.val + 1) % M) (j.val + 1) hj1 (hmod ▸ hj1) hmod]
          exact hQ_ge3 (j.val + 1) (by omega) (hmod ▸ hj1)
        · have hjeq : j.val + 1 = M := by have := j.isLt; omega
          have hmod : (j.val + 1) % M = 0 := by rw [hjeq, Nat.mod_self]
          rw [hIdxQ ((j.val + 1) % M) 0 hj1 (hmod ▸ hj1) hmod, hQ0 (hmod ▸ hj1), hjeq, hsFn_M]
          norm_num
      change sqPerimParam 1 s =
        (1 - lam) • ((squareBdryPoly M)[j.val]'hj0) +
        lam • ((squareBdryPoly M)[(j.val + 1) % M]'hj1)
      rw [hSouth s (by linarith) (by linarith), hQ_ge3 j.val hj3 hj0, hQj1]
      ext <;> simp only [s, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
  have hHullSq : ∀ (M : ℕ), 4 ≤ M →
      convexHull ℝ {q : ℝ × ℝ | q ∈ squareBdryPoly M} = closedSquare2 1 := by
    intro M hM4
    let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | q ∈ squareBdryPoly M}
    apply Set.Subset.antisymm
    · have hConvSq : Convex ℝ (closedSquare2 1) := by
        intro x hx y hy u v hu hv huv
        refine ⟨?_, ?_⟩
        · calc |(u • x + v • y).1|
              = |u * x.1 + v * y.1| := rfl
            _ ≤ |u * x.1| + |v * y.1| := abs_add_le _ _
            _ = u * |x.1| + v * |y.1| := by
                rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
            _ ≤ u * 1 + v * 1 :=
                add_le_add (mul_le_mul_of_nonneg_left hx.1 hu)
                  (mul_le_mul_of_nonneg_left hy.1 hv)
            _ = 1 := by linarith
        · calc |(u • x + v • y).2|
              = |u * x.2 + v * y.2| := rfl
            _ ≤ |u * x.2| + |v * y.2| := abs_add_le _ _
            _ = u * |x.2| + v * |y.2| := by
                rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
            _ ≤ u * 1 + v * 1 :=
                add_le_add (mul_le_mul_of_nonneg_left hx.2 hu)
                  (mul_le_mul_of_nonneg_left hy.2 hv)
            _ = 1 := by linarith
      have hSubSq : S ⊆ closedSquare2 1 := by
        intro q hq
        change q ∈ squareBdryPoly M at hq
        unfold squareBdryPoly at hq
        rcases List.mem_append.mp hq with h4corners | hSouth
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h4corners
          rcases h4corners with rfl | rfl | rfl | rfl <;>
            (simp only [closedSquare2, Set.mem_ofPred_eq]; norm_num)
        · rcases List.mem_map.mp hSouth with ⟨r, hr, rfl⟩
          have hr_lt : r < M - 4 := List.mem_range.mp hr
          have hK_pos : (0 : ℝ) < ((M - 3 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          have hr1_nonneg : (0 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          have hr1_le : ((r + 1 : ℕ) : ℝ) ≤ ((M - 3 : ℕ) : ℝ) := by
            exact_mod_cast (show r + 1 ≤ M - 3 by omega)
          have hdiv0 : 0 ≤ ((r + 1 : ℕ) : ℝ) / ((M - 3 : ℕ) : ℝ) :=
            div_nonneg hr1_nonneg (le_of_lt hK_pos)
          have hdiv1 : ((r + 1 : ℕ) : ℝ) / ((M - 3 : ℕ) : ℝ) ≤ 1 :=
            (div_le_one hK_pos).mpr hr1_le
          refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by norm_num⟩
      exact convexHull_min hSubSq hConvSq
    · intro p hp
      rcases abs_le.mp hp.1 with ⟨hx_lo, hx_hi⟩
      rcases abs_le.mp hp.2 with ⟨hy_lo, hy_hi⟩
      have hc0 : ((1 : ℝ), (-1 : ℝ)) ∈ convexHull ℝ S :=
        subset_convexHull ℝ S (by simp [S, squareBdryPoly])
      have hc1 : ((1 : ℝ), (1 : ℝ)) ∈ convexHull ℝ S :=
        subset_convexHull ℝ S (by simp [S, squareBdryPoly])
      have hc2 : ((-1 : ℝ), (1 : ℝ)) ∈ convexHull ℝ S :=
        subset_convexHull ℝ S (by simp [S, squareBdryPoly])
      have hc3 : ((-1 : ℝ), (-1 : ℝ)) ∈ convexHull ℝ S :=
        subset_convexHull ℝ S (by simp [S, squareBdryPoly])
      have hConvC : Convex ℝ (convexHull ℝ S) := convex_convexHull ℝ S
      have hqR : ((1 - p.2) / 2) • ((1 : ℝ), (-1 : ℝ)) +
          ((1 + p.2) / 2) • ((1 : ℝ), (1 : ℝ)) ∈ convexHull ℝ S :=
        hConvC hc0 hc1 (by linarith) (by linarith) (by ring)
      have hqL : ((1 - p.2) / 2) • ((-1 : ℝ), (-1 : ℝ)) +
          ((1 + p.2) / 2) • ((-1 : ℝ), (1 : ℝ)) ∈ convexHull ℝ S :=
        hConvC hc3 hc2 (by linarith) (by linarith) (by ring)
      have hp_comb : ((1 - p.1) / 2) •
          (((1 - p.2) / 2) • ((-1 : ℝ), (-1 : ℝ)) + ((1 + p.2) / 2) • ((-1 : ℝ), (1 : ℝ))) +
          ((1 + p.1) / 2) •
          (((1 - p.2) / 2) • ((1 : ℝ), (-1 : ℝ)) + ((1 + p.2) / 2) • ((1 : ℝ), (1 : ℝ))) ∈
          convexHull ℝ S :=
        hConvC hqL hqR (by linarith) (by linarith) (by ring)
      have hp_eq : ((1 - p.1) / 2) •
          (((1 - p.2) / 2) • ((-1 : ℝ), (-1 : ℝ)) + ((1 + p.2) / 2) • ((-1 : ℝ), (1 : ℝ))) +
          ((1 + p.1) / 2) •
          (((1 - p.2) / 2) • ((1 : ℝ), (-1 : ℝ)) + ((1 + p.2) / 2) • ((1 : ℝ), (1 : ℝ))) = p := by
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul] <;> ring
      rwa [hp_eq] at hp_comb
  intro N fTris cyc uTris Φ hM4 hData
  obtain ⟨hQLen, hDetPos, hVertsNe, hConfInter, hDisjIntFin, hCovC, _, _,
    hContC, hInjC, hImgC, hAffΦ, _, hBdryΦ⟩ := hData
  have hCEq : convexHull ℝ {q : ℝ × ℝ | q ∈ squareBdryPoly cyc.length} = closedSquare2 1 :=
    hHullSq cyc.length hM4
  have hCovSq : closedSquare2 1 = {p : ℝ × ℝ | ∃ T ∈ uTris, p ∈ triHull2D T} :=
    hCEq.symm.trans hCovC
  have hContΦ : ContinuousOn Φ (closedSquare2 1) := hCEq ▸ hContC
  have hInjΦ : Set.InjOn Φ (closedSquare2 1) := hCEq ▸ hInjC
  have hImgΦ : Φ '' (closedSquare2 1) = surf2Carrier N fTris := hCEq ▸ hImgC
  obtain ⟨s_pts, hLen_s, hHead, hLast, hMono, hEq4, hPerim_s⟩ := hPerimSpec cyc.length hM4
  have huTris_ne : uTris ≠ [] := by
    have h00 : ((0 : ℝ), (0 : ℝ)) ∈ closedSquare2 1 := by simp [closedSquare2]
    rw [hCovSq] at h00
    rcases h00 with ⟨T₀, hT₀, _⟩
    rintro rfl
    cases hT₀
  have huTris_nodup : uTris.Nodup := by
    rw [List.nodup_iff_injective_get]
    intro r s hrs
    by_contra hne
    apply hVertsNe r s hne
    have hget : uTris[r.val]'r.isLt = uTris[s.val]'s.isLt := by
      simpa only [List.get_eq_getElem] using hrs
    rw [hget]
  have huTris_pw : List.Pairwise (fun T₁ T₂ => Disjoint (triInt2D T₁) (triInt2D T₂)) uTris := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hne : (⟨i, hi⟩ : Fin uTris.length) ≠ ⟨j, hj⟩ := by
      intro h
      have hval : i = j := Fin.mk.inj h
      omega
    have hDisjInt : Disjoint (interior (triHull2D uTris[i])) (interior (triHull2D uTris[j])) :=
      hDisjIntFin ⟨i, hi⟩ ⟨j, hj⟩ hne
    exact hDisjInt.mono
      (hIntSub uTris[i] (hDetPos uTris[i] (List.getElem_mem hi)))
      (hIntSub uTris[j] (hDetPos uTris[j] (List.getElem_mem hj)))
  have hPosConf : IsPosConformingTri2D (closedSquare2 1) uTris :=
    ⟨huTris_ne, huTris_nodup, hDetPos, huTris_pw, hConfInter, hCovSq⟩
  have hBijΦ : Set.BijOn Φ (closedSquare2 1) (surf2Carrier N fTris) :=
    Set.BijOn.mk
      (fun p hp => hImgΦ ▸ Set.mem_image_of_mem Φ hp)
      hInjΦ
      (fun y hy => by rwa [← hImgΦ] at hy)
  have hStdEq : ∀ v : Fin N, stdSimplexVert N v = Pi.single v (1 : ℝ) := by
    intro v
    ext k
    simp [stdSimplexVert, Pi.single_apply]
  refine ⟨s_pts, hLen_s, hPosConf, hContΦ, hBijΦ, fun T hT => (hAffΦ T hT).1,
    hHead, hLast, hMono, hEq4, ?_⟩
  intro j lam hlam
  have hj0 : j.val < (squareBdryPoly cyc.length).length := by
    rw [hQLen]; exact j.isLt
  have hj1 : (j.val + 1) % cyc.length < (squareBdryPoly cyc.length).length := by
    rw [hQLen]; exact Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)
  dsimp only
  rw [hPerim_s j hj0 hj1 lam hlam, hBdryΦ j hj0 hj1 lam hlam, hStdEq, hStdEq]


theorem comb_disk_square_pl_parameterization : ∀ (n : ℕ) (tris : List (CombTri n)) (bdry : List (Fin n)),
      IsCombOrientedSurf2 n tris →
      combNegTwoChi n tris = -2 →
      IsCombBdryCycle tris bdry →
      ∃ (uTris : List Tri2D) (g_sq : ℝ × ℝ → (Fin n → ℝ)) (s_pts : List ℝ)
        (hLen_s : s_pts.length = bdry.length + 1),
        IsPosConformingTri2D (closedSquare2 1) uTris ∧
        ContinuousOn g_sq (closedSquare2 1) ∧
        Set.BijOn g_sq (closedSquare2 1) (combCarrier n tris) ∧
        (∀ T ∈ uTris, ∃ A : (ℝ × ℝ) →ᵃ[ℝ] (Fin n → ℝ), Set.EqOn g_sq A (triHull2D T)) ∧
        s_pts.head? = some 0 ∧
        s_pts.getLast? = some 8 ∧
        StrictMono (fun i : Fin s_pts.length => s_pts[i.val]'i.isLt) ∧
        (∀ j : Fin bdry.length, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
          let s := (1 - lam) * (s_pts[j.val]'(by have hj := j.isLt; omega)) +
                   lam * (s_pts[j.val + 1]'(by have hj := j.isLt; omega))
          let v₀ := bdry[j.val]'j.isLt
          let v₁ := bdry[(j.val + 1) % bdry.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))
          g_sq (sqPerimParam 1 s) =
            (1 - lam) • Pi.single v₀ (1 : ℝ) + lam • Pi.single v₁ (1 : ℝ)) :=
by
  have hWind : WindingEngineSpec := w_ray_engine_and_triangle
  obtain ⟨hBase3, hSqGe4, _⟩ := square_boundary_poly_and_perim_reparam hWind
  have hInd : ∀ k : ℕ, ∀ (N : ℕ) (fTris : List (Finset (Fin N))) (cyc : List (Fin N))
      (Q : List (ℝ × ℝ)),
      fTris.length = k →
      IsCombDisk2 N fTris →
      IsBdryCycleWalk2 N fTris cyc →
      IsWeakConvexCCW Q →
      Q.length = cyc.length →
      ∃ (pTris : List Tri2D) (Φ : ℝ × ℝ → (Fin N → ℝ)),
        ConvexDiskParamData N fTris cyc Q pTris Φ := by
    intro k
    refine Nat.strongRecOn k ?_
    intro k ih N fTris cyc Q hk hDisk hWalk hWeak hQLen
    have hTrisNe : fTris ≠ [] := hDisk.1
    have hk_pos : 0 < k := by
      rw [← hk]
      exact List.length_pos_of_ne_nil hTrisNe
    obtain ⟨hDich1, hDich2⟩ := comb_disk2_shelling_dichotomy_and_peel N fTris cyc hDisk hWalk
    by_cases hk1 : k = 1
    · have hTrisLen1 : fTris.length = 1 := hk.trans hk1
      obtain ⟨h3, hTrisEq⟩ := hDich1 hTrisLen1
      exact hBase3 N fTris cyc Q h3 hTrisEq hDisk hWalk hWeak (hQLen.trans h3)
    · have hk2 : 2 ≤ fTris.length := by omega
      rcases hDich2 hk2 with ⟨i, f₀, w, hPeel⟩ | ⟨i₁, i₂, f₁, f₂, hne, hEar₁, hEar₂⟩
      · have hM_pos : 0 < cyc.length := Nat.zero_lt_of_lt i.isLt
        have hiQ : i.val < Q.length := by omega
        have hjQ : (i.val + 1) % cyc.length < Q.length := by
          rw [hQLen]
          exact Nat.mod_lt _ hM_pos
        obtain ⟨hWeak', hStep⟩ :=
          convex_poly_interior_apex_perturb_step hWind N fTris cyc Q i f₀ w
            hDisk hWalk hWeak hQLen hPeel hiQ hjQ
        rcases hPeel with ⟨_, _, _, hEraseLen, hDisk', hWalk', _, _, _⟩
        have hLt : (fTris.erase f₀).length < k := by omega
        let m_i : ℝ × ℝ :=
          ((1 / 2 : ℝ) • (Q[i.val]'hiQ) + (1 / 2 : ℝ) • (Q[(i.val + 1) % cyc.length]'hjQ))
        let Q' : List (ℝ × ℝ) := Q.take (i.val + 1) ++ [m_i] ++ Q.drop (i.val + 1)
        let cyc' : List (Fin N) := cyc.take (i.val + 1) ++ [w] ++ cyc.drop (i.val + 1)
        have hQLen' : Q'.length = cyc'.length := by
          simp only [Q', cyc', List.length_append, List.length_take, List.length_drop,
            List.length_singleton, hQLen]
        obtain ⟨pTris', Φ', hData'⟩ :=
          ih (fTris.erase f₀).length hLt N (fTris.erase f₀) cyc' Q' rfl hDisk' hWalk' hWeak' hQLen'
        exact hStep pTris' Φ' hData'
      · obtain ⟨i, f₀, hChoice, hWeak_sub, hStep⟩ :=
          convex_poly_ear_chop_and_median_step hWind N fTris cyc Q i₁ i₂ f₁ f₂
            hDisk hWalk hWeak hQLen hne hEar₁ hEar₂
        have hEar : IsEarPeel N fTris cyc i f₀ := by
          rcases hChoice with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hEar₁
          · exact hEar₂
        rcases hEar with ⟨_, _, _, _, _, hEraseLen, hDisk', hWalk', _, _, _⟩
        have hLt : (fTris.erase f₀).length < k := by omega
        let Q_sub : List (ℝ × ℝ) := Q.take i.val ++ Q.drop (i.val + 1)
        let cyc_sub : List (Fin N) := cyc.take i.val ++ cyc.drop (i.val + 1)
        have hQLen_sub : Q_sub.length = cyc_sub.length := by
          simp only [Q_sub, cyc_sub, List.length_append, List.length_take, List.length_drop, hQLen]
        obtain ⟨pTris', Φ', hData'⟩ :=
          ih (fTris.erase f₀).length hLt N (fTris.erase f₀) cyc_sub Q_sub rfl
            hDisk' hWalk' hWeak_sub hQLen_sub
        exact hStep pTris' Φ' hData'
  have hSolve4 : ∀ (N : ℕ) (tris' : List (CombTri N)) (bdry' : List (Fin N)),
      IsCombOrientedSurf2 N tris' →
      combNegTwoChi N tris' = -2 →
      IsCombBdryCycle tris' bdry' →
      4 ≤ bdry'.length →
      ∃ (uTris : List Tri2D) (g_sq : ℝ × ℝ → (Fin N → ℝ)) (s_pts : List ℝ)
        (hLen_s : s_pts.length = bdry'.length + 1),
        IsPosConformingTri2D (closedSquare2 1) uTris ∧
        ContinuousOn g_sq (closedSquare2 1) ∧
        Set.BijOn g_sq (closedSquare2 1) (combCarrier N tris') ∧
        (∀ T ∈ uTris, ∃ A : (ℝ × ℝ) →ᵃ[ℝ] (Fin N → ℝ), Set.EqOn g_sq A (triHull2D T)) ∧
        s_pts.head? = some 0 ∧
        s_pts.getLast? = some 8 ∧
        StrictMono (fun i : Fin s_pts.length => s_pts[i.val]'i.isLt) ∧
        (bdry'.length = 4 → s_pts = [0, 2, 4, 6, 8]) ∧
        (∀ j : Fin bdry'.length, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
          let s := (1 - lam) * (s_pts[j.val]'(by have hj := j.isLt; omega)) +
                   lam * (s_pts[j.val + 1]'(by have hj := j.isLt; omega))
          let v₀ := bdry'[j.val]'j.isLt
          let v₁ := bdry'[(j.val + 1) % bdry'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))
          g_sq (sqPerimParam 1 s) =
            (1 - lam) • Pi.single v₀ (1 : ℝ) + lam • Pi.single v₁ (1 : ℝ)) := by
    intro N tris' bdry' hSurf' hChi' hBdry' hM4
    obtain ⟨hDisk, hWalk, hCarrierEq⟩ :=
      comb_oriented_disk_to_comb_disk2 N tris' bdry' hSurf' hChi' hBdry'
    obtain ⟨hWeakSq, hLenSq, _⟩ := hSqGe4 N (tris'.map combTriFinset) bdry' hM4
    obtain ⟨uTris, Φ, hData⟩ :=
      hInd (tris'.map combTriFinset).length N (tris'.map combTriFinset) bdry'
        (squareBdryPoly bdry'.length) rfl hDisk hWalk hWeakSq hLenSq
    obtain ⟨s_pts, hLen_s, hPos, hCont, hBij, hAff, hHead, hLast, hMono, hEq4, hSeg⟩ :=
      convex_square_data_to_pos_conforming_and_s_pts N (tris'.map combTriFinset) bdry'
        uTris Φ hM4 hData
    rw [← hCarrierEq] at hBij
    exact ⟨uTris, Φ, s_pts, hLen_s, hPos, hCont, hBij, hAff, hHead, hLast, hMono, hEq4, hSeg⟩
  intro n tris bdry hSurf hChi hBdry
  have hM3_le : 3 ≤ bdry.length := hBdry.1
  by_cases hM4 : 4 ≤ bdry.length
  · obtain ⟨uTris, g_sq, s_pts, hLen_s, hPos, hCont, hBij, hAff, hHead, hLast, hMono, _, hSeg⟩ :=
      hSolve4 n tris bdry hSurf hChi hBdry hM4
    exact ⟨uTris, g_sq, s_pts, hLen_s, hPos, hCont, hBij, hAff, hHead, hLast, hMono, hSeg⟩
  · have h3 : bdry.length = 3 := by omega
    obtain ⟨tris₄, bdry₄, π, h4, hSurf4, hChi4, hBdry4, hBijπ, hπ0, hπ1, hπ2, hπ3⟩ :=
      comb_oriented_disk_three_to_four_subdiv n tris bdry hSurf hChi hBdry h3
    obtain ⟨uTris, Φ₄, s_pts₄, hLen4, hPos, hCont4, hBij4, hAff4, _, _, _, hEq_s4, hBdry4_eq⟩ :=
      hSolve4 (n + 1) tris₄ bdry₄ hSurf4 hChi4 hBdry4 (by omega)
    have hs4 : s_pts₄ = [0, 2, 4, 6, 8] := hEq_s4 h4
    let g_sq : ℝ × ℝ → (Fin n → ℝ) := fun p => π (Φ₄ p)
    let s_pts : List ℝ := [(0 : ℝ), 4, 6, 8]
    have hLen_s : s_pts.length = bdry.length + 1 := by simp [s_pts, h3]
    have hs_val : ∀ (k : ℕ) (hk : k < s_pts.length),
        s_pts[k]'hk = if k = 0 then 0 else if k = 1 then 4 else if k = 2 then 6 else 8 := by
      intro k hk
      have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
        change k < 4 at hk
        omega
      rcases hk4 with rfl | rfl | rfl | rfl <;> rfl
    have hs4_0 : ∀ h : 0 < s_pts₄.length, s_pts₄[0]'h = 0 := by
      intro h; revert h; rw [hs4]; intro _; rfl
    have hs4_1 : ∀ h : 1 < s_pts₄.length, s_pts₄[1]'h = 2 := by
      intro h; revert h; rw [hs4]; intro _; rfl
    have hs4_2 : ∀ h : 2 < s_pts₄.length, s_pts₄[2]'h = 4 := by
      intro h; revert h; rw [hs4]; intro _; rfl
    have hs4_3 : ∀ h : 3 < s_pts₄.length, s_pts₄[3]'h = 6 := by
      intro h; revert h; rw [hs4]; intro _; rfl
    have hs4_4 : ∀ h : 4 < s_pts₄.length, s_pts₄[4]'h = 8 := by
      intro h; revert h; rw [hs4]; intro _; rfl
    have hIdxBdry : ∀ (a b : ℕ) (ha : a < bdry.length) (hb : b < bdry.length),
        a = b → bdry[a]'ha = bdry[b]'hb := by
      rintro _ _ _ _ rfl; rfl
    have hIdxBdry4 : ∀ (a b : ℕ) (ha : a < bdry₄.length) (hb : b < bdry₄.length),
        a = b → bdry₄[a]'ha = bdry₄[b]'hb := by
      rintro _ _ _ _ rfl; rfl
    refine ⟨uTris, g_sq, s_pts, hLen_s, hPos,
      (LinearMap.continuous_of_finiteDimensional π).comp_continuousOn hCont4,
      hBijπ.comp hBij4, ?_, rfl, rfl, ?_, ?_⟩
    · intro T hT
      obtain ⟨A₄, hEq₄⟩ := hAff4 T hT
      refine ⟨π.toAffineMap.comp A₄, ?_⟩
      intro p hp
      change π (Φ₄ p) = π (A₄ p)
      rw [hEq₄ hp]
    · intro i₁ i₂ hlt
      dsimp only
      rw [hs_val i₁.val i₁.isLt, hs_val i₂.val i₂.isLt]
      have hi₁ : i₁.val < 4 := i₁.isLt
      have hi₂ : i₂.val < 4 := i₂.isLt
      have hlt_val : i₁.val < i₂.val := hlt
      have hc₁ : i₁.val = 0 ∨ i₁.val = 1 ∨ i₁.val = 2 ∨ i₁.val = 3 := by omega
      have hc₂ : i₂.val = 0 ∨ i₂.val = 1 ∨ i₂.val = 2 ∨ i₂.val = 3 := by omega
      rcases hc₁ with h1 | h1 | h1 | h1 <;> rcases hc₂ with h2 | h2 | h2 | h2 <;>
        (try omega) <;> (simp only [h1, h2]; norm_num)
    · intro j lam hlam
      dsimp only
      rw [hs_val j.val (by have hj := j.isLt; omega),
          hs_val (j.val + 1) (by have hj := j.isLt; omega)]
      have hj_lt : j.val < 3 := by have := j.isLt; omega
      have hj_cases : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
      rcases hj_cases with hj | hj | hj
      · have hMod01 : (j.val + 1) % bdry.length = 1 := by rw [hj, h3]
        rw [hIdxBdry j.val 0 _ (by omega) hj,
            hIdxBdry ((j.val + 1) % bdry.length) 1 _ (by omega) hMod01]
        simp only [hj, Nat.zero_add, ↓reduceIte, show ¬ (1 = 0) by decide]
        by_cases hlam12 : lam ≤ 1 / 2
        · let μ : ℝ := 2 * lam
          have hμ : μ ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [μ]; linarith [hlam.1], by dsimp [μ]; linarith⟩
          have hEq4_0 := hBdry4_eq ⟨0, by omega⟩ μ hμ
          dsimp only at hEq4_0
          rw [hs4_0, hs4_1,
              hIdxBdry4 ((0 + 1) % bdry₄.length) 1 _ (by omega) (by rw [h4])] at hEq4_0
          have hs_eq : (1 - lam) * (0 : ℝ) + lam * 4 = (1 - μ) * 0 + μ * 2 := by
            dsimp [μ]; ring
          change π (Φ₄ _) = _
          rw [hs_eq, hEq4_0, map_add, map_smul, map_smul, hπ0, hπ1]
          ext k
          simp only [μ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        · let μ : ℝ := 2 * lam - 1
          have hμ : μ ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨by dsimp [μ]; linarith, by dsimp [μ]; linarith [hlam.2]⟩
          have hEq4_1 := hBdry4_eq ⟨1, by omega⟩ μ hμ
          dsimp only at hEq4_1
          rw [hs4_1, hs4_2,
              hIdxBdry4 ((1 + 1) % bdry₄.length) 2 _ (by omega) (by rw [h4])] at hEq4_1
          have hs_eq : (1 - lam) * (0 : ℝ) + lam * 4 = (1 - μ) * 2 + μ * 4 := by
            dsimp [μ]; ring
          change π (Φ₄ _) = _
          rw [hs_eq, hEq4_1, map_add, map_smul, map_smul, hπ1, hπ2]
          ext k
          simp only [μ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
      · have hMod12 : (j.val + 1) % bdry.length = 2 := by rw [hj, h3]
        rw [hIdxBdry j.val 1 _ (by omega) hj,
            hIdxBdry ((j.val + 1) % bdry.length) 2 _ (by omega) hMod12]
        simp only [hj, ↓reduceIte, show ¬ (1 = 0) by decide,
          show ¬ (1 + 1 = 0) by decide, show ¬ (1 + 1 = 1) by decide]
        have hEq4_2 := hBdry4_eq ⟨2, by omega⟩ lam hlam
        dsimp only at hEq4_2
        rw [hs4_2, hs4_3,
            hIdxBdry4 ((2 + 1) % bdry₄.length) 3 _ (by omega) (by rw [h4])] at hEq4_2
        change π (Φ₄ _) = _
        rw [hEq4_2, map_add, map_smul, map_smul, hπ2, hπ3]
      · have hMod20 : (j.val + 1) % bdry.length = 0 := by rw [hj, h3]
        rw [hIdxBdry j.val 2 _ (by omega) hj,
            hIdxBdry ((j.val + 1) % bdry.length) 0 _ (by omega) hMod20]
        simp only [hj, ↓reduceIte, show ¬ (2 = 0) by decide, show ¬ (2 = 1) by decide,
          show ¬ (2 + 1 = 0) by decide, show ¬ (2 + 1 = 1) by decide,
          show ¬ (2 + 1 = 2) by decide]
        have hEq4_3 := hBdry4_eq ⟨3, by omega⟩ lam hlam
        dsimp only at hEq4_3
        rw [hs4_3, hs4_4,
            hIdxBdry4 ((3 + 1) % bdry₄.length) 0 _ (by omega) (by rw [h4])] at hEq4_3
        change π (Φ₄ _) = _
        rw [hEq4_3, map_add, map_smul, map_smul, hπ3, hπ0]


theorem square_annulus_quotient_winding_coherence : ∀ (Ψ_sq : ℝ × ℝ → R3) (θ_map : R3 → AddCircle (1 : ℝ))
      (X : Set R3) (M_in k M_out : ℕ) (s_pts : List ℝ)
      (x_in' x_out' : ℤ → ℝ) (ε_out : ℝ),
      let L := M_in + k + M_out + k
      (hMin : 1 ≤ M_in) → (hk : 1 ≤ k) → (hMout : 1 ≤ M_out) →
      ContinuousOn Ψ_sq (closedSquare2 1) →
      Set.MapsTo Ψ_sq (closedSquare2 1) X →
      ContinuousOn θ_map X →
      (hLen_s : s_pts.length = L + 1) →
      s_pts.head? = some 0 →
      s_pts.getLast? = some 8 →
      StrictMono (fun i : Fin s_pts.length => s_pts[i.val]'i.isLt) →
      (∀ m : ℤ, x_in' (m + (M_in : ℤ)) = x_in' m + 4) →
      (ε_out = 1 ∨ ε_out = -1) →
      (∀ m : ℤ, x_out' (m + (M_out : ℤ)) = x_out' m + 4 * ε_out) →
      (∀ j : Fin M_in, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
        let s := (1 - lam) * (s_pts[j.val]'(by have hj := j.isLt; dsimp only [L] at *; omega)) +
                 lam * (s_pts[j.val + 1]'(by have hj := j.isLt; dsimp only [L] at *; omega))
        θ_map (Ψ_sq (sqPerimParam 1 s)) =
          QuotientAddGroup.mk (((1 - lam) * x_in' (j.val : ℤ) + lam * x_in' ((j.val : ℤ) + 1)) / 4)) →
      (∀ j : Fin M_out, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
        let idx := M_in + k + M_out - j.val
        let s := (1 - lam) * (s_pts[idx]'(by have hj := j.isLt; dsimp only [idx, L] at *; omega)) +
                 lam * (s_pts[idx - 1]'(by have hj := j.isLt; dsimp only [idx, L] at *; omega))
        θ_map (Ψ_sq (sqPerimParam 1 s)) =
          QuotientAddGroup.mk (((1 - lam) * x_out' (j.val : ℤ) + lam * x_out' ((j.val : ℤ) + 1)) / 4)) →
      (∀ i : Fin k, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
        let sR := (1 - lam) * (s_pts[M_in + i.val]'(by have hi := i.isLt; dsimp only [L] at *; omega)) +
                  lam * (s_pts[M_in + i.val + 1]'(by have hi := i.isLt; dsimp only [L] at *; omega))
        let sL := (1 - lam) * (s_pts[L - i.val]'(by have hi := i.isLt; dsimp only [L] at *; omega)) +
                  lam * (s_pts[L - 1 - i.val]'(by have hi := i.isLt; dsimp only [L] at *; omega))
        Ψ_sq (sqPerimParam 1 sL) = Ψ_sq (sqPerimParam 1 sR)) →
      ε_out = 1 :=
by
  intro Ψ_sq θ_map X M_in k M_out s_pts x_in' x_out' ε_out L
    hMin hk hMout hCont_Ψ hMaps_Ψ hCont_θ hLen_s hHead hLast hMono
    hPer_in _hε_cases hPer_out hBot hTop hCut

  
  have h0_lt : 0 < s_pts.length := by dsimp only [L] at *; omega
  have hL_lt : L < s_pts.length := by omega
  have hs0 : s_pts[0]'h0_lt = 0 := by
    obtain ⟨ys, hys⟩ := List.head?_eq_some_iff.mp hHead
    simp [hys]
  have hsL : s_pts[L]'hL_lt = 8 := by
    obtain ⟨zs, hzs⟩ := List.getLast?_eq_some_iff.mp hLast
    have hzs_len : zs.length = L := by
      have hlen := congr_arg List.length hzs
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen
      omega
    calc s_pts[L]'hL_lt
        = (zs ++ [8])[L]'(hzs ▸ hL_lt) := by simp only [← hzs]
      _ = [8][L - zs.length]'(by simp [hzs_len]) :=
          List.getElem_append_right (le_of_eq hzs_len)
      _ = 8 := by simp [hzs_len]
  have hMono' := hMono.monotone
  have hs_bounds : ∀ (m : ℕ) (hm : m < s_pts.length),
      0 ≤ s_pts[m]'hm ∧ s_pts[m]'hm ≤ 8 := by
    intro m hm
    have hle0 : (⟨0, h0_lt⟩ : Fin s_pts.length) ≤ ⟨m, hm⟩ := Nat.zero_le m
    have hleL : (⟨m, hm⟩ : Fin s_pts.length) ≤ ⟨L, hL_lt⟩ := by
      show m ≤ L; omega
    refine ⟨?_, ?_⟩
    · have h := hMono' hle0
      dsimp only at h
      linarith [hs0]
    · have h := hMono' hleL
      dsimp only at h
      linarith [hsL]
  have hx_in_per0 : x_in' (M_in : ℤ) = x_in' 0 + 4 := by
    simpa using hPer_in 0
  have hx_out_per0 : x_out' (M_out : ℤ) = x_out' 0 + 4 * ε_out := by
    simpa using hPer_out 0

  
  have hSq0 : sqPerimParam 1 0 = (1, -1) := by
    simp [sqPerimParam]
  have hSq8 : sqPerimParam 1 8 = (1, -1) := by
    unfold sqPerimParam
    have hr : ¬ ((1 : ℝ) ≤ 0) := by norm_num
    have hfl : Int.floor ((8 : ℝ) / (8 * 1)) = 1 := by norm_num
    simp only [hr, ↓reduceIte, hfl]
    norm_num
  have hPerim_in_sq : ∀ s : ℝ, sqPerimParam 1 s ∈ closedSquare2 1 := by
    intro s
    have hr : ¬ ((1 : ℝ) ≤ 0) := by norm_num
    let u : ℝ := s - (8 * (1 : ℝ)) * (Int.floor (s / (8 * (1 : ℝ))) : ℝ)
    have hfl_le : (Int.floor (s / (8 * (1 : ℝ))) : ℝ) ≤ s / (8 * (1 : ℝ)) := Int.floor_le _
    have hlt_fl : s / (8 * (1 : ℝ)) < (Int.floor (s / (8 * (1 : ℝ))) : ℝ) + 1 :=
      Int.lt_floor_add_one _
    have hu0 : 0 ≤ u := by dsimp only [u]; linarith
    have hu8 : u < 8 := by dsimp only [u]; linarith
    unfold sqPerimParam closedSquare2
    simp only [hr, ↓reduceIte, Set.mem_ofPred_eq]
    change |(if u < 2 * 1 then ((1 : ℝ), -1 + u)
      else if u < 4 * 1 then (3 * 1 - u, 1)
      else if u < 6 * 1 then (-1, 5 * 1 - u)
      else (-7 * 1 + u, -1)).1| ≤ 1 ∧
      |(if u < 2 * 1 then ((1 : ℝ), -1 + u)
      else if u < 4 * 1 then (3 * 1 - u, 1)
      else if u < 6 * 1 then (-1, 5 * 1 - u)
      else (-7 * 1 + u, -1)).2| ≤ 1
    split_ifs <;> refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩,
      abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have hConv_sq : ∀ {p q : ℝ × ℝ} {μ : ℝ},
      p ∈ closedSquare2 1 → q ∈ closedSquare2 1 → μ ∈ Set.Icc (0 : ℝ) 1 →
      (1 - μ) • p + μ • q ∈ closedSquare2 1 := by
    intro p q μ hp hq hμ
    rcases abs_le.mp hp.1 with ⟨hp1_lo, hp1_hi⟩
    rcases abs_le.mp hp.2 with ⟨hp2_lo, hp2_hi⟩
    rcases abs_le.mp hq.1 with ⟨hq1_lo, hq1_hi⟩
    rcases abs_le.mp hq.2 with ⟨hq2_lo, hq2_hi⟩
    rcases hμ with ⟨hμ0, hμ1⟩
    have h1μ : 0 ≤ 1 - μ := by linarith
    refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩
    · change -1 ≤ (1 - μ) * p.1 + μ * q.1; nlinarith
    · change (1 - μ) * p.1 + μ * q.1 ≤ 1; nlinarith
    · change -1 ≤ (1 - μ) * p.2 + μ * q.2; nlinarith
    · change (1 - μ) * p.2 + μ * q.2 ≤ 1; nlinarith
  have hFloor0 : ∀ s ∈ Set.Ico (0 : ℝ) 8, Int.floor (s / 8) = 0 := by
    intro s hs
    rw [Int.floor_eq_iff]
    exact ⟨by norm_num; linarith [hs.1], by norm_num; linarith [hs.2]⟩
  have hSq_Ico : ∀ s ∈ Set.Ico (0 : ℝ) 8,
      sqPerimParam 1 s =
        if s < 2 then ((1 : ℝ), -1 + s)
        else if s < 4 then (3 - s, 1)
        else if s < 6 then (-1, 5 - s)
        else (-7 + s, -1) := by
    intro s hs
    unfold sqPerimParam
    have hr : ¬ ((1 : ℝ) ≤ 0) := by norm_num
    simp only [hr, ↓reduceIte, mul_one, hFloor0 s hs, Int.cast_zero, mul_zero, sub_zero]
  have hCont_sq : ContinuousOn (sqPerimParam 1) (Set.Icc (0 : ℝ) 8) := by
    have hc02 : Continuous (fun s : ℝ => ((1 : ℝ), -1 + s)) :=
      continuous_const.prodMk (continuous_const.add continuous_id)
    have hc24 : Continuous (fun s : ℝ => (3 - s, (1 : ℝ))) :=
      (continuous_const.sub continuous_id).prodMk continuous_const
    have hc46 : Continuous (fun s : ℝ => ((-1 : ℝ), 5 - s)) :=
      continuous_const.prodMk (continuous_const.sub continuous_id)
    have hc68 : Continuous (fun s : ℝ => (-7 + s, (-1 : ℝ))) :=
      (continuous_const.add continuous_id).prodMk continuous_const
    have h02 : ContinuousOn (sqPerimParam 1) (Set.Icc (0 : ℝ) 2) := by
      refine hc02.continuousOn.congr ?_
      intro s hs
      change sqPerimParam 1 s = ((1 : ℝ), -1 + s)
      rcases lt_or_eq_of_le hs.2 with hlt | rfl
      · rw [hSq_Ico s ⟨hs.1, by linarith⟩, if_pos hlt]
      · rw [hSq_Ico 2 ⟨by norm_num, by norm_num⟩]; norm_num
    have h24 : ContinuousOn (sqPerimParam 1) (Set.Icc (2 : ℝ) 4) := by
      refine hc24.continuousOn.congr ?_
      intro s hs
      change sqPerimParam 1 s = (3 - s, (1 : ℝ))
      rcases lt_or_eq_of_le hs.2 with hlt | rfl
      · rw [hSq_Ico s ⟨by linarith [hs.1], by linarith⟩,
            if_neg (by linarith [hs.1]), if_pos hlt]
      · rw [hSq_Ico 4 ⟨by norm_num, by norm_num⟩]; norm_num
    have h46 : ContinuousOn (sqPerimParam 1) (Set.Icc (4 : ℝ) 6) := by
      refine hc46.continuousOn.congr ?_
      intro s hs
      change sqPerimParam 1 s = ((-1 : ℝ), 5 - s)
      rcases lt_or_eq_of_le hs.2 with hlt | rfl
      · rw [hSq_Ico s ⟨by linarith [hs.1], by linarith⟩,
            if_neg (by linarith [hs.1]), if_neg (by linarith [hs.1]), if_pos hlt]
      · rw [hSq_Ico 6 ⟨by norm_num, by norm_num⟩]; norm_num
    have h68 : ContinuousOn (sqPerimParam 1) (Set.Icc (6 : ℝ) 8) := by
      refine hc68.continuousOn.congr ?_
      intro s hs
      change sqPerimParam 1 s = (-7 + s, (-1 : ℝ))
      rcases lt_or_eq_of_le hs.2 with hlt | rfl
      · rw [hSq_Ico s ⟨by linarith [hs.1], hlt⟩,
            if_neg (by linarith [hs.1]), if_neg (by linarith [hs.1]), if_neg (by linarith [hs.1])]
      · rw [hSq8]; norm_num
    have h04 : ContinuousOn (sqPerimParam 1) (Set.Icc (0 : ℝ) 4) := by
      rw [← Set.Icc_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 4)]
      exact h02.union_of_isClosed h24 isClosed_Icc isClosed_Icc
    have h48 : ContinuousOn (sqPerimParam 1) (Set.Icc (4 : ℝ) 8) := by
      rw [← Set.Icc_union_Icc_eq_Icc (by norm_num : (4 : ℝ) ≤ 6) (by norm_num : (6 : ℝ) ≤ 8)]
      exact h46.union_of_isClosed h68 isClosed_Icc isClosed_Icc
    rw [← Set.Icc_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 4) (by norm_num : (4 : ℝ) ≤ 8)]
    exact h04.union_of_isClosed h48 isClosed_Icc isClosed_Icc

  
  let clamp01 : ℝ → ℝ := fun x => max (0 : ℝ) (min 1 x)
  let plInterp1D : ℕ → (ℕ → ℝ) → ℝ → ℝ := fun N a t =>
    a 0 + ∑ j ∈ Finset.range N, clamp01 ((N : ℝ) * t - (j : ℝ)) * (a (j + 1) - a j)
  have hClamp_le0 : ∀ {x : ℝ}, x ≤ 0 → clamp01 x = 0 := by
    intro x hx
    dsimp only [clamp01]
    rw [min_eq_right (by linarith), max_eq_left hx]
  have hClamp_ge1 : ∀ {x : ℝ}, 1 ≤ x → clamp01 x = 1 := by
    intro x hx
    dsimp only [clamp01]
    rw [min_eq_left hx, max_eq_right (by norm_num)]
  have hClamp_Icc : ∀ {x : ℝ}, x ∈ Set.Icc (0 : ℝ) 1 → clamp01 x = x := by
    intro x hx
    dsimp only [clamp01]
    rw [min_eq_right hx.2, max_eq_right hx.1]
  have hCont_pl : ∀ (N : ℕ) (a : ℕ → ℝ), Continuous (plInterp1D N a) := by
    intro N a
    refine continuous_const.add (continuous_finsetSum _ fun j _ => ?_)
    exact (continuous_const.max
      (continuous_const.min ((continuous_const.mul continuous_id).sub continuous_const))).mul
      continuous_const
  have hPl_zero : ∀ (N : ℕ) (a : ℕ → ℝ), plInterp1D N a 0 = a 0 := by
    intro N a
    dsimp only [plInterp1D]
    have hsum : ∑ j ∈ Finset.range N, clamp01 ((N : ℝ) * 0 - (j : ℝ)) * (a (j + 1) - a j) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      rw [hClamp_le0 (by linarith), zero_mul]
    rw [hsum, add_zero]
  have hPl_one : ∀ (N : ℕ) (a : ℕ → ℝ), plInterp1D N a 1 = a N := by
    intro N a
    dsimp only [plInterp1D]
    have hsum :
        ∑ j ∈ Finset.range N, clamp01 ((N : ℝ) * 1 - (j : ℝ)) * (a (j + 1) - a j) =
          ∑ j ∈ Finset.range N, (a (j + 1) - a j) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_lt : j < N := Finset.mem_range.mp hj
      have hj_le : (j : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hj_lt)
      rw [hClamp_ge1 (by linarith), one_mul]
    rw [hsum, Finset.sum_range_sub a N]
    ring
  have hPl_seg : ∀ (N : ℕ) (a : ℕ → ℝ) (m : Fin N) (lam t : ℝ),
      lam ∈ Set.Icc (0 : ℝ) 1 →
      (N : ℝ) * t = (m.val : ℝ) + lam →
      plInterp1D N a t = (1 - lam) * a m.val + lam * a (m.val + 1) := by
    intro N a m lam t hlam hNt
    dsimp only [plInterp1D]
    have hm_split : N = (m.val + 1) + (N - 1 - m.val) := by have := m.isLt; omega
    let term : ℕ → ℝ := fun j => clamp01 ((N : ℝ) * t - (j : ℝ)) * (a (j + 1) - a j)
    have hsum_split :
        ∑ j ∈ Finset.range N, term j =
          (∑ j ∈ Finset.range m.val, term j + term m.val) +
            ∑ r ∈ Finset.range (N - 1 - m.val), term (m.val + 1 + r) := by
      calc ∑ j ∈ Finset.range N, term j
          = ∑ j ∈ Finset.range ((m.val + 1) + (N - 1 - m.val)), term j :=
              congr_arg (fun K => ∑ j ∈ Finset.range K, term j) hm_split
        _ = ∑ j ∈ Finset.range (m.val + 1), term j +
              ∑ r ∈ Finset.range (N - 1 - m.val), term (m.val + 1 + r) :=
              Finset.sum_range_add term (m.val + 1) (N - 1 - m.val)
        _ = (∑ j ∈ Finset.range m.val, term j + term m.val) +
              ∑ r ∈ Finset.range (N - 1 - m.val), term (m.val + 1 + r) := by
              rw [Finset.sum_range_succ term m.val]
    have h_pre : ∑ j ∈ Finset.range m.val, term j = a m.val - a 0 := by
      calc ∑ j ∈ Finset.range m.val, term j
          = ∑ j ∈ Finset.range m.val, (a (j + 1) - a j) := by
              refine Finset.sum_congr rfl fun j hj => ?_
              have hj_lt : j < m.val := Finset.mem_range.mp hj
              have hj_le : (j : ℝ) + 1 ≤ (m.val : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hj_lt)
              dsimp only [term]
              rw [hClamp_ge1 (by linarith [hlam.1]), one_mul]
        _ = a m.val - a 0 := Finset.sum_range_sub a m.val
    have h_mid : term m.val = lam * (a (m.val + 1) - a m.val) := by
      dsimp only [term]
      have hdiff : (N : ℝ) * t - (m.val : ℝ) = lam := by linarith
      rw [hdiff, hClamp_Icc hlam]
    have h_post : ∑ r ∈ Finset.range (N - 1 - m.val), term (m.val + 1 + r) = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      dsimp only [term]
      have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      have hcast : ((m.val + 1 + r : ℕ) : ℝ) = (m.val : ℝ) + 1 + (r : ℝ) := by push_cast; ring
      rw [hcast, hClamp_le0 (by linarith [hlam.2]), zero_mul]
    change a 0 + ∑ j ∈ Finset.range N, term j = _
    rw [hsum_split, h_pre, h_mid, h_post]
    ring
  have hCell_decomp : ∀ {N : ℕ}, 1 ≤ N → ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 →
      ∃ (m : Fin N) (lam : ℝ), lam ∈ Set.Icc (0 : ℝ) 1 ∧ (N : ℝ) * t = (m.val : ℝ) + lam := by
    intro N hN t ht
    by_cases ht1 : t = 1
    · refine ⟨⟨N - 1, by omega⟩, 1, ⟨by norm_num, by norm_num⟩, ?_⟩
      subst ht1
      have hcast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast (Nat.sub_add_cancel hN)
      linarith
    · have ht_lt1 : t < 1 := lt_of_le_of_ne ht.2 ht1
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hNt_nonneg : 0 ≤ (N : ℝ) * t := mul_nonneg (le_of_lt hN_pos) ht.1
      have hNt_lt : (N : ℝ) * t < (N : ℝ) := mul_lt_of_lt_one_right hN_pos ht_lt1
      let z : ℤ := Int.floor ((N : ℝ) * t)
      have hz0 : 0 ≤ z := Int.floor_nonneg.mpr hNt_nonneg
      have hzN : z < (N : ℤ) := Int.floor_lt.mpr hNt_lt
      let j : ℕ := z.toNat
      have hj_z : (j : ℤ) = z := Int.toNat_of_nonneg hz0
      have hj_lt : j < N := by omega
      have hj_r : (j : ℝ) = (z : ℝ) := by exact_mod_cast hj_z
      let lam : ℝ := (N : ℝ) * t - (j : ℝ)
      have hfl_le : (z : ℝ) ≤ (N : ℝ) * t := Int.floor_le _
      have hlt_fl : (N : ℝ) * t < (z : ℝ) + 1 := Int.lt_floor_add_one _
      refine ⟨⟨j, hj_lt⟩, lam, ⟨by dsimp [lam]; linarith, by dsimp [lam]; linarith⟩, ?_⟩
      dsimp only [lam]
      ring

  
  let s_fn : ℕ → ℝ := fun m => if hm : m < s_pts.length then s_pts[m]'hm else 0
  have hs_fn_eq : ∀ (m : ℕ) (hm : m < s_pts.length), s_fn m = s_pts[m]'hm := by
    intro m hm
    simp only [s_fn, hm, ↓reduceDIte]
  have hs_fn_mem : ∀ m ≤ L, s_fn m ∈ Set.Icc (0 : ℝ) 8 := by
    intro m hm
    have hlt : m < s_pts.length := by omega
    rw [hs_fn_eq m hlt]
    exact hs_bounds m hlt
  have hIcc_conv : ∀ {a b lam : ℝ}, a ∈ Set.Icc (0 : ℝ) 8 → b ∈ Set.Icc (0 : ℝ) 8 →
      lam ∈ Set.Icc (0 : ℝ) 1 → (1 - lam) * a + lam * b ∈ Set.Icc (0 : ℝ) 8 := by
    intro a b lam ha hb hlam
    refine ⟨by nlinarith [ha.1, hb.1, hlam.1, hlam.2],
            by nlinarith [ha.2, hb.2, hlam.1, hlam.2]⟩

  let σ_bot : ℝ → ℝ := plInterp1D M_in (fun m => s_fn m)
  let φ_in  : ℝ → ℝ := plInterp1D M_in (fun m => x_in' (m : ℤ))
  let σ_top : ℝ → ℝ := plInterp1D M_out (fun m => s_fn (M_in + k + M_out - m))
  let φ_out : ℝ → ℝ := plInterp1D M_out (fun m => x_out' (m : ℤ))
  let σ_R   : ℝ → ℝ := plInterp1D k (fun m => s_fn (M_in + m))
  let σ_L   : ℝ → ℝ := plInterp1D k (fun m => s_fn (L - m))

  have hCont_σbot : Continuous σ_bot := hCont_pl M_in (fun m => s_fn m)
  have hCont_φin  : Continuous φ_in  := hCont_pl M_in (fun m => x_in' (m : ℤ))
  have hCont_σtop : Continuous σ_top := hCont_pl M_out (fun m => s_fn (M_in + k + M_out - m))
  have hCont_φout : Continuous φ_out := hCont_pl M_out (fun m => x_out' (m : ℤ))
  have hCont_σR   : Continuous σ_R   := hCont_pl k (fun m => s_fn (M_in + m))
  have hCont_σL   : Continuous σ_L   := hCont_pl k (fun m => s_fn (L - m))

  have hSeg_bot : ∀ v ∈ Set.Icc (0 : ℝ) 1,
      σ_bot v ∈ Set.Icc (0 : ℝ) 8 ∧
      θ_map (Ψ_sq (sqPerimParam 1 (σ_bot v))) = QuotientAddGroup.mk (φ_in v / 4) := by
    intro v hv
    obtain ⟨j, lam, hlam, hv_eq⟩ := hCell_decomp hMin hv
    have hj0_le : j.val ≤ L := by dsimp only [L] at *; omega
    have hj1_le : j.val + 1 ≤ L := by have := j.isLt; dsimp only [L] at *; omega
    have hσ : σ_bot v = (1 - lam) * s_fn j.val + lam * s_fn (j.val + 1) :=
      hPl_seg M_in (fun m => s_fn m) j lam v hlam hv_eq
    have hφ : φ_in v = (1 - lam) * x_in' (j.val : ℤ) + lam * x_in' ((j.val + 1 : ℕ) : ℤ) :=
      hPl_seg M_in (fun m => x_in' (m : ℤ)) j lam v hlam hv_eq
    refine ⟨?_, ?_⟩
    · rw [hσ]
      exact hIcc_conv (hs_fn_mem _ hj0_le) (hs_fn_mem _ hj1_le) hlam
    · rw [hσ, hφ, hs_fn_eq j.val (by omega), hs_fn_eq (j.val + 1) (by omega),
          show ((j.val + 1 : ℕ) : ℤ) = (j.val : ℤ) + 1 by push_cast; ring]
      exact hBot j lam hlam

  have hSeg_top : ∀ v ∈ Set.Icc (0 : ℝ) 1,
      σ_top v ∈ Set.Icc (0 : ℝ) 8 ∧
      θ_map (Ψ_sq (sqPerimParam 1 (σ_top v))) = QuotientAddGroup.mk (φ_out v / 4) := by
    intro v hv
    obtain ⟨j, lam, hlam, hv_eq⟩ := hCell_decomp hMout hv
    let idx : ℕ := M_in + k + M_out - j.val
    have hidx_sub : M_in + k + M_out - (j.val + 1) = idx - 1 := by dsimp only [idx]; omega
    have hidx_le : idx ≤ L := by dsimp only [idx, L] at *; omega
    have hidx1_le : idx - 1 ≤ L := by omega
    have hσ : σ_top v = (1 - lam) * s_fn idx + lam * s_fn (idx - 1) := by
      have h := hPl_seg M_out (fun m => s_fn (M_in + k + M_out - m)) j lam v hlam hv_eq
      rw [hidx_sub] at h
      exact h
    have hφ : φ_out v = (1 - lam) * x_out' (j.val : ℤ) + lam * x_out' ((j.val + 1 : ℕ) : ℤ) :=
      hPl_seg M_out (fun m => x_out' (m : ℤ)) j lam v hlam hv_eq
    refine ⟨?_, ?_⟩
    · rw [hσ]
      exact hIcc_conv (hs_fn_mem _ hidx_le) (hs_fn_mem _ hidx1_le) hlam
    · rw [hσ, hφ, hs_fn_eq idx (by omega), hs_fn_eq (idx - 1) (by omega),
          show ((j.val + 1 : ℕ) : ℤ) = (j.val : ℤ) + 1 by push_cast; ring]
      exact hTop j lam hlam

  have hSeg_cut : ∀ v ∈ Set.Icc (0 : ℝ) 1,
      σ_R v ∈ Set.Icc (0 : ℝ) 8 ∧
      σ_L v ∈ Set.Icc (0 : ℝ) 8 ∧
      Ψ_sq (sqPerimParam 1 (σ_L v)) = Ψ_sq (sqPerimParam 1 (σ_R v)) := by
    intro v hv
    obtain ⟨i, lam, hlam, hv_eq⟩ := hCell_decomp hk hv
    have hR_add : M_in + (i.val + 1) = M_in + i.val + 1 := by omega
    have hL_sub : L - (i.val + 1) = L - 1 - i.val := by
      have := i.isLt; dsimp only [L] at *; omega
    have hR0_le : M_in + i.val ≤ L := by have := i.isLt; dsimp only [L] at *; omega
    have hR1_le : M_in + i.val + 1 ≤ L := by have := i.isLt; dsimp only [L] at *; omega
    have hL0_le : L - i.val ≤ L := by omega
    have hL1_le : L - 1 - i.val ≤ L := by omega
    have hσR : σ_R v = (1 - lam) * s_fn (M_in + i.val) + lam * s_fn (M_in + i.val + 1) := by
      have h := hPl_seg k (fun m => s_fn (M_in + m)) i lam v hlam hv_eq
      rw [hR_add] at h
      exact h
    have hσL : σ_L v = (1 - lam) * s_fn (L - i.val) + lam * s_fn (L - 1 - i.val) := by
      have h := hPl_seg k (fun m => s_fn (L - m)) i lam v hlam hv_eq
      rw [hL_sub] at h
      exact h
    refine ⟨?_, ?_, ?_⟩
    · rw [hσR]; exact hIcc_conv (hs_fn_mem _ hR0_le) (hs_fn_mem _ hR1_le) hlam
    · rw [hσL]; exact hIcc_conv (hs_fn_mem _ hL0_le) (hs_fn_mem _ hL1_le) hlam
    · rw [hσL, hσR,
          hs_fn_eq (L - i.val) (by omega), hs_fn_eq (L - 1 - i.val) (by omega),
          hs_fn_eq (M_in + i.val) (by omega), hs_fn_eq (M_in + i.val + 1) (by omega)]
      exact hCut i lam hlam

  have hσ_bot0 : σ_bot 0 = 0 := by
    dsimp only [σ_bot]
    rw [hPl_zero, hs_fn_eq 0 h0_lt, hs0]
  have hσ_bot1_R0 : σ_bot 1 = σ_R 0 :=
    (hPl_one M_in (fun m => s_fn m)).trans
      ((congr_arg s_fn (Nat.add_zero M_in).symm).trans
        (hPl_zero k (fun m => s_fn (M_in + m))).symm)
  have hσ_L0 : σ_L 0 = 8 :=
    (hPl_zero k (fun m => s_fn (L - m))).trans
      ((congr_arg s_fn (Nat.sub_zero L)).trans ((hs_fn_eq L hL_lt).trans hsL))
  have hσ_L1_top0 : σ_L 1 = σ_top 0 := by
    have h_idx : L - k = M_in + k + M_out - 0 := by dsimp only [L]; omega
    exact (hPl_one k (fun m => s_fn (L - m))).trans
      ((congr_arg s_fn h_idx).trans
        (hPl_zero M_out (fun m => s_fn (M_in + k + M_out - m))).symm)
  have hσ_R1_top1 : σ_R 1 = σ_top 1 := by
    have h_idx : M_in + k = M_in + k + M_out - M_out := by omega
    exact (hPl_one k (fun m => s_fn (M_in + m))).trans
      ((congr_arg s_fn h_idx).trans
        (hPl_one M_out (fun m => s_fn (M_in + k + M_out - m))).symm)
  have hφ_in0 : φ_in 0 = x_in' 0 :=
    (hPl_zero M_in (fun m => x_in' (m : ℤ))).trans (congr_arg x_in' Nat.cast_zero)
  have hφ_in1 : φ_in 1 = x_in' 0 + 4 :=
    (hPl_one M_in (fun m => x_in' (m : ℤ))).trans hx_in_per0
  have hφ_out0 : φ_out 0 = x_out' 0 :=
    (hPl_zero M_out (fun m => x_out' (m : ℤ))).trans (congr_arg x_out' Nat.cast_zero)
  have hφ_out1 : φ_out 1 = x_out' 0 + 4 * ε_out :=
    (hPl_one M_out (fun m => x_out' (m : ℤ))).trans hx_out_per0

  let σ₁ : ℝ → ℝ := fun t => σ_bot (min 1 (2 * t)) + σ_R (max 0 (2 * t - 1)) - σ_R 0
  let σ₂ : ℝ → ℝ := fun t => σ_L (min 1 (2 * t)) + σ_top (max 0 (2 * t - 1)) - σ_top 0
  have hCont_σ₁ : Continuous σ₁ := by
    refine ((hCont_σbot.comp ?_).add (hCont_σR.comp ?_)).sub continuous_const
    · exact continuous_const.min (continuous_const.mul continuous_id)
    · exact continuous_const.max ((continuous_const.mul continuous_id).sub continuous_const)
  have hCont_σ₂ : Continuous σ₂ := by
    refine ((hCont_σL.comp ?_).add (hCont_σtop.comp ?_)).sub continuous_const
    · exact continuous_const.min (continuous_const.mul continuous_id)
    · exact continuous_const.max ((continuous_const.mul continuous_id).sub continuous_const)
  have hσ₁_lo : ∀ v ∈ Set.Icc (0 : ℝ) 1, σ₁ (v / 2) = σ_bot v := by
    intro v hv
    dsimp only [σ₁]
    have h2 : 2 * (v / 2) = v := by ring
    rw [h2, min_eq_right hv.2, max_eq_left (by linarith [hv.2])]
    ring
  have hσ₂_lo : ∀ v ∈ Set.Icc (0 : ℝ) 1, σ₂ (v / 2) = σ_L v := by
    intro v hv
    dsimp only [σ₂]
    have h2 : 2 * (v / 2) = v := by ring
    rw [h2, min_eq_right hv.2, max_eq_left (by linarith [hv.2])]
    ring
  have hσ₁_hi : ∀ v ∈ Set.Icc (0 : ℝ) 1, σ₁ ((1 + v) / 2) = σ_R v := by
    intro v hv
    dsimp only [σ₁]
    have h2 : 2 * ((1 + v) / 2) = 1 + v := by ring
    have h2' : 1 + v - 1 = v := by ring
    rw [h2, min_eq_left (by linarith [hv.1]), h2', max_eq_right hv.1, hσ_bot1_R0]
    ring
  have hσ₂_hi : ∀ v ∈ Set.Icc (0 : ℝ) 1, σ₂ ((1 + v) / 2) = σ_top v := by
    intro v hv
    dsimp only [σ₂]
    have h2 : 2 * ((1 + v) / 2) = 1 + v := by ring
    have h2' : 1 + v - 1 = v := by ring
    rw [h2, min_eq_left (by linarith [hv.1]), h2', max_eq_right hv.1, hσ_L1_top0]
    ring
  have hσ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, σ₁ t ∈ Set.Icc (0 : ℝ) 8 ∧ σ₂ t ∈ Set.Icc (0 : ℝ) 8 := by
    intro t ht
    rcases le_total t (1 / 2) with hle | hge
    · have hv : 2 * t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith⟩
      have ht_eq : t = (2 * t) / 2 := by ring
      rw [ht_eq, hσ₁_lo _ hv, hσ₂_lo _ hv]
      exact ⟨(hSeg_bot _ hv).1, (hSeg_cut _ hv).2.1⟩
    · have hv : 2 * t - 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [ht.2]⟩
      have ht_eq : t = (1 + (2 * t - 1)) / 2 := by ring
      rw [ht_eq, hσ₁_hi _ hv, hσ₂_hi _ hv]
      exact ⟨(hSeg_cut _ hv).1, (hSeg_top _ hv).1⟩

  
  let γ₁ : _root_.unitInterval → ℝ × ℝ := fun t => sqPerimParam 1 (σ₁ (t : ℝ))
  let γ₂ : _root_.unitInterval → ℝ × ℝ := fun t => sqPerimParam 1 (σ₂ (t : ℝ))
  have hCont_γ₁ : Continuous γ₁ :=
    hCont_sq.comp_continuous (hCont_σ₁.comp continuous_subtype_val) (fun t => (hσ_mem t.1 t.2).1)
  have hCont_γ₂ : Continuous γ₂ :=
    hCont_sq.comp_continuous (hCont_σ₂.comp continuous_subtype_val) (fun t => (hσ_mem t.1 t.2).2)
  have hγ_zero : γ₂ 0 = γ₁ 0 := by
    dsimp only [γ₁, γ₂]
    have h0_eq : ((0 : _root_.unitInterval) : ℝ) = (0 : ℝ) / 2 := by norm_num
    rw [h0_eq, hσ₁_lo 0 ⟨by norm_num, by norm_num⟩, hσ₂_lo 0 ⟨by norm_num, by norm_num⟩,
        hσ_bot0, hσ_L0, hSq0, hSq8]
  have hγ_one : γ₂ 1 = γ₁ 1 := by
    dsimp only [γ₁, γ₂]
    have h1_eq : ((1 : _root_.unitInterval) : ℝ) = (1 + (1 : ℝ)) / 2 := by norm_num
    rw [h1_eq, hσ₁_hi 1 ⟨by norm_num, by norm_num⟩, hσ₂_hi 1 ⟨by norm_num, by norm_num⟩,
        hσ_R1_top1]

  let Φ_hom : _root_.unitInterval × _root_.unitInterval → ℝ × ℝ :=
    fun p => (1 - (p.2 : ℝ)) • γ₁ p.1 + (p.2 : ℝ) • γ₂ p.1
  have hCont_Φhom : Continuous Φ_hom :=
    (((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
      (hCont_γ₁.comp continuous_fst)).add
     ((continuous_subtype_val.comp continuous_snd).smul
      (hCont_γ₂.comp continuous_fst)))
  have hΦhom_mem : ∀ p : _root_.unitInterval × _root_.unitInterval, Φ_hom p ∈ closedSquare2 1 :=
    fun p => hConv_sq (hPerim_in_sq _) (hPerim_in_sq _) p.2.2
  have hCont_ΨΦ : Continuous (fun p : _root_.unitInterval × _root_.unitInterval => Ψ_sq (Φ_hom p)) :=
    hCont_Ψ.comp_continuous hCont_Φhom hΦhom_mem
  have hCont_H' : Continuous (fun p : _root_.unitInterval × _root_.unitInterval => θ_map (Ψ_sq (Φ_hom p))) :=
    hCont_θ.comp_continuous hCont_ΨΦ (fun p => hMaps_Ψ (hΦhom_mem p))

  let H' : C(_root_.unitInterval × _root_.unitInterval, AddCircle (1 : ℝ)) :=
    ⟨fun p => θ_map (Ψ_sq (Φ_hom p)), hCont_H'⟩
  let f_init : C(_root_.unitInterval, ℝ) := ContinuousMap.const _root_.unitInterval (x_in' 0 / 4)
  have hΦhom_zero : ∀ u : _root_.unitInterval, Φ_hom (0, u) = sqPerimParam 1 (σ_bot 0) := by
    intro u
    dsimp only [Φ_hom]
    rw [hγ_zero, sub_smul, one_smul, sub_add_cancel]
    dsimp only [γ₁]
    have h0_eq : ((0 : _root_.unitInterval) : ℝ) = (0 : ℝ) / 2 := by norm_num
    rw [h0_eq, hσ₁_lo 0 ⟨by norm_num, by norm_num⟩]
  have hH'_zero : ∀ u : _root_.unitInterval, H' (0, u) = QuotientAddGroup.mk (f_init u) := by
    intro u
    change θ_map (Ψ_sq (Φ_hom (0, u))) = QuotientAddGroup.mk (x_in' 0 / 4)
    rw [hΦhom_zero u, (hSeg_bot 0 ⟨by norm_num, by norm_num⟩).2, hφ_in0]

  let cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  let H_tilde : C(_root_.unitInterval × _root_.unitInterval, ℝ) := cov.liftHomotopy H' f_init hH'_zero
  have hLift_zero : ∀ u : _root_.unitInterval, H_tilde (0, u) = x_in' 0 / 4 :=
    fun u => cov.liftHomotopy_zero H' f_init hH'_zero u
  have hLift_proj : ∀ p : _root_.unitInterval × _root_.unitInterval,
      (QuotientAddGroup.mk (H_tilde p) : AddCircle (1 : ℝ)) = H' p :=
    fun p => congr_fun (cov.liftHomotopy_lifts H' f_init hH'_zero) p

  
  let half₀ : _root_.unitInterval → _root_.unitInterval :=
    fun v => ⟨(v : ℝ) / 2, ⟨by linarith [v.2.1], by linarith [v.2.2]⟩⟩
  let half₁ : _root_.unitInterval → _root_.unitInterval :=
    fun v => ⟨(1 + (v : ℝ)) / 2, ⟨by linarith [v.2.1], by linarith [v.2.2]⟩⟩
  let u_half : _root_.unitInterval := ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩
  have hCont_half₀ : Continuous half₀ :=
    (continuous_subtype_val.div_const 2).subtype_mk _
  have hCont_half₁ : Continuous half₁ :=
    ((continuous_const.add continuous_subtype_val).div_const 2).subtype_mk _
  have hhalf₀_0 : half₀ 0 = 0 := by ext; norm_num [half₀]
  have hhalf₀_1 : half₀ 1 = u_half := by ext; norm_num [half₀, u_half]
  have hhalf₁_0 : half₁ 0 = u_half := by ext; norm_num [half₁, u_half]
  have hhalf₁_1 : half₁ 1 = 1 := by ext; norm_num [half₁]
  have hOne_zero : (QuotientAddGroup.mk (1 : ℝ) : AddCircle (1 : ℝ)) = 0 :=
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨1, one_smul _ _⟩

  
  have hEq_right : H_tilde (1, 1) = H_tilde (1, 0) := by
    let g₁ : _root_.unitInterval → ℝ := fun u => H_tilde (1, u)
    let g₂ : _root_.unitInterval → ℝ := fun _ => H_tilde (1, 0)
    have hCont1 : Continuous g₁ := H_tilde.continuous.comp (continuous_const.prodMk continuous_id)
    have hCont2 : Continuous g₂ := continuous_const
    have hComp : (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) ∘ g₁ =
        (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) ∘ g₂ := by
      funext u
      dsimp only [Function.comp_apply, g₁, g₂]
      rw [hLift_proj (1, u), hLift_proj (1, 0)]
      change θ_map (Ψ_sq (Φ_hom (1, u))) = θ_map (Ψ_sq (Φ_hom (1, 0)))
      have hΦ1 : Φ_hom (1, u) = Φ_hom (1, 0) := by
        dsimp only [Φ_hom]
        rw [hγ_one, sub_smul, one_smul, sub_add_cancel]
        have h0_val : ((0 : _root_.unitInterval) : ℝ) = 0 := rfl
        rw [h0_val, sub_zero, one_smul, zero_smul, add_zero]
      rw [hΦ1]
    exact congr_fun (cov.eq_of_comp_eq hCont1 hCont2 hComp (0 : _root_.unitInterval) rfl) 1

  
  have hEq_bot : H_tilde (u_half, 0) = x_in' 0 / 4 + 1 := by
    let g₁ : _root_.unitInterval → ℝ := fun v => H_tilde (half₀ v, 0)
    let g₂ : _root_.unitInterval → ℝ := fun v => φ_in (v : ℝ) / 4
    have hCont1 : Continuous g₁ := H_tilde.continuous.comp (hCont_half₀.prodMk continuous_const)
    have hCont2 : Continuous g₂ := (hCont_φin.comp continuous_subtype_val).div_const 4
    have hComp : (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) ∘ g₁ =
        (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) ∘ g₂ := by
      funext v
      dsimp only [Function.comp_apply, g₁, g₂]
      rw [hLift_proj (half₀ v, 0)]
      change θ_map (Ψ_sq (Φ_hom (half₀ v, 0))) = QuotientAddGroup.mk (φ_in (v : ℝ) / 4)
      have hΦ : Φ_hom (half₀ v, 0) = sqPerimParam 1 (σ_bot (v : ℝ)) := by
        dsimp only [Φ_hom, half₀, γ₁]
        have h0_val : ((0 : _root_.unitInterval) : ℝ) = 0 := rfl
        rw [h0_val, sub_zero, one_smul, zero_smul, add_zero, hσ₁_lo (v : ℝ) v.2]
      rw [hΦ]
      exact (hSeg_bot (v : ℝ) v.2).2
    have hAt0 : g₁ 0 = g₂ 0 := by
      dsimp only [g₁, g₂]
      rw [hhalf₀_0, hLift_zero 0]
      change x_in' 0 / 4 = φ_in 0 / 4
      rw [hφ_in0]
    have h1 := congr_fun (cov.eq_of_comp_eq hCont1 hCont2 hComp (0 : _root_.unitInterval) hAt0) 1
    dsimp only [g₁, g₂] at h1
    rw [hhalf₀_1] at h1
    change H_tilde (u_half, 0) = φ_in 1 / 4 at h1
    rw [hφ_in1] at h1
    linarith

  
  have hEq_cut : H_tilde (1, 0) = H_tilde (u_half, 1) + 1 := by
    let g₁ : _root_.unitInterval → ℝ := fun v => H_tilde (half₁ v, 0)
    let g₂ : _root_.unitInterval → ℝ := fun v => H_tilde (half₀ v, 1) + 1
    have hCont1 : Continuous g₁ := H_tilde.continuous.comp (hCont_half₁.prodMk continuous_const)
    have hCont2 : Continuous g₂ :=
      (H_tilde.continuous.comp (hCont_half₀.prodMk continuous_const)).add continuous_const
    have hComp : (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) ∘ g₁ =
        (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) ∘ g₂ := by
      funext v
      dsimp only [Function.comp_apply, g₁, g₂]
      rw [AddCircle.coe_add (1 : ℝ), hOne_zero, add_zero,
          hLift_proj (half₁ v, 0), hLift_proj (half₀ v, 1)]
      change θ_map (Ψ_sq (Φ_hom (half₁ v, 0))) = θ_map (Ψ_sq (Φ_hom (half₀ v, 1)))
      have hΦR : Φ_hom (half₁ v, 0) = sqPerimParam 1 (σ_R (v : ℝ)) := by
        dsimp only [Φ_hom, half₁, γ₁]
        have h0_val : ((0 : _root_.unitInterval) : ℝ) = 0 := rfl
        rw [h0_val, sub_zero, one_smul, zero_smul, add_zero, hσ₁_hi (v : ℝ) v.2]
      have hΦL : Φ_hom (half₀ v, 1) = sqPerimParam 1 (σ_L (v : ℝ)) := by
        dsimp only [Φ_hom, half₀, γ₂]
        have h1_val : ((1 : _root_.unitInterval) : ℝ) = 1 := rfl
        rw [h1_val, sub_self, zero_smul, one_smul, zero_add, hσ₂_lo (v : ℝ) v.2]
      rw [hΦR, hΦL, (hSeg_cut (v : ℝ) v.2).2.2]
    have hAt0 : g₁ 0 = g₂ 0 := by
      dsimp only [g₁, g₂]
      rw [hhalf₁_0, hhalf₀_0, hEq_bot, hLift_zero 1]
    have h1 := congr_fun (cov.eq_of_comp_eq hCont1 hCont2 hComp (0 : _root_.unitInterval) hAt0) 1
    dsimp only [g₁, g₂] at h1
    rw [hhalf₁_1, hhalf₀_1] at h1
    exact h1

  
  have hEq_top : H_tilde (1, 1) = H_tilde (u_half, 1) + ε_out := by
    let g₁ : _root_.unitInterval → ℝ := fun v => H_tilde (half₁ v, 1)
    let g₂ : _root_.unitInterval → ℝ := fun v => H_tilde (u_half, 1) + (φ_out (v : ℝ) - φ_out 0) / 4
    have hCont1 : Continuous g₁ := H_tilde.continuous.comp (hCont_half₁.prodMk continuous_const)
    have hCont2 : Continuous g₂ := by
      refine continuous_const.add
        (((hCont_φout.comp continuous_subtype_val).sub continuous_const).div_const 4)
    have hΦ_top : ∀ v : _root_.unitInterval, Φ_hom (half₁ v, 1) = sqPerimParam 1 (σ_top (v : ℝ)) := by
      intro v
      dsimp only [Φ_hom, half₁, γ₂]
      have h1_val : ((1 : _root_.unitInterval) : ℝ) = 1 := rfl
      rw [h1_val, sub_self, zero_smul, one_smul, zero_add, hσ₂_hi (v : ℝ) v.2]
    have hBase_proj :
        (QuotientAddGroup.mk (H_tilde (u_half, 1)) : AddCircle (1 : ℝ)) =
          QuotientAddGroup.mk (φ_out 0 / 4) := by
      rw [← hhalf₁_0, hLift_proj (half₁ 0, 1)]
      change θ_map (Ψ_sq (Φ_hom (half₁ 0, 1))) = QuotientAddGroup.mk (φ_out 0 / 4)
      rw [hΦ_top 0]
      exact (hSeg_top 0 ⟨by norm_num, by norm_num⟩).2
    have hComp : (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) ∘ g₁ =
        (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) ∘ g₂ := by
      funext v
      dsimp only [Function.comp_apply, g₁, g₂]
      have hsub_div : (φ_out (v : ℝ) - φ_out 0) / 4 = φ_out (v : ℝ) / 4 - φ_out 0 / 4 := by ring
      rw [hsub_div, AddCircle.coe_add (1 : ℝ), AddCircle.coe_sub (1 : ℝ),
          hBase_proj, add_sub_left_comm, sub_self, add_zero, hLift_proj (half₁ v, 1)]
      change θ_map (Ψ_sq (Φ_hom (half₁ v, 1))) = QuotientAddGroup.mk (φ_out (v : ℝ) / 4)
      rw [hΦ_top v]
      exact (hSeg_top (v : ℝ) v.2).2
    have hAt0 : g₁ 0 = g₂ 0 := by
      dsimp only [g₁, g₂]
      rw [hhalf₁_0]
      change H_tilde (u_half, 1) = H_tilde (u_half, 1) + (φ_out 0 - φ_out 0) / 4
      ring
    have h1 := congr_fun (cov.eq_of_comp_eq hCont1 hCont2 hComp (0 : _root_.unitInterval) hAt0) 1
    dsimp only [g₁, g₂] at h1
    rw [hhalf₁_1] at h1
    change H_tilde (1, 1) = H_tilde (u_half, 1) + (φ_out 1 - φ_out 0) / 4 at h1
    rw [hφ_out1, hφ_out0] at h1
    linarith

  
  linarith [hEq_right, hEq_cut, hEq_top]


theorem pos_conforming_sq_to_oriented_tri_surf : ∀ (uTris : List Tri2D) (Ψ_sq : ℝ × ℝ → R3),
      IsPosConformingTri2D (closedSquare2 1) uTris →
      ContinuousOn Ψ_sq (closedSquare2 1) →
      (∀ T ∈ uTris, ∃ A : (ℝ × ℝ) →ᵃ[ℝ] R3, Set.EqOn Ψ_sq A (triHull2D T)) →
      ∃ K_sq : List AnnTri3,
        K_sq ≠ [] ∧
        IsPAOnTriSurf K_sq (lift02 '' closedSquare2 1) (fun u => Ψ_sq (u 0, u 2)) ∧
        (∀ d ∈ K_sq, 0 < annTriDet02 d) ∧
        annBdryCarrier K_sq =
          lift02 '' {p : ℝ × ℝ | p ∈ closedSquare2 1 ∧ max (|p.1|) (|p.2|) = 1} :=
by
  intro uTris Ψ_sq hPosConf hCont hAff
  classical

  
  
  
  let chainEdges2D : List (ℝ × ℝ) → List ((ℝ × ℝ) × (ℝ × ℝ)) := fun us =>
    (List.finRange (us.length - 1)).map fun i =>
      (us[i.val]'(by omega), us[i.val + 1]'(by omega))

  have hGraphSplit : ∀ (p₀ : ℝ × ℝ) (arrows : List ((ℝ × ℝ) × (ℝ × ℝ))),
      arrows ≠ [] →
      (arrows.map Prod.fst).Nodup →
      (arrows.map Prod.snd).Nodup →
      (∀ e ∈ arrows, e.1 ≠ p₀ ∧ e.2 ≠ p₀) →
      ((∀ x : ℝ × ℝ, x ∈ arrows.map Prod.fst ↔ x ∈ arrows.map Prod.snd) →
        ∃ (cs : List (ℝ × ℝ)) (rem : List ((ℝ × ℝ) × (ℝ × ℝ))),
          cs ≠ [] ∧ cs.Nodup ∧ p₀ ∉ cs ∧
          arrows.Perm (cycEdgeList cs ++ rem)) ∧
      (∀ u_start w_end : ℝ × ℝ,
        (∀ x : ℝ × ℝ, (x ∈ arrows.map Prod.fst ∧ x ∉ arrows.map Prod.snd) ↔ x = u_start) →
        (∀ x : ℝ × ℝ, (x ∈ arrows.map Prod.snd ∧ x ∉ arrows.map Prod.fst) ↔ x = w_end) →
        ∃ (us : List (ℝ × ℝ)) (rem : List ((ℝ × ℝ) × (ℝ × ℝ))),
          2 ≤ us.length ∧ us.Nodup ∧ p₀ ∉ us ∧
          arrows.Perm (chainEdges2D us ++ rem) ∧
          (∀ x : ℝ × ℝ, x ∈ rem.map Prod.fst ↔ x ∈ rem.map Prod.snd)) := by
    clear hPosConf hCont hAff uTris Ψ_sq
    have hChainCons : ∀ (u y : ℝ × ℝ) (zs : List (ℝ × ℝ)),
        chainEdges2D (u :: y :: zs) = (u, y) :: chainEdges2D (y :: zs) := by
      intro u y zs
      change (List.finRange (zs.length + 1)).map
          (fun i => ((u :: y :: zs)[i.val]'(Nat.lt_trans i.isLt (Nat.lt_succ_self _)),
                     (u :: y :: zs)[i.val + 1]'(Nat.succ_lt_succ i.isLt))) =
        (u, y) :: (List.finRange zs.length).map
          (fun i => ((y :: zs)[i.val]'(Nat.lt_trans i.isLt (Nat.lt_succ_self _)),
                     (y :: zs)[i.val + 1]'(Nat.succ_lt_succ i.isLt)))
      rw [List.finRange_succ, List.map_cons, List.map_map]
      rfl
    have hFinRangeSnoc : ∀ (k : ℕ) (f : Fin (k + 1) → (ℝ × ℝ) × (ℝ × ℝ)),
        (List.finRange (k + 1)).map f =
          (List.finRange k).map (fun i => f i.castSucc) ++ [f (Fin.last k)] := by
      intro k
      induction k with
      | zero => intro f; simp [List.finRange_succ]
      | succ k ih =>
        intro f
        rw [List.finRange_succ, List.map_cons, List.map_map, ih (f ∘ Fin.succ)]
        rw [List.finRange_succ, List.map_cons, List.map_map]
        rfl
    have hCycEqChain : ∀ (us : List (ℝ × ℝ)) (h1 : 1 ≤ us.length),
        cycEdgeList us =
          chainEdges2D us ++ [(us[us.length - 1]'(by omega), us[0]'(by omega))] := by
      intro us h1
      cases us with
      | nil => simp at h1
      | cons x xs =>
        change (List.finRange (xs.length + 1)).map
            (fun i => ((x :: xs)[i.val]'i.isLt,
              (x :: xs)[(i.val + 1) % (xs.length + 1)]'(Nat.mod_lt _ (Nat.zero_lt_succ _)))) =
          (List.finRange xs.length).map
            (fun i => ((x :: xs)[i.val]'(Nat.lt_trans i.isLt (Nat.lt_succ_self _)),
              (x :: xs)[i.val + 1]'(Nat.succ_lt_succ i.isLt))) ++
          [((x :: xs)[xs.length]'(Nat.lt_succ_self _), x)]
        rw [hFinRangeSnoc xs.length]
        congr 1
        · apply List.map_congr_left
          intro i _
          have hmod : (i.val + 1) % (xs.length + 1) = i.val + 1 :=
            Nat.mod_eq_of_lt (by omega)
          ext <;> simp [hmod]
        · simp [Fin.last]
    have hPathStrong : ∀ (n : ℕ) (p₀ : ℝ × ℝ) (arrows : List ((ℝ × ℝ) × (ℝ × ℝ))),
        arrows.length = n →
        arrows ≠ [] →
        (arrows.map Prod.fst).Nodup →
        (arrows.map Prod.snd).Nodup →
        (∀ e ∈ arrows, e.1 ≠ p₀ ∧ e.2 ≠ p₀) →
        ∀ u_start w_end : ℝ × ℝ,
          (∀ x : ℝ × ℝ, (x ∈ arrows.map Prod.fst ∧ x ∉ arrows.map Prod.snd) ↔ x = u_start) →
          (∀ x : ℝ × ℝ, (x ∈ arrows.map Prod.snd ∧ x ∉ arrows.map Prod.fst) ↔ x = w_end) →
          ∃ (us : List (ℝ × ℝ)) (rem : List ((ℝ × ℝ) × (ℝ × ℝ))),
            ∃ (h2 : 2 ≤ us.length),
              us.Nodup ∧ p₀ ∉ us ∧
              us[0]'(by omega) = u_start ∧
              us[us.length - 1]'(by omega) = w_end ∧
              (∀ z ∈ us, z ∈ arrows.map Prod.fst ∨ z ∈ arrows.map Prod.snd) ∧
              arrows.Perm (chainEdges2D us ++ rem) ∧
              (∀ x : ℝ × ℝ, x ∈ rem.map Prod.fst ↔ x ∈ rem.map Prod.snd) := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro p₀ arrows hlen hne hnf hns havoid u_start w_end hsrc hsnk
        have hu_mem : u_start ∈ arrows.map Prod.fst ∧ u_start ∉ arrows.map Prod.snd :=
          (hsrc u_start).mpr rfl
        have hw_mem : w_end ∈ arrows.map Prod.snd ∧ w_end ∉ arrows.map Prod.fst :=
          (hsnk w_end).mpr rfl
        have huw_ne : u_start ≠ w_end := fun h => hw_mem.2 (h ▸ hu_mem.1)
        have hbal_other : ∀ x : ℝ × ℝ, x ≠ u_start → x ≠ w_end →
            (x ∈ arrows.map Prod.fst ↔ x ∈ arrows.map Prod.snd) := by
          intro x hxu hxw
          constructor
          · intro hxf; by_contra hxs; exact hxu ((hsrc x).mp ⟨hxf, hxs⟩)
          · intro hxs; by_contra hxf; exact hxw ((hsnk x).mp ⟨hxs, hxf⟩)
        rcases List.mem_map.mp hu_mem.1 with ⟨⟨u₀, y⟩, huy_mem, rfl⟩
        dsimp only at hu_mem hsrc hbal_other huw_ne ⊢
        let arrows' := arrows.erase (u₀, y)
        have hp : arrows.Perm ((u₀, y) :: arrows') := List.perm_cons_erase huy_mem
        have hlen' : arrows'.length < n := by
          have := hp.length_eq; simp at this; omega
        have hpf : (arrows.map Prod.fst).Perm (u₀ :: arrows'.map Prod.fst) := hp.map Prod.fst
        have hps : (arrows.map Prod.snd).Perm (y :: arrows'.map Prod.snd) := hp.map Prod.snd
        obtain ⟨hu₀_not_f', hnf'⟩ := List.nodup_cons.mp (hpf.nodup_iff.mp hnf)
        obtain ⟨hy_not_s', hns'⟩ := List.nodup_cons.mp (hps.nodup_iff.mp hns)
        have hu₀_not_s' : u₀ ∉ arrows'.map Prod.snd := fun h =>
          hu_mem.2 (hps.mem_iff.mpr (List.mem_cons_of_mem _ h))
        have havoid' : ∀ e ∈ arrows', e.1 ≠ p₀ ∧ e.2 ≠ p₀ := fun e he =>
          havoid e (hp.mem_iff.mpr (List.mem_cons_of_mem _ he))
        have huy_p₀ := havoid (u₀, y) huy_mem
        by_cases hyw : y = w_end
        · subst hyw
          have hw_not_f' : y ∉ arrows'.map Prod.fst := fun h =>
            hw_mem.2 (hpf.mem_iff.mpr (List.mem_cons_of_mem _ h))
          refine ⟨[u₀, y], arrows', by simp, ?_, ?_, rfl, rfl, ?_, ?_, ?_⟩
          · simp [huw_ne]
          · simp [Ne.symm huy_p₀.1, Ne.symm huy_p₀.2]
          · intro z hz
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl
            · exact Or.inl hu_mem.1
            · exact Or.inr hw_mem.1
          · simpa [chainEdges2D] using hp
          · intro x
            by_cases hxu : x = u₀
            · subst hxu; simp [hu₀_not_f', hu₀_not_s']
            · by_cases hxy : x = y
              · subst hxy; simp [hw_not_f', hy_not_s']
              · have hb := hbal_other x hxu hxy
                rw [hpf.mem_iff, hps.mem_iff] at hb
                simp only [List.mem_cons, hxu, hxy, false_or] at hb
                exact hb
        · have hy_in_s : y ∈ arrows.map Prod.snd :=
            hps.mem_iff.mpr List.mem_cons_self
          have hy_ne_u₀ : y ≠ u₀ := fun h => hu_mem.2 (h ▸ hy_in_s)
          have hy_in_f : y ∈ arrows.map Prod.fst :=
            (hbal_other y hy_ne_u₀ hyw).mpr hy_in_s
          have hy_in_f' : y ∈ arrows'.map Prod.fst := by
            rcases List.mem_cons.mp (hpf.mem_iff.mp hy_in_f) with h | h
            · exact absurd h hy_ne_u₀
            · exact h
          have hne' : arrows' ≠ [] := fun hnil => by simp [hnil] at hy_in_f'
          have hsrc' : ∀ x : ℝ × ℝ, (x ∈ arrows'.map Prod.fst ∧ x ∉ arrows'.map Prod.snd) ↔ x = y := by
            intro x
            constructor
            · rintro ⟨hxf', hxs'⟩
              by_contra hxy
              have hxu : x ≠ u₀ := fun h => hu₀_not_f' (h ▸ hxf')
              have hxw : x ≠ w_end := fun h =>
                hw_mem.2 (hpf.mem_iff.mpr (List.mem_cons_of_mem _ (h ▸ hxf')))
              have hxs : x ∈ arrows.map Prod.snd :=
                (hbal_other x hxu hxw).mp (hpf.mem_iff.mpr (List.mem_cons_of_mem _ hxf'))
              rcases List.mem_cons.mp (hps.mem_iff.mp hxs) with h | h
              · exact hxy h
              · exact hxs' h
            · rintro rfl; exact ⟨hy_in_f', hy_not_s'⟩
          have hsnk' : ∀ x : ℝ × ℝ, (x ∈ arrows'.map Prod.snd ∧ x ∉ arrows'.map Prod.fst) ↔ x = w_end := by
            intro x
            constructor
            · rintro ⟨hxs', hxf'⟩
              by_contra hxw
              have hxu : x ≠ u₀ := fun h => hu₀_not_s' (h ▸ hxs')
              have hxf : x ∈ arrows.map Prod.fst :=
                (hbal_other x hxu hxw).mpr (hps.mem_iff.mpr (List.mem_cons_of_mem _ hxs'))
              rcases List.mem_cons.mp (hpf.mem_iff.mp hxf) with h | h
              · exact hxu h
              · exact hxf' h
            · intro hxw
              subst hxw
              have hw_in_s' : x ∈ arrows'.map Prod.snd := by
                rcases List.mem_cons.mp (hps.mem_iff.mp hw_mem.1) with h | h
                · exact absurd h.symm hyw
                · exact h
              have hw_not_f' : x ∉ arrows'.map Prod.fst := fun h =>
                hw_mem.2 (hpf.mem_iff.mpr (List.mem_cons_of_mem _ h))
              exact ⟨hw_in_s', hw_not_f'⟩
          obtain ⟨us', rem, h2', hnodup', hp₀_us', hus'_head, hus'_last, hus'_mem, hperm', hbal_rem⟩ :=
            ih arrows'.length hlen' p₀ arrows' rfl hne' hnf' hns' havoid' y w_end hsrc' hsnk'
          have hu₀_not_us' : u₀ ∉ us' := by
            intro hu
            rcases hus'_mem u₀ hu with hf | hs
            · exact hu₀_not_f' hf
            · exact hu₀_not_s' hs
          rcases us' with _ | ⟨y₀, _ | ⟨z₀, zs⟩⟩
          · simp at h2'
          · simp at h2'
          · have hy₀_eq : y₀ = y := hus'_head
            subst hy₀_eq
            refine ⟨u₀ :: y₀ :: z₀ :: zs, rem, by simp,
              List.nodup_cons.mpr ⟨hu₀_not_us', hnodup'⟩,
              fun h => (List.mem_cons.mp h).elim (fun h1 => huy_p₀.1 h1.symm) hp₀_us',
              rfl, hus'_last, ?_, ?_, hbal_rem⟩
            · intro z hz
              rcases List.mem_cons.mp hz with rfl | hz'
              · exact Or.inl hu_mem.1
              · rcases hus'_mem z hz' with hf | hs
                · exact Or.inl (hpf.mem_iff.mpr (List.mem_cons_of_mem _ hf))
                · exact Or.inr (hps.mem_iff.mpr (List.mem_cons_of_mem _ hs))
            · rw [hChainCons, List.cons_append]
              exact hp.trans (List.Perm.cons _ hperm')
    intro p₀ arrows hne hnf hns havoid
    refine ⟨?_, ?_⟩
    · intro hbal
      cases arrows with
      | nil => exact absurd rfl hne
      | cons e arrows' =>
        rcases e with ⟨u₀, v₀⟩
        obtain ⟨hu₀_not_f', hnf'⟩ := List.nodup_cons.mp hnf
        obtain ⟨hv₀_not_s', hns'⟩ := List.nodup_cons.mp hns
        have he_p₀ := havoid (u₀, v₀) List.mem_cons_self
        by_cases huv : u₀ = v₀
        · subst huv
          refine ⟨[u₀], arrows', List.cons_ne_nil _ _, List.nodup_singleton _, ?_, ?_⟩
          · simp [Ne.symm he_p₀.1]
          · simp [cycEdgeList]
        · have hv₀_ne_u₀ : v₀ ≠ u₀ := Ne.symm huv
          have hv₀_in_f : v₀ ∈ ((u₀, v₀) :: arrows').map Prod.fst :=
            (hbal v₀).mpr List.mem_cons_self
          have hv₀_in_f' : v₀ ∈ arrows'.map Prod.fst := by
            rcases List.mem_cons.mp hv₀_in_f with h | h
            · exact absurd h hv₀_ne_u₀
            · exact h
          have hu₀_in_s : u₀ ∈ ((u₀, v₀) :: arrows').map Prod.snd :=
            (hbal u₀).mp List.mem_cons_self
          have hu₀_in_s' : u₀ ∈ arrows'.map Prod.snd := by
            rcases List.mem_cons.mp hu₀_in_s with h | h
            · exact absurd h huv
            · exact h
          have hne' : arrows' ≠ [] := fun hnil => by simp [hnil] at hv₀_in_f'
          have havoid' : ∀ e ∈ arrows', e.1 ≠ p₀ ∧ e.2 ≠ p₀ := fun e he =>
            havoid e (List.mem_cons_of_mem _ he)
          have hsrc' : ∀ x : ℝ × ℝ, (x ∈ arrows'.map Prod.fst ∧ x ∉ arrows'.map Prod.snd) ↔ x = v₀ := by
            intro x
            constructor
            · rintro ⟨hxf', hxs'⟩
              have hxs : x ∈ v₀ :: arrows'.map Prod.snd :=
                (hbal x).mp (List.mem_cons_of_mem _ hxf')
              rcases List.mem_cons.mp hxs with h | h
              · exact h
              · exact absurd h hxs'
            · rintro rfl; exact ⟨hv₀_in_f', hv₀_not_s'⟩
          have hsnk' : ∀ x : ℝ × ℝ, (x ∈ arrows'.map Prod.snd ∧ x ∉ arrows'.map Prod.fst) ↔ x = u₀ := by
            intro x
            constructor
            · rintro ⟨hxs', hxf'⟩
              have hxf : x ∈ u₀ :: arrows'.map Prod.fst :=
                (hbal x).mpr (List.mem_cons_of_mem _ hxs')
              rcases List.mem_cons.mp hxf with h | h
              · exact h
              · exact absurd h hxf'
            · rintro rfl; exact ⟨hu₀_in_s', hu₀_not_f'⟩
          obtain ⟨us, rem, h2, hnodup, hp₀_us, hus0, husL, _, hperm', _⟩ :=
            hPathStrong arrows'.length p₀ arrows' rfl hne' hnf' hns' havoid' v₀ u₀ hsrc' hsnk'
          have hus_ne : us ≠ [] := by intro h; simp [h] at h2
          refine ⟨us, rem, hus_ne, hnodup, hp₀_us, ?_⟩
          rw [hCycEqChain us (by omega), husL, hus0, List.append_assoc]
          have hcons_perm : ((u₀, v₀) :: (chainEdges2D us ++ rem)).Perm
              (chainEdges2D us ++ ((u₀, v₀) :: rem)) := by
            simpa using (List.perm_middle (l₁ := chainEdges2D us) (l₂ := rem) (a := (u₀, v₀))).symm
          exact (List.Perm.cons (u₀, v₀) hperm').trans hcons_perm
    · intro u_start w_end hsrc hsnk
      obtain ⟨us, rem, h2, hnodup, hp₀_us, _, _, _, hperm, hbal⟩ :=
        hPathStrong arrows.length p₀ arrows rfl hne hnf hns havoid u_start w_end hsrc hsnk
      exact ⟨us, rem, h2, hnodup, hp₀_us, hperm, hbal⟩

  
  
  
  let baryβ : ℝ × ℝ → ℝ × ℝ → ℝ × ℝ → ℝ × ℝ → ℝ :=
    fun a b c p => det2D (p - a) (c - a) / det2D (b - a) (c - a)
  let baryγ : ℝ × ℝ → ℝ × ℝ → ℝ × ℝ → ℝ × ℝ → ℝ :=
    fun a b c p => det2D (b - a) (p - a) / det2D (b - a) (c - a)
  let baryα : ℝ × ℝ → ℝ × ℝ → ℝ × ℝ → ℝ × ℝ → ℝ :=
    fun a b c p => 1 - baryβ a b c p - baryγ a b c p

  have hbary_rec : ∀ {a b c : ℝ × ℝ}, 0 < det2D (b - a) (c - a) → ∀ p : ℝ × ℝ,
      baryα a b c p • a + baryβ a b c p • b + baryγ a b c p • c = p := by
    clear hPosConf hCont hAff hGraphSplit
    intro a b c hD p
    have hD_ne : det2D (b - a) (c - a) ≠ 0 := ne_of_gt hD
    have h1 : (1 - det2D (p - a) (c - a) / det2D (b - a) (c - a) -
        det2D (b - a) (p - a) / det2D (b - a) (c - a)) * a.1 +
        (det2D (p - a) (c - a) / det2D (b - a) (c - a)) * b.1 +
        (det2D (b - a) (p - a) / det2D (b - a) (c - a)) * c.1 = p.1 := by
      have hmul : ((1 - det2D (p - a) (c - a) / det2D (b - a) (c - a) -
          det2D (b - a) (p - a) / det2D (b - a) (c - a)) * a.1 +
          (det2D (p - a) (c - a) / det2D (b - a) (c - a)) * b.1 +
          (det2D (b - a) (p - a) / det2D (b - a) (c - a)) * c.1) * det2D (b - a) (c - a) =
          p.1 * det2D (b - a) (c - a) := by
        calc ((1 - det2D (p - a) (c - a) / det2D (b - a) (c - a) -
              det2D (b - a) (p - a) / det2D (b - a) (c - a)) * a.1 +
              (det2D (p - a) (c - a) / det2D (b - a) (c - a)) * b.1 +
              (det2D (b - a) (p - a) / det2D (b - a) (c - a)) * c.1) * det2D (b - a) (c - a)
            = (det2D (b - a) (c - a) - det2D (p - a) (c - a) - det2D (b - a) (p - a)) * a.1 +
              det2D (p - a) (c - a) * b.1 + det2D (b - a) (p - a) * c.1 := by
                field_simp [hD_ne]
          _ = p.1 * det2D (b - a) (c - a) := by
                dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
      exact mul_right_cancel₀ hD_ne hmul
    have h2 : (1 - det2D (p - a) (c - a) / det2D (b - a) (c - a) -
        det2D (b - a) (p - a) / det2D (b - a) (c - a)) * a.2 +
        (det2D (p - a) (c - a) / det2D (b - a) (c - a)) * b.2 +
        (det2D (b - a) (p - a) / det2D (b - a) (c - a)) * c.2 = p.2 := by
      have hmul : ((1 - det2D (p - a) (c - a) / det2D (b - a) (c - a) -
          det2D (b - a) (p - a) / det2D (b - a) (c - a)) * a.2 +
          (det2D (p - a) (c - a) / det2D (b - a) (c - a)) * b.2 +
          (det2D (b - a) (p - a) / det2D (b - a) (c - a)) * c.2) * det2D (b - a) (c - a) =
          p.2 * det2D (b - a) (c - a) := by
        calc ((1 - det2D (p - a) (c - a) / det2D (b - a) (c - a) -
              det2D (b - a) (p - a) / det2D (b - a) (c - a)) * a.2 +
              (det2D (p - a) (c - a) / det2D (b - a) (c - a)) * b.2 +
              (det2D (b - a) (p - a) / det2D (b - a) (c - a)) * c.2) * det2D (b - a) (c - a)
            = (det2D (b - a) (c - a) - det2D (p - a) (c - a) - det2D (b - a) (p - a)) * a.2 +
              det2D (p - a) (c - a) * b.2 + det2D (b - a) (p - a) * c.2 := by
                field_simp [hD_ne]
          _ = p.2 * det2D (b - a) (c - a) := by
                dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
      exact mul_right_cancel₀ hD_ne hmul
    ext
    · simpa [baryα, baryβ, baryγ, smul_eq_mul] using h1
    · simpa [baryα, baryβ, baryγ, smul_eq_mul] using h2

  have hbary_uniq : ∀ {a b c : ℝ × ℝ}, 0 < det2D (b - a) (c - a) →
      ∀ {α β γ : ℝ} {p : ℝ × ℝ}, α + β + γ = 1 → α • a + β • b + γ • c = p →
        α = baryα a b c p ∧ β = baryβ a b c p ∧ γ = baryγ a b c p := by
    clear hPosConf hCont hAff hGraphSplit
    intro a b c hD α β γ p hsum hp
    have hD_ne : det2D (b - a) (c - a) ≠ 0 := ne_of_gt hD
    have hp1 : α * a.1 + β * b.1 + γ * c.1 = p.1 := by
      simpa [Prod.fst_add, Prod.smul_fst, smul_eq_mul] using congr_arg Prod.fst hp
    have hp2 : α * a.2 + β * b.2 + γ * c.2 = p.2 := by
      simpa [Prod.snd_add, Prod.smul_snd, smul_eq_mul] using congr_arg Prod.snd hp
    have hα_eq : α = 1 - β - γ := by linarith
    have hβ : β = baryβ a b c p := by
      dsimp only [baryβ]
      rw [eq_div_iff hD_ne]
      dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]
      rw [← hp1, ← hp2, hα_eq]; ring
    have hγ : γ = baryγ a b c p := by
      dsimp only [baryγ]
      rw [eq_div_iff hD_ne]
      dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]
      rw [← hp1, ← hp2, hα_eq]; ring
    exact ⟨by dsimp only [baryα]; linarith, hβ, hγ⟩

  have hbary_aff : ∀ {a b c : ℝ × ℝ}, 0 < det2D (b - a) (c - a) →
      ∀ {s t : ℝ}, s + t = 1 → ∀ p q : ℝ × ℝ,
        baryα a b c (s • p + t • q) = s * baryα a b c p + t * baryα a b c q ∧
        baryβ a b c (s • p + t • q) = s * baryβ a b c p + t * baryβ a b c q ∧
        baryγ a b c (s • p + t • q) = s * baryγ a b c p + t * baryγ a b c q := by
    clear hPosConf hCont hAff hGraphSplit
    intro a b c hD s t hst p q
    have hsum : (s * baryα a b c p + t * baryα a b c q) +
        (s * baryβ a b c p + t * baryβ a b c q) +
        (s * baryγ a b c p + t * baryγ a b c q) = 1 := by
      dsimp only [baryα]; linear_combination hst
    have hvec : (s * baryα a b c p + t * baryα a b c q) • a +
        (s * baryβ a b c p + t * baryβ a b c q) • b +
        (s * baryγ a b c p + t * baryγ a b c q) • c = s • p + t • q := by
      calc (s * baryα a b c p + t * baryα a b c q) • a +
            (s * baryβ a b c p + t * baryβ a b c q) • b +
            (s * baryγ a b c p + t * baryγ a b c q) • c
          = s • (baryα a b c p • a + baryβ a b c p • b + baryγ a b c p • c) +
            t • (baryα a b c q • a + baryβ a b c q • b + baryγ a b c q • c) := by module
        _ = s • p + t • q := by rw [hbary_rec hD p, hbary_rec hD q]
    obtain ⟨h1, h2, h3⟩ := hbary_uniq hD hsum hvec
    exact ⟨h1.symm, h2.symm, h3.symm⟩

  have hbary_verts : ∀ {a b c : ℝ × ℝ}, 0 < det2D (b - a) (c - a) →
      (baryα a b c a = 1 ∧ baryβ a b c a = 0 ∧ baryγ a b c a = 0) ∧
      (baryα a b c b = 0 ∧ baryβ a b c b = 1 ∧ baryγ a b c b = 0) ∧
      (baryα a b c c = 0 ∧ baryβ a b c c = 0 ∧ baryγ a b c c = 1) := by
    clear hPosConf hCont hAff hGraphSplit
    intro a b c hD
    obtain ⟨ha1, ha2, ha3⟩ := hbary_uniq hD (α := 1) (β := 0) (γ := 0) (p := a) (by ring) (by simp)
    obtain ⟨hb1, hb2, hb3⟩ := hbary_uniq hD (α := 0) (β := 1) (γ := 0) (p := b) (by ring) (by simp)
    obtain ⟨hc1, hc2, hc3⟩ := hbary_uniq hD (α := 0) (β := 0) (γ := 1) (p := c) (by ring) (by simp)
    exact ⟨⟨ha1.symm, ha2.symm, ha3.symm⟩, ⟨hb1.symm, hb2.symm, hb3.symm⟩, ⟨hc1.symm, hc2.symm, hc3.symm⟩⟩

  have htriHull_iff : ∀ {a b c : ℝ × ℝ}, 0 < det2D (b - a) (c - a) → ∀ p : ℝ × ℝ,
      p ∈ triHull2D (a, b, c) ↔ 0 ≤ baryα a b c p ∧ 0 ≤ baryβ a b c p ∧ 0 ≤ baryγ a b c p := by
    clear hPosConf hCont hAff hGraphSplit
    intro a b c hD p
    obtain ⟨ha, hb, hc⟩ := hbary_verts hD
    constructor
    · have hconv : Convex ℝ {q : ℝ × ℝ | 0 ≤ baryα a b c q ∧ 0 ≤ baryβ a b c q ∧ 0 ≤ baryγ a b c q} := by
        intro x hx y hy s t hs ht hst
        obtain ⟨h1, h2, h3⟩ := hbary_aff hD hst x y
        exact ⟨by rw [h1]; nlinarith [hx.1, hy.1],
               by rw [h2]; nlinarith [hx.2.1, hy.2.1],
               by rw [h3]; nlinarith [hx.2.2, hy.2.2]⟩
      have hsub : ({a, b, c} : Set (ℝ × ℝ)) ⊆
          {q : ℝ × ℝ | 0 ≤ baryα a b c q ∧ 0 ≤ baryβ a b c q ∧ 0 ≤ baryγ a b c q} := by
        rintro q (rfl | rfl | rfl)
        · exact ⟨by linarith [ha.1], by linarith [ha.2.1], by linarith [ha.2.2]⟩
        · exact ⟨by linarith [hb.1], by linarith [hb.2.1], by linarith [hb.2.2]⟩
        · exact ⟨by linarith [hc.1], by linarith [hc.2.1], by linarith [hc.2.2]⟩
      exact fun hp => convexHull_min hsub hconv hp
    · rintro ⟨hα, hβ, hγ⟩
      have hrec := (hbary_rec hD p).symm
      have hsum : baryα a b c p + (baryβ a b c p + baryγ a b c p) = 1 := by
        dsimp only [baryα]; ring
      have ha_mem : a ∈ triHull2D (a, b, c) := subset_convexHull ℝ _ (by simp)
      have hb_mem : b ∈ triHull2D (a, b, c) := subset_convexHull ℝ _ (by simp)
      have hc_mem : c ∈ triHull2D (a, b, c) := subset_convexHull ℝ _ (by simp)
      rcases eq_or_lt_of_le (add_nonneg hβ hγ) with hzero | hpos
      · have hβ0 : baryβ a b c p = 0 := by linarith
        have hγ0 : baryγ a b c p = 0 := by linarith
        have hα1 : baryα a b c p = 1 := by linarith
        have hp_a : p = a := by
          calc p = baryα a b c p • a + baryβ a b c p • b + baryγ a b c p • c := hrec
            _ = a := by rw [hα1, hβ0, hγ0]; simp
        rw [hp_a]; exact ha_mem
      · let s := baryβ a b c p + baryγ a b c p
        have hs_ne : s ≠ 0 := ne_of_gt hpos
        let q := (baryβ a b c p / s) • b + (baryγ a b c p / s) • c
        have hq_mem : q ∈ triHull2D (a, b, c) :=
          (convex_convexHull ℝ _) hb_mem hc_mem (div_nonneg hβ (le_of_lt hpos))
            (div_nonneg hγ (le_of_lt hpos)) (by dsimp only [s]; field_simp [hs_ne])
        have hp_eq : p = baryα a b c p • a + s • q := by
          calc p = baryα a b c p • a + baryβ a b c p • b + baryγ a b c p • c := hrec
            _ = baryα a b c p • a + s • q := by
                dsimp only [q]
                rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hs_ne,
                  mul_div_cancel₀ _ hs_ne, add_assoc]
        rw [hp_eq]
        exact (convex_convexHull ℝ _) ha_mem hq_mem hα (le_of_lt hpos) hsum

  have hseg_bary : ∀ {a b c : ℝ × ℝ}, 0 < det2D (b - a) (c - a) → ∀ p : ℝ × ℝ,
      (p ∈ segment ℝ a b ↔ 0 ≤ baryα a b c p ∧ 0 ≤ baryβ a b c p ∧ baryγ a b c p = 0) ∧
      (p ∈ segment ℝ b c ↔ baryα a b c p = 0 ∧ 0 ≤ baryβ a b c p ∧ 0 ≤ baryγ a b c p) ∧
      (p ∈ segment ℝ c a ↔ 0 ≤ baryα a b c p ∧ baryβ a b c p = 0 ∧ 0 ≤ baryγ a b c p) := by
    clear hPosConf hCont hAff hGraphSplit
    intro a b c hD p
    refine ⟨?_, ?_, ?_⟩
    · rw [segment_eq_image]
      constructor
      · rintro ⟨t, ⟨ht0, ht1⟩, hpt⟩
        obtain ⟨h1, h2, h3⟩ := hbary_uniq hD (α := 1 - t) (β := t) (γ := 0) (p := p) (by ring)
          (by simpa using hpt)
        exact ⟨by linarith, by linarith, h3.symm⟩
      · rintro ⟨hα, hβ, hγ⟩
        refine ⟨baryβ a b c p, ⟨hβ, by dsimp only [baryα] at hα; linarith⟩, ?_⟩
        have hα_eq : 1 - baryβ a b c p = baryα a b c p := by dsimp only [baryα]; linarith
        calc (1 - baryβ a b c p) • a + baryβ a b c p • b
            = baryα a b c p • a + baryβ a b c p • b + baryγ a b c p • c := by
                rw [hα_eq, hγ, zero_smul, add_zero]
          _ = p := hbary_rec hD p
    · rw [segment_eq_image]
      constructor
      · rintro ⟨t, ⟨ht0, ht1⟩, hpt⟩
        obtain ⟨h1, h2, h3⟩ := hbary_uniq hD (α := 0) (β := 1 - t) (γ := t) (p := p) (by ring)
          (by simpa [add_assoc] using hpt)
        exact ⟨h1.symm, by linarith, by linarith⟩
      · rintro ⟨hα, hβ, hγ⟩
        refine ⟨baryγ a b c p, ⟨hγ, by dsimp only [baryα] at hα; linarith⟩, ?_⟩
        have hβ_eq : 1 - baryγ a b c p = baryβ a b c p := by dsimp only [baryα] at hα; linarith
        calc (1 - baryγ a b c p) • b + baryγ a b c p • c
            = baryα a b c p • a + baryβ a b c p • b + baryγ a b c p • c := by
                rw [hβ_eq, hα, zero_smul, zero_add]
          _ = p := hbary_rec hD p
    · rw [segment_eq_image]
      constructor
      · rintro ⟨t, ⟨ht0, ht1⟩, hpt⟩
        obtain ⟨h1, h2, h3⟩ := hbary_uniq hD (α := t) (β := 0) (γ := 1 - t) (p := p) (by ring)
          (by dsimp only at hpt; rw [← hpt]; module)
        exact ⟨by linarith, h2.symm, by linarith⟩
      · rintro ⟨hα, hβ, hγ⟩
        refine ⟨baryα a b c p, ⟨hα, by dsimp only [baryα]; linarith⟩, ?_⟩
        have hγ_eq : 1 - baryα a b c p = baryγ a b c p := by dsimp only [baryα]; linarith
        calc (1 - baryα a b c p) • c + baryα a b c p • a
            = baryα a b c p • a + baryβ a b c p • b + baryγ a b c p • c := by
                rw [hγ_eq, hβ, zero_smul]; module
          _ = p := hbary_rec hD p

  have htriInt_iff : ∀ {a b c : ℝ × ℝ}, 0 < det2D (b - a) (c - a) → ∀ p : ℝ × ℝ,
      p ∈ triInt2D (a, b, c) ↔ 0 < baryα a b c p ∧ 0 < baryβ a b c p ∧ 0 < baryγ a b c p := by
    clear hPosConf hCont hAff hGraphSplit
    intro a b c hD p
    obtain ⟨hs1, hs2, hs3⟩ := hseg_bary hD p
    simp only [triInt2D, triEdges2D, Set.mem_sdiff, Set.mem_union, htriHull_iff hD p, hs1, hs2, hs3]
    constructor
    · rintro ⟨⟨hα, hβ, hγ⟩, hnot⟩
      have hα_ne : baryα a b c p ≠ 0 := fun h0 => hnot (Or.inl (Or.inr ⟨h0, hβ, hγ⟩))
      have hβ_ne : baryβ a b c p ≠ 0 := fun h0 => hnot (Or.inr ⟨hα, h0, hγ⟩)
      have hγ_ne : baryγ a b c p ≠ 0 := fun h0 => hnot (Or.inl (Or.inl ⟨hα, hβ, h0⟩))
      exact ⟨lt_of_le_of_ne hα hα_ne.symm, lt_of_le_of_ne hβ hβ_ne.symm, lt_of_le_of_ne hγ hγ_ne.symm⟩
    · rintro ⟨hα, hβ, hγ⟩
      refine ⟨⟨le_of_lt hα, le_of_lt hβ, le_of_lt hγ⟩, ?_⟩
      rintro ((⟨_, _, hγ0⟩ | ⟨hα0, _, _⟩) | ⟨_, hβ0, _⟩) <;> linarith

  have htriInt_open : ∀ {a b c : ℝ × ℝ}, 0 < det2D (b - a) (c - a) →
      IsOpen (triInt2D (a, b, c)) := by
    clear hPosConf hCont hAff hGraphSplit
    intro a b c hD
    have hcontβ : Continuous (baryβ a b c) := by
      dsimp only [baryβ, det2D, Prod.fst_sub, Prod.snd_sub]; fun_prop
    have hcontγ : Continuous (baryγ a b c) := by
      dsimp only [baryγ, det2D, Prod.fst_sub, Prod.snd_sub]; fun_prop
    have hcontα : Continuous (baryα a b c) :=
      (continuous_const.sub hcontβ).sub hcontγ
    have heq : triInt2D (a, b, c) =
        {p | 0 < baryα a b c p} ∩ {p | 0 < baryβ a b c p} ∩ {p | 0 < baryγ a b c p} := by
      ext p
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, htriInt_iff hD p]
      tauto
    rw [heq]
    exact ((isOpen_lt continuous_const hcontα).inter (isOpen_lt continuous_const hcontβ)).inter
      (isOpen_lt continuous_const hcontγ)

  
  
  
  have hConeBall : ∀ (p₀ : ℝ × ℝ) (cs : List (ℝ × ℝ)),
      cs ≠ [] →
      (∀ i : Fin cs.length,
        0 < det2D (cs[i.val]'i.isLt - p₀)
                  (cs[(i.val + 1) % cs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) - p₀)) →
      3 ≤ cs.length ∧
      ∃ r : ℝ, 0 < r ∧
        Metric.ball p₀ r ⊆
          ⋃ i : Fin cs.length,
            triHull2D (p₀, cs[i.val]'i.isLt,
              cs[(i.val + 1) % cs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) := by
    clear hPosConf hCont hAff hGraphSplit hbary_rec hbary_aff hbary_verts hseg_bary htriInt_iff htriInt_open
    intro p₀ cs hcs_ne hdet
    have hm_pos : 0 < cs.length := List.length_pos_iff.mpr hcs_ne
    have hm_ge3 : 3 ≤ cs.length := by
      by_contra hlt
      have hcases : cs.length = 1 ∨ cs.length = 2 := by omega
      rcases hcases with hm1 | hm2
      · have h0 := hdet ⟨0, by omega⟩
        have hmod : (0 + 1) % cs.length = 0 := by rw [hm1]
        dsimp only at h0
        simp only [hmod] at h0
        dsimp only [det2D] at h0
        linarith
      · have h0 := hdet ⟨0, by omega⟩
        have h1 := hdet ⟨1, by omega⟩
        have hm0 : (0 + 1) % cs.length = 1 := by rw [hm2]
        have hm1 : (1 + 1) % cs.length = 0 := by rw [hm2]
        dsimp only at h0 h1
        simp only [hm0] at h0
        simp only [hm1] at h1
        dsimp only [det2D] at h0 h1
        linarith
    let m := cs.length
    let v : ℕ → ℝ × ℝ := fun k => cs[k % m]'(Nat.mod_lt k hm_pos) - p₀
    have hv_per : ∀ k : ℕ, v (k + m) = v k := by
      intro k; dsimp only [v]; simp [Nat.add_mod_right]
    have hv_det : ∀ k : ℕ, 0 < det2D (v k) (v (k + 1)) := by
      intro k
      have hi := hdet ⟨k % m, Nat.mod_lt k hm_pos⟩
      have hmod : (k % m + 1) % m = (k + 1) % m := by simp [Nat.add_mod]
      dsimp only [v, m] at hi hmod ⊢
      simpa [hmod] using hi
    have hLagrange : ∀ w a b : ℝ × ℝ,
        dot2D w a * det2D w b - dot2D w b * det2D w a = (w.1 ^ 2 + w.2 ^ 2) * det2D a b := by
      intro w a b; dsimp only [dot2D, det2D]; ring
    have hNotAllNonneg : ∀ w' : ℝ × ℝ, w' ≠ (0, 0) → ¬ (∀ k : ℕ, 0 ≤ det2D w' (v k)) := by
      intro w' hw' hall
      have hW2 : 0 < w'.1 ^ 2 + w'.2 ^ 2 := by
        by_contra hle
        have h1 : w'.1 = 0 := by nlinarith [sq_nonneg w'.1, sq_nonneg w'.2]
        have h2 : w'.2 = 0 := by nlinarith [sq_nonneg w'.1, sq_nonneg w'.2]
        exact hw' (Prod.ext h1 h2)
      have hStrictPos_succ : ∀ k : ℕ, 0 < det2D w' (v (k + 1)) := by
        intro k
        rcases lt_or_eq_of_le (hall (k + 1)) with hpos | hzero
        · exact hpos
        · exfalso
          have hL1 := hLagrange w' (v (k + 1)) (v (k + 2))
          have hL2 := hLagrange w' (v k) (v (k + 1))
          rw [← hzero, mul_zero, sub_zero] at hL1
          rw [← hzero, mul_zero, zero_sub] at hL2
          have hRHS1 : 0 < (w'.1 ^ 2 + w'.2 ^ 2) * det2D (v (k + 1)) (v (k + 2)) :=
            mul_pos hW2 (hv_det (k + 1))
          have hRHS2 : 0 < (w'.1 ^ 2 + w'.2 ^ 2) * det2D (v k) (v (k + 1)) :=
            mul_pos hW2 (hv_det k)
          have hd2_nonneg := hall (k + 2)
          have hd0_nonneg := hall k
          have hdot_pos : 0 < dot2D w' (v (k + 1)) := by nlinarith
          nlinarith
      have hStrictPos : ∀ k : ℕ, 0 < det2D w' (v k) := by
        intro k
        cases k with
        | zero =>
          have h0eq : v 0 = v ((m - 1) + 1) := by
            have hm_eq : (m - 1) + 1 = 0 + m := by omega
            rw [hm_eq, hv_per 0]
          rw [h0eq]; exact hStrictPos_succ (m - 1)
        | succ k => exact hStrictPos_succ k
      let q : ℕ → ℝ := fun k => dot2D w' (v k) / det2D w' (v k)
      have hq_dec : ∀ k : ℕ, q (k + 1) < q k := by
        intro k
        have hd0 := hStrictPos k
        have hd1 := hStrictPos (k + 1)
        have hprod : 0 < det2D w' (v k) * det2D w' (v (k + 1)) := mul_pos hd0 hd1
        have hnum : dot2D w' (v k) * det2D w' (v (k + 1)) -
            det2D w' (v k) * dot2D w' (v (k + 1)) =
            (w'.1 ^ 2 + w'.2 ^ 2) * det2D (v k) (v (k + 1)) := by
          dsimp only [dot2D, det2D]; ring
        have hdiff : q k - q (k + 1) =
            ((w'.1 ^ 2 + w'.2 ^ 2) * det2D (v k) (v (k + 1))) /
              (det2D w' (v k) * det2D w' (v (k + 1))) := by
          dsimp only [q]
          rw [div_sub_div _ _ (ne_of_gt hd0) (ne_of_gt hd1), hnum]
        have hdiff_pos : 0 < q k - q (k + 1) := by
          rw [hdiff]; exact div_pos (mul_pos hW2 (hv_det k)) hprod
        linarith
      have hq_lt0 : ∀ r : ℕ, q (r + 1) < q 0 := by
        intro r
        induction r with
        | zero => exact hq_dec 0
        | succ r ihr => exact lt_trans (hq_dec (r + 1)) ihr
      have hqm := hq_lt0 (m - 1)
      have hm_sub : m - 1 + 1 = 0 + m := by omega
      have hqm_eq : q (m - 1 + 1) = q 0 := by
        dsimp only [q]; rw [hm_sub, hv_per 0]
      linarith
    have hSignChange : ∀ w : ℝ × ℝ, w ≠ (0, 0) →
        ∃ i : Fin m,
          det2D w (cs[i.val]'i.isLt - p₀) ≤ 0 ∧
          0 < det2D w (cs[(i.val + 1) % m]'(Nat.mod_lt _ hm_pos) - p₀) := by
      intro w hw
      have ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, det2D w (v k₀) < 0 := by
        by_contra h; exact hNotAllNonneg w hw fun k => not_lt.mp (forall_not_of_not_exists h k)
      have hnw : -w ≠ (0, 0) := by
        intro h; apply hw; ext
        · have := congr_arg Prod.fst h; dsimp at this; linarith
        · have := congr_arg Prod.snd h; dsimp at this; linarith
      have ⟨k₁, hk₁⟩ : ∃ k₁ : ℕ, det2D (-w) (v k₁) < 0 := by
        by_contra h; exact hNotAllNonneg (-w) hnw fun k => not_lt.mp (forall_not_of_not_exists h k)
      have hk₁_pos : 0 < det2D w (v k₁) := by
        dsimp only [det2D, Prod.fst_neg, Prod.snd_neg] at hk₁ ⊢; linarith
      let a₀ := k₀ % m
      let t := (k₁ % m) + m - a₀
      have hda₀ : det2D w (v a₀) ≤ 0 := by
        have : v a₀ = v k₀ := by dsimp only [v, a₀]; simp
        rw [this]; exact le_of_lt hk₀
      have hdat : 0 < det2D w (v (a₀ + t)) := by
        have hsum : a₀ + t = (k₁ % m) + m := by
          have : a₀ < m := Nat.mod_lt k₀ hm_pos
          dsimp only [t]; omega
        rw [hsum, hv_per]
        have : v (k₁ % m) = v k₁ := by dsimp only [v]; simp
        rw [this]; exact hk₁_pos
      have hex_step : ∃ j < t, det2D w (v (a₀ + j)) ≤ 0 ∧ 0 < det2D w (v (a₀ + j + 1)) := by
        by_contra hno
        have hind : ∀ j ≤ t, det2D w (v (a₀ + j)) ≤ 0 := by
          intro j hj
          induction j with
          | zero => simpa using hda₀
          | succ j ihj =>
            have hj_lt : j < t := by omega
            have hprev := ihj (le_of_lt hj_lt)
            by_contra hgt
            exact hno ⟨j, hj_lt, hprev, by simpa [Nat.add_assoc] using not_le.mp hgt⟩
        linarith [hind t le_rfl]
      obtain ⟨j, _, hj0, hj1⟩ := hex_step
      refine ⟨⟨(a₀ + j) % m, Nat.mod_lt _ hm_pos⟩, ?_, ?_⟩
      · simpa [v] using hj0
      · have hmod : ((a₀ + j) % m + 1) % m = (a₀ + j + 1) % m := by simp [Nat.add_mod]
        simpa [v, hmod] using hj1
    let radFn : Fin m → ℝ := fun i =>
      let vi := cs[i.val]'i.isLt - p₀
      let vi1 := cs[(i.val + 1) % m]'(Nat.mod_lt _ hm_pos) - p₀
      det2D vi vi1 / (4 * (|vi.1| + |vi.2| + |vi1.1| + |vi1.2| + 1))
    have hrad_pos : ∀ i : Fin m, 0 < radFn i := by
      intro i; dsimp only [radFn]; have hnum := hdet i; positivity
    let i₀ : Fin m := ⟨0, hm_pos⟩
    let r : ℝ := Finset.univ.inf' ⟨i₀, Finset.mem_univ i₀⟩ radFn
    have hr_pos : 0 < r := (Finset.lt_inf'_iff _).mpr fun i _ => hrad_pos i
    refine ⟨hm_ge3, r, hr_pos, ?_⟩
    intro z hz
    rw [Set.mem_iUnion]
    by_cases hzp : z = p₀
    · subst hzp
      exact ⟨i₀, subset_convexHull ℝ _ (by simp)⟩
    · let w := z - p₀
      have hw_ne : w ≠ (0, 0) := sub_ne_zero.mpr hzp
      obtain ⟨i, hdi_le, hdi1_pos⟩ := hSignChange w hw_ne
      refine ⟨i, ?_⟩
      let ci := cs[i.val]'i.isLt
      let ci1 := cs[(i.val + 1) % m]'(Nat.mod_lt _ hm_pos)
      let vi := ci - p₀
      let vi1 := ci1 - p₀
      have hDi : 0 < det2D vi vi1 := hdet i
      have hDi_ne : det2D vi vi1 ≠ 0 := ne_of_gt hDi
      have hr_le : r ≤ radFn i := Finset.inf'_le radFn (Finset.mem_univ i)
      have hdist : dist z p₀ < r := Metric.mem_ball.mp hz
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hdist
      have hw1 : |w.1| ≤ r := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hdist)
      have hw2 : |w.2| ≤ r := le_of_lt (lt_of_le_of_lt (le_max_right _ _) hdist)
      have hdet_bound : ∀ u : ℝ × ℝ, |det2D w u| ≤ r * (|u.1| + |u.2|) := by
        intro u; dsimp only [det2D]
        calc |w.1 * u.2 - w.2 * u.1|
            ≤ |w.1 * u.2| + |w.2 * u.1| := abs_sub _ _
          _ = |w.1| * |u.2| + |w.2| * |u.1| := by rw [abs_mul, abs_mul]
          _ ≤ r * |u.2| + r * |u.1| :=
              add_le_add (mul_le_mul_of_nonneg_right hw1 (abs_nonneg _))
                (mul_le_mul_of_nonneg_right hw2 (abs_nonneg _))
          _ = r * (|u.1| + |u.2|) := by ring
      have hbi1 : det2D w vi1 ≤ r * (|vi1.1| + |vi1.2|) :=
        le_trans (le_abs_self _) (hdet_bound vi1)
      have hbi : -det2D w vi ≤ r * (|vi.1| + |vi.2|) :=
        le_trans (neg_le_abs _) (hdet_bound vi)
      let α := det2D w vi1 / det2D vi vi1
      let β := -det2D w vi / det2D vi vi1
      have hα_nonneg : 0 ≤ α := div_nonneg (le_of_lt hdi1_pos) (le_of_lt hDi)
      have hβ_nonneg : 0 ≤ β := div_nonneg (by linarith) (le_of_lt hDi)
      have hdenom_pos : 0 < 4 * (|vi.1| + |vi.2| + |vi1.1| + |vi1.2| + 1) := by positivity
      have hr_mul : r * (|vi.1| + |vi.2| + |vi1.1| + |vi1.2|) ≤ det2D vi vi1 / 4 := by
        have hr1 : r * (4 * (|vi.1| + |vi.2| + |vi1.1| + |vi1.2| + 1)) ≤ det2D vi vi1 := by
          have := mul_le_mul_of_nonneg_right hr_le (le_of_lt hdenom_pos)
          dsimp only [radFn, vi, vi1, ci, ci1] at this
          rwa [div_mul_cancel₀ _ (ne_of_gt hdenom_pos)] at this
        nlinarith [le_of_lt hr_pos]
      have hαβ_le : α + β ≤ 1 / 4 := by
        dsimp only [α, β]
        rw [← add_div, div_le_iff₀ hDi]
        linarith
      have h1αβ_nonneg : 0 ≤ 1 - α - β := by linarith
      have hz1 : (1 - α - β) * p₀.1 + α * ci.1 + β * ci1.1 = z.1 := by
        have hmul : ((1 - α - β) * p₀.1 + α * ci.1 + β * ci1.1) * det2D vi vi1 =
            z.1 * det2D vi vi1 := by
          calc ((1 - α - β) * p₀.1 + α * ci.1 + β * ci1.1) * det2D vi vi1
              = (det2D vi vi1 - det2D w vi1 + det2D w vi) * p₀.1 +
                det2D w vi1 * ci.1 - det2D w vi * ci1.1 := by
                  dsimp only [α, β]; field_simp [hDi_ne]; ring
            _ = z.1 * det2D vi vi1 := by
                  dsimp only [vi, vi1, w, det2D, Prod.fst_sub, Prod.snd_sub]; ring
        exact mul_right_cancel₀ hDi_ne hmul
      have hz2 : (1 - α - β) * p₀.2 + α * ci.2 + β * ci1.2 = z.2 := by
        have hmul : ((1 - α - β) * p₀.2 + α * ci.2 + β * ci1.2) * det2D vi vi1 =
            z.2 * det2D vi vi1 := by
          calc ((1 - α - β) * p₀.2 + α * ci.2 + β * ci1.2) * det2D vi vi1
              = (det2D vi vi1 - det2D w vi1 + det2D w vi) * p₀.2 +
                det2D w vi1 * ci.2 - det2D w vi * ci1.2 := by
                  dsimp only [α, β]; field_simp [hDi_ne]; ring
            _ = z.2 * det2D vi vi1 := by
                  dsimp only [vi, vi1, w, det2D, Prod.fst_sub, Prod.snd_sub]; ring
        exact mul_right_cancel₀ hDi_ne hmul
      have hz_eq : (1 - α - β) • p₀ + α • ci + β • ci1 = z := by
        ext
        · simpa [smul_eq_mul] using hz1
        · simpa [smul_eq_mul] using hz2
      obtain ⟨hb0, hb1, hb2⟩ := hbary_uniq hDi (α := 1 - α - β) (β := α) (γ := β) (p := z) (by ring) hz_eq
      rw [htriHull_iff hDi z]
      exact ⟨hb0 ▸ h1αβ_nonneg, hb1 ▸ hα_nonneg, hb2 ▸ hβ_nonneg⟩

  have hOpenIntRayAndOverlap : ∀ {a b c : ℝ × ℝ},
      0 < det2D (b - a) (c - a) →
      (∀ r : ℝ, 0 < r → ∃ q ∈ Metric.ball a r, q ∈ triInt2D (a, b, c)) ∧
      (∀ T' : Tri2D, 0 < det2D (T'.2.1 - T'.1) (T'.2.2 - T'.1) →
        ∀ q ∈ triInt2D (a, b, c), q ∈ triHull2D T' →
          ¬ Disjoint (triInt2D (a, b, c)) (triInt2D T')) := by
    clear hPosConf hCont hAff hGraphSplit hConeBall hbary_rec hbary_verts hseg_bary
    intro a b c hD
    refine ⟨?_, ?_⟩
    · intro r hr
      let S : ℝ := |b.1 - a.1| + |b.2 - a.2| + |c.1 - a.1| + |c.2 - a.2| + 1
      have hS_pos : 0 < S := by dsimp only [S]; positivity
      let ε : ℝ := min (1 / 4) (r / (2 * S))
      have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hr (by linarith))
      have hε_le1 : ε ≤ 1 / 4 := min_le_left _ _
      have hε_le2 : ε ≤ r / (2 * S) := min_le_right _ _
      let q : ℝ × ℝ := (1 - 2 * ε) • a + ε • b + ε • c
      refine ⟨q, ?_, ?_⟩
      · rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        have hq1 : q.1 - a.1 = ε * ((b.1 - a.1) + (c.1 - a.1)) := by
          dsimp only [q]; simp [smul_eq_mul]; ring
        have hq2 : q.2 - a.2 = ε * ((b.2 - a.2) + (c.2 - a.2)) := by
          dsimp only [q]; simp [smul_eq_mul]; ring
        have hεS : ε * S < r := by
          have := mul_le_mul_of_nonneg_right hε_le2 (by positivity : 0 ≤ 2 * S)
          rw [div_mul_cancel₀ _ (by positivity)] at this
          linarith [mul_pos hε_pos hS_pos]
        have hb1 : |q.1 - a.1| < r := by
          rw [hq1, abs_mul, abs_of_pos hε_pos]
          have hle : |(b.1 - a.1) + (c.1 - a.1)| ≤ S := by
            dsimp only [S]
            linarith [abs_add_le (b.1 - a.1) (c.1 - a.1), abs_nonneg (b.2 - a.2), abs_nonneg (c.2 - a.2)]
          exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle (le_of_lt hε_pos)) hεS
        have hb2 : |q.2 - a.2| < r := by
          rw [hq2, abs_mul, abs_of_pos hε_pos]
          have hle : |(b.2 - a.2) + (c.2 - a.2)| ≤ S := by
            dsimp only [S]
            linarith [abs_add_le (b.2 - a.2) (c.2 - a.2), abs_nonneg (b.1 - a.1), abs_nonneg (c.1 - a.1)]
          exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle (le_of_lt hε_pos)) hεS
        exact max_lt hb1 hb2
      · obtain ⟨h1, h2, h3⟩ := hbary_uniq hD (α := 1 - 2 * ε) (β := ε) (γ := ε) (p := q) (by ring) rfl
        rw [htriInt_iff hD q, ← h1, ← h2, ← h3]
        exact ⟨by linarith, hε_pos, hε_pos⟩
    · rintro ⟨a', b', c'⟩ hD' q hq_int hq_hull
      dsimp only at hD'
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp (htriInt_open hD) q hq_int
      let g : ℝ × ℝ := (1 / 3 : ℝ) • a' + (1 / 3 : ℝ) • b' + (1 / 3 : ℝ) • c'
      have hd_nonneg : 0 ≤ dist g q := dist_nonneg
      let t : ℝ := min (1 / 2) (δ / (2 * (dist g q + 1)))
      have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hδ_pos (by linarith))
      have ht_le1 : t ≤ 1 / 2 := min_le_left _ _
      have ht_le2 : t ≤ δ / (2 * (dist g q + 1)) := min_le_right _ _
      let qt : ℝ × ℝ := (1 - t) • q + t • g
      rw [Set.not_disjoint_iff]
      refine ⟨qt, ?_, ?_⟩
      · apply hball
        rw [Metric.mem_ball]
        have hqt_sub : qt - q = t • (g - q) := by dsimp only [qt]; module
        rw [dist_eq_norm, hqt_sub, norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos), ← dist_eq_norm]
        have ht_mul : t * (2 * (dist g q + 1)) ≤ δ := by
          have := mul_le_mul_of_nonneg_right ht_le2 (by linarith : 0 ≤ 2 * (dist g q + 1))
          rwa [div_mul_cancel₀ _ (by linarith)] at this
        nlinarith
      · obtain ⟨hqα, hqβ, hqγ⟩ := (htriHull_iff hD' q).mp hq_hull
        obtain ⟨hg1, hg2, hg3⟩ := hbary_uniq hD' (α := 1 / 3) (β := 1 / 3) (γ := 1 / 3) (p := g) (by ring) rfl
        obtain ⟨ha1, ha2, ha3⟩ := hbary_aff hD' (s := 1 - t) (t := t) (by ring) q g
        rw [htriInt_iff hD' qt, ha1, ha2, ha3, ← hg1, ← hg2, ← hg3]
        exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

  
  
  
  obtain ⟨hNe, hNodup, hDet, hDisjInt, hConf, hCover⟩ := hPosConf
  let rot2D : Tri2D → Tri2D := fun T => (T.2.1, T.2.2, T.1)
  have hrot_props : ∀ T : Tri2D,
      det2D ((rot2D T).2.1 - (rot2D T).1) ((rot2D T).2.2 - (rot2D T).1) =
        det2D (T.2.1 - T.1) (T.2.2 - T.1) ∧
      tri2Verts (rot2D T) = tri2Verts T ∧
      triHull2D (rot2D T) = triHull2D T ∧
      triInt2D (rot2D T) = triInt2D T := by
    clear hCont hAff hGraphSplit hConeBall hOpenIntRayAndOverlap
    intro T
    have hv : tri2Verts (rot2D T) = tri2Verts T := by
      ext x; simp [tri2Verts, rot2D]; tauto
    have hh : triHull2D (rot2D T) = triHull2D T := by
      dsimp only [triHull2D, tri2Verts] at hv ⊢; rw [hv]
    have he : triEdges2D (rot2D T) = triEdges2D T := by
      ext x; simp [triEdges2D, rot2D]; tauto
    exact ⟨by dsimp only [rot2D, det2D, Prod.fst_sub, Prod.snd_sub]; ring,
      hv, hh, by simp [triInt2D, hh, he]⟩

  have hDetVertsNe : ∀ {a b c : ℝ × ℝ}, 0 < det2D (b - a) (c - a) →
      a ≠ b ∧ b ≠ c ∧ c ≠ a := by
    intro a b c hD
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl; simp [det2D] at hD
    · rintro rfl; dsimp [det2D] at hD; linarith
    · rintro rfl; simp [det2D] at hD

  have hRotChainProps : ∀ {T T' : Tri2D}, T ∈ uTris →
      (T' = T ∨ T' = rot2D T ∨ T' = rot2D (rot2D T)) →
      0 < det2D (T'.2.1 - T'.1) (T'.2.2 - T'.1) ∧
      tri2Verts T' = tri2Verts T ∧
      triHull2D T' = triHull2D T ∧
      triInt2D T' = triInt2D T := by
    intro T T' hT hch
    have hD := hDet T hT
    obtain ⟨hd1, hv1, hh1, hi1⟩ := hrot_props T
    obtain ⟨hd2, hv2, hh2, hi2⟩ := hrot_props (rot2D T)
    rcases hch with rfl | rfl | rfl
    · exact ⟨hD, rfl, rfl, rfl⟩
    · exact ⟨hd1.symm ▸ hD, hv1, hh1, hi1⟩
    · exact ⟨(hd2.trans hd1).symm ▸ hD, hv2.trans hv1, hh2.trans hh1, hi2.trans hi1⟩

  have hTriSubSq : ∀ T ∈ uTris, triHull2D T ⊆ closedSquare2 1 := by
    intro T hT p hp; rw [hCover]; exact ⟨T, hT, hp⟩

  let bdrySq : Set (ℝ × ℝ) := {p : ℝ × ℝ | p ∈ closedSquare2 1 ∧ max (|p.1|) (|p.2|) = 1}

  
  have hStage2 :
      (triDirEdges uTris).Nodup ∧
      (∀ e ∈ triDirEdges uTris,
        (e.2, e.1) ∉ triDirEdges uTris ↔ segment ℝ e.1 e.2 ⊆ bdrySq) ∧
      {p : ℝ × ℝ | ∃ e ∈ triDirEdges uTris,
        (e.2, e.1) ∉ triDirEdges uTris ∧ p ∈ segment ℝ e.1 e.2} = bdrySq ∧
      (∀ p₀ : ℝ × ℝ, (∃ T₀ ∈ uTris, p₀ ∈ tri2Verts T₀) →
        max (|p₀.1|) (|p₀.2|) = 1 →
        (∃! u : ℝ × ℝ, (p₀, u) ∈ triDirEdges uTris ∧ (u, p₀) ∉ triDirEdges uTris) ∧
        (∃! w : ℝ × ℝ, (w, p₀) ∈ triDirEdges uTris ∧ (p₀, w) ∉ triDirEdges uTris)) := by
    clear hCont hAff hGraphSplit hConeBall hOpenIntRayAndOverlap htriInt_open

    have hsubHull_pos : ∀ {a b c : ℝ × ℝ}, 0 < det2D (b - a) (c - a) →
        ∀ {W : Set (ℝ × ℝ)}, W ⊆ ({a, b, c} : Set (ℝ × ℝ)) →
        ∀ {p : ℝ × ℝ}, p ∈ convexHull ℝ W →
          (0 < baryα a b c p → a ∈ W) ∧ (0 < baryβ a b c p → b ∈ W) := by
      intro a b c hD W hW p hp
      obtain ⟨ha, hb, hc⟩ := hbary_verts hD
      refine ⟨?_, ?_⟩
      · intro hα_pos
        by_contra ha_not
        have hconv0 : Convex ℝ {q : ℝ × ℝ | baryα a b c q = 0} := by
          intro x hx y hy s t _ _ hst
          obtain ⟨h1, _, _⟩ := hbary_aff hD hst x y
          change baryα a b c (s • x + t • y) = 0
          rw [h1, hx, hy]; ring
        have hsub0 : W ⊆ {q : ℝ × ℝ | baryα a b c q = 0} := by
          intro q hq
          rcases hW hq with rfl | rfl | rfl
          · exact absurd hq ha_not
          · exact hb.1
          · exact hc.1
        have h0 : baryα a b c p = 0 := convexHull_min hsub0 hconv0 hp
        linarith
      · intro hβ_pos
        by_contra hb_not
        have hconv0 : Convex ℝ {q : ℝ × ℝ | baryβ a b c q = 0} := by
          intro x hx y hy s t _ _ hst
          obtain ⟨_, h2, _⟩ := hbary_aff hD hst x y
          change baryβ a b c (s • x + t • y) = 0
          rw [h2, hx, hy]; ring
        have hsub0 : W ⊆ {q : ℝ × ℝ | baryβ a b c q = 0} := by
          intro q hq
          rcases hW hq with rfl | rfl | rfl
          · exact ha.2.1
          · exact absurd hq hb_not
          · exact hc.2.1
        have h0 : baryβ a b c p = 0 := convexHull_min hsub0 hconv0 hp
        linarith

    have hMeshVertInHull : ∀ {p₀ : ℝ × ℝ}, (∃ T₀ ∈ uTris, p₀ ∈ tri2Verts T₀) →
        ∀ {T : Tri2D}, T ∈ uTris → p₀ ∈ triHull2D T → p₀ ∈ tri2Verts T := by
      rintro p₀ ⟨T₀, hT₀, hp₀_v⟩ T hT hp₀_hull
      have hrot₀ : ∃ T₀' : Tri2D, (T₀' = T₀ ∨ T₀' = rot2D T₀ ∨ T₀' = rot2D (rot2D T₀)) ∧ T₀'.1 = p₀ := by
        rcases hp₀_v with rfl | rfl | rfl
        · exact ⟨T₀, Or.inl rfl, rfl⟩
        · exact ⟨rot2D T₀, Or.inr (Or.inl rfl), rfl⟩
        · exact ⟨rot2D (rot2D T₀), Or.inr (Or.inr rfl), rfl⟩
      obtain ⟨⟨a₀, b₀, c₀⟩, hch₀, rfl⟩ := hrot₀
      dsimp only at hch₀ ⊢
      obtain ⟨hD₀, hv₀, hh₀, _⟩ := hRotChainProps hT₀ hch₀
      have hp₀_in₀ : a₀ ∈ triHull2D T₀ := hh₀ ▸ subset_convexHull ℝ _ (by simp)
      have hinter : a₀ ∈ triHull2D T₀ ∩ triHull2D T := ⟨hp₀_in₀, hp₀_hull⟩
      rw [hConf T₀ hT₀ T hT] at hinter
      change a₀ ∈ convexHull ℝ (tri2Verts T₀ ∩ tri2Verts T) at hinter
      rw [← hv₀] at hinter
      have hW_sub : tri2Verts (a₀, b₀, c₀) ∩ tri2Verts T ⊆ ({a₀, b₀, c₀} : Set (ℝ × ℝ)) :=
        Set.inter_subset_left
      have ha_pos : 0 < baryα a₀ b₀ c₀ a₀ := by rw [(hbary_verts hD₀).1.1]; norm_num
      exact ((hsubHull_pos hD₀ hW_sub hinter).1 ha_pos).2

    let midPt : ℝ × ℝ → ℝ × ℝ → ℝ × ℝ := fun a b => (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
    let nLeft : ℝ × ℝ → ℝ × ℝ → ℝ × ℝ := fun a b => (-(b.2 - a.2), b.1 - a.1)
    let triEdgeList : Tri2D → List ((ℝ × ℝ) × (ℝ × ℝ)) :=
      fun T => [(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)]

    have hEdgeRot : ∀ {T : Tri2D} {e : (ℝ × ℝ) × (ℝ × ℝ)}, e ∈ triEdgeList T →
        ∃ c : ℝ × ℝ, (e.1, e.2, c) = T ∨ (e.1, e.2, c) = rot2D T ∨ (e.1, e.2, c) = rot2D (rot2D T) := by
      intro T e he
      simp only [triEdgeList, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact ⟨T.2.2, Or.inl rfl⟩
      · exact ⟨T.1, Or.inr (Or.inl rfl)⟩
      · exact ⟨T.2.1, Or.inr (Or.inr rfl)⟩

    have hPerturbBary : ∀ {a b c : ℝ × ℝ}, 0 < det2D (b - a) (c - a) →
        ((∀ ε : ℝ, ε < 0 → midPt a b + ε • nLeft a b ∉ triHull2D (a, b, c)) ∧
         (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
           midPt a b + ε • nLeft a b ∈ triInt2D (a, b, c))) := by
      intro a b c hD
      have hD_ne : det2D (b - a) (c - a) ≠ 0 := ne_of_gt hD
      have hab_ne : a ≠ b := (hDetVertsNe hD).1
      let L2 : ℝ := (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2
      have hL2_pos : 0 < L2 := by
        by_contra hle
        have h1 : b.1 = a.1 := by dsimp only [L2] at hle; nlinarith [sq_nonneg (b.1 - a.1), sq_nonneg (b.2 - a.2)]
        have h2 : b.2 = a.2 := by dsimp only [L2] at hle; nlinarith [sq_nonneg (b.1 - a.1), sq_nonneg (b.2 - a.2)]
        exact hab_ne (Prod.ext h1.symm h2.symm)
      have hγ_eq : ∀ ε : ℝ,
          baryγ a b c (midPt a b + ε • nLeft a b) = ε * L2 / det2D (b - a) (c - a) := by
        intro ε
        dsimp only [baryγ, L2]
        rw [div_eq_div_iff hD_ne hD_ne]
        dsimp only [midPt, nLeft, det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      refine ⟨?_, ?_⟩
      · intro ε hε hmem
        have hγ_nonneg := ((htriHull_iff hD _).mp hmem).2.2
        rw [hγ_eq ε] at hγ_nonneg
        have hγ_neg : ε * L2 / det2D (b - a) (c - a) < 0 :=
          div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hε hL2_pos) hD
        linarith
      · let K : ℝ := |det2D (nLeft a b) (c - a)| + L2 + 1
        have hK_pos : 0 < K := by dsimp only [K]; positivity
        let ε₀ : ℝ := det2D (b - a) (c - a) / (4 * K)
        have hε₀_pos : 0 < ε₀ := div_pos hD (by positivity)
        refine ⟨ε₀, hε₀_pos, ?_⟩
        intro ε hε_pos hε_lt
        rw [htriInt_iff hD]
        have hεK : 4 * (ε * K) < det2D (b - a) (c - a) := by
          have := mul_lt_mul_of_pos_right hε_lt (by positivity : 0 < 4 * K)
          dsimp only [ε₀] at this
          rw [div_mul_cancel₀ _ (by positivity)] at this
          linarith
        have hγ_pos : 0 < baryγ a b c (midPt a b + ε • nLeft a b) := by
          rw [hγ_eq ε]; exact div_pos (mul_pos hε_pos hL2_pos) hD
        have hγ_lt : baryγ a b c (midPt a b + ε • nLeft a b) < 1 / 4 := by
          rw [hγ_eq ε, div_lt_iff₀ hD]
          have : L2 ≤ K := by dsimp only [K]; linarith [abs_nonneg (det2D (nLeft a b) (c - a))]
          nlinarith
        have hβ_abs : |ε * det2D (nLeft a b) (c - a) / det2D (b - a) (c - a)| < 1 / 4 := by
          rw [abs_div, abs_mul, abs_of_pos hε_pos, abs_of_pos hD, div_lt_iff₀ hD]
          have : |det2D (nLeft a b) (c - a)| ≤ K := by dsimp only [K]; linarith
          nlinarith
        have hβ_bounds := abs_lt.mp hβ_abs
        have hβ_val : baryβ a b c (midPt a b + ε • nLeft a b) =
            1 / 2 + ε * det2D (nLeft a b) (c - a) / det2D (b - a) (c - a) := by
          have hmul : baryβ a b c (midPt a b + ε • nLeft a b) * det2D (b - a) (c - a) =
              (1 / 2 + ε * det2D (nLeft a b) (c - a) / det2D (b - a) (c - a)) * det2D (b - a) (c - a) := by
            calc baryβ a b c (midPt a b + ε • nLeft a b) * det2D (b - a) (c - a)
                = det2D (midPt a b + ε • nLeft a b - a) (c - a) := by
                    dsimp only [baryβ]; exact div_mul_cancel₀ _ hD_ne
              _ = (1 / 2) * det2D (b - a) (c - a) + ε * det2D (nLeft a b) (c - a) := by
                    dsimp only [midPt, nLeft, det2D, Prod.fst_add, Prod.snd_add,
                      Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
              _ = (1 / 2 + ε * det2D (nLeft a b) (c - a) / det2D (b - a) (c - a)) * det2D (b - a) (c - a) := by
                    rw [add_mul, div_mul_cancel₀ _ hD_ne]
          exact mul_right_cancel₀ hD_ne hmul
        refine ⟨?_, ?_, hγ_pos⟩
        · dsimp only [baryα]; rw [hβ_val]; linarith
        · rw [hβ_val]; linarith

    have hSameDirEdgeEq : ∀ {T₁ T₂ : Tri2D} {e : (ℝ × ℝ) × (ℝ × ℝ)},
        T₁ ∈ uTris → T₂ ∈ uTris → e ∈ triEdgeList T₁ → e ∈ triEdgeList T₂ → T₁ = T₂ := by
      intro T₁ T₂ e hT₁ hT₂ he₁ he₂
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hT₁
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hT₂
      by_contra hne
      have hij_ne : i ≠ j := fun h => hne (by simp [h])
      have hdisj : Disjoint (triInt2D uTris[i]) (triInt2D uTris[j]) := by
        have hp := List.pairwise_iff_getElem.mp hDisjInt
        rcases lt_trichotomy i j with hlt | heq | hgt
        · exact hp i j hi hj hlt
        · exact absurd heq hij_ne
        · exact (hp j i hj hi hgt).symm
      obtain ⟨c₁, hc₁⟩ := hEdgeRot he₁
      obtain ⟨c₂, hc₂⟩ := hEdgeRot he₂
      obtain ⟨hD₁, _, _, hint₁⟩ := hRotChainProps (List.getElem_mem hi) hc₁
      obtain ⟨hD₂, _, _, hint₂⟩ := hRotChainProps (List.getElem_mem hj) hc₂
      obtain ⟨ε₁, hε₁, hp₁⟩ := (hPerturbBary hD₁).2
      obtain ⟨ε₂, hε₂, hp₂⟩ := (hPerturbBary hD₂).2
      let ε : ℝ := (1 / 2) * min ε₁ ε₂
      have hmin_pos : 0 < min ε₁ ε₂ := lt_min hε₁ hε₂
      have hε_pos : 0 < ε := mul_pos (by norm_num) hmin_pos
      have hε_lt_min : ε < min ε₁ ε₂ := by dsimp only [ε]; linarith
      have hm₁ : midPt e.1 e.2 + ε • nLeft e.1 e.2 ∈ triInt2D uTris[i] :=
        hint₁ ▸ hp₁ ε hε_pos (lt_of_lt_of_le hε_lt_min (min_le_left _ _))
      have hm₂ : midPt e.1 e.2 + ε • nLeft e.1 e.2 ∈ triInt2D uTris[j] :=
        hint₂ ▸ hp₂ ε hε_pos (lt_of_lt_of_le hε_lt_min (min_le_right _ _))
      exact Set.disjoint_left.mp hdisj hm₁ hm₂

    have hNodupDir2D : (triDirEdges uTris).Nodup := by
      have haux : ∀ L : List Tri2D, L.Nodup → (∀ T ∈ L, T ∈ uTris) → (triDirEdges L).Nodup := by
        intro L
        induction L with
        | nil => intro _ _; exact List.nodup_nil
        | cons T rest ih =>
          intro hLn hsub
          obtain ⟨hT_not_rest, hrest_n⟩ := List.nodup_cons.mp hLn
          have hT_mem : T ∈ uTris := hsub T List.mem_cons_self
          obtain ⟨hne1, hne2, hne3⟩ := hDetVertsNe (hDet T hT_mem)
          change (triEdgeList T ++ triDirEdges rest).Nodup
          refine List.nodup_append.mpr ⟨?_, ih hrest_n (fun T' hT' => hsub T' (List.mem_cons_of_mem _ hT')), ?_⟩
          · dsimp only [triEdgeList]
            rw [List.nodup_cons, List.nodup_cons]
            refine ⟨?_, ?_, List.nodup_singleton _⟩
            · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
              rintro (⟨h, _⟩ | ⟨h, _⟩)
              · exact hne1 h
              · exact hne3 h.symm
            · simp only [List.mem_singleton, Prod.mk.injEq]
              rintro ⟨h, _⟩; exact hne2 h
          · intro e₁ he₁ e₂ he₂ heq
            subst heq
            rw [triDirEdges, List.mem_flatMap] at he₂
            obtain ⟨T', hT'_rest, he_T'⟩ := he₂
            have hT'_mem : T' ∈ uTris := hsub T' (List.mem_cons_of_mem _ hT'_rest)
            have hEqT : T = T' := hSameDirEdgeEq hT_mem hT'_mem he₁ he_T'
            exact hT_not_rest (hEqT ▸ hT'_rest)
      exact haux uTris hNodup (fun _ h => h)

    have hAvoidNonInc : ∀ p : ℝ × ℝ,
        ∃ r_av : ℝ, 0 < r_av ∧ ∀ q ∈ Metric.ball p r_av, ∀ T ∈ uTris,
          q ∈ triHull2D T → p ∈ triHull2D T := by
      intro p
      let S_bad : Set Tri2D := {T : Tri2D | T ∈ uTris ∧ p ∉ triHull2D T}
      have hFin : S_bad.Finite :=
        uTris.toFinset.finite_toSet.subset (fun T hT => List.mem_toFinset.mpr hT.1)
      let F_bad : Set (ℝ × ℝ) := ⋃ T ∈ S_bad, triHull2D T
      have hClosed : IsClosed F_bad := by
        refine hFin.isClosed_biUnion fun T _ => ?_
        have hfin3 : ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)).Finite := by simp
        exact (hfin3.isCompact_convexHull (𝕜 := ℝ)).isClosed
      have hp_not : p ∉ F_bad := by
        intro hpF
        rcases Set.mem_iUnion₂.mp hpF with ⟨T, hT, hpT⟩
        exact hT.2 hpT
      obtain ⟨r_av, hr_av, hball⟩ := Metric.isOpen_iff.mp hClosed.isOpen_compl p hp_not
      refine ⟨r_av, hr_av, ?_⟩
      intro q hq T hT hqT
      by_contra hpT
      have hqF : q ∈ F_bad := Set.mem_iUnion₂.mpr ⟨T, ⟨hT, hpT⟩, hqT⟩
      exact hball hq hqF

    let isSideNormal : ℝ × ℝ → Prop := fun n => n = (1, 0) ∨ n = (0, 1) ∨ n = (-1, 0) ∨ n = (0, -1)
    let rot90 : ℝ × ℝ → ℝ × ℝ := fun n => (-n.2, n.1)

    have hConvSq : Convex ℝ (closedSquare2 1) := by
      intro x hx y hy s t hs ht hst
      refine ⟨?_, ?_⟩
      · calc |(s • x + t • y).1| = |s * x.1 + t * y.1| := rfl
          _ ≤ |s * x.1| + |t * y.1| := abs_add_le _ _
          _ = s * |x.1| + t * |y.1| := by rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
          _ ≤ s * 1 + t * 1 := add_le_add (mul_le_mul_of_nonneg_left hx.1 hs) (mul_le_mul_of_nonneg_left hy.1 ht)
          _ = 1 := by linarith
      · calc |(s • x + t • y).2| = |s * x.2 + t * y.2| := rfl
          _ ≤ |s * x.2| + |t * y.2| := abs_add_le _ _
          _ = s * |x.2| + t * |y.2| := by rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
          _ ≤ s * 1 + t * 1 := add_le_add (mul_le_mul_of_nonneg_left hx.2 hs) (mul_le_mul_of_nonneg_left hy.2 ht)
          _ = 1 := by linarith

    have hNormSq : ∀ {n : ℝ × ℝ}, isSideNormal n → n.1 ^ 2 + n.2 ^ 2 = 1 := by
      rintro n (rfl | rfl | rfl | rfl) <;> norm_num

    have hSqIff : ∀ {n : ℝ × ℝ}, isSideNormal n → ∀ p : ℝ × ℝ,
        p ∈ closedSquare2 1 ↔ |dot2D n p| ≤ 1 ∧ |dot2D (rot90 n) p| ≤ 1 := by
      rintro n (rfl | rfl | rfl | rfl) p <;>
        simp [closedSquare2, rot90, dot2D, and_comm]

    have hDotLeOne : ∀ {n : ℝ × ℝ}, isSideNormal n → ∀ {p : ℝ × ℝ},
        p ∈ closedSquare2 1 → dot2D n p ≤ 1 := by
      intro n hn p hp
      exact le_trans (le_abs_self _) ((hSqIff hn p).mp hp).1

    have hDotRotLeOne : ∀ {n : ℝ × ℝ}, isSideNormal n → ∀ {p : ℝ × ℝ},
        p ∈ closedSquare2 1 → dot2D (rot90 n) p ≤ 1 := by
      intro n hn p hp
      exact le_trans (le_abs_self _) ((hSqIff hn p).mp hp).2

    have hOrthoEq : ∀ {n u v : ℝ × ℝ}, isSideNormal n →
        dot2D n u = dot2D n v → dot2D (rot90 n) u = dot2D (rot90 n) v → u = v := by
      rintro n u v (rfl | rfl | rfl | rfl) h1 h2 <;>
        ext <;> dsimp [dot2D, rot90] at h1 h2 <;> linarith

    have hBdryIffSide : ∀ p : ℝ × ℝ,
        p ∈ bdrySq ↔ p ∈ closedSquare2 1 ∧ ∃ n, isSideNormal n ∧ dot2D n p = 1 := by
      intro p
      constructor
      · rintro ⟨hp_sq, hmax⟩
        refine ⟨hp_sq, ?_⟩
        rcases max_choice (|p.1|) (|p.2|) with hch | hch
        · rcases eq_or_eq_neg_of_abs_eq (hch.symm.trans hmax) with h1 | h1
          · exact ⟨(1, 0), Or.inl rfl, by simp [dot2D, h1]⟩
          · exact ⟨(-1, 0), Or.inr (Or.inr (Or.inl rfl)), by simp [dot2D, h1]⟩
        · rcases eq_or_eq_neg_of_abs_eq (hch.symm.trans hmax) with h2 | h2
          · exact ⟨(0, 1), Or.inr (Or.inl rfl), by simp [dot2D, h2]⟩
          · exact ⟨(0, -1), Or.inr (Or.inr (Or.inr rfl)), by simp [dot2D, h2]⟩
      · rintro ⟨hp_sq, n, hn, hdot⟩
        refine ⟨hp_sq, le_antisymm (max_le hp_sq.1 hp_sq.2) ?_⟩
        rcases hn with rfl | rfl | rfl | rfl <;> dsimp [dot2D] at hdot
        · have hp1 : p.1 = 1 := by linarith
          calc (1 : ℝ) = |p.1| := by rw [hp1, abs_one]
            _ ≤ max (|p.1|) (|p.2|) := le_max_left _ _
        · have hp2 : p.2 = 1 := by linarith
          calc (1 : ℝ) = |p.2| := by rw [hp2, abs_one]
            _ ≤ max (|p.1|) (|p.2|) := le_max_right _ _
        · have hp1 : p.1 = -1 := by linarith
          calc (1 : ℝ) = |p.1| := by rw [hp1, abs_neg, abs_one]
            _ ≤ max (|p.1|) (|p.2|) := le_max_left _ _
        · have hp2 : p.2 = -1 := by linarith
          calc (1 : ℝ) = |p.2| := by rw [hp2, abs_neg, abs_one]
            _ ≤ max (|p.1|) (|p.2|) := le_max_right _ _

    have hMidBdryToSide : ∀ {a b : ℝ × ℝ}, a ∈ closedSquare2 1 → b ∈ closedSquare2 1 →
        midPt a b ∈ bdrySq → ∃ n, isSideNormal n ∧ dot2D n a = 1 ∧ dot2D n b = 1 := by
      intro a b ha hb hm
      obtain ⟨_, n, hn, hdot_m⟩ := (hBdryIffSide (midPt a b)).mp hm
      have hlin : dot2D n (midPt a b) = (1 / 2) * dot2D n a + (1 / 2) * dot2D n b := by
        dsimp only [midPt, dot2D]; simp [smul_eq_mul]; ring
      have ha1 := hDotLeOne hn ha
      have hb1 := hDotLeOne hn hb
      exact ⟨n, hn, by linarith, by linarith⟩

    have hSideToSegBdry : ∀ {n a b : ℝ × ℝ}, isSideNormal n →
        a ∈ closedSquare2 1 → b ∈ closedSquare2 1 → dot2D n a = 1 → dot2D n b = 1 →
        segment ℝ a b ⊆ bdrySq := by
      intro n a b hn ha hb hda hdb p hp
      rw [segment_eq_image] at hp
      rcases hp with ⟨t, ⟨ht0, ht1⟩, rfl⟩
      refine (hBdryIffSide _).mpr ⟨hConvSq ha hb (by linarith) ht0 (by ring), n, hn, ?_⟩
      have hlin : dot2D n ((1 - t) • a + t • b) = (1 - t) * dot2D n a + t * dot2D n b := by
        dsimp only [dot2D]; simp [smul_eq_mul]; ring
      rw [hlin, hda, hdb]; ring

    have hSideSign : ∀ {n a b c : ℝ × ℝ}, isSideNormal n →
        c ∈ closedSquare2 1 → dot2D n a = 1 → dot2D n b = 1 → 0 < det2D (b - a) (c - a) →
        dot2D n c < 1 ∧ dot2D (rot90 n) a < dot2D (rot90 n) b := by
      intro n a b c hn hc ha hb hD
      have hn1 := hNormSq hn
      have hc1 := hDotLeOne hn hc
      have hid : (n.1 ^ 2 + n.2 ^ 2) * det2D (b - a) (c - a) =
          (dot2D (rot90 n) b - dot2D (rot90 n) a) * (dot2D n a - dot2D n c) +
          (dot2D n b - dot2D n a) * (dot2D (rot90 n) c - dot2D (rot90 n) a) := by
        dsimp only [dot2D, det2D, rot90, Prod.fst_sub, Prod.snd_sub]; ring
      rw [hn1, one_mul, ha, hb, sub_self, zero_mul, add_zero] at hid
      have hc_lt : dot2D n c < 1 := by
        rcases lt_or_eq_of_le hc1 with hlt | heq
        · exact hlt
        · exfalso; rw [heq, sub_self, mul_zero] at hid; linarith
      have hpos_prod : 0 < (dot2D (rot90 n) b - dot2D (rot90 n) a) * (1 - dot2D n c) :=
        hid ▸ hD
      have hpos_diff : 0 < dot2D (rot90 n) b - dot2D (rot90 n) a :=
        pos_of_mul_pos_left hpos_prod (by linarith)
      exact ⟨hc_lt, by linarith⟩

    have hEdgeBdryIff : ∀ e ∈ triDirEdges uTris,
        (e.2, e.1) ∉ triDirEdges uTris ↔ segment ℝ e.1 e.2 ⊆ bdrySq := by
      intro e he
      rw [triDirEdges, List.mem_flatMap] at he
      obtain ⟨T₁, hT₁, he_T₁⟩ := he
      obtain ⟨c₁, hc₁⟩ := hEdgeRot he_T₁
      obtain ⟨hD₁, hv₁, hh₁, _⟩ := hRotChainProps hT₁ hc₁
      have ha_sq : e.1 ∈ closedSquare2 1 :=
        hTriSubSq T₁ hT₁ (hh₁ ▸ subset_convexHull ℝ _ (by simp))
      have hb_sq : e.2 ∈ closedSquare2 1 :=
        hTriSubSq T₁ hT₁ (hh₁ ▸ subset_convexHull ℝ _ (by simp))
      have hc₁_sq : c₁ ∈ closedSquare2 1 :=
        hTriSubSq T₁ hT₁ (hh₁ ▸ subset_convexHull ℝ _ (by simp))
      constructor
      · intro hnot_rev
        by_contra hnot_sub
        have hm_seg : midPt e.1 e.2 ∈ segment ℝ e.1 e.2 := by
          rw [segment_eq_image]
          exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by dsimp [midPt]; norm_num⟩
        have hm_not_bdry : midPt e.1 e.2 ∉ bdrySq := by
          intro hm_b
          obtain ⟨n, hn, hda, hdb⟩ := hMidBdryToSide ha_sq hb_sq hm_b
          exact hnot_sub (hSideToSegBdry hn ha_sq hb_sq hda hdb)
        have hm_sq : midPt e.1 e.2 ∈ closedSquare2 1 :=
          hConvSq ha_sq hb_sq (by norm_num) (by norm_num) (by norm_num)
        have hm_max_lt : max (|(midPt e.1 e.2).1|) (|(midPt e.1 e.2).2|) < 1 :=
          lt_of_le_of_ne (max_le hm_sq.1 hm_sq.2) (fun heq => hm_not_bdry ⟨hm_sq, heq⟩)
        have hm1_lt : |(midPt e.1 e.2).1| < 1 := lt_of_le_of_lt (le_max_left _ _) hm_max_lt
        have hm2_lt : |(midPt e.1 e.2).2| < 1 := lt_of_le_of_lt (le_max_right _ _) hm_max_lt
        obtain ⟨r_av, hr_av, hAv⟩ := hAvoidNonInc (midPt e.1 e.2)
        let r_in : ℝ := min r_av (min (1 - |(midPt e.1 e.2).1|) (1 - |(midPt e.1 e.2).2|))
        have hr_in_pos : 0 < r_in := lt_min hr_av (lt_min (by linarith) (by linarith))
        let M_n : ℝ := |(nLeft e.1 e.2).1| + |(nLeft e.1 e.2).2| + 1
        have hMn_pos : 0 < M_n := by dsimp only [M_n]; positivity
        let δ : ℝ := r_in / (2 * M_n)
        have hδ_pos : 0 < δ := div_pos hr_in_pos (by linarith)
        let q : ℝ × ℝ := midPt e.1 e.2 + (-δ) • nLeft e.1 e.2
        have hdist_qm : dist q (midPt e.1 e.2) < r_in := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          have hq1 : |q.1 - (midPt e.1 e.2).1| = δ * |(nLeft e.1 e.2).1| := by
            dsimp only [q]; simp [smul_eq_mul, abs_mul, abs_of_pos hδ_pos]
          have hq2 : |q.2 - (midPt e.1 e.2).2| = δ * |(nLeft e.1 e.2).2| := by
            dsimp only [q]; simp [smul_eq_mul, abs_mul, abs_of_pos hδ_pos]
          have hδM : δ * M_n < r_in := by
            have h2M : δ * (2 * M_n) = r_in := div_mul_cancel₀ _ (by linarith)
            linarith [mul_pos hδ_pos hMn_pos]
          have hb1 : |q.1 - (midPt e.1 e.2).1| < r_in := by
            rw [hq1]
            have : |(nLeft e.1 e.2).1| ≤ M_n := by dsimp [M_n]; linarith [abs_nonneg (nLeft e.1 e.2).2]
            exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left this (le_of_lt hδ_pos)) hδM
          have hb2 : |q.2 - (midPt e.1 e.2).2| < r_in := by
            rw [hq2]
            have : |(nLeft e.1 e.2).2| ≤ M_n := by dsimp [M_n]; linarith [abs_nonneg (nLeft e.1 e.2).1]
            exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left this (le_of_lt hδ_pos)) hδM
          exact max_lt hb1 hb2
        have hq_sq : q ∈ closedSquare2 1 := by
          have h1 : |q.1 - (midPt e.1 e.2).1| < 1 - |(midPt e.1 e.2).1| :=
            lt_of_le_of_lt (le_max_left _ _)
              (lt_of_lt_of_le (by rwa [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hdist_qm)
                (le_trans (min_le_right _ _) (min_le_left _ _)))
          have h2 : |q.2 - (midPt e.1 e.2).2| < 1 - |(midPt e.1 e.2).2| :=
            lt_of_le_of_lt (le_max_right _ _)
              (lt_of_lt_of_le (by rwa [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hdist_qm)
                (le_trans (min_le_right _ _) (min_le_right _ _)))
          refine ⟨?_, ?_⟩
          · have := abs_add_le (midPt e.1 e.2).1 (q.1 - (midPt e.1 e.2).1)
            rw [add_sub_cancel] at this; linarith
          · have := abs_add_le (midPt e.1 e.2).2 (q.2 - (midPt e.1 e.2).2)
            rw [add_sub_cancel] at this; linarith
        have hq_cov : q ∈ {p : ℝ × ℝ | ∃ T ∈ uTris, p ∈ triHull2D T} := hCover ▸ hq_sq
        obtain ⟨T₂, hT₂, hq_T₂⟩ := hq_cov
        have hm_T₂ : midPt e.1 e.2 ∈ triHull2D T₂ :=
          hAv q (Metric.mem_ball.mpr (lt_of_lt_of_le hdist_qm (min_le_left _ _))) T₂ hT₂ hq_T₂
        have hm_T₁ : midPt e.1 e.2 ∈ triHull2D T₁ :=
          hh₁ ▸ segment_subset_convexHull (by simp) (by simp) hm_seg
        have hm_inter : midPt e.1 e.2 ∈ triHull2D T₁ ∩ triHull2D T₂ := ⟨hm_T₁, hm_T₂⟩
        rw [hConf T₁ hT₁ T₂ hT₂] at hm_inter
        change midPt e.1 e.2 ∈ convexHull ℝ (tri2Verts T₁ ∩ tri2Verts T₂) at hm_inter
        rw [← hv₁] at hm_inter
        obtain ⟨haff1, haff2, _⟩ := hbary_aff hD₁ (s := 1 / 2) (t := 1 / 2) (by norm_num) e.1 e.2
        obtain ⟨hva, hvb, _⟩ := hbary_verts hD₁
        have hm_α : 0 < baryα e.1 e.2 c₁ (midPt e.1 e.2) := by
          dsimp only [midPt]; rw [haff1, hva.1, hvb.1]; norm_num
        have hm_β : 0 < baryβ e.1 e.2 c₁ (midPt e.1 e.2) := by
          dsimp only [midPt]; rw [haff2, hva.2.1, hvb.2.1]; norm_num
        have hW_sub : tri2Verts (e.1, e.2, c₁) ∩ tri2Verts T₂ ⊆ ({e.1, e.2, c₁} : Set (ℝ × ℝ)) :=
          Set.inter_subset_left
        have he1_T₂ : e.1 ∈ tri2Verts T₂ := ((hsubHull_pos hD₁ hW_sub hm_inter).1 hm_α).2
        have he2_T₂ : e.2 ∈ tri2Verts T₂ := ((hsubHull_pos hD₁ hW_sub hm_inter).2 hm_β).2
        have hab_ne : e.1 ≠ e.2 := (hDetVertsNe hD₁).1
        simp only [tri2Verts, Set.mem_insert_iff, Set.mem_singleton_iff] at he1_T₂ he2_T₂
        have he_or_rev : e ∈ triEdgeList T₂ ∨ (e.2, e.1) ∈ triEdgeList T₂ := by
          rcases e with ⟨ea, eb⟩
          dsimp only at hab_ne he1_T₂ he2_T₂ ⊢
          rcases he1_T₂ with rfl | rfl | rfl <;> rcases he2_T₂ with h2 | h2 | h2
          · exact absurd h2.symm hab_ne
          · left; rw [h2]; simp [triEdgeList]
          · right; rw [h2]; simp [triEdgeList]
          · right; rw [h2]; simp [triEdgeList]
          · exact absurd h2.symm hab_ne
          · left; rw [h2]; simp [triEdgeList]
          · left; rw [h2]; simp [triEdgeList]
          · right; rw [h2]; simp [triEdgeList]
          · exact absurd h2.symm hab_ne
        rcases he_or_rev with he_T₂ | hrev_T₂
        · have hEqT : T₁ = T₂ := hSameDirEdgeEq hT₁ hT₂ he_T₁ he_T₂
          have hq_not_T₁ : q ∉ triHull2D T₁ := hh₁ ▸ (hPerturbBary hD₁).1 (-δ) (by linarith)
          exact hq_not_T₁ (hEqT.symm ▸ hq_T₂)
        · exact hnot_rev (List.mem_flatMap.mpr ⟨T₂, hT₂, hrev_T₂⟩)
      · intro hseg_bdry hrev
        have hm_seg : midPt e.1 e.2 ∈ segment ℝ e.1 e.2 := by
          rw [segment_eq_image]
          exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by dsimp [midPt]; norm_num⟩
        obtain ⟨n, hn, hda, hdb⟩ := hMidBdryToSide ha_sq hb_sq (hseg_bdry hm_seg)
        have hlt1 := (hSideSign hn hc₁_sq hda hdb hD₁).2
        rw [triDirEdges, List.mem_flatMap] at hrev
        obtain ⟨T₂, hT₂, hrev_T₂⟩ := hrev
        obtain ⟨c₂, hc₂⟩ := hEdgeRot hrev_T₂
        obtain ⟨hD₂, _, hh₂, _⟩ := hRotChainProps hT₂ hc₂
        have hc₂_sq : c₂ ∈ closedSquare2 1 :=
          hTriSubSq T₂ hT₂ (hh₂ ▸ subset_convexHull ℝ _ (by simp))
        have hlt2 := (hSideSign hn hc₂_sq hdb hda hD₂).2
        linarith

    have hSupportLine : ∀ {n : ℝ × ℝ} {T : Tri2D} {p₁ p₂ : ℝ × ℝ},
        isSideNormal n → T ∈ uTris →
        p₁ ∈ triHull2D T → p₂ ∈ triHull2D T → p₁ ≠ p₂ →
        dot2D n p₁ = 1 → dot2D n p₂ = 1 →
        ∃ a b c : ℝ × ℝ,
          ((a, b, c) = T ∨ (a, b, c) = rot2D T ∨ (a, b, c) = rot2D (rot2D T)) ∧
          (a, b) ∈ triDirEdges uTris ∧
          dot2D n a = 1 ∧ dot2D n b = 1 ∧ dot2D n c < 1 ∧
          p₁ ∈ segment ℝ a b ∧ p₂ ∈ segment ℝ a b := by
      intro n T p₁ p₂ hn hT hp₁ hp₂ hp_ne hd₁ hd₂
      rcases T with ⟨v₀, v₁, v₂⟩
      have hDT : 0 < det2D (v₁ - v₀) (v₂ - v₀) := hDet (v₀, v₁, v₂) hT
      have hv₀_sq : v₀ ∈ closedSquare2 1 := hTriSubSq (v₀, v₁, v₂) hT (subset_convexHull ℝ _ (by simp))
      have hv₁_sq : v₁ ∈ closedSquare2 1 := hTriSubSq (v₀, v₁, v₂) hT (subset_convexHull ℝ _ (by simp))
      have hv₂_sq : v₂ ∈ closedSquare2 1 := hTriSubSq (v₀, v₁, v₂) hT (subset_convexHull ℝ _ (by simp))
      have hdv₀ := hDotLeOne hn hv₀_sq
      have hdv₁ := hDotLeOne hn hv₁_sq
      have hdv₂ := hDotLeOne hn hv₂_sq
      have hWeightZero : ∀ {p : ℝ × ℝ}, p ∈ triHull2D (v₀, v₁, v₂) → dot2D n p = 1 →
          (dot2D n v₀ < 1 → baryα v₀ v₁ v₂ p = 0) ∧
          (dot2D n v₁ < 1 → baryβ v₀ v₁ v₂ p = 0) ∧
          (dot2D n v₂ < 1 → baryγ v₀ v₁ v₂ p = 0) := by
        intro p hp hdp
        obtain ⟨hα, hβ, hγ⟩ := (htriHull_iff hDT p).mp hp
        have hrec := (hbary_rec hDT p).symm
        have hlin : dot2D n p = baryα v₀ v₁ v₂ p * dot2D n v₀ +
            baryβ v₀ v₁ v₂ p * dot2D n v₁ + baryγ v₀ v₁ v₂ p * dot2D n v₂ := by
          calc dot2D n p = dot2D n (baryα v₀ v₁ v₂ p • v₀ + baryβ v₀ v₁ v₂ p • v₁ + baryγ v₀ v₁ v₂ p • v₂) :=
                congr_arg (dot2D n) hrec
            _ = baryα v₀ v₁ v₂ p * dot2D n v₀ + baryβ v₀ v₁ v₂ p * dot2D n v₁ + baryγ v₀ v₁ v₂ p * dot2D n v₂ := by
                dsimp only [dot2D]; simp [smul_eq_mul]; ring
        have hsum1 : baryα v₀ v₁ v₂ p + baryβ v₀ v₁ v₂ p + baryγ v₀ v₁ v₂ p = 1 := by
          dsimp only [baryα]; ring
        have hcomp : baryα v₀ v₁ v₂ p * (1 - dot2D n v₀) +
            baryβ v₀ v₁ v₂ p * (1 - dot2D n v₁) +
            baryγ v₀ v₁ v₂ p * (1 - dot2D n v₂) = 0 := by linarith
        have ht0 : 0 ≤ baryα v₀ v₁ v₂ p * (1 - dot2D n v₀) := mul_nonneg hα (by linarith)
        have ht1 : 0 ≤ baryβ v₀ v₁ v₂ p * (1 - dot2D n v₁) := mul_nonneg hβ (by linarith)
        have ht2 : 0 ≤ baryγ v₀ v₁ v₂ p * (1 - dot2D n v₂) := mul_nonneg hγ (by linarith)
        exact ⟨fun hlt => by nlinarith, fun hlt => by nlinarith, fun hlt => by nlinarith⟩
      have hNotAllOne : ¬ (dot2D n v₀ = 1 ∧ dot2D n v₁ = 1 ∧ dot2D n v₂ = 1) := by
        rintro ⟨he0, he1, he2⟩
        have hn1 := hNormSq hn
        have hid : (n.1 ^ 2 + n.2 ^ 2) * det2D (v₁ - v₀) (v₂ - v₀) =
            (dot2D n v₁ - dot2D n v₀) * (dot2D (rot90 n) v₂ - dot2D (rot90 n) v₀) -
            (dot2D n v₂ - dot2D n v₀) * (dot2D (rot90 n) v₁ - dot2D (rot90 n) v₀) := by
          dsimp only [dot2D, det2D, rot90, Prod.fst_sub, Prod.snd_sub]; ring
        rw [hn1, he0, he1, he2] at hid
        linarith
      obtain ⟨hw1_0, hw1_1, hw1_2⟩ := hWeightZero hp₁ hd₁
      obtain ⟨hw2_0, hw2_1, hw2_2⟩ := hWeightZero hp₂ hd₂
      obtain ⟨hp1_α, hp1_β, hp1_γ⟩ := (htriHull_iff hDT p₁).mp hp₁
      obtain ⟨hp2_α, hp2_β, hp2_γ⟩ := (htriHull_iff hDT p₂).mp hp₂
      rcases lt_or_eq_of_le hdv₀ with hlt0 | heq0 <;>
        rcases lt_or_eq_of_le hdv₁ with hlt1 | heq1 <;>
        rcases lt_or_eq_of_le hdv₂ with hlt2 | heq2
      · exfalso
        have ha1 := hw1_0 hlt0; have hb1 := hw1_1 hlt1; have hc1 := hw1_2 hlt2
        have : baryα v₀ v₁ v₂ p₁ + baryβ v₀ v₁ v₂ p₁ + baryγ v₀ v₁ v₂ p₁ = 1 := by dsimp [baryα]; ring
        linarith
      · exfalso
        have ha1 := hw1_0 hlt0; have hb1 := hw1_1 hlt1
        have ha2 := hw2_0 hlt0; have hb2 := hw2_1 hlt1
        have hc1 : baryγ v₀ v₁ v₂ p₁ = 1 := by dsimp [baryα] at ha1; linarith
        have hc2 : baryγ v₀ v₁ v₂ p₂ = 1 := by dsimp [baryα] at ha2; linarith
        have hp1_eq : p₁ = v₂ := by
          have h := (hbary_rec hDT p₁).symm; rw [ha1, hb1, hc1] at h; simpa using h
        have hp2_eq : p₂ = v₂ := by
          have h := (hbary_rec hDT p₂).symm; rw [ha2, hb2, hc2] at h; simpa using h
        exact hp_ne (hp1_eq.trans hp2_eq.symm)
      · exfalso
        have ha1 := hw1_0 hlt0; have hc1 := hw1_2 hlt2
        have ha2 := hw2_0 hlt0; have hc2 := hw2_2 hlt2
        have hb1 : baryβ v₀ v₁ v₂ p₁ = 1 := by dsimp [baryα] at ha1; linarith
        have hb2 : baryβ v₀ v₁ v₂ p₂ = 1 := by dsimp [baryα] at ha2; linarith
        have hp1_eq : p₁ = v₁ := by
          have h := (hbary_rec hDT p₁).symm; rw [ha1, hb1, hc1] at h; simpa using h
        have hp2_eq : p₂ = v₁ := by
          have h := (hbary_rec hDT p₂).symm; rw [ha2, hb2, hc2] at h; simpa using h
        exact hp_ne (hp1_eq.trans hp2_eq.symm)
      · refine ⟨v₁, v₂, v₀, Or.inr (Or.inl rfl),
          List.mem_flatMap.mpr ⟨(v₀, v₁, v₂), hT, by simp⟩,
          heq1, heq2, hlt0,
          (hseg_bary hDT p₁).2.1.mpr ⟨hw1_0 hlt0, hp1_β, hp1_γ⟩,
          (hseg_bary hDT p₂).2.1.mpr ⟨hw2_0 hlt0, hp2_β, hp2_γ⟩⟩
      · exfalso
        have hb1 := hw1_1 hlt1; have hc1 := hw1_2 hlt2
        have hb2 := hw2_1 hlt1; have hc2 := hw2_2 hlt2
        have ha1 : baryα v₀ v₁ v₂ p₁ = 1 := by dsimp [baryα]; linarith
        have ha2 : baryα v₀ v₁ v₂ p₂ = 1 := by dsimp [baryα]; linarith
        have hp1_eq : p₁ = v₀ := by
          have h := (hbary_rec hDT p₁).symm; rw [ha1, hb1, hc1] at h; simpa using h
        have hp2_eq : p₂ = v₀ := by
          have h := (hbary_rec hDT p₂).symm; rw [ha2, hb2, hc2] at h; simpa using h
        exact hp_ne (hp1_eq.trans hp2_eq.symm)
      · refine ⟨v₂, v₀, v₁, Or.inr (Or.inr rfl),
          List.mem_flatMap.mpr ⟨(v₀, v₁, v₂), hT, by simp⟩,
          heq2, heq0, hlt1,
          (hseg_bary hDT p₁).2.2.mpr ⟨hp1_α, hw1_1 hlt1, hp1_γ⟩,
          (hseg_bary hDT p₂).2.2.mpr ⟨hp2_α, hw2_1 hlt1, hp2_γ⟩⟩
      · refine ⟨v₀, v₁, v₂, Or.inl rfl,
          List.mem_flatMap.mpr ⟨(v₀, v₁, v₂), hT, by simp⟩,
          heq0, heq1, hlt2,
          (hseg_bary hDT p₁).1.mpr ⟨hp1_α, hp1_β, hw1_2 hlt2⟩,
          (hseg_bary hDT p₂).1.mpr ⟨hp2_α, hp2_β, hw2_2 hlt2⟩⟩
      · exact absurd ⟨heq0, heq1, heq2⟩ hNotAllOne

    have hOutZone : ∀ p ∈ bdrySq,
        ∃! n : ℝ × ℝ, isSideNormal n ∧ dot2D n p = 1 ∧ dot2D (rot90 n) p < 1 := by
      rintro p ⟨⟨hp1, hp2⟩, hmax⟩
      rcases abs_le.mp hp1 with ⟨hp1_lo, hp1_hi⟩
      rcases abs_le.mp hp2 with ⟨hp2_lo, hp2_hi⟩
      by_cases hE : p.1 = 1 ∧ p.2 < 1
      · refine ⟨(1, 0), ⟨Or.inl rfl, by simp [dot2D, hE.1], by simp [dot2D, rot90, hE.2]⟩, ?_⟩
        rintro n ⟨rfl | rfl | rfl | rfl, hd1, hd2⟩ <;> dsimp [dot2D, rot90] at hd1 hd2 <;>
          first | rfl | (exfalso; linarith)
      · by_cases hN : p.2 = 1 ∧ -1 < p.1
        · refine ⟨(0, 1), ⟨Or.inr (Or.inl rfl), by simp [dot2D, hN.1], by dsimp [dot2D, rot90]; linarith⟩, ?_⟩
          rintro n ⟨rfl | rfl | rfl | rfl, hd1, hd2⟩ <;> dsimp [dot2D, rot90] at hd1 hd2 <;>
            first | rfl | (exfalso; linarith)
        · by_cases hW : p.1 = -1 ∧ -1 < p.2
          · refine ⟨(-1, 0), ⟨Or.inr (Or.inr (Or.inl rfl)), by dsimp [dot2D]; linarith, by dsimp [dot2D, rot90]; linarith⟩, ?_⟩
            rintro n ⟨rfl | rfl | rfl | rfl, hd1, hd2⟩ <;> dsimp [dot2D, rot90] at hd1 hd2 <;>
              first | rfl | (exfalso; linarith)
          · have hS : p.2 = -1 ∧ p.1 < 1 := by
              rcases max_choice (|p.1|) (|p.2|) with hch | hch
              · rcases eq_or_eq_neg_of_abs_eq (hch.symm.trans hmax) with h1 | h1
                · have hp2_one : p.2 = 1 := by by_contra hlt; exact hE ⟨h1, lt_of_le_of_ne hp2_hi hlt⟩
                  exfalso; exact hN ⟨hp2_one, by linarith⟩
                · have hp2_neg : p.2 = -1 := by by_contra hgt; exact hW ⟨h1, lt_of_le_of_ne hp2_lo (Ne.symm hgt)⟩
                  exact ⟨hp2_neg, by linarith⟩
              · rcases eq_or_eq_neg_of_abs_eq (hch.symm.trans hmax) with h2 | h2
                · have hp1_neg : p.1 = -1 := by by_contra hgt; exact hN ⟨h2, lt_of_le_of_ne hp1_lo (Ne.symm hgt)⟩
                  exfalso; exact hW ⟨hp1_neg, by linarith⟩
                · refine ⟨h2, ?_⟩
                  by_contra hge
                  have hp1_one : p.1 = 1 := by linarith
                  exact hE ⟨hp1_one, by linarith⟩
            refine ⟨(0, -1), ⟨Or.inr (Or.inr (Or.inr rfl)), by dsimp [dot2D]; linarith, by simp [dot2D, rot90, hS.2]⟩, ?_⟩
            rintro n ⟨rfl | rfl | rfl | rfl, hd1, hd2⟩ <;> dsimp [dot2D, rot90] at hd1 hd2 <;>
              first | rfl | (exfalso; linarith)

    have hInZone : ∀ p ∈ bdrySq,
        ∃! n : ℝ × ℝ, isSideNormal n ∧ dot2D n p = 1 ∧ -1 < dot2D (rot90 n) p := by
      rintro p ⟨⟨hp1, hp2⟩, hmax⟩
      rcases abs_le.mp hp1 with ⟨hp1_lo, hp1_hi⟩
      rcases abs_le.mp hp2 with ⟨hp2_lo, hp2_hi⟩
      by_cases hE : p.1 = 1 ∧ -1 < p.2
      · refine ⟨(1, 0), ⟨Or.inl rfl, by simp [dot2D, hE.1], by simp [dot2D, rot90, hE.2]⟩, ?_⟩
        rintro n ⟨rfl | rfl | rfl | rfl, hd1, hd2⟩ <;> dsimp [dot2D, rot90] at hd1 hd2 <;>
          first | rfl | (exfalso; linarith)
      · by_cases hN : p.2 = 1 ∧ p.1 < 1
        · refine ⟨(0, 1), ⟨Or.inr (Or.inl rfl), by simp [dot2D, hN.1], by dsimp [dot2D, rot90]; linarith⟩, ?_⟩
          rintro n ⟨rfl | rfl | rfl | rfl, hd1, hd2⟩ <;> dsimp [dot2D, rot90] at hd1 hd2 <;>
            first | rfl | (exfalso; linarith)
        · by_cases hW : p.1 = -1 ∧ p.2 < 1
          · refine ⟨(-1, 0), ⟨Or.inr (Or.inr (Or.inl rfl)), by dsimp [dot2D]; linarith, by dsimp [dot2D, rot90]; linarith⟩, ?_⟩
            rintro n ⟨rfl | rfl | rfl | rfl, hd1, hd2⟩ <;> dsimp [dot2D, rot90] at hd1 hd2 <;>
              first | rfl | (exfalso; linarith)
          · have hS : p.2 = -1 ∧ -1 < p.1 := by
              rcases max_choice (|p.1|) (|p.2|) with hch | hch
              · rcases eq_or_eq_neg_of_abs_eq (hch.symm.trans hmax) with h1 | h1
                · have hp2_neg : p.2 = -1 := by by_contra hgt; exact hE ⟨h1, lt_of_le_of_ne hp2_lo (Ne.symm hgt)⟩
                  exact ⟨hp2_neg, by linarith⟩
                · have hp2_one : p.2 = 1 := by by_contra hlt; exact hW ⟨h1, lt_of_le_of_ne hp2_hi hlt⟩
                  exfalso; exact hN ⟨hp2_one, by linarith⟩
              · rcases eq_or_eq_neg_of_abs_eq (hch.symm.trans hmax) with h2 | h2
                · have hp1_one : p.1 = 1 := by by_contra hlt; exact hN ⟨h2, lt_of_le_of_ne hp1_hi hlt⟩
                  exfalso; exact hE ⟨hp1_one, by linarith⟩
                · refine ⟨h2, ?_⟩
                  by_contra hle
                  have hp1_neg : p.1 = -1 := by linarith
                  exact hW ⟨hp1_neg, by linarith⟩
            refine ⟨(0, -1), ⟨Or.inr (Or.inr (Or.inr rfl)), by dsimp [dot2D]; linarith, by simp [dot2D, rot90, hS.2]⟩, ?_⟩
            rintro n ⟨rfl | rfl | rfl | rfl, hd1, hd2⟩ <;> dsimp [dot2D, rot90] at hd1 hd2 <;>
              first | rfl | (exfalso; linarith)

    have hOutSlide : ∀ p ∈ bdrySq, ∀ n : ℝ × ℝ,
        isSideNormal n → dot2D n p = 1 → dot2D (rot90 n) p < 1 →
        ∃ T ∈ uTris, ∃ a b c : ℝ × ℝ, ∃ q_plus : ℝ × ℝ,
          ((a, b, c) = T ∨ (a, b, c) = rot2D T ∨ (a, b, c) = rot2D (rot2D T)) ∧
          (a, b) ∈ triDirEdges uTris ∧
          dot2D n a = 1 ∧ dot2D n b = 1 ∧ dot2D n c < 1 ∧
          dot2D (rot90 n) p < dot2D (rot90 n) q_plus ∧
          p ∈ segment ℝ a b ∧ q_plus ∈ segment ℝ a b := by
      intro p hp n hn hdn hdd_lt
      have hp_d_abs := ((hSqIff hn p).mp hp.1).2
      have hdd_lo : -1 ≤ dot2D (rot90 n) p := (abs_le.mp hp_d_abs).1
      obtain ⟨r_av, hr_av, hAv⟩ := hAvoidNonInc p
      have hmin_pos : 0 < min r_av (1 - dot2D (rot90 n) p) := lt_min hr_av (by linarith)
      let δ : ℝ := (1 / 2) * min r_av (1 - dot2D (rot90 n) p)
      have hδ_pos : 0 < δ := mul_pos (by norm_num) hmin_pos
      have hδ_lt_min : δ < min r_av (1 - dot2D (rot90 n) p) := by dsimp only [δ]; linarith
      have hδ_lt_av : δ < r_av := lt_of_lt_of_le hδ_lt_min (min_le_left _ _)
      have hδ_le_gap : δ ≤ 1 - dot2D (rot90 n) p := le_trans (le_of_lt hδ_lt_min) (min_le_right _ _)
      let q_plus : ℝ × ℝ := p + δ • rot90 n
      have hdn_q : dot2D n q_plus = 1 := by
        have horth : dot2D n (rot90 n) = 0 := by dsimp [dot2D, rot90]; ring
        have hlin : dot2D n q_plus = dot2D n p + δ * dot2D n (rot90 n) := by
          dsimp only [q_plus, dot2D, rot90, Prod.fst_add, Prod.snd_add,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
        rw [hlin, hdn, horth, mul_zero, add_zero]
      have hdd_q : dot2D (rot90 n) q_plus = dot2D (rot90 n) p + δ := by
        have hn1 := hNormSq hn
        have hlin : dot2D (rot90 n) q_plus = dot2D (rot90 n) p + δ * (n.1 ^ 2 + n.2 ^ 2) := by
          dsimp only [q_plus, dot2D, rot90, Prod.fst_add, Prod.snd_add,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
        rw [hlin, hn1, mul_one]
      have hq_sq : q_plus ∈ closedSquare2 1 :=
        (hSqIff hn q_plus).mpr ⟨by rw [hdn_q, abs_one], abs_le.mpr ⟨by linarith, by linarith⟩⟩
      have hdist_qp : dist q_plus p < r_av := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        have hmax_d : max (|(rot90 n).1|) (|(rot90 n).2|) = 1 := by
          rcases hn with rfl | rfl | rfl | rfl <;> norm_num [rot90]
        have h1 : |q_plus.1 - p.1| = δ * |(rot90 n).1| := by
          dsimp [q_plus]; simp [abs_mul, abs_of_pos hδ_pos]
        have h2 : |q_plus.2 - p.2| = δ * |(rot90 n).2| := by
          dsimp [q_plus]; simp [abs_mul, abs_of_pos hδ_pos]
        rw [h1, h2, ← mul_max_of_nonneg _ _ (le_of_lt hδ_pos), hmax_d, mul_one]
        exact hδ_lt_av
      have hqp_ne : p ≠ q_plus := by
        intro heq; have := congr_arg (dot2D (rot90 n)) heq; linarith [hdd_q]
      have hq_cov : q_plus ∈ {x : ℝ × ℝ | ∃ T ∈ uTris, x ∈ triHull2D T} := hCover ▸ hq_sq
      obtain ⟨T, hT, hq_T⟩ := hq_cov
      have hp_T : p ∈ triHull2D T := hAv q_plus (Metric.mem_ball.mpr hdist_qp) T hT hq_T
      obtain ⟨a, b, c, hrotT, hab_dir, hna, hnb, hnc, hp_seg, hq_seg⟩ :=
        hSupportLine hn hT hp_T hq_T hqp_ne hdn hdn_q
      exact ⟨T, hT, a, b, c, q_plus, hrotT, hab_dir, hna, hnb, hnc, by linarith, hp_seg, hq_seg⟩

    have hPerimCover : {p : ℝ × ℝ | ∃ e ∈ triDirEdges uTris,
        (e.2, e.1) ∉ triDirEdges uTris ∧ p ∈ segment ℝ e.1 e.2} = bdrySq := by
      ext p
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨e, he, hnot_rev, hp_seg⟩
        exact (hEdgeBdryIff e he).mp hnot_rev hp_seg
      · intro hp
        obtain ⟨n, ⟨hn, hdn, hdd⟩, _⟩ := hOutZone p hp
        obtain ⟨T, hT, a, b, c, _, hrotT, hab_dir, hna, hnb, _, _, hp_seg, _⟩ :=
          hOutSlide p hp n hn hdn hdd
        obtain ⟨_, _, hhT, _⟩ := hRotChainProps hT hrotT
        have ha_sq : a ∈ closedSquare2 1 := hTriSubSq T hT (hhT ▸ subset_convexHull ℝ _ (by simp))
        have hb_sq : b ∈ closedSquare2 1 := hTriSubSq T hT (hhT ▸ subset_convexHull ℝ _ (by simp))
        have hseg_sub : segment ℝ a b ⊆ bdrySq := hSideToSegBdry hn ha_sq hb_sq hna hnb
        exact ⟨(a, b), hab_dir, (hEdgeBdryIff (a, b) hab_dir).mpr hseg_sub, hp_seg⟩

    have hUniqueBdryIncident : ∀ p₀ : ℝ × ℝ, (∃ T₀ ∈ uTris, p₀ ∈ tri2Verts T₀) →
        max (|p₀.1|) (|p₀.2|) = 1 →
        (∃! u : ℝ × ℝ, (p₀, u) ∈ triDirEdges uTris ∧ (u, p₀) ∉ triDirEdges uTris) ∧
        (∃! w : ℝ × ℝ, (w, p₀) ∈ triDirEdges uTris ∧ (p₀, w) ∉ triDirEdges uTris) := by
      intro p₀ hp₀_vert hmax₀
      have hp₀_sq : p₀ ∈ closedSquare2 1 := by
        rcases hp₀_vert with ⟨T₀, hT₀, hv⟩
        exact hTriSubSq T₀ hT₀ (subset_convexHull ℝ _ hv)
      have hp₀_bdry : p₀ ∈ bdrySq := ⟨hp₀_sq, hmax₀⟩
      refine ⟨?_, ?_⟩
      · obtain ⟨n_out, ⟨hn_out, hdn_out, hdd_out⟩, huniq_nout⟩ := hOutZone p₀ hp₀_bdry
        obtain ⟨T, hT, a, b, c, q_plus, hrotT, hab_dir, hna, hnb, hnc, hq_gt, hp₀_seg, hq_seg⟩ :=
          hOutSlide p₀ hp₀_bdry n_out hn_out hdn_out hdd_out
        obtain ⟨hD_abc, hvT, hhT, _⟩ := hRotChainProps hT hrotT
        have ha_sq : a ∈ closedSquare2 1 := hTriSubSq T hT (hhT ▸ subset_convexHull ℝ _ (by simp))
        have hb_sq : b ∈ closedSquare2 1 := hTriSubSq T hT (hhT ▸ subset_convexHull ℝ _ (by simp))
        have hc_sq : c ∈ closedSquare2 1 := hTriSubSq T hT (hhT ▸ subset_convexHull ℝ _ (by simp))
        have hp₀_in_T : p₀ ∈ tri2Verts (a, b, c) :=
          hvT.symm ▸ hMeshVertInHull hp₀_vert hT (hhT ▸ segment_subset_convexHull (by simp) (by simp) hp₀_seg)
        have hda_lt_db : dot2D (rot90 n_out) a < dot2D (rot90 n_out) b :=
          (hSideSign hn_out hc_sq hna hnb hD_abc).2
        have hq_le_b : dot2D (rot90 n_out) q_plus ≤ dot2D (rot90 n_out) b := by
          rw [segment_eq_image] at hq_seg
          rcases hq_seg with ⟨t, ⟨ht0, ht1⟩, hqt⟩
          have hlin : dot2D (rot90 n_out) q_plus =
              (1 - t) * dot2D (rot90 n_out) a + t * dot2D (rot90 n_out) b := by
            rw [← hqt]; dsimp only [dot2D, Prod.fst_add, Prod.snd_add,
              Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
          rw [hlin]; nlinarith
        have hp₀_eq_a : p₀ = a := by
          simp only [tri2Verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hp₀_in_T
          rcases hp₀_in_T with h | h | h
          · exact h
          · exfalso; rw [h] at hq_gt; linarith
          · exfalso; rw [h] at hdn_out; linarith
        rw [hp₀_eq_a]
        have hseg_ab : segment ℝ a b ⊆ bdrySq := hSideToSegBdry hn_out ha_sq hb_sq hna hnb
        refine ⟨b, ⟨hab_dir, (hEdgeBdryIff (a, b) hab_dir).mpr hseg_ab⟩, ?_⟩
        have hOutProp : ∀ u : ℝ × ℝ, (a, u) ∈ triDirEdges uTris → (u, a) ∉ triDirEdges uTris →
            ∃ T_u ∈ uTris, ∃ c_u : ℝ × ℝ,
              ((a, u, c_u) = T_u ∨ (a, u, c_u) = rot2D T_u ∨ (a, u, c_u) = rot2D (rot2D T_u)) ∧
              dot2D n_out u = 1 ∧ dot2D n_out c_u < 1 ∧ dot2D (rot90 n_out) a < dot2D (rot90 n_out) u := by
          intro u hau hnot_ua
          have hseg_au : segment ℝ a u ⊆ bdrySq := (hEdgeBdryIff (a, u) hau).mp hnot_ua
          rw [triDirEdges, List.mem_flatMap] at hau
          obtain ⟨T_u, hT_u, he_Tu⟩ := hau
          obtain ⟨c_u, hc_u⟩ := hEdgeRot he_Tu
          obtain ⟨hD_u, _, hh_u, _⟩ := hRotChainProps hT_u hc_u
          have hu_sq : u ∈ closedSquare2 1 := hTriSubSq T_u hT_u (hh_u ▸ subset_convexHull ℝ _ (by simp))
          have hcu_sq : c_u ∈ closedSquare2 1 := hTriSubSq T_u hT_u (hh_u ▸ subset_convexHull ℝ _ (by simp))
          have hm_au : midPt a u ∈ segment ℝ a u := by
            rw [segment_eq_image]; exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by dsimp [midPt]; norm_num⟩
          obtain ⟨n', hn', hdna', hdnu'⟩ := hMidBdryToSide ha_sq hu_sq (hseg_au hm_au)
          obtain ⟨hdnc', hlt'⟩ := hSideSign hn' hcu_sq hdna' hdnu' hD_u
          have hdu_le1 : dot2D (rot90 n') u ≤ 1 := hDotRotLeOne hn' hu_sq
          have hn'_eq : n' = n_out :=
            (huniq_nout n' ⟨hn', hp₀_eq_a.symm ▸ hdna', hp₀_eq_a.symm ▸ lt_of_lt_of_le hlt' hdu_le1⟩)
          subst hn'_eq
          exact ⟨T_u, hT_u, c_u, hc_u, hdnu', hdnc', hlt'⟩
        have hLeEq : ∀ u₁ u₂ : ℝ × ℝ,
            (a, u₁) ∈ triDirEdges uTris → (u₁, a) ∉ triDirEdges uTris →
            (a, u₂) ∈ triDirEdges uTris → (u₂, a) ∉ triDirEdges uTris →
            dot2D (rot90 n_out) u₁ ≤ dot2D (rot90 n_out) u₂ → u₁ = u₂ := by
          intro u₁ u₂ h1d h1n h2d h2n hle
          obtain ⟨T₁_u, hT₁_u, _, hrot1, hnu1, _, hlt1⟩ := hOutProp u₁ h1d h1n
          obtain ⟨T₂_u, hT₂_u, c₂, hrot2, hnu2, hnc2, hlt2⟩ := hOutProp u₂ h2d h2n
          obtain ⟨_, hv1_u, _, _⟩ := hRotChainProps hT₁_u hrot1
          obtain ⟨_, hv2_u, hh2_u, _⟩ := hRotChainProps hT₂_u hrot2
          let lam : ℝ := (dot2D (rot90 n_out) u₁ - dot2D (rot90 n_out) a) /
                         (dot2D (rot90 n_out) u₂ - dot2D (rot90 n_out) a)
          have hden_pos : 0 < dot2D (rot90 n_out) u₂ - dot2D (rot90 n_out) a := by linarith
          have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (le_of_lt hden_pos)
          have hlam1 : lam ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
          have hu1_seg : u₁ ∈ segment ℝ a u₂ := by
            rw [segment_eq_image]
            refine ⟨lam, ⟨hlam0, hlam1⟩, hOrthoEq hn_out ?_ ?_⟩
            · have hlin : dot2D n_out ((1 - lam) • a + lam • u₂) =
                  (1 - lam) * dot2D n_out a + lam * dot2D n_out u₂ := by
                dsimp only [dot2D, Prod.fst_add, Prod.snd_add,
                  Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
              rw [hlin, hna, hnu2, hnu1]; ring
            · have hlin : dot2D (rot90 n_out) ((1 - lam) • a + lam • u₂) =
                  (1 - lam) * dot2D (rot90 n_out) a + lam * dot2D (rot90 n_out) u₂ := by
                dsimp only [dot2D, Prod.fst_add, Prod.snd_add,
                  Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
              rw [hlin]
              dsimp only [lam]
              field_simp [ne_of_gt hden_pos]
              ring
          have hu1_vert : ∃ T₀ ∈ uTris, u₁ ∈ tri2Verts T₀ :=
            ⟨T₁_u, hT₁_u, hv1_u ▸ by simp [tri2Verts]⟩
          have hu1_in2 : u₁ ∈ tri2Verts (a, u₂, c₂) :=
            hv2_u.symm ▸ hMeshVertInHull hu1_vert hT₂_u (hh2_u ▸ segment_subset_convexHull (by simp) (by simp) hu1_seg)
          simp only [tri2Verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hu1_in2
          rcases hu1_in2 with h | h | h
          · exfalso; rw [h] at hlt1; linarith
          · exact h
          · exfalso; rw [h] at hnu1; linarith
        rintro u ⟨hau, hnot_ua⟩
        rcases le_total (dot2D (rot90 n_out) u) (dot2D (rot90 n_out) b) with hle | hge
        · exact hLeEq u b hau hnot_ua hab_dir ((hEdgeBdryIff (a, b) hab_dir).mpr hseg_ab) hle
        · exact (hLeEq b u hab_dir ((hEdgeBdryIff (a, b) hab_dir).mpr hseg_ab) hau hnot_ua hge).symm
      · obtain ⟨n_in, ⟨hn_in, hdn_in, hdd_in⟩, huniq_nin⟩ := hInZone p₀ hp₀_bdry
        have hp_d_abs := ((hSqIff hn_in p₀).mp hp₀_sq).2
        have hdd_hi : dot2D (rot90 n_in) p₀ ≤ 1 := (abs_le.mp hp_d_abs).2
        obtain ⟨r_av, hr_av, hAv⟩ := hAvoidNonInc p₀
        have hmin_pos : 0 < min r_av (dot2D (rot90 n_in) p₀ + 1) := lt_min hr_av (by linarith)
        let δ : ℝ := (1 / 2) * min r_av (dot2D (rot90 n_in) p₀ + 1)
        have hδ_pos : 0 < δ := mul_pos (by norm_num) hmin_pos
        have hδ_lt_min : δ < min r_av (dot2D (rot90 n_in) p₀ + 1) := by dsimp only [δ]; linarith
        have hδ_lt_av : δ < r_av := lt_of_lt_of_le hδ_lt_min (min_le_left _ _)
        have hδ_le_gap : δ ≤ dot2D (rot90 n_in) p₀ + 1 := le_trans (le_of_lt hδ_lt_min) (min_le_right _ _)
        let q_minus : ℝ × ℝ := p₀ + (-δ) • rot90 n_in
        have hdn_q : dot2D n_in q_minus = 1 := by
          have horth : dot2D n_in (rot90 n_in) = 0 := by dsimp [dot2D, rot90]; ring
          have hlin : dot2D n_in q_minus = dot2D n_in p₀ - δ * dot2D n_in (rot90 n_in) := by
            dsimp only [q_minus, dot2D, rot90, Prod.fst_add, Prod.snd_add,
              Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
          rw [hlin, hdn_in, horth, mul_zero, sub_zero]
        have hdd_q : dot2D (rot90 n_in) q_minus = dot2D (rot90 n_in) p₀ - δ := by
          have hn1 := hNormSq hn_in
          have hlin : dot2D (rot90 n_in) q_minus = dot2D (rot90 n_in) p₀ - δ * (n_in.1 ^ 2 + n_in.2 ^ 2) := by
            dsimp only [q_minus, dot2D, rot90, Prod.fst_add, Prod.snd_add,
              Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
          rw [hlin, hn1, mul_one]
        have hq_sq : q_minus ∈ closedSquare2 1 :=
          (hSqIff hn_in q_minus).mpr ⟨by rw [hdn_q, abs_one], abs_le.mpr ⟨by linarith, by linarith⟩⟩
        have hdist_qp : dist q_minus p₀ < r_av := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          have hmax_d : max (|(rot90 n_in).1|) (|(rot90 n_in).2|) = 1 := by
            rcases hn_in with rfl | rfl | rfl | rfl <;> norm_num [rot90]
          have h1 : |q_minus.1 - p₀.1| = δ * |(rot90 n_in).1| := by
            dsimp [q_minus]; simp [abs_mul, abs_of_pos hδ_pos]
          have h2 : |q_minus.2 - p₀.2| = δ * |(rot90 n_in).2| := by
            dsimp [q_minus]; simp [abs_mul, abs_of_pos hδ_pos]
          rw [h1, h2, ← mul_max_of_nonneg _ _ (le_of_lt hδ_pos), hmax_d, mul_one]
          exact hδ_lt_av
        have hqp_ne : p₀ ≠ q_minus := by
          intro heq; have := congr_arg (dot2D (rot90 n_in)) heq; linarith [hdd_q]
        have hq_cov : q_minus ∈ {x : ℝ × ℝ | ∃ T ∈ uTris, x ∈ triHull2D T} := hCover ▸ hq_sq
        obtain ⟨T, hT, hq_T⟩ := hq_cov
        have hp_T : p₀ ∈ triHull2D T := hAv q_minus (Metric.mem_ball.mpr hdist_qp) T hT hq_T
        obtain ⟨a, b, c, hrotT, hab_dir, hna, hnb, hnc, hp₀_seg, hq_seg⟩ :=
          hSupportLine hn_in hT hp_T hq_T hqp_ne hdn_in hdn_q
        obtain ⟨hD_abc, hvT, hhT, _⟩ := hRotChainProps hT hrotT
        have ha_sq : a ∈ closedSquare2 1 := hTriSubSq T hT (hhT ▸ subset_convexHull ℝ _ (by simp))
        have hb_sq : b ∈ closedSquare2 1 := hTriSubSq T hT (hhT ▸ subset_convexHull ℝ _ (by simp))
        have hc_sq : c ∈ closedSquare2 1 := hTriSubSq T hT (hhT ▸ subset_convexHull ℝ _ (by simp))
        have hp₀_in_T : p₀ ∈ tri2Verts (a, b, c) :=
          hvT.symm ▸ hMeshVertInHull hp₀_vert hT (hhT ▸ segment_subset_convexHull (by simp) (by simp) hp₀_seg)
        have hda_lt_db : dot2D (rot90 n_in) a < dot2D (rot90 n_in) b :=
          (hSideSign hn_in hc_sq hna hnb hD_abc).2
        have ha_le_q : dot2D (rot90 n_in) a ≤ dot2D (rot90 n_in) q_minus := by
          rw [segment_eq_image] at hq_seg
          rcases hq_seg with ⟨t, ⟨ht0, ht1⟩, hqt⟩
          have hlin : dot2D (rot90 n_in) q_minus =
              (1 - t) * dot2D (rot90 n_in) a + t * dot2D (rot90 n_in) b := by
            rw [← hqt]; dsimp only [dot2D, Prod.fst_add, Prod.snd_add,
              Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
          rw [hlin]; nlinarith
        have hp₀_eq_b : p₀ = b := by
          simp only [tri2Verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hp₀_in_T
          rcases hp₀_in_T with h | h | h
          · exfalso; rw [h] at hdd_q; linarith
          · exact h
          · exfalso; rw [h] at hdn_in; linarith
        rw [hp₀_eq_b]
        have hseg_ab : segment ℝ a b ⊆ bdrySq := hSideToSegBdry hn_in ha_sq hb_sq hna hnb
        refine ⟨a, ⟨hab_dir, (hEdgeBdryIff (a, b) hab_dir).mpr hseg_ab⟩, ?_⟩
        have hInProp : ∀ w : ℝ × ℝ, (w, b) ∈ triDirEdges uTris → (b, w) ∉ triDirEdges uTris →
            ∃ T_w ∈ uTris, ∃ c_w : ℝ × ℝ,
              ((w, b, c_w) = T_w ∨ (w, b, c_w) = rot2D T_w ∨ (w, b, c_w) = rot2D (rot2D T_w)) ∧
              dot2D n_in w = 1 ∧ dot2D n_in c_w < 1 ∧ dot2D (rot90 n_in) w < dot2D (rot90 n_in) b := by
          intro w hwb hnot_bw
          have hseg_wb : segment ℝ w b ⊆ bdrySq := (hEdgeBdryIff (w, b) hwb).mp hnot_bw
          rw [triDirEdges, List.mem_flatMap] at hwb
          obtain ⟨T_w, hT_w, he_Tw⟩ := hwb
          obtain ⟨c_w, hc_w⟩ := hEdgeRot he_Tw
          obtain ⟨hD_w, _, hh_w, _⟩ := hRotChainProps hT_w hc_w
          have hw_sq : w ∈ closedSquare2 1 := hTriSubSq T_w hT_w (hh_w ▸ subset_convexHull ℝ _ (by simp))
          have hcw_sq : c_w ∈ closedSquare2 1 := hTriSubSq T_w hT_w (hh_w ▸ subset_convexHull ℝ _ (by simp))
          have hm_wb : midPt w b ∈ segment ℝ w b := by
            rw [segment_eq_image]; exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by dsimp [midPt]; norm_num⟩
          obtain ⟨n', hn', hdnw', hdnb'⟩ := hMidBdryToSide hw_sq hb_sq (hseg_wb hm_wb)
          obtain ⟨hdnc', hlt'⟩ := hSideSign hn' hcw_sq hdnw' hdnb' hD_w
          have hdw_ge : -1 ≤ dot2D (rot90 n') w := (abs_le.mp ((hSqIff hn' w).mp hw_sq).2).1
          have hn'_eq : n' = n_in :=
            huniq_nin n' ⟨hn', hp₀_eq_b.symm ▸ hdnb', hp₀_eq_b.symm ▸ lt_of_le_of_lt hdw_ge hlt'⟩
          subst hn'_eq
          exact ⟨T_w, hT_w, c_w, hc_w, hdnw', hdnc', hlt'⟩
        have hGeEq : ∀ w₁ w₂ : ℝ × ℝ,
            (w₁, b) ∈ triDirEdges uTris → (b, w₁) ∉ triDirEdges uTris →
            (w₂, b) ∈ triDirEdges uTris → (b, w₂) ∉ triDirEdges uTris →
            dot2D (rot90 n_in) w₂ ≤ dot2D (rot90 n_in) w₁ → w₁ = w₂ := by
          intro w₁ w₂ h1d h1n h2d h2n hle
          obtain ⟨T₁_w, hT₁_w, _, hrot1, hnw1, _, hlt1⟩ := hInProp w₁ h1d h1n
          obtain ⟨T₂_w, hT₂_w, c₂, hrot2, hnw2, hnc2, hlt2⟩ := hInProp w₂ h2d h2n
          obtain ⟨_, hv1_w, _, _⟩ := hRotChainProps hT₁_w hrot1
          obtain ⟨_, hv2_w, hh2_w, _⟩ := hRotChainProps hT₂_w hrot2
          let lam : ℝ := (dot2D (rot90 n_in) b - dot2D (rot90 n_in) w₁) /
                         (dot2D (rot90 n_in) b - dot2D (rot90 n_in) w₂)
          have hden_pos : 0 < dot2D (rot90 n_in) b - dot2D (rot90 n_in) w₂ := by linarith
          have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (le_of_lt hden_pos)
          have hlam1 : lam ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
          have hw1_seg : w₁ ∈ segment ℝ b w₂ := by
            rw [segment_eq_image]
            refine ⟨lam, ⟨hlam0, hlam1⟩, hOrthoEq hn_in ?_ ?_⟩
            · have hlin : dot2D n_in ((1 - lam) • b + lam • w₂) =
                  (1 - lam) * dot2D n_in b + lam * dot2D n_in w₂ := by
                dsimp only [dot2D, Prod.fst_add, Prod.snd_add,
                  Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
              rw [hlin, hnb, hnw2, hnw1]; ring
            · have hlin : dot2D (rot90 n_in) ((1 - lam) • b + lam • w₂) =
                  (1 - lam) * dot2D (rot90 n_in) b + lam * dot2D (rot90 n_in) w₂ := by
                dsimp only [dot2D, Prod.fst_add, Prod.snd_add,
                  Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
              rw [hlin]
              dsimp only [lam]
              field_simp [ne_of_gt hden_pos]
              ring
          have hw1_vert : ∃ T₀ ∈ uTris, w₁ ∈ tri2Verts T₀ :=
            ⟨T₁_w, hT₁_w, hv1_w ▸ by simp [tri2Verts]⟩
          have hw1_in2 : w₁ ∈ tri2Verts (w₂, b, c₂) :=
            hv2_w.symm ▸ hMeshVertInHull hw1_vert hT₂_w (hh2_w ▸ segment_subset_convexHull (by simp) (by simp) hw1_seg)
          simp only [tri2Verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hw1_in2
          rcases hw1_in2 with h | h | h
          · exact h
          · exfalso; rw [h] at hlt1; linarith
          · exfalso; rw [h] at hnw1; linarith
        rintro w ⟨hwb, hnot_bw⟩
        rcases le_total (dot2D (rot90 n_in) a) (dot2D (rot90 n_in) w) with hle | hge
        · exact hGeEq w a hwb hnot_bw hab_dir ((hEdgeBdryIff (a, b) hab_dir).mpr hseg_ab) hle
        · exact (hGeEq a w hab_dir ((hEdgeBdryIff (a, b) hab_dir).mpr hseg_ab) hwb hnot_bw hge).symm

    exact ⟨hNodupDir2D, hEdgeBdryIff, hPerimCover, hUniqueBdryIncident⟩

  obtain ⟨hNodupDir2D, hEdgeBdryIff, hPerimCover, hUniqueBdryIncident⟩ := hStage2
  clear hbary_rec hbary_uniq hbary_aff hbary_verts htriHull_iff hseg_bary htriInt_iff htriInt_open

  
  
  
  let liftTri : Tri2D → AnnTri3 := fun T => (lift02 T.1, lift02 T.2.1, lift02 T.2.2)
  let K_sq : List AnnTri3 := uTris.map liftTri

  have hlift_coord : ∀ p : ℝ × ℝ, (lift02 p) 0 = p.1 ∧ (lift02 p) 1 = 0 ∧ (lift02 p) 2 = p.2 := by
    intro p; simp [lift02, BraidClosure.mkR3]

  let lift02Lin : (ℝ × ℝ) →ₗ[ℝ] R3 := {
    toFun := lift02
    map_add' := fun x y => by ext i; fin_cases i <;> simp [lift02, BraidClosure.mkR3]
    map_smul' := fun r x => by ext i; fin_cases i <;> simp [lift02, BraidClosure.mkR3]
  }
  let proj02Lin : R3 →ₗ[ℝ] (ℝ × ℝ) := {
    toFun := fun u => (u 0, u 2)
    map_add' := fun x y => by ext <;> simp
    map_smul' := fun r x => by ext <;> simp
  }

  have hproj_lift : ∀ p : ℝ × ℝ, proj02Lin (lift02 p) = p := by
    intro p; ext
    · exact (hlift_coord p).1
    · exact (hlift_coord p).2.2

  have hInj_lift : Function.Injective lift02 :=
    Function.LeftInverse.injective hproj_lift

  have hInj_prod : Function.Injective (Prod.map lift02 lift02) := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    simp only [Prod.map, Prod.mk.injEq] at h
    exact Prod.ext (hInj_lift h.1) (hInj_lift h.2)

  have hInj_liftTri : Function.Injective liftTri := by
    rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h
    simp only [liftTri, Prod.mk.injEq] at h
    exact Prod.ext (hInj_lift h.1) (Prod.ext (hInj_lift h.2.1) (hInj_lift h.2.2))

  have hannTriSet_eq : ∀ T : Tri2D, annTriSet (liftTri T) = lift02 '' triHull2D T := by
    intro T
    dsimp only [annTriSet, triHull2D, liftTri]
    have himg : lift02Lin '' ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)) =
        ({lift02 T.1, lift02 T.2.1, lift02 T.2.2} : Set R3) := by
      simp [lift02Lin]
    rw [← himg, ← LinearMap.image_convexHull]
    rfl

  have hseg_lift : ∀ a b : ℝ × ℝ, segment ℝ (lift02 a) (lift02 b) = lift02 '' segment ℝ a b := by
    intro a b
    rw [← convexHull_pair, ← convexHull_pair]
    change convexHull ℝ ({lift02 a, lift02 b} : Set R3) = lift02Lin '' convexHull ℝ ({a, b} : Set (ℝ × ℝ))
    rw [LinearMap.image_convexHull]
    simp [lift02Lin]

  have hK_ne : K_sq ≠ [] := by
    cases h : uTris with
    | nil => exact absurd h hNe
    | cons _ _ => simp [K_sq, h]

  have hDet_K : ∀ d ∈ K_sq, 0 < annTriDet02 d := by
    intro d hd
    rcases List.mem_map.mp hd with ⟨T, hT, rfl⟩
    have h02 : annTriDet02 (liftTri T) = det2D (T.2.1 - T.1) (T.2.2 - T.1) := by
      simp only [annTriDet02, det2D, liftTri, (hlift_coord _).1, (hlift_coord _).2.2,
        Prod.fst_sub, Prod.snd_sub]
    rw [h02]
    exact hDet T hT

  have hDirEq : annDirEdges K_sq = (triDirEdges uTris).map (Prod.map lift02 lift02) := by
    have haux : ∀ L : List Tri2D,
        annDirEdges (L.map liftTri) = (triDirEdges L).map (Prod.map lift02 lift02) := by
      intro L
      induction L with
      | nil => rfl
      | cons T rest ih =>
        dsimp only [annDirEdges, triDirEdges, liftTri] at ih ⊢
        rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, List.map_append, ih]
        rfl
    exact haux uTris

  have hBdryEdgesEq : ∀ e₃ : R3 × R3,
      e₃ ∈ annBdryEdges K_sq ↔
        ∃ e ∈ triDirEdges uTris, (e.2, e.1) ∉ triDirEdges uTris ∧ e₃ = (lift02 e.1, lift02 e.2) := by
    intro e₃
    dsimp only [annBdryEdges]
    rw [List.mem_filter, (@decide_eq_true_eq _ (Classical.propDecidable _)), hDirEq]
    constructor
    · rintro ⟨he₃, hnot⟩
      rcases List.mem_map.mp he₃ with ⟨e, he, rfl⟩
      refine ⟨e, he, ?_, rfl⟩
      intro hrev
      exact hnot (List.mem_map.mpr ⟨(e.2, e.1), hrev, rfl⟩)
    · rintro ⟨e, he, hnot, rfl⟩
      refine ⟨List.mem_map.mpr ⟨e, he, rfl⟩, ?_⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨e', he', heq⟩
      have hpair : e' = (e.2, e.1) := hInj_prod heq
      exact hnot (hpair ▸ he')

  have hBdryCarrierEq : annBdryCarrier K_sq = lift02 '' bdrySq := by
    ext y
    simp only [annBdryCarrier, Set.mem_ofPred_eq, Set.mem_image, hBdryEdgesEq, ← hPerimCover]
    constructor
    · rintro ⟨_, ⟨e, he, hnot, rfl⟩, hy⟩
      dsimp only at hy
      rw [hseg_lift] at hy
      rcases hy with ⟨p, hp, rfl⟩
      exact ⟨p, ⟨e, he, hnot, hp⟩, rfl⟩
    · rintro ⟨p, ⟨e, he, hnot, hp⟩, rfl⟩
      refine ⟨(lift02 e.1, lift02 e.2), ⟨e, he, hnot, rfl⟩, ?_⟩
      dsimp only
      rw [hseg_lift]
      exact ⟨p, hp, rfl⟩

  let arrowAt2D : ℝ × ℝ → Tri2D → Option ((ℝ × ℝ) × (ℝ × ℝ)) := fun p₀ T =>
    if @decide (p₀ = T.1) (Classical.propDecidable _) then some (T.2.1, T.2.2)
    else if @decide (p₀ = T.2.1) (Classical.propDecidable _) then some (T.2.2, T.1)
    else if @decide (p₀ = T.2.2) (Classical.propDecidable _) then some (T.1, T.2.1)
    else none

  have hLinkArrowsEq : ∀ p₀ : ℝ × ℝ,
      annLinkArrows K_sq (lift02 p₀) =
        (uTris.filterMap (arrowAt2D p₀)).map (Prod.map lift02 lift02) := by
    intro p₀
    have haux : ∀ L : List Tri2D,
        annLinkArrows (L.map liftTri) (lift02 p₀) =
          (L.filterMap (arrowAt2D p₀)).map (Prod.map lift02 lift02) := by
      intro L
      induction L with
      | nil => rfl
      | cons T rest ih =>
        dsimp only [annLinkArrows] at ih ⊢
        rw [List.map_cons, List.filterMap_cons, List.filterMap_cons]
        dsimp only [liftTri, arrowAt2D]
        by_cases h1 : p₀ = T.1
        · have h1L : lift02 p₀ = lift02 T.1 := congr_arg lift02 h1
          rw [@decide_eq_true _ (Classical.propDecidable _) h1L,
              @decide_eq_true _ (Classical.propDecidable _) h1]
          simp only [↓reduceIte, List.map_cons]
          exact congr_arg _ ih
        · have h1L : ¬ (lift02 p₀ = lift02 T.1) := fun h => h1 (hInj_lift h)
          rw [@decide_eq_false _ (Classical.propDecidable _) h1L,
              @decide_eq_false _ (Classical.propDecidable _) h1]
          by_cases h2 : p₀ = T.2.1
          · have h2L : lift02 p₀ = lift02 T.2.1 := congr_arg lift02 h2
            rw [@decide_eq_true _ (Classical.propDecidable _) h2L,
                @decide_eq_true _ (Classical.propDecidable _) h2]
            simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons]
            exact congr_arg _ ih
          · have h2L : ¬ (lift02 p₀ = lift02 T.2.1) := fun h => h2 (hInj_lift h)
            rw [@decide_eq_false _ (Classical.propDecidable _) h2L,
                @decide_eq_false _ (Classical.propDecidable _) h2]
            by_cases h3 : p₀ = T.2.2
            · have h3L : lift02 p₀ = lift02 T.2.2 := congr_arg lift02 h3
              rw [@decide_eq_true _ (Classical.propDecidable _) h3L,
                  @decide_eq_true _ (Classical.propDecidable _) h3]
              simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons]
              exact congr_arg _ ih
            · have h3L : ¬ (lift02 p₀ = lift02 T.2.2) := fun h => h3 (hInj_lift h)
              rw [@decide_eq_false _ (Classical.propDecidable _) h3L,
                  @decide_eq_false _ (Classical.propDecidable _) h3]
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact ih
    exact haux uTris

  have hArrowAtRot : ∀ {p₀ : ℝ × ℝ} {T : Tri2D} {e : (ℝ × ℝ) × (ℝ × ℝ)},
      arrowAt2D p₀ T = some e →
      ((p₀, e.1, e.2) = T ∨ (p₀, e.1, e.2) = rot2D T ∨ (p₀, e.1, e.2) = rot2D (rot2D T)) ∧
      (p₀, e.1) ∈ [(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)] ∧
      (e.2, p₀) ∈ [(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)] := by
    intro p₀ T e h
    dsimp only [arrowAt2D] at h
    by_cases h1 : p₀ = T.1
    · rw [@decide_eq_true _ (Classical.propDecidable _) h1] at h
      simp only [↓reduceIte, Option.some.injEq] at h
      subst h; subst h1
      exact ⟨Or.inl rfl, by simp, by simp⟩
    · rw [@decide_eq_false _ (Classical.propDecidable _) h1] at h
      by_cases h2 : p₀ = T.2.1
      · rw [@decide_eq_true _ (Classical.propDecidable _) h2] at h
        simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
        subst h; subst h2
        exact ⟨Or.inr (Or.inl rfl), by simp, by simp⟩
      · rw [@decide_eq_false _ (Classical.propDecidable _) h2] at h
        by_cases h3 : p₀ = T.2.2
        · rw [@decide_eq_true _ (Classical.propDecidable _) h3] at h
          simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
          subst h; subst h3
          exact ⟨Or.inr (Or.inr rfl), by simp, by simp⟩
        · rw [@decide_eq_false _ (Classical.propDecidable _) h3] at h
          simp at h

  have hVertexFans : ∀ v ∈ annSurfVerts K_sq, IsValidVertexFan (annLinkArrows K_sq v) v := by
    clear hCont hAff hConf hCover hDirEq hBdryEdgesEq hBdryCarrierEq hseg_lift hannTriSet_eq
    intro v hv
    dsimp only [annSurfVerts] at hv
    rw [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap] at hv
    obtain ⟨t₀, ht₀, hvt₀⟩ := hv
    obtain ⟨T₀, hT₀, rfl⟩ := List.mem_map.mp ht₀
    have hex_p₀ : ∃ p₀ : ℝ × ℝ, p₀ ∈ tri2Verts T₀ ∧ v = lift02 p₀ := by
      simp only [liftTri, List.mem_cons, List.not_mem_nil, or_false] at hvt₀
      rcases hvt₀ with rfl | rfl | rfl
      · exact ⟨T₀.1, by simp [tri2Verts], rfl⟩
      · exact ⟨T₀.2.1, by simp [tri2Verts], rfl⟩
      · exact ⟨T₀.2.2, by simp [tri2Verts], rfl⟩
    obtain ⟨p₀, hp₀_T₀, rfl⟩ := hex_p₀
    have hp₀_vert : ∃ T ∈ uTris, p₀ ∈ tri2Verts T := ⟨T₀, hT₀, hp₀_T₀⟩
    have hp₀_sq : p₀ ∈ closedSquare2 1 :=
      hTriSubSq T₀ hT₀ (subset_convexHull ℝ _ hp₀_T₀)
    let arrows2D := uTris.filterMap (arrowAt2D p₀)
    rw [hLinkArrowsEq p₀]

    have harrows_ne : arrows2D ≠ [] := by
      have hex_opt : ∃ e₀, arrowAt2D p₀ T₀ = some e₀ := by
        dsimp only [arrowAt2D]
        by_cases h1 : p₀ = T₀.1
        · rw [@decide_eq_true _ (Classical.propDecidable _) h1]; exact ⟨_, rfl⟩
        · rw [@decide_eq_false _ (Classical.propDecidable _) h1]
          by_cases h2 : p₀ = T₀.2.1
          · rw [@decide_eq_true _ (Classical.propDecidable _) h2]; exact ⟨_, rfl⟩
          · rw [@decide_eq_false _ (Classical.propDecidable _) h2]
            simp only [tri2Verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hp₀_T₀
            rcases hp₀_T₀ with h | h | h
            · exact absurd h h1
            · exact absurd h h2
            · rw [@decide_eq_true _ (Classical.propDecidable _) h]; exact ⟨_, rfl⟩
      obtain ⟨e₀, he₀⟩ := hex_opt
      intro hnil
      have hmem : e₀ ∈ arrows2D := List.mem_filterMap.mpr ⟨T₀, hT₀, he₀⟩
      rw [hnil] at hmem
      exact List.not_mem_nil hmem

    have hSublistFstSnd : ∀ L : List Tri2D,
        ((L.filterMap (arrowAt2D p₀)).map (fun e => (p₀, e.1))).Sublist (triDirEdges L) ∧
        ((L.filterMap (arrowAt2D p₀)).map (fun e => (e.2, p₀))).Sublist (triDirEdges L) := by
      intro L
      induction L with
      | nil => exact ⟨List.Sublist.slnil, List.Sublist.slnil⟩
      | cons T rest ih =>
        rw [List.filterMap_cons, triDirEdges, List.flatMap_cons]
        cases hopt : arrowAt2D p₀ T with
        | none =>
          exact ⟨ih.1.trans (List.sublist_append_right _ _),
                 ih.2.trans (List.sublist_append_right _ _)⟩
        | some e =>
          obtain ⟨_, hout, hin⟩ := hArrowAtRot hopt
          have hs1 : [(p₀, e.1)].Sublist [(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)] := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hout
            rcases hout with h | h | h <;> rw [h]
            · exact List.Sublist.cons_cons _ (List.nil_sublist _)
            · exact List.Sublist.cons _ (List.Sublist.cons_cons _ (List.nil_sublist _))
            · exact List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.cons_cons _ (List.nil_sublist _)))
          have hs2 : [(e.2, p₀)].Sublist [(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)] := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hin
            rcases hin with h | h | h <;> rw [h]
            · exact List.Sublist.cons_cons _ (List.nil_sublist _)
            · exact List.Sublist.cons _ (List.Sublist.cons_cons _ (List.nil_sublist _))
            · exact List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.cons_cons _ (List.nil_sublist _)))
          exact ⟨hs1.append ih.1, hs2.append ih.2⟩

    have hNodupFst : (arrows2D.map Prod.fst).Nodup := by
      have hsub := (hSublistFstSnd uTris).1
      have hmap : (arrows2D.map Prod.fst).map (fun x => (p₀, x)) =
          arrows2D.map (fun e => (p₀, e.1)) := by rw [List.map_map]; rfl
      exact List.Nodup.of_map _ (hmap.symm ▸ hNodupDir2D.sublist hsub)

    have hNodupSnd : (arrows2D.map Prod.snd).Nodup := by
      have hsub := (hSublistFstSnd uTris).2
      have hmap : (arrows2D.map Prod.snd).map (fun x => (x, p₀)) =
          arrows2D.map (fun e => (e.2, p₀)) := by rw [List.map_map]; rfl
      exact List.Nodup.of_map _ (hmap.symm ▸ hNodupDir2D.sublist hsub)

    have hMemFstIff : ∀ x : ℝ × ℝ, x ∈ arrows2D.map Prod.fst ↔ (p₀, x) ∈ triDirEdges uTris := by
      intro x
      constructor
      · intro hx
        rcases List.mem_map.mp hx with ⟨⟨a, b⟩, hab, rfl⟩
        rcases List.mem_filterMap.mp hab with ⟨T, hT, hopt⟩
        exact List.mem_flatMap.mpr ⟨T, hT, (hArrowAtRot hopt).2.1⟩
      · intro hx
        rw [triDirEdges, List.mem_flatMap] at hx
        obtain ⟨T, hT, hxT⟩ := hx
        obtain ⟨hne1, hne2, hne3⟩ := hDetVertsNe (hDet T hT)
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hxT
        rcases hxT with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine List.mem_map.mpr ⟨(T.2.1, T.2.2), List.mem_filterMap.mpr ⟨T, hT, ?_⟩, rfl⟩
          dsimp only [arrowAt2D]; rw [@decide_eq_true _ (Classical.propDecidable _) rfl]; rfl
        · refine List.mem_map.mpr ⟨(T.2.2, T.1), List.mem_filterMap.mpr ⟨T, hT, ?_⟩, rfl⟩
          dsimp only [arrowAt2D]
          rw [@decide_eq_false _ (Classical.propDecidable _) (Ne.symm hne1),
              @decide_eq_true _ (Classical.propDecidable _) rfl]; rfl
        · refine List.mem_map.mpr ⟨(T.1, T.2.1), List.mem_filterMap.mpr ⟨T, hT, ?_⟩, rfl⟩
          dsimp only [arrowAt2D]
          rw [@decide_eq_false _ (Classical.propDecidable _) hne3,
              @decide_eq_false _ (Classical.propDecidable _) (Ne.symm hne2),
              @decide_eq_true _ (Classical.propDecidable _) rfl]; rfl

    have hMemSndIff : ∀ x : ℝ × ℝ, x ∈ arrows2D.map Prod.snd ↔ (x, p₀) ∈ triDirEdges uTris := by
      intro x
      constructor
      · intro hx
        rcases List.mem_map.mp hx with ⟨⟨a, b⟩, hab, rfl⟩
        rcases List.mem_filterMap.mp hab with ⟨T, hT, hopt⟩
        exact List.mem_flatMap.mpr ⟨T, hT, (hArrowAtRot hopt).2.2⟩
      · intro hx
        rw [triDirEdges, List.mem_flatMap] at hx
        obtain ⟨T, hT, hxT⟩ := hx
        obtain ⟨hne1, hne2, hne3⟩ := hDetVertsNe (hDet T hT)
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hxT
        rcases hxT with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine List.mem_map.mpr ⟨(T.2.2, T.1), List.mem_filterMap.mpr ⟨T, hT, ?_⟩, rfl⟩
          dsimp only [arrowAt2D]
          rw [@decide_eq_false _ (Classical.propDecidable _) (Ne.symm hne1),
              @decide_eq_true _ (Classical.propDecidable _) rfl]; rfl
        · refine List.mem_map.mpr ⟨(T.1, T.2.1), List.mem_filterMap.mpr ⟨T, hT, ?_⟩, rfl⟩
          dsimp only [arrowAt2D]
          rw [@decide_eq_false _ (Classical.propDecidable _) hne3,
              @decide_eq_false _ (Classical.propDecidable _) (Ne.symm hne2),
              @decide_eq_true _ (Classical.propDecidable _) rfl]; rfl
        · refine List.mem_map.mpr ⟨(T.2.1, T.2.2), List.mem_filterMap.mpr ⟨T, hT, ?_⟩, rfl⟩
          dsimp only [arrowAt2D]; rw [@decide_eq_true _ (Classical.propDecidable _) rfl]; rfl

    have hArrowGeom : ∀ {e : (ℝ × ℝ) × (ℝ × ℝ)}, e ∈ arrows2D →
        0 < det2D (e.1 - p₀) (e.2 - p₀) ∧ e.1 ≠ p₀ ∧ e.2 ≠ p₀ ∧
        ∃ r : Fin uTris.length,
          arrowAt2D p₀ (uTris[r.val]'r.isLt) = some e ∧
          triHull2D (p₀, e.1, e.2) = triHull2D (uTris[r.val]'r.isLt) ∧
          triInt2D (p₀, e.1, e.2) = triInt2D (uTris[r.val]'r.isLt) := by
      intro e he
      obtain ⟨T, hT, hopt⟩ := List.mem_filterMap.mp he
      obtain ⟨r_idx, hr_lt, rfl⟩ := List.mem_iff_getElem.mp hT
      obtain ⟨hrot, _, _⟩ := hArrowAtRot hopt
      obtain ⟨hD_e, _, hh_e, hi_e⟩ := hRotChainProps (List.getElem_mem hr_lt) hrot
      obtain ⟨hne1, _, hne3⟩ := hDetVertsNe hD_e
      exact ⟨hD_e, hne1.symm, hne3, ⟨r_idx, hr_lt⟩, hopt, hh_e, hi_e⟩

    have hAvoidP0 : ∀ e ∈ arrows2D, e.1 ≠ p₀ ∧ e.2 ≠ p₀ :=
      fun e he => ⟨(hArrowGeom he).2.1, (hArrowGeom he).2.2.1⟩

    rcases lt_or_eq_of_le (max_le hp₀_sq.1 hp₀_sq.2) with hmax_lt | hmax_eq
    · 
      have hp₀_not_bdry : p₀ ∉ bdrySq := fun hb => by linarith [hb.2]
      have hBal : ∀ x : ℝ × ℝ, x ∈ arrows2D.map Prod.fst ↔ x ∈ arrows2D.map Prod.snd := by
        intro x
        rw [hMemFstIff, hMemSndIff]
        constructor
        · intro hpx
          by_contra hnot
          have hsub := (hEdgeBdryIff (p₀, x) hpx).mp hnot
          exact hp₀_not_bdry (hsub (left_mem_segment ℝ p₀ x))
        · intro hxp
          by_contra hnot
          have hsub := (hEdgeBdryIff (x, p₀) hxp).mp hnot
          exact hp₀_not_bdry (hsub (right_mem_segment ℝ x p₀))
      obtain ⟨cs, rem, hcs_ne, hcs_nodup, hp₀_not_cs, hperm⟩ :=
        (hGraphSplit p₀ arrows2D harrows_ne hNodupFst hNodupSnd hAvoidP0).1 hBal
      have hcs_mem : ∀ i : Fin cs.length,
          (cs[i.val]'i.isLt,
           cs[(i.val + 1) % cs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ∈ arrows2D := by
        intro i
        apply hperm.mem_iff.mpr
        exact List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
      have hcs_det : ∀ i : Fin cs.length,
          0 < det2D (cs[i.val]'i.isLt - p₀)
                    (cs[(i.val + 1) % cs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) - p₀) :=
        fun i => (hArrowGeom (hcs_mem i)).1
      obtain ⟨hcs_ge3, r, hr_pos, hball_sub⟩ := hConeBall p₀ cs hcs_ne hcs_det
      have hrem_nil : rem = [] := by
        cases hrem : rem with
        | nil => rfl
        | cons e_star rem_tl =>
          exfalso
          have hperm' : arrows2D.Perm (cycEdgeList cs ++ (e_star :: rem_tl)) := hrem ▸ hperm
          have he_star_mem : e_star ∈ arrows2D :=
            hperm'.mem_iff.mpr (List.mem_append_right _ List.mem_cons_self)
          obtain ⟨hD_star, _, _, r_star, hopt_star, _, hint_star⟩ := hArrowGeom he_star_mem
          have hnf_app : ((cycEdgeList cs).map Prod.fst ++ (e_star :: rem_tl).map Prod.fst).Nodup := by
            rw [← List.map_append]
            exact (hperm'.map Prod.fst).nodup_iff.mp hNodupFst
          have hdisj_fst := (List.nodup_append.mp hnf_app).2.2
          obtain ⟨q, hq_ball, hq_int⟩ := (hOpenIntRayAndOverlap hD_star).1 r hr_pos
          have hq_union := hball_sub hq_ball
          rw [Set.mem_iUnion] at hq_union
          obtain ⟨i, hq_hull_i⟩ := hq_union
          obtain ⟨hD_i, _, _, r_i, hopt_i, hhull_i, hint_i⟩ := hArrowGeom (hcs_mem i)
          have hr_ne : r_star ≠ r_i := by
            intro hreq
            rw [hreq] at hopt_star
            have he_eq : e_star = (cs[i.val]'i.isLt,
                cs[(i.val + 1) % cs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) :=
              Option.some.inj (hopt_star.symm.trans hopt_i)
            have hin_cyc : e_star.1 ∈ (cycEdgeList cs).map Prod.fst := by
              rw [he_eq]
              exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, rfl⟩
            exact hdisj_fst e_star.1 hin_cyc e_star.1 List.mem_cons_self rfl
          have hnot_disj :=
            (hOpenIntRayAndOverlap hD_star).2 _ hD_i q hq_int hq_hull_i
          rw [hint_star, hint_i] at hnot_disj
          have hp_pair := List.pairwise_iff_getElem.mp hDisjInt
          rcases lt_trichotomy r_star.val r_i.val with hlt | heq | hgt
          · exact hnot_disj (hp_pair r_star.val r_i.val r_star.isLt r_i.isLt hlt)
          · exact hr_ne (Fin.ext heq)
          · exact hnot_disj (hp_pair r_i.val r_star.val r_i.isLt r_star.isLt hgt).symm
      rw [hrem_nil, List.append_nil] at hperm
      let us₃ := cs.map lift02
      refine ⟨us₃, hcs_nodup.map hInj_lift,
        fun h => hp₀_not_cs ((List.mem_map_of_injective hInj_lift).mp h),
        Or.inl ⟨by simpa [us₃] using hcs_ge3, ?_⟩⟩
      refine (hperm.map (Prod.map lift02 lift02)).trans ?_
      have hlist_eq : (cycEdgeList cs).map (Prod.map lift02 lift02) =
          (List.finRange us₃.length).map fun i =>
            (us₃[i.val]'i.isLt,
             us₃[(i.val + 1) % us₃.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) := by
        apply List.ext_getElem
        · simp [cycEdgeList, us₃]
        · intro k hk1 hk2
          simp [cycEdgeList, us₃, Prod.map]
      rw [hlist_eq]
    · 
      obtain ⟨⟨u_start, ⟨hu_d, hu_n⟩, hu_uniq⟩, ⟨w_end, ⟨hw_d, hw_n⟩, hw_uniq⟩⟩ :=
        hUniqueBdryIncident p₀ hp₀_vert hmax_eq
      have hSrc : ∀ x : ℝ × ℝ,
          (x ∈ arrows2D.map Prod.fst ∧ x ∉ arrows2D.map Prod.snd) ↔ x = u_start := by
        intro x
        rw [hMemFstIff, hMemSndIff]
        exact ⟨fun h => hu_uniq x h, fun h => h ▸ ⟨hu_d, hu_n⟩⟩
      have hSnk : ∀ x : ℝ × ℝ,
          (x ∈ arrows2D.map Prod.snd ∧ x ∉ arrows2D.map Prod.fst) ↔ x = w_end := by
        intro x
        rw [hMemSndIff, hMemFstIff]
        exact ⟨fun h => hw_uniq x h, fun h => h ▸ ⟨hw_d, hw_n⟩⟩
      obtain ⟨us, rem, hus_ge2, hus_nodup, hp₀_not_us, hperm, hrem_bal⟩ :=
        (hGraphSplit p₀ arrows2D harrows_ne hNodupFst hNodupSnd hAvoidP0).2 u_start w_end hSrc hSnk
      have hrem_nil : rem = [] := by
        by_contra hrem_ne
        have hrem_sub : ∀ e ∈ rem, e ∈ arrows2D :=
          fun e he => hperm.mem_iff.mpr (List.mem_append_right _ he)
        have hrem_nf : (rem.map Prod.fst).Nodup := by
          have := (hperm.map Prod.fst).nodup_iff.mp hNodupFst
          rw [List.map_append] at this
          exact (List.nodup_append.mp this).2.1
        have hrem_ns : (rem.map Prod.snd).Nodup := by
          have := (hperm.map Prod.snd).nodup_iff.mp hNodupSnd
          rw [List.map_append] at this
          exact (List.nodup_append.mp this).2.1
        have hrem_av : ∀ e ∈ rem, e.1 ≠ p₀ ∧ e.2 ≠ p₀ :=
          fun e he => hAvoidP0 e (hrem_sub e he)
        obtain ⟨cs', rem', hcs'_ne, _, _, hperm_rem⟩ :=
          (hGraphSplit p₀ rem hrem_ne hrem_nf hrem_ns hrem_av).1 hrem_bal
        have hcs'_mem : ∀ i : Fin cs'.length,
            (cs'[i.val]'i.isLt,
             cs'[(i.val + 1) % cs'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ∈ arrows2D := by
          intro i
          apply hrem_sub
          exact hperm_rem.mem_iff.mpr
            (List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))
        have hcs'_det : ∀ i : Fin cs'.length,
            0 < det2D (cs'[i.val]'i.isLt - p₀)
                      (cs'[(i.val + 1) % cs'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) - p₀) :=
          fun i => (hArrowGeom (hcs'_mem i)).1
        obtain ⟨_, r, hr_pos, hball_sub⟩ := hConeBall p₀ cs' hcs'_ne hcs'_det
        let q_ext : ℝ × ℝ := (1 + r / 2) • p₀
        have hq_ball : q_ext ∈ Metric.ball p₀ r := by
          rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          have h1 : |q_ext.1 - p₀.1| = (r / 2) * |p₀.1| := by
            have : q_ext.1 - p₀.1 = (r / 2) * p₀.1 := by
              dsimp only [q_ext, Prod.smul_fst, smul_eq_mul]; ring
            rw [this, abs_mul, abs_of_pos (by linarith)]
          have h2 : |q_ext.2 - p₀.2| = (r / 2) * |p₀.2| := by
            have : q_ext.2 - p₀.2 = (r / 2) * p₀.2 := by
              dsimp only [q_ext, Prod.smul_snd, smul_eq_mul]; ring
            rw [this, abs_mul, abs_of_pos (by linarith)]
          rw [h1, h2, ← mul_max_of_nonneg _ _ (by linarith), hmax_eq, mul_one]
          linarith
        have hq_union := hball_sub hq_ball
        rw [Set.mem_iUnion] at hq_union
        obtain ⟨i, hq_hull_i⟩ := hq_union
        obtain ⟨_, _, _, r_i, _, hhull_i, _⟩ := hArrowGeom (hcs'_mem i)
        have hq_sq : q_ext ∈ closedSquare2 1 :=
          hTriSubSq _ (List.getElem_mem r_i.isLt) (hhull_i ▸ hq_hull_i)
        have hq_le1 : max (|q_ext.1|) (|q_ext.2|) ≤ 1 := max_le hq_sq.1 hq_sq.2
        have hq_gt1 : 1 < max (|q_ext.1|) (|q_ext.2|) := by
          have hc_pos : 0 < 1 + r / 2 := by linarith
          have h1 : |q_ext.1| = (1 + r / 2) * |p₀.1| := by
            dsimp [q_ext]; simp [abs_mul, abs_of_pos hc_pos]
          have h2 : |q_ext.2| = (1 + r / 2) * |p₀.2| := by
            dsimp [q_ext]; simp [abs_mul, abs_of_pos hc_pos]
          rw [h1, h2, ← mul_max_of_nonneg _ _ (le_of_lt hc_pos), hmax_eq, mul_one]
          linarith
        linarith
      rw [hrem_nil, List.append_nil] at hperm
      let us₃ := us.map lift02
      refine ⟨us₃, hus_nodup.map hInj_lift,
        fun h => hp₀_not_us ((List.mem_map_of_injective hInj_lift).mp h),
        Or.inr ⟨by simpa [us₃] using hus_ge2, ?_⟩⟩
      refine (hperm.map (Prod.map lift02 lift02)).trans ?_
      have hlist_eq : (chainEdges2D us).map (Prod.map lift02 lift02) =
          (List.finRange (us₃.length - 1)).map fun i =>
            (us₃[i.val]'(by omega), us₃[i.val + 1]'(by omega)) := by
        apply List.ext_getElem
        · simp [chainEdges2D, us₃]
        · intro k hk1 hk2
          simp [chainEdges2D, us₃, Prod.map]
      rw [hlist_eq]

  
  
  
  refine ⟨K_sq, hK_ne, ⟨⟨hNodup.map hInj_liftTri, ?_, ?_, ?_, hVertexFans⟩, ?_, ?_, ?_⟩,
    hDet_K, hBdryCarrierEq⟩
  · rw [hDirEq]
    exact hNodupDir2D.map hInj_prod
  · intro d hd hcol
    have hd_pos := hDet_K d hd
    rw [collinear_iff_of_mem (show d.1 ∈ ({d.1, d.2.1, d.2.2} : Set R3) by simp)] at hcol
    rcases hcol with ⟨v, hv⟩
    obtain ⟨r₁, hr₁⟩ := hv d.2.1 (by simp)
    obtain ⟨r₂, hr₂⟩ := hv d.2.2 (by simp)
    have hsub1 : ∀ i : Fin 3, d.2.1 i - d.1 i = r₁ * v i := by
      intro i; rw [hr₁]; simp [smul_eq_mul]
    have hsub2 : ∀ i : Fin 3, d.2.2 i - d.1 i = r₂ * v i := by
      intro i; rw [hr₂]; simp [smul_eq_mul]
    have hzero : annTriDet02 d = 0 := by
      dsimp only [annTriDet02]
      rw [hsub1 0, hsub1 2, hsub2 0, hsub2 2]; ring
    linarith
  · intro t₁ ht₁ t₂ ht₂
    rcases List.mem_map.mp ht₁ with ⟨T₁, hT₁, rfl⟩
    rcases List.mem_map.mp ht₂ with ⟨T₂, hT₂, rfl⟩
    rw [hannTriSet_eq T₁, hannTriSet_eq T₂,
      ← hInj_lift.injOn.image_inter (Set.subset_univ _) (Set.subset_univ _),
      hConf T₁ hT₁ T₂ hT₂]
    change lift02Lin '' convexHull ℝ _ = _
    rw [LinearMap.image_convexHull]
    congr 1
    change lift02 '' _ = _
    rw [hInj_lift.injOn.image_inter (Set.subset_univ _) (Set.subset_univ _)]
    simp [liftTri]
  · ext y
    dsimp only [K_sq]
    simp only [annSurfCarrier, List.mem_map, Set.mem_ofPred_eq, Set.mem_image, hCover]
    constructor
    · rintro ⟨_, ⟨T, hT, rfl⟩, hy⟩
      rw [hannTriSet_eq T] at hy
      rcases hy with ⟨p, hp, rfl⟩
      exact ⟨p, ⟨T, hT, hp⟩, rfl⟩
    · rintro ⟨p, ⟨T, hT, hp⟩, rfl⟩
      refine ⟨liftTri T, ⟨T, hT, rfl⟩, ?_⟩
      rw [hannTriSet_eq T]
      exact ⟨p, hp, rfl⟩
  · have hcont_proj : Continuous (fun u : R3 => (u 0, u 2)) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).prodMk
        (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2)
    refine hCont.comp hcont_proj.continuousOn ?_
    rintro u ⟨p, hp, rfl⟩
    change proj02Lin (lift02 p) ∈ closedSquare2 1
    rwa [hproj_lift p]
  · intro d hd
    rcases List.mem_map.mp hd with ⟨T, hT, rfl⟩
    obtain ⟨A₂, hA₂⟩ := hAff T hT
    refine ⟨A₂.comp proj02Lin.toAffineMap, ?_⟩
    intro y hy
    rw [hannTriSet_eq T] at hy
    rcases hy with ⟨p, hp, rfl⟩
    change Ψ_sq (proj02Lin (lift02 p)) = A₂ (proj02Lin (lift02 p))
    rw [hproj_lift p]
    exact hA₂ hp


theorem cut_surf_by_planes_preserves_pos_det02 (planes : List (R3 × ℝ)) (S : List AnnTri3)
    (hDet : ∀ d ∈ S, 0 < annTriDet02 d) :
    ∀ d' ∈ cutSurfByPlanes planes S, 0 < annTriDet02 d' :=
by
  have dec_true : ∀ (P : Prop), P → @decide P (Classical.propDecidable P) = true := by
    intro P hP
    letI : Decidable P := Classical.propDecidable P
    exact decide_eq_true hP
  have dec_false : ∀ (P : Prop), ¬ P → @decide P (Classical.propDecidable P) = false := by
    intro P hP
    letI : Decidable P := Classical.propDecidable P
    exact decide_eq_false hP
  have hEdgeRoot : ∀ (w : R3) (b : ℝ) (p q : R3),
      (inner ℝ w p - b) * (inner ℝ w q - b) < 0 →
      ∃ μ : ℝ, 0 < μ ∧ μ < 1 ∧ edgeRoot w b p q = (1 - μ) • p + μ • q := by
    intro w b p q hpq
    let h : R3 → ℝ := fun x => inner ℝ w x - b
    have hRootCore : ∀ (a c : R3), h a * h c < 0 →
        0 < -h a / (h c - h a) ∧ -h a / (h c - h a) < 1 := by
      intro a c hac
      rcases lt_trichotomy (h a) 0 with han | haz | hap
      · have hcp : 0 < h c := by nlinarith
        exact ⟨div_pos (by linarith) (by linarith),
          (div_lt_one (by linarith)).mpr (by linarith)⟩
      · exfalso
        rw [haz, zero_mul] at hac
        exact lt_irrefl 0 hac
      · have hcn : h c < 0 := by nlinarith
        exact ⟨div_pos_of_neg_of_neg (by linarith) (by linarith),
          (div_lt_one_of_neg (by linarith)).mpr (by linarith)⟩
    unfold edgeRoot
    by_cases hLex : lexLeR3 p q
    · rw [dec_true _ hLex]
      simp only [↓reduceIte]
      obtain ⟨h0, h1⟩ := hRootCore p q hpq
      exact ⟨-h p / (h q - h p), h0, h1, rfl⟩
    · rw [dec_false _ hLex]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hqp : h q * h p < 0 := by
        dsimp only [h]
        rw [mul_comm]
        exact hpq
      obtain ⟨h0, h1⟩ := hRootCore q p hqp
      let lam' : ℝ := -h q / (h p - h q)
      refine ⟨1 - lam', by dsimp only [lam']; linarith, by dsimp only [lam']; linarith, ?_⟩
      change (1 - lam') • q + lam' • p = (1 - (1 - lam')) • p + (1 - lam') • q
      rw [sub_sub_cancel, add_comm]
  have hCoordComb : ∀ (α β : ℝ) (u v : R3) (i : Fin 3),
      (α • u + β • v) i = α * u i + β * v i := by
    intro α β u v i
    simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hDetRot : ∀ (A B C : R3), annTriDet02 (B, C, A) = annTriDet02 (A, B, C) := by
    intro A B C
    unfold annTriDet02
    dsimp only
    ring
  have hDetSplit2 : ∀ (A B C M : R3) (μ : ℝ),
      M = (1 - μ) • B + μ • C →
      annTriDet02 (A, B, M) = μ * annTriDet02 (A, B, C) ∧
      annTriDet02 (A, M, C) = (1 - μ) * annTriDet02 (A, B, C) := by
    intro A B C M μ hM
    subst hM
    unfold annTriDet02
    dsimp only
    simp only [hCoordComb]
    constructor <;> ring
  have hDetSplit3 : ∀ (A B C M₁ M₂ : R3) (α β : ℝ),
      M₁ = (1 - α) • A + α • B →
      M₂ = (1 - β) • A + β • C →
      annTriDet02 (A, M₁, M₂) = α * β * annTriDet02 (A, B, C) ∧
      annTriDet02 (M₁, B, C) = (1 - α) * annTriDet02 (A, B, C) ∧
      annTriDet02 (M₁, C, M₂) = α * (1 - β) * annTriDet02 (A, B, C) := by
    intro A B C M₁ M₂ α β hM₁ hM₂
    subst hM₁; subst hM₂
    unfold annTriDet02
    dsimp only
    simp only [hCoordComb]
    refine ⟨by ring, by ring, by ring⟩
  have hOneZeroDet : ∀ (w : R3) (b : ℝ) (A B C : R3),
      0 < annTriDet02 (A, B, C) →
      (inner ℝ w B - b) * (inner ℝ w C - b) < 0 →
      ∀ d' ∈ ([(A, B, edgeRoot w b B C), (A, edgeRoot w b B C, C)] : List AnnTri3),
        0 < annTriDet02 d' := by
    intro w b A B C hABC hBC d' hd'
    obtain ⟨μ, hμ0, hμ1, hM⟩ := hEdgeRoot w b B C hBC
    obtain ⟨hSplitL, hSplitR⟩ := hDetSplit2 A B C (edgeRoot w b B C) μ hM
    simp only [List.mem_cons] at hd'
    rcases hd' with rfl | rfl | hd'
    · rw [hSplitL]
      exact mul_pos hμ0 hABC
    · rw [hSplitR]
      exact mul_pos (by linarith) hABC
    · cases hd'
  have hQuadDet : ∀ (w : R3) (b : ℝ) (A B C : R3),
      0 < annTriDet02 (A, B, C) →
      (inner ℝ w A - b) * (inner ℝ w B - b) < 0 →
      (inner ℝ w A - b) * (inner ℝ w C - b) < 0 →
      ∀ d' ∈ ([(A, edgeRoot w b A B, edgeRoot w b A C),
               (edgeRoot w b A B, B, C),
               (edgeRoot w b A B, C, edgeRoot w b A C)] : List AnnTri3),
        0 < annTriDet02 d' := by
    intro w b A B C hABC hAB hAC d' hd'
    obtain ⟨α, hα0, hα1, hM₁⟩ := hEdgeRoot w b A B hAB
    obtain ⟨β, hβ0, hβ1, hM₂⟩ := hEdgeRoot w b A C hAC
    obtain ⟨hS1, hS2, hS3⟩ :=
      hDetSplit3 A B C (edgeRoot w b A B) (edgeRoot w b A C) α β hM₁ hM₂
    simp only [List.mem_cons] at hd'
    rcases hd' with rfl | rfl | rfl | hd'
    · rw [hS1]
      exact mul_pos (mul_pos hα0 hβ0) hABC
    · rw [hS2]
      exact mul_pos (by linarith) hABC
    · rw [hS3]
      exact mul_pos (mul_pos hα0 (by linarith)) hABC
    · cases hd'
  have hZeroSignOpp : ∀ (x y z : ℝ),
      ¬ ((0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z) ∨ (x ≤ 0 ∧ y ≤ 0 ∧ z ≤ 0)) →
      x = 0 → y * z < 0 := by
    intro x y z hNotSame hx0
    rcases lt_trichotomy y 0 with hyn | hy0 | hyp <;>
      rcases lt_trichotomy z 0 with hzn | hz0 | hzp
    · exfalso; exact hNotSame (Or.inr ⟨by linarith, by linarith, by linarith⟩)
    · exfalso; exact hNotSame (Or.inr ⟨by linarith, by linarith, by linarith⟩)
    · nlinarith
    · exfalso; exact hNotSame (Or.inr ⟨by linarith, by linarith, by linarith⟩)
    · exfalso; exact hNotSame (Or.inr ⟨by linarith, by linarith, by linarith⟩)
    · exfalso; exact hNotSame (Or.inl ⟨by linarith, by linarith, by linarith⟩)
    · nlinarith
    · exfalso; exact hNotSame (Or.inl ⟨by linarith, by linarith, by linarith⟩)
    · exfalso; exact hNotSame (Or.inl ⟨by linarith, by linarith, by linarith⟩)
  have hCutTriDet : ∀ (w : R3) (b : ℝ) (t : AnnTri3),
      0 < annTriDet02 t → ∀ d' ∈ cutTriByPlane w b t, 0 < annTriDet02 d' := by
    rintro w b ⟨p₀, p₁, p₂⟩ hDet0
    let h : R3 → ℝ := fun x => inner ℝ w x - b
    have hDet1 : 0 < annTriDet02 (p₁, p₂, p₀) := by rwa [hDetRot]
    have hDet2 : 0 < annTriDet02 (p₂, p₀, p₁) := by rwa [hDetRot]
    unfold cutTriByPlane
    dsimp only
    by_cases hG1 : (0 ≤ h p₀ ∧ 0 ≤ h p₁ ∧ 0 ≤ h p₂) ∨ (h p₀ ≤ 0 ∧ h p₁ ≤ 0 ∧ h p₂ ≤ 0)
    · rw [dec_true _ hG1]; simp only [↓reduceIte]
      intro d' hd'
      rw [List.mem_singleton.mp hd']
      exact hDet0
    · rw [dec_false _ hG1]; simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hG2 : h p₀ = 0
      · rw [dec_true _ hG2]; simp only [↓reduceIte]
        exact hOneZeroDet w b p₀ p₁ p₂ hDet0 (hZeroSignOpp (h p₀) (h p₁) (h p₂) hG1 hG2)
      · rw [dec_false _ hG2]; simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hG3 : h p₁ = 0
        · rw [dec_true _ hG3]; simp only [↓reduceIte]
          have hG1' : ¬ ((0 ≤ h p₁ ∧ 0 ≤ h p₂ ∧ 0 ≤ h p₀) ∨ (h p₁ ≤ 0 ∧ h p₂ ≤ 0 ∧ h p₀ ≤ 0)) := by
            tauto
          exact hOneZeroDet w b p₁ p₂ p₀ hDet1 (hZeroSignOpp (h p₁) (h p₂) (h p₀) hG1' hG3)
        · rw [dec_false _ hG3]; simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hG4 : h p₂ = 0
          · rw [dec_true _ hG4]; simp only [↓reduceIte]
            have hG1'' : ¬ ((0 ≤ h p₂ ∧ 0 ≤ h p₀ ∧ 0 ≤ h p₁) ∨ (h p₂ ≤ 0 ∧ h p₀ ≤ 0 ∧ h p₁ ≤ 0)) := by
              tauto
            exact hOneZeroDet w b p₂ p₀ p₁ hDet2 (hZeroSignOpp (h p₂) (h p₀) (h p₁) hG1'' hG4)
          · rw [dec_false _ hG4]; simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases hG5 : h p₀ * h p₁ < 0 ∧ h p₀ * h p₂ < 0
            · rw [dec_true _ hG5]; simp only [↓reduceIte]
              exact hQuadDet w b p₀ p₁ p₂ hDet0 hG5.1 hG5.2
            · rw [dec_false _ hG5]; simp only [Bool.false_eq_true, ↓reduceIte]
              by_cases hG6 : h p₁ * h p₂ < 0 ∧ h p₁ * h p₀ < 0
              · rw [dec_true _ hG6]; simp only [↓reduceIte]
                exact hQuadDet w b p₁ p₂ p₀ hDet1 hG6.1 hG6.2
              · rw [dec_false _ hG6]; simp only [Bool.false_eq_true, ↓reduceIte]
                have hG7 : h p₂ * h p₀ < 0 ∧ h p₂ * h p₁ < 0 := by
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
                exact hQuadDet w b p₂ p₀ p₁ hDet2 hG7.1 hG7.2
  have hCutSurfDet : ∀ (w : R3) (b : ℝ) (L : List AnnTri3),
      (∀ d ∈ L, 0 < annTriDet02 d) →
      ∀ d' ∈ cutSurfByPlane w b L, 0 < annTriDet02 d' := by
    intro w b L hL d' hd'
    unfold cutSurfByPlane at hd'
    rcases List.mem_flatMap.mp hd' with ⟨d, hd, hd'⟩
    exact hCutTriDet w b d (hL d hd) d' hd'
  unfold cutSurfByPlanes
  induction planes generalizing S with
  | nil =>
      rw [List.foldl_nil]
      exact hDet
  | cons p ps ih =>
      rw [List.foldl_cons]
      exact ih (cutSurfByPlane p.1 p.2 S) (hCutSurfDet p.1 p.2 S hDet)


theorem perim_piecewise_affine_reparam_and_seam_sync (M_in k M_out : ℕ) (s_pts : List ℝ) (x_in' x_out' : ℤ → ℝ)
    (hMin : 1 ≤ M_in) (hk : 1 ≤ k) (hMout : 1 ≤ M_out)
    (hLen_s : s_pts.length = M_in + k + M_out + k + 1)
    (hHead_s : s_pts.head? = some 0)
    (hLast_s : s_pts.getLast? = some 8)
    (hMono_s : StrictMono (fun i : Fin s_pts.length => s_pts[i.val]'i.isLt))
    (hMono_xin' : StrictMono x_in')
    (hPer_xin' : ∀ m : ℤ, x_in' (m + (M_in : ℤ)) = x_in' m + 4)
    (hMono_xout' : StrictMono x_out')
    (hPer_xout' : ∀ m : ℤ, x_out' (m + (M_out : ℤ)) = x_out' m + 4) :
    let L := M_in + k + M_out + k
    let x_in0 := x_in' 0
    let x_out0 := x_out' 0
    ∃ (τ τ_inv : ℝ → ℝ) (ts : List ℝ),
      (∀ r : Fin s_pts.length, s_pts[r.val]'r.isLt ∈ Set.Icc (0 : ℝ) 8) ∧
      τ 0 = 6 ∧ τ 8 = 14 ∧
      StrictMonoOn τ (Set.Icc (0 : ℝ) 8) ∧
      Set.MapsTo τ (Set.Icc (0 : ℝ) 8) (Set.Icc (6 : ℝ) 14) ∧
      Set.MapsTo τ_inv (Set.Icc (6 : ℝ) 14) (Set.Icc (0 : ℝ) 8) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 8, τ_inv (τ s) = s) ∧
      (∀ u ∈ Set.Icc (6 : ℝ) 14, τ (τ_inv u) = u) ∧
      2 ≤ ts.length ∧
      (∀ h0 : 0 < ts.length, ts[0]'h0 = 0) ∧
      (∀ hN : ts.length - 1 < ts.length, ts[ts.length - 1]'hN = 8) ∧
      StrictMono (fun i : Fin ts.length => ts[i.val]'i.isLt) ∧
      (0 : ℝ) ∈ ts ∧ (2 : ℝ) ∈ ts ∧ (4 : ℝ) ∈ ts ∧ (6 : ℝ) ∈ ts ∧ (8 : ℝ) ∈ ts ∧
      (∀ m : ℕ, ∀ hm : m + 1 < ts.length,
        let tm := ts[m]'(Nat.lt_of_succ_lt hm)
        let tm1 := ts[m + 1]'hm
        ((0 ≤ tm ∧ tm1 ≤ 2) ∨ (2 ≤ tm ∧ tm1 ≤ 4) ∨
         (4 ≤ tm ∧ tm1 ≤ 6) ∨ (6 ≤ tm ∧ tm1 ≤ 8)) ∧
        ((6 ≤ τ tm ∧ τ tm1 ≤ 8) ∨ (8 ≤ τ tm ∧ τ tm1 ≤ 10) ∨
         (10 ≤ τ tm ∧ τ tm1 ≤ 12) ∨ (12 ≤ τ tm ∧ τ tm1 ≤ 14)) ∧
        (∀ lam ∈ Set.Icc (0 : ℝ) 1,
          τ ((1 - lam) * tm + lam * tm1) = (1 - lam) * τ tm + lam * τ tm1)) ∧
      (∀ x ∈ Set.Icc x_in0 (x_in0 + 4),
        ∃ (j : Fin M_in) (lam : ℝ), lam ∈ Set.Icc (0 : ℝ) 1 ∧
          x = (1 - lam) * x_in' (j.val : ℤ) + lam * x_in' ((j.val : ℤ) + 1) ∧
          τ ((1 - lam) * (s_pts[j.val]'(by have := j.isLt; omega)) +
             lam * (s_pts[j.val + 1]'(by have := j.isLt; omega))) =
            6 + (x - x_in0) / 2) ∧
      (∀ x ∈ Set.Icc x_out0 (x_out0 + 4),
        ∃ (j : Fin M_out) (lam : ℝ), lam ∈ Set.Icc (0 : ℝ) 1 ∧
          x = (1 - lam) * x_out' (j.val : ℤ) + lam * x_out' ((j.val : ℤ) + 1) ∧
          let idx := M_in + k + M_out - j.val
          τ ((1 - lam) * (s_pts[idx]'(by have := j.isLt; dsimp only [idx]; omega)) +
             lam * (s_pts[idx - 1]'(by have := j.isLt; dsimp only [idx]; omega))) =
            12 - (x - x_out0) / 2) ∧
      (∀ (i : Fin k) (lam : ℝ), lam ∈ Set.Icc (0 : ℝ) 1 →
        let y := ((i.val : ℝ) + lam) / (k : ℝ)
        y ∈ Set.Icc (0 : ℝ) 1 ∧
        τ ((1 - lam) * (s_pts[M_in + i.val]'(by have := i.isLt; omega)) +
           lam * (s_pts[M_in + i.val + 1]'(by have := i.isLt; omega))) =
          8 + 2 * y ∧
        τ ((1 - lam) * (s_pts[L - i.val]'(by have := i.isLt; dsimp only [L]; omega)) +
           lam * (s_pts[L - 1 - i.val]'(by have := i.isLt; dsimp only [L]; omega))) =
          14 - 2 * y) ∧
      (∀ y ∈ Set.Icc (0 : ℝ) 1,
        ∃ (i : Fin k) (lam : ℝ), lam ∈ Set.Icc (0 : ℝ) 1 ∧
          y = ((i.val : ℝ) + lam) / (k : ℝ)) :=
by
  classical
  let L := M_in + k + M_out + k
  let x_in0 := x_in' 0
  let x_out0 := x_out' 0
  have hL_ge4 : 4 ≤ L := by dsimp only [L]; omega
  have hL_pos : 1 ≤ L := by omega
  have hLen_L : s_pts.length = L + 1 := hLen_s
  have hLen_pos : 0 < s_pts.length := by omega

  
  let a : ℕ → ℝ := fun r => if h : r < s_pts.length then s_pts[r]'h else 0
  have ha_eq : ∀ (r : ℕ) (hr : r < s_pts.length), s_pts[r]'hr = a r := by
    intro r hr
    dsimp only [a]
    rw [dif_pos hr]
  have ha_0 : a 0 = 0 := by
    obtain ⟨ys, h_cons⟩ := List.head?_eq_some_iff.mp hHead_s
    have h0_opt : s_pts[0]? = some 0 := by rw [h_cons]; rfl
    rw [List.getElem?_eq_getElem hLen_pos] at h0_opt
    rw [← ha_eq 0 hLen_pos]
    exact Option.some.inj h0_opt
  have ha_L : a L = 8 := by
    have hL_lt : L < s_pts.length := by omega
    have hlen_sub : s_pts.length - 1 = L := by omega
    have hL_opt : s_pts[L]? = some 8 := by
      rw [← hlen_sub, ← List.getLast?_eq_getElem?, hLast_s]
    rw [List.getElem?_eq_getElem hL_lt] at hL_opt
    rw [← ha_eq L hL_lt]
    exact Option.some.inj hL_opt
  have ha_mono : ∀ i j : ℕ, i < j → j ≤ L → a i < a j := by
    intro i j hij hjL
    have hi : i < s_pts.length := by omega
    have hj : j < s_pts.length := by omega
    rw [← ha_eq i hi, ← ha_eq j hj]
    exact hMono_s (show (⟨i, hi⟩ : Fin s_pts.length) < ⟨j, hj⟩ from hij)
  have ha_le : ∀ i j : ℕ, i ≤ j → j ≤ L → a i ≤ a j := by
    intro i j hij hjL
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (ha_mono i j hlt hjL)
  have hs_Icc : ∀ r : Fin s_pts.length, s_pts[r.val]'r.isLt ∈ Set.Icc (0 : ℝ) 8 := by
    intro r
    have hrL : r.val ≤ L := by omega
    rw [ha_eq r.val r.isLt]
    refine ⟨?_, ?_⟩
    · rw [← ha_0]
      exact ha_le 0 r.val (Nat.zero_le _) hrL
    · rw [← ha_L]
      exact ha_le r.val L hrL le_rfl

  
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
  have hxin_M : x_in' (M_in : ℤ) = x_in0 + 4 := by
    have h := hPer_xin' 0
    simpa [x_in0] using h
  have hxout_M : x_out' (M_out : ℤ) = x_out0 + 4 := by
    have h := hPer_xout' 0
    simpa [x_out0] using h

  let b : ℕ → ℝ := fun r =>
    if r ≤ M_in then
      6 + (x_in' (r : ℤ) - x_in0) / 2
    else if r ≤ M_in + k then
      8 + 2 * ((r - M_in : ℕ) : ℝ) / (k : ℝ)
    else if r ≤ M_in + k + M_out then
      12 - (x_out' (((M_in + k + M_out - r : ℕ) : ℤ)) - x_out0) / 2
    else
      12 + 2 * ((r - (M_in + k + M_out) : ℕ) : ℝ) / (k : ℝ)

  have hb_zone1 : ∀ r : ℕ, r ≤ M_in → b r = 6 + (x_in' (r : ℤ) - x_in0) / 2 := by
    intro r hr
    dsimp only [b]
    rw [if_pos hr]
  have hb_0 : b 0 = 6 := by
    rw [hb_zone1 0 (Nat.zero_le _)]
    dsimp only [x_in0]
    norm_num
  have hb_Min : b M_in = 8 := by
    rw [hb_zone1 M_in le_rfl, hxin_M]
    ring

  have hb_zone2 : ∀ i : ℕ, i ≤ k → b (M_in + i) = 8 + 2 * (i : ℝ) / (k : ℝ) := by
    intro i hi
    rcases eq_or_lt_of_le (Nat.zero_le i) with h0 | hpos
    · subst h0
      simp [hb_Min]
    · have h1 : ¬ (M_in + i ≤ M_in) := by omega
      have h2 : M_in + i ≤ M_in + k := by omega
      have hsub : M_in + i - M_in = i := by omega
      dsimp only [b]
      rw [if_neg h1, if_pos h2, hsub]
  have hb_Mink : b (M_in + k) = 10 := by
    rw [hb_zone2 k le_rfl]
    field_simp [hk_ne]
    ring

  have hb_zone3_rev : ∀ j : ℕ, j ≤ M_out →
      b (M_in + k + M_out - j) = 12 - (x_out' (j : ℤ) - x_out0) / 2 := by
    intro j hj
    rcases lt_or_eq_of_le hj with hlt | hj_eq
    · set r := M_in + k + M_out - j
      have h1 : ¬ (r ≤ M_in) := by omega
      have h2 : ¬ (r ≤ M_in + k) := by omega
      have h3 : r ≤ M_in + k + M_out := by omega
      have hsub : M_in + k + M_out - r = j := by omega
      dsimp only [b]
      rw [if_neg h1, if_neg h2, if_pos h3, hsub]
    · have hsub : M_in + k + M_out - j = M_in + k := by omega
      rw [hsub, hb_Mink, hj_eq, hxout_M]
      ring
  have hb_MinkMout : b (M_in + k + M_out) = 12 := by
    have h := hb_zone3_rev 0 (Nat.zero_le _)
    simpa [x_out0] using h

  have hb_zone4 : ∀ m : ℕ, m ≤ k →
      b (M_in + k + M_out + m) = 12 + 2 * (m : ℝ) / (k : ℝ) := by
    intro m hm
    rcases eq_or_lt_of_le (Nat.zero_le m) with h0 | hpos
    · subst h0
      simp [hb_MinkMout]
    · have h1 : ¬ (M_in + k + M_out + m ≤ M_in) := by omega
      have h2 : ¬ (M_in + k + M_out + m ≤ M_in + k) := by omega
      have h3 : ¬ (M_in + k + M_out + m ≤ M_in + k + M_out) := by omega
      have hsub : M_in + k + M_out + m - (M_in + k + M_out) = m := by omega
      dsimp only [b]
      rw [if_neg h1, if_neg h2, if_neg h3, hsub]
  have hb_L : b L = 14 := by
    dsimp only [L]
    rw [hb_zone4 k le_rfl]
    field_simp [hk_ne]
    ring
  have hb_zone4_rev : ∀ i : ℕ, i ≤ k → b (L - i) = 14 - 2 * (i : ℝ) / (k : ℝ) := by
    intro i hi
    have hidx : L - i = M_in + k + M_out + (k - i) := by dsimp only [L]; omega
    rw [hidx, hb_zone4 (k - i) (by omega), Nat.cast_sub hi]
    field_simp [hk_ne]
    ring

  have hb_succ : ∀ r : ℕ, r < L → b r < b (r + 1) := by
    intro r hrL
    by_cases h1 : r < M_in
    · rw [hb_zone1 r (by omega), hb_zone1 (r + 1) (by omega)]
      have hlt : x_in' (r : ℤ) < x_in' (((r + 1 : ℕ) : ℤ)) :=
        hMono_xin' (by omega)
      linarith
    · by_cases h2 : r < M_in + k
      · set i := r - M_in
        have hr_eq : r = M_in + i := by omega
        have hr1_eq : r + 1 = M_in + (i + 1) := by omega
        rw [hr1_eq, hr_eq, hb_zone2 i (by omega), hb_zone2 (i + 1) (by omega)]
        have hstep : 0 < 2 / (k : ℝ) := div_pos zero_lt_two hk_pos
        have hdiff : (8 + 2 * (((i + 1 : ℕ) : ℝ)) / (k : ℝ)) -
            (8 + 2 * (i : ℝ) / (k : ℝ)) = 2 / (k : ℝ) := by
          push_cast
          field_simp [hk_ne]
          ring
        linarith
      · by_cases h3 : r < M_in + k + M_out
        · set j := M_in + k + M_out - (r + 1)
          have hr_eq : r = M_in + k + M_out - (j + 1) := by omega
          have hr1_eq : r + 1 = M_in + k + M_out - j := by omega
          rw [hr1_eq, hr_eq, hb_zone3_rev (j + 1) (by omega), hb_zone3_rev j (by omega)]
          have hlt : x_out' (j : ℤ) < x_out' (((j + 1 : ℕ) : ℤ)) :=
            hMono_xout' (by omega)
          linarith
        · set m := r - (M_in + k + M_out)
          have hr_eq : r = M_in + k + M_out + m := by omega
          have hr1_eq : r + 1 = M_in + k + M_out + (m + 1) := by omega
          have hm_lt : m < k := by dsimp only [L] at hrL; omega
          rw [hr1_eq, hr_eq, hb_zone4 m (by omega), hb_zone4 (m + 1) (by omega)]
          have hstep : 0 < 2 / (k : ℝ) := div_pos zero_lt_two hk_pos
          have hdiff : (12 + 2 * (((m + 1 : ℕ) : ℝ)) / (k : ℝ)) -
              (12 + 2 * (m : ℝ) / (k : ℝ)) = 2 / (k : ℝ) := by
            push_cast
            field_simp [hk_ne]
            ring
          linarith

  have hb_mono : ∀ i j : ℕ, i < j → j ≤ L → b i < b j := by
    intro i j hij hjL
    induction j with
    | zero => omega
    | succ n ih =>
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hij) with rfl | hlt
      · exact hb_succ i (by omega)
      · exact lt_trans (ih hlt (by omega)) (hb_succ n (by omega))
  have hb_le : ∀ i j : ℕ, i ≤ j → j ≤ L → b i ≤ b j := by
    intro i j hij hjL
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (hb_mono i j hlt hjL)

  have hb_side : ∀ r : ℕ, r < L →
      (6 ≤ b r ∧ b (r + 1) ≤ 8) ∨ (8 ≤ b r ∧ b (r + 1) ≤ 10) ∨
      (10 ≤ b r ∧ b (r + 1) ≤ 12) ∨ (12 ≤ b r ∧ b (r + 1) ≤ 14) := by
    intro r hrL
    by_cases h1 : r < M_in
    · left
      refine ⟨?_, ?_⟩
      · rw [← hb_0]; exact hb_le 0 r (Nat.zero_le _) (by omega)
      · rw [← hb_Min]; exact hb_le (r + 1) M_in (by omega) (by dsimp only [L] at *; omega)
    · by_cases h2 : r < M_in + k
      · right; left
        refine ⟨?_, ?_⟩
        · rw [← hb_Min]; exact hb_le M_in r (by omega) (by omega)
        · rw [← hb_Mink]; exact hb_le (r + 1) (M_in + k) (by omega) (by dsimp only [L] at *; omega)
      · by_cases h3 : r < M_in + k + M_out
        · right; right; left
          refine ⟨?_, ?_⟩
          · rw [← hb_Mink]; exact hb_le (M_in + k) r (by omega) (by omega)
          · rw [← hb_MinkMout]
            exact hb_le (r + 1) (M_in + k + M_out) (by omega) (by dsimp only [L] at *; omega)
        · right; right; right
          refine ⟨?_, ?_⟩
          · rw [← hb_MinkMout]; exact hb_le (M_in + k + M_out) r (by omega) (by omega)
          · rw [← hb_L]; exact hb_le (r + 1) L (by omega) le_rfl

  
  let pwLinInterp : (ℕ → ℝ) → (ℕ → ℝ) → ℝ → ℕ → ℝ :=
    fun f g x =>
      Nat.rec (motive := fun _ => ℝ) (g 0) (fun n acc =>
        if f n ≤ x then
          let t := (x - f n) / (f (n + 1) - f n)
          (1 - t) * g n + t * g (n + 1)
        else acc)
  have hpw_succ : ∀ (f g : ℕ → ℝ) (x : ℝ) (n : ℕ),
      pwLinInterp f g x (n + 1) =
        if f n ≤ x then
          (1 - (x - f n) / (f (n + 1) - f n)) * g n +
            ((x - f n) / (f (n + 1) - f n)) * g (n + 1)
        else pwLinInterp f g x n :=
    fun _ _ _ _ => rfl

  have h_stable : ∀ (N : ℕ) (f g : ℕ → ℝ),
      (∀ i j : ℕ, i < j → j ≤ N → f i < f j) →
      ∀ (m : ℕ), m ≤ N → ∀ (q : ℕ), q ≤ m → ∀ (x : ℝ), x < f q →
      pwLinInterp f g x m = pwLinInterp f g x q := by
    intro N f g hf m hmN q hqm x hxfq
    induction m with
    | zero =>
      have hq0 : q = 0 := by omega
      subst hq0
      rfl
    | succ n ih =>
      rcases eq_or_lt_of_le hqm with rfl | hlt
      · rfl
      · have hqn : q ≤ n := by omega
        have hfq_le : f q ≤ f n := by
          rcases eq_or_lt_of_le hqn with rfl | hqlt
          · exact le_rfl
          · exact le_of_lt (hf q n hqlt (by omega))
        have hnot : ¬ (f n ≤ x) := by linarith
        rw [hpw_succ, if_neg hnot]
        exact ih (by omega) hqn

  have h_seg : ∀ (N : ℕ) (f g : ℕ → ℝ),
      (∀ i j : ℕ, i < j → j ≤ N → f i < f j) →
      ∀ (r : ℕ), r < N → ∀ (lam : ℝ), lam ∈ Set.Icc (0 : ℝ) 1 →
      pwLinInterp f g ((1 - lam) * f r + lam * f (r + 1)) N =
        (1 - lam) * g r + lam * g (r + 1) := by
    intro N f g hf r hrN lam hlam
    set x := (1 - lam) * f r + lam * f (r + 1)
    have hfr : f r < f (r + 1) := hf r (r + 1) (by omega) (by omega)
    have hdf_pos : 0 < f (r + 1) - f r := by linarith
    have hdf_ne : f (r + 1) - f r ≠ 0 := ne_of_gt hdf_pos
    rcases lt_or_eq_of_le hlam.2 with hlam_lt | hlam_eq
    · have hfr_le_x : f r ≤ x := by
        have hnonneg : 0 ≤ lam * (f (r + 1) - f r) := mul_nonneg hlam.1 (le_of_lt hdf_pos)
        dsimp only [x]
        linarith
      have hx_lt : x < f (r + 1) := by
        have hpos : 0 < (1 - lam) * (f (r + 1) - f r) := mul_pos (by linarith) hdf_pos
        dsimp only [x]
        linarith
      rw [h_stable N f g hf N le_rfl (r + 1) (by omega) x hx_lt]
      rw [hpw_succ, if_pos hfr_le_x]
      have hratio : (x - f r) / (f (r + 1) - f r) = lam := by
        dsimp only [x]
        field_simp [hdf_ne]
        ring
      rw [hratio]
    · have hx_eq : x = f (r + 1) := by
        dsimp only [x]
        rw [hlam_eq]
        ring
      have hrhs_eq : (1 - lam) * g r + lam * g (r + 1) = g (r + 1) := by
        rw [hlam_eq]
        ring
      rw [hx_eq, hrhs_eq]
      rcases lt_or_eq_of_le (show r + 1 ≤ N by omega) with hr1_lt | hr1_eq
      · have hf_next : f (r + 1) < f ((r + 1) + 1) :=
          hf (r + 1) ((r + 1) + 1) (by omega) (by omega)
        rw [h_stable N f g hf N le_rfl ((r + 1) + 1) (by omega) (f (r + 1)) hf_next]
        rw [hpw_succ, if_pos (le_rfl : f (r + 1) ≤ f (r + 1))]
        simp
      · rw [← hr1_eq, hpw_succ, if_pos (le_of_lt hfr), div_self hdf_ne]
        ring

  have h_cover : ∀ (M : ℕ), 1 ≤ M → ∀ (f : ℕ → ℝ),
      (∀ i : ℕ, i < M → f i < f (i + 1)) →
      ∀ x ∈ Set.Icc (f 0) (f M),
      ∃ r : ℕ, r < M ∧ ∃ lam ∈ Set.Icc (0 : ℝ) 1,
        x = (1 - lam) * f r + lam * f (r + 1) := by
    intro M hM f hf x hx
    induction M with
    | zero => omega
    | succ n ih =>
      rcases le_or_gt (f n) x with hle | hgt
      · have hfn : f n < f (n + 1) := hf n (by omega)
        have hdf_pos : 0 < f (n + 1) - f n := by linarith
        have hdf_ne : f (n + 1) - f n ≠ 0 := ne_of_gt hdf_pos
        let lam := (x - f n) / (f (n + 1) - f n)
        have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (le_of_lt hdf_pos)
        have hlam1 : lam ≤ 1 := (div_le_one hdf_pos).mpr (by linarith [hx.2])
        refine ⟨n, by omega, lam, ⟨hlam0, hlam1⟩, ?_⟩
        dsimp only [lam]
        field_simp [hdf_ne]
        ring
      · rcases eq_or_lt_of_le (Nat.zero_le n) with h0 | hn_pos
        · subst h0
          linarith [hx.1]
        · obtain ⟨r, hrn, lam, hlam, hxeq⟩ :=
            ih (by omega) (fun i hi => hf i (by omega)) ⟨hx.1, le_of_lt hgt⟩
          exact ⟨r, by omega, lam, hlam, hxeq⟩

  have h_half_open : ∀ (M : ℕ), 1 ≤ M → ∀ (f : ℕ → ℝ),
      (∀ i : ℕ, i < M → f i < f (i + 1)) →
      ∀ x : ℝ, f 0 ≤ x → x < f M →
      ∃ r : ℕ, r < M ∧ f r ≤ x ∧ x < f (r + 1) := by
    intro M hM f hf x hx0 hxM
    induction M with
    | zero => omega
    | succ n ih =>
      rcases le_or_gt (f n) x with hle | hgt
      · exact ⟨n, by omega, hle, hxM⟩
      · rcases eq_or_lt_of_le (Nat.zero_le n) with h0 | hn_pos
        · subst h0
          linarith
        · obtain ⟨r, hrn, h1, h2⟩ := ih (by omega) (fun i hi => hf i (by omega)) hgt
          exact ⟨r, by omega, h1, h2⟩

  have h_conv_bounds : ∀ {lo hi u v lam : ℝ},
      0 ≤ lam → lam ≤ 1 → lo ≤ u → u ≤ v → v ≤ hi →
      lo ≤ (1 - lam) * u + lam * v ∧ (1 - lam) * u + lam * v ≤ hi := by
    intro lo hi u v lam hlam0 hlam1 hlo huv hhi
    have h1lam : 0 ≤ 1 - lam := by linarith
    have hlo_v : lo ≤ v := le_trans hlo huv
    have hu_hi : u ≤ hi := le_trans huv hhi
    refine ⟨?_, ?_⟩
    · calc lo = (1 - lam) * lo + lam * lo := by ring
        _ ≤ (1 - lam) * u + lam * v :=
          add_le_add (mul_le_mul_of_nonneg_left hlo h1lam)
            (mul_le_mul_of_nonneg_left hlo_v hlam0)
    · calc (1 - lam) * u + lam * v
          ≤ (1 - lam) * hi + lam * hi :=
            add_le_add (mul_le_mul_of_nonneg_left hu_hi h1lam)
              (mul_le_mul_of_nonneg_left hhi hlam0)
        _ = hi := by ring

  
  let τ : ℝ → ℝ := fun s => pwLinInterp a b s L
  let τ_inv : ℝ → ℝ := fun u => pwLinInterp b a u L

  have hτ0 : τ 0 = 6 := by
    have h := h_seg L a b ha_mono 0 (by omega) 0 ⟨le_rfl, zero_le_one⟩
    dsimp only [τ]
    rw [ha_0, hb_0] at h
    simpa using h

  have hτ8 : τ 8 = 14 := by
    have hsub : L - 1 + 1 = L := by omega
    have h := h_seg L a b ha_mono (L - 1) (by omega) 1 ⟨zero_le_one, le_rfl⟩
    dsimp only [τ]
    rw [hsub, ha_L, hb_L] at h
    simpa using h

  have ha_step : ∀ i : ℕ, i < L → a i < a (i + 1) :=
    fun i hi => ha_mono i (i + 1) (by omega) (by omega)
  have hb_step : ∀ i : ℕ, i < L → b i < b (i + 1) :=
    fun i hi => hb_mono i (i + 1) (by omega) (by omega)

  have hFwd : ∀ s ∈ Set.Icc (0 : ℝ) 8, τ s ∈ Set.Icc (6 : ℝ) 14 ∧ τ_inv (τ s) = s := by
    intro s hs
    have hs_a : s ∈ Set.Icc (a 0) (a L) := by rwa [ha_0, ha_L]
    obtain ⟨r, hrL, lam, hlam, hs_eq⟩ := h_cover L hL_pos a ha_step s hs_a
    have hτs : τ s = (1 - lam) * b r + lam * b (r + 1) := by
      dsimp only [τ]
      rw [hs_eq]
      exact h_seg L a b ha_mono r hrL lam hlam
    have hbr_lo : 6 ≤ b r := by rw [← hb_0]; exact hb_le 0 r (Nat.zero_le _) (by omega)
    have hbr_mid : b r ≤ b (r + 1) := le_of_lt (hb_step r hrL)
    have hbr_hi : b (r + 1) ≤ 14 := by rw [← hb_L]; exact hb_le (r + 1) L (by omega) le_rfl
    refine ⟨?_, ?_⟩
    · rw [hτs]
      exact h_conv_bounds hlam.1 hlam.2 hbr_lo hbr_mid hbr_hi
    · dsimp only [τ_inv]
      rw [hτs, h_seg L b a hb_mono r hrL lam hlam, ← hs_eq]

  have hBwd : ∀ u ∈ Set.Icc (6 : ℝ) 14, τ_inv u ∈ Set.Icc (0 : ℝ) 8 ∧ τ (τ_inv u) = u := by
    intro u hu
    have hu_b : u ∈ Set.Icc (b 0) (b L) := by rwa [hb_0, hb_L]
    obtain ⟨r, hrL, lam, hlam, hu_eq⟩ := h_cover L hL_pos b hb_step u hu_b
    have hτinv_u : τ_inv u = (1 - lam) * a r + lam * a (r + 1) := by
      dsimp only [τ_inv]
      rw [hu_eq]
      exact h_seg L b a hb_mono r hrL lam hlam
    have har_lo : 0 ≤ a r := by rw [← ha_0]; exact ha_le 0 r (Nat.zero_le _) (by omega)
    have har_mid : a r ≤ a (r + 1) := le_of_lt (ha_step r hrL)
    have har_hi : a (r + 1) ≤ 8 := by rw [← ha_L]; exact ha_le (r + 1) L (by omega) le_rfl
    refine ⟨?_, ?_⟩
    · rw [hτinv_u]
      exact h_conv_bounds hlam.1 hlam.2 har_lo har_mid har_hi
    · dsimp only [τ]
      rw [hτinv_u, h_seg L a b ha_mono r hrL lam hlam, ← hu_eq]

  have hMaps_τ : Set.MapsTo τ (Set.Icc (0 : ℝ) 8) (Set.Icc (6 : ℝ) 14) :=
    fun s hs => (hFwd s hs).1
  have hMaps_τinv : Set.MapsTo τ_inv (Set.Icc (6 : ℝ) 14) (Set.Icc (0 : ℝ) 8) :=
    fun u hu => (hBwd u hu).1
  have hLeft_τ : ∀ s ∈ Set.Icc (0 : ℝ) 8, τ_inv (τ s) = s :=
    fun s hs => (hFwd s hs).2
  have hRight_τ : ∀ u ∈ Set.Icc (6 : ℝ) 14, τ (τ_inv u) = u :=
    fun u hu => (hBwd u hu).2

  have hMono_τ : StrictMonoOn τ (Set.Icc (0 : ℝ) 8) := by
    intro s₁ hs₁ s₂ hs₂ hs12
    have hs₁_a : s₁ ∈ Set.Icc (a 0) (a L) := by rwa [ha_0, ha_L]
    have hs₂_a : s₂ ∈ Set.Icc (a 0) (a L) := by rwa [ha_0, ha_L]
    obtain ⟨r₁, hr₁, lam₁, hlam₁, hs₁_eq⟩ := h_cover L hL_pos a ha_step s₁ hs₁_a
    obtain ⟨r₂, hr₂, lam₂, hlam₂, hs₂_eq⟩ := h_cover L hL_pos a ha_step s₂ hs₂_a
    have hτ₁ : τ s₁ = (1 - lam₁) * b r₁ + lam₁ * b (r₁ + 1) := by
      dsimp only [τ]; rw [hs₁_eq]; exact h_seg L a b ha_mono r₁ hr₁ lam₁ hlam₁
    have hτ₂ : τ s₂ = (1 - lam₂) * b r₂ + lam₂ * b (r₂ + 1) := by
      dsimp only [τ]; rw [hs₂_eq]; exact h_seg L a b ha_mono r₂ hr₂ lam₂ hlam₂
    have hs₁_bds : a r₁ ≤ s₁ ∧ s₁ ≤ a (r₁ + 1) := by
      rw [hs₁_eq]
      exact h_conv_bounds hlam₁.1 hlam₁.2 le_rfl (le_of_lt (ha_step r₁ hr₁)) le_rfl
    have hs₂_bds : a r₂ ≤ s₂ ∧ s₂ ≤ a (r₂ + 1) := by
      rw [hs₂_eq]
      exact h_conv_bounds hlam₂.1 hlam₂.2 le_rfl (le_of_lt (ha_step r₂ hr₂)) le_rfl
    have hτ₁_bds : b r₁ ≤ τ s₁ ∧ τ s₁ ≤ b (r₁ + 1) := by
      rw [hτ₁]
      exact h_conv_bounds hlam₁.1 hlam₁.2 le_rfl (le_of_lt (hb_step r₁ hr₁)) le_rfl
    have hτ₂_bds : b r₂ ≤ τ s₂ ∧ τ s₂ ≤ b (r₂ + 1) := by
      rw [hτ₂]
      exact h_conv_bounds hlam₂.1 hlam₂.2 le_rfl (le_of_lt (hb_step r₂ hr₂)) le_rfl
    rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
    · have hb_mid : b (r₁ + 1) ≤ b r₂ := hb_le (r₁ + 1) r₂ (by omega) (by omega)
      have hle : τ s₁ ≤ τ s₂ := le_trans hτ₁_bds.2 (le_trans hb_mid hτ₂_bds.1)
      have hne : τ s₁ ≠ τ s₂ := by
        intro hEq
        have hs_eq : s₁ = s₂ := by
          calc s₁ = τ_inv (τ s₁) := (hLeft_τ s₁ hs₁).symm
            _ = τ_inv (τ s₂) := by rw [hEq]
            _ = s₂ := hLeft_τ s₂ hs₂
        linarith
      exact lt_of_le_of_ne hle hne
    · have hda : 0 < a (r₁ + 1) - a r₁ := by linarith [ha_step r₁ hr₁]
      have hdb : 0 < b (r₁ + 1) - b r₁ := by linarith [hb_step r₁ hr₁]
      have hs_diff : s₂ - s₁ = (lam₂ - lam₁) * (a (r₁ + 1) - a r₁) := by
        rw [hs₁_eq, hs₂_eq]; ring
      have hlam_lt : 0 < lam₂ - lam₁ := by
        by_contra hnot
        have hnonpos : (lam₂ - lam₁) * (a (r₁ + 1) - a r₁) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hda)
        linarith
      have hτ_diff : τ s₂ - τ s₁ = (lam₂ - lam₁) * (b (r₁ + 1) - b r₁) := by
        rw [hτ₁, hτ₂]; ring
      have hpos : 0 < τ s₂ - τ s₁ := by
        rw [hτ_diff]
        exact mul_pos hlam_lt hdb
      linarith
    · have ha_mid : a (r₂ + 1) ≤ a r₁ := ha_le (r₂ + 1) r₁ (by omega) (by omega)
      linarith [hs₂_bds.2, hs₁_bds.1]

  have h_sub_aff : ∀ (r : ℕ), r < L →
      ∀ t₀ ∈ Set.Icc (a r) (a (r + 1)), ∀ t₁ ∈ Set.Icc (a r) (a (r + 1)),
      b r ≤ τ t₀ ∧ τ t₁ ≤ b (r + 1) ∧
      (∀ lam ∈ Set.Icc (0 : ℝ) 1,
        τ ((1 - lam) * t₀ + lam * t₁) = (1 - lam) * τ t₀ + lam * τ t₁) := by
    intro r hrL t₀ ht₀ t₁ ht₁
    have hda_pos : 0 < a (r + 1) - a r := by linarith [ha_step r hrL]
    have hda_ne : a (r + 1) - a r ≠ 0 := ne_of_gt hda_pos
    let α₀ := (t₀ - a r) / (a (r + 1) - a r)
    let α₁ := (t₁ - a r) / (a (r + 1) - a r)
    have hα₀ : α₀ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith [ht₀.1]) (le_of_lt hda_pos),
       (div_le_one hda_pos).mpr (by linarith [ht₀.2])⟩
    have hα₁ : α₁ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith [ht₁.1]) (le_of_lt hda_pos),
       (div_le_one hda_pos).mpr (by linarith [ht₁.2])⟩
    have ht₀_eq : t₀ = (1 - α₀) * a r + α₀ * a (r + 1) := by
      dsimp only [α₀]; field_simp [hda_ne]; ring
    have ht₁_eq : t₁ = (1 - α₁) * a r + α₁ * a (r + 1) := by
      dsimp only [α₁]; field_simp [hda_ne]; ring
    have hτ₀_eq : τ t₀ = (1 - α₀) * b r + α₀ * b (r + 1) := by
      dsimp only [τ]; rw [ht₀_eq]; exact h_seg L a b ha_mono r hrL α₀ hα₀
    have hτ₁_eq : τ t₁ = (1 - α₁) * b r + α₁ * b (r + 1) := by
      dsimp only [τ]; rw [ht₁_eq]; exact h_seg L a b ha_mono r hrL α₁ hα₁
    have hbr_le : b r ≤ b (r + 1) := le_of_lt (hb_step r hrL)
    have hτ₀_bds := h_conv_bounds hα₀.1 hα₀.2 le_rfl hbr_le le_rfl
    have hτ₁_bds := h_conv_bounds hα₁.1 hα₁.2 le_rfl hbr_le le_rfl
    refine ⟨by linarith [hτ₀_eq, hτ₀_bds.1], by linarith [hτ₁_eq, hτ₁_bds.2], ?_⟩
    intro lam hlam
    let α_lam := (1 - lam) * α₀ + lam * α₁
    have hα_lam : α_lam ∈ Set.Icc (0 : ℝ) 1 := by
      dsimp only [α_lam]
      refine ⟨add_nonneg (mul_nonneg (by linarith [hlam.2]) hα₀.1) (mul_nonneg hlam.1 hα₁.1), ?_⟩
      calc (1 - lam) * α₀ + lam * α₁
          ≤ (1 - lam) * 1 + lam * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left hα₀.2 (by linarith [hlam.2]))
              (mul_le_mul_of_nonneg_left hα₁.2 hlam.1)
        _ = 1 := by ring
    have h_comb : (1 - lam) * t₀ + lam * t₁ = (1 - α_lam) * a r + α_lam * a (r + 1) := by
      rw [ht₀_eq, ht₁_eq]; dsimp only [α_lam]; ring
    have hτ_comb : τ ((1 - lam) * t₀ + lam * t₁) = (1 - α_lam) * b r + α_lam * b (r + 1) := by
      dsimp only [τ]; rw [h_comb]; exact h_seg L a b ha_mono r hrL α_lam hα_lam
    rw [hτ_comb, hτ₀_eq, hτ₁_eq]
    dsimp only [α_lam]
    ring

  
  let corners : Finset ℝ := {0, 2, 4, 6, 8}
  let S_fin : Finset ℝ := s_pts.toFinset ∪ corners
  let K := S_fin.card
  let e : Fin K ↪o ℝ := S_fin.orderEmbOfFin rfl
  let ts : List ℝ := List.ofFn e
  have hts_len : ts.length = K := by simp [ts]

  have hS_Icc : ∀ z ∈ S_fin, z ∈ Set.Icc (0 : ℝ) 8 := by
    intro z hz
    rcases Finset.mem_union.mp hz with hs_mem | hc_mem
    · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hs_mem)
      exact hs_Icc ⟨idx, hidx⟩
    · simp only [corners, Finset.mem_insert, Finset.mem_singleton] at hc_mem
      rcases hc_mem with rfl | rfl | rfl | rfl | rfl <;> refine ⟨by norm_num, by norm_num⟩

  have hz_in_ts : ∀ z : ℝ, z ∈ S_fin ↔ z ∈ ts := by
    intro z
    have hrange : Set.range e = (S_fin : Set ℝ) := Finset.range_orderEmbOfFin S_fin rfl
    have hmem_set : z ∈ S_fin ↔ z ∈ (S_fin : Set ℝ) := Iff.rfl
    rw [hmem_set, ← hrange, Set.mem_range]
    simp [ts]

  have hc_in_S : ∀ z ∈ corners, z ∈ S_fin := fun z hz => Finset.mem_union_right _ hz
  have h0_S : (0 : ℝ) ∈ S_fin := hc_in_S 0 (by simp [corners])
  have h2_S : (2 : ℝ) ∈ S_fin := hc_in_S 2 (by simp [corners])
  have h4_S : (4 : ℝ) ∈ S_fin := hc_in_S 4 (by simp [corners])
  have h6_S : (6 : ℝ) ∈ S_fin := hc_in_S 6 (by simp [corners])
  have h8_S : (8 : ℝ) ∈ S_fin := hc_in_S 8 (by simp [corners])

  have h0_ts : (0 : ℝ) ∈ ts := (hz_in_ts 0).mp h0_S
  have h2_ts : (2 : ℝ) ∈ ts := (hz_in_ts 2).mp h2_S
  have h4_ts : (4 : ℝ) ∈ ts := (hz_in_ts 4).mp h4_S
  have h6_ts : (6 : ℝ) ∈ ts := (hz_in_ts 6).mp h6_S
  have h8_ts : (8 : ℝ) ∈ ts := (hz_in_ts 8).mp h8_S

  have ha_in_S : ∀ r : ℕ, r ≤ L → a r ∈ S_fin := by
    intro r hrL
    have hr_lt : r < s_pts.length := by omega
    rw [← ha_eq r hr_lt]
    exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.getElem_mem hr_lt))

  have hMono_ts : StrictMono (fun i : Fin ts.length => ts[i.val]'i.isLt) := by
    intro i j hij
    simp only [ts, List.getElem_ofFn]
    exact e.strictMono (show (⟨i.val, _⟩ : Fin K) < ⟨j.val, _⟩ from hij)

  have hts_le : ∀ (i j : ℕ) (hi : i < ts.length) (hj : j < ts.length),
      i ≤ j → ts[i]'hi ≤ ts[j]'hj := by
    intro i j hi hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (hMono_ts (show (⟨i, hi⟩ : Fin ts.length) < ⟨j, hj⟩ from hlt))

  obtain ⟨i0, hi0, hts_i0⟩ := List.mem_iff_getElem.mp h0_ts
  obtain ⟨i8, hi8, hts_i8⟩ := List.mem_iff_getElem.mp h8_ts

  have hLen2_ts : 2 ≤ ts.length := by
    by_contra hlt2
    have heq_idx : i0 = i8 := by omega
    have heq_val : ts[i0]'hi0 = ts[i8]'hi8 := by subst heq_idx; rfl
    linarith [hts_i0, hts_i8]

  have hts_first : ∀ h0 : 0 < ts.length, ts[0]'h0 = 0 := by
    intro h0
    have hmem : ts[0]'h0 ∈ S_fin := (hz_in_ts _).mpr (List.getElem_mem h0)
    have hge : (0 : ℝ) ≤ ts[0]'h0 := (hS_Icc _ hmem).1
    have hle : ts[0]'h0 ≤ ts[i0]'hi0 := hts_le 0 i0 h0 hi0 (Nat.zero_le _)
    linarith [hts_i0]

  have hts_last : ∀ hN : ts.length - 1 < ts.length, ts[ts.length - 1]'hN = 8 := by
    intro hN
    have hmem : ts[ts.length - 1]'hN ∈ S_fin := (hz_in_ts _).mpr (List.getElem_mem hN)
    have hle : ts[ts.length - 1]'hN ≤ (8 : ℝ) := (hS_Icc _ hmem).2
    have hge : ts[i8]'hi8 ≤ ts[ts.length - 1]'hN :=
      hts_le i8 (ts.length - 1) hi8 hN (by omega)
    linarith [hts_i8]

  
  have hSectors : ∀ m : ℕ, ∀ hm : m + 1 < ts.length,
      let tm := ts[m]'(Nat.lt_of_succ_lt hm)
      let tm1 := ts[m + 1]'hm
      ((0 ≤ tm ∧ tm1 ≤ 2) ∨ (2 ≤ tm ∧ tm1 ≤ 4) ∨
       (4 ≤ tm ∧ tm1 ≤ 6) ∨ (6 ≤ tm ∧ tm1 ≤ 8)) ∧
      ((6 ≤ τ tm ∧ τ tm1 ≤ 8) ∨ (8 ≤ τ tm ∧ τ tm1 ≤ 10) ∨
       (10 ≤ τ tm ∧ τ tm1 ≤ 12) ∨ (12 ≤ τ tm ∧ τ tm1 ≤ 14)) ∧
      (∀ lam ∈ Set.Icc (0 : ℝ) 1,
        τ ((1 - lam) * tm + lam * tm1) = (1 - lam) * τ tm + lam * τ tm1) := by
    intro m hm
    set tm := ts[m]'(Nat.lt_of_succ_lt hm)
    set tm1 := ts[m + 1]'hm
    have htm_lt_tm1 : tm < tm1 :=
      hMono_ts (show (⟨m, Nat.lt_of_succ_lt hm⟩ : Fin ts.length) < ⟨m + 1, hm⟩ from Nat.lt_succ_self m)
    have htm_Icc08 : tm ∈ Set.Icc (0 : ℝ) 8 :=
      hS_Icc tm ((hz_in_ts tm).mpr (List.getElem_mem (Nat.lt_of_succ_lt hm)))
    have htm1_Icc08 : tm1 ∈ Set.Icc (0 : ℝ) 8 :=
      hS_Icc tm1 ((hz_in_ts tm1).mpr (List.getElem_mem hm))
    have h_no_between : ∀ z ∈ S_fin, ¬ (tm < z ∧ z < tm1) := by
      intro z hz ⟨hz1, hz2⟩
      obtain ⟨idx, hidx, hts_idx⟩ := List.mem_iff_getElem.mp ((hz_in_ts z).mp hz)
      by_cases hle_m : idx ≤ m
      · have hle : ts[idx]'hidx ≤ tm := hts_le idx m hidx (Nat.lt_of_succ_lt hm) hle_m
        linarith [hts_idx]
      · have hge_m1 : m + 1 ≤ idx := by omega
        have hge : tm1 ≤ ts[idx]'hidx := hts_le (m + 1) idx hm hidx hge_m1
        linarith [hts_idx]
    have hSrc_side : (0 ≤ tm ∧ tm1 ≤ 2) ∨ (2 ≤ tm ∧ tm1 ≤ 4) ∨
        (4 ≤ tm ∧ tm1 ≤ 6) ∨ (6 ≤ tm ∧ tm1 ≤ 8) := by
      by_cases hc2 : tm1 ≤ 2
      · exact Or.inl ⟨htm_Icc08.1, hc2⟩
      · have h2_le_tm : 2 ≤ tm := by
          by_contra hlt; exact h_no_between 2 h2_S ⟨by linarith, by linarith⟩
        by_cases hc4 : tm1 ≤ 4
        · exact Or.inr (Or.inl ⟨h2_le_tm, hc4⟩)
        · have h4_le_tm : 4 ≤ tm := by
            by_contra hlt; exact h_no_between 4 h4_S ⟨by linarith, by linarith⟩
          by_cases hc6 : tm1 ≤ 6
          · exact Or.inr (Or.inr (Or.inl ⟨h4_le_tm, hc6⟩))
          · have h6_le_tm : 6 ≤ tm := by
              by_contra hlt; exact h_no_between 6 h6_S ⟨by linarith, by linarith⟩
            exact Or.inr (Or.inr (Or.inr ⟨h6_le_tm, htm1_Icc08.2⟩))
    obtain ⟨r, hrL, har_le_tm, htm_lt_ar1⟩ :=
      h_half_open L hL_pos a ha_step tm (by linarith [ha_0, htm_Icc08.1])
        (by linarith [ha_L, htm_lt_tm1, htm1_Icc08.2])
    have htm1_le_ar1 : tm1 ≤ a (r + 1) := by
      by_contra hgt
      exact h_no_between (a (r + 1)) (ha_in_S (r + 1) (by omega))
        ⟨htm_lt_ar1, by linarith⟩
    have htm_ar : tm ∈ Set.Icc (a r) (a (r + 1)) := ⟨har_le_tm, le_of_lt htm_lt_ar1⟩
    have htm1_ar : tm1 ∈ Set.Icc (a r) (a (r + 1)) :=
      ⟨le_trans har_le_tm (le_of_lt htm_lt_tm1), htm1_le_ar1⟩
    obtain ⟨hbr_le_τm, hτm1_le_br1, hAff_m⟩ := h_sub_aff r hrL tm htm_ar tm1 htm1_ar
    have hTgt_side : (6 ≤ τ tm ∧ τ tm1 ≤ 8) ∨ (8 ≤ τ tm ∧ τ tm1 ≤ 10) ∨
        (10 ≤ τ tm ∧ τ tm1 ≤ 12) ∨ (12 ≤ τ tm ∧ τ tm1 ≤ 14) := by
      rcases hb_side r hrL with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by linarith, by linarith⟩
      · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith⟩))
    exact ⟨hSrc_side, hTgt_side, hAff_m⟩

  
  have hBot_sync : ∀ x ∈ Set.Icc x_in0 (x_in0 + 4),
      ∃ (j : Fin M_in) (lam : ℝ), lam ∈ Set.Icc (0 : ℝ) 1 ∧
        x = (1 - lam) * x_in' (j.val : ℤ) + lam * x_in' ((j.val : ℤ) + 1) ∧
        τ ((1 - lam) * (s_pts[j.val]'(by have := j.isLt; omega)) +
           lam * (s_pts[j.val + 1]'(by have := j.isLt; omega))) =
          6 + (x - x_in0) / 2 := by
    intro x hx
    let f_in : ℕ → ℝ := fun m => x_in' (m : ℤ)
    have hfin_step : ∀ m : ℕ, m < M_in → f_in m < f_in (m + 1) :=
      fun m _ => hMono_xin' (by omega)
    have hx_fin : x ∈ Set.Icc (f_in 0) (f_in M_in) := by
      dsimp only [f_in]
      rwa [show x_in' ((0 : ℕ) : ℤ) = x_in0 from rfl, hxin_M]
    obtain ⟨r, hrMin, lam, hlam, hx_eq⟩ := h_cover M_in hMin f_in hfin_step x hx_fin
    let j : Fin M_in := ⟨r, hrMin⟩
    have hx_eq' : x = (1 - lam) * x_in' (j.val : ℤ) + lam * x_in' ((j.val : ℤ) + 1) := by
      dsimp only [f_in, j] at hx_eq ⊢
      push_cast at hx_eq
      exact hx_eq
    refine ⟨j, lam, hlam, hx_eq', ?_⟩
    rw [ha_eq, ha_eq]
    dsimp only [τ]
    rw [h_seg L a b ha_mono j.val (by have := j.isLt; dsimp only [L]; omega) lam hlam]
    rw [hb_zone1 j.val (by have := j.isLt; omega),
        hb_zone1 (j.val + 1) (by have := j.isLt; omega)]
    push_cast
    rw [hx_eq']
    ring

  have hTop_sync : ∀ x ∈ Set.Icc x_out0 (x_out0 + 4),
      ∃ (j : Fin M_out) (lam : ℝ), lam ∈ Set.Icc (0 : ℝ) 1 ∧
        x = (1 - lam) * x_out' (j.val : ℤ) + lam * x_out' ((j.val : ℤ) + 1) ∧
        let idx := M_in + k + M_out - j.val
        τ ((1 - lam) * (s_pts[idx]'(by have := j.isLt; dsimp only [idx]; omega)) +
           lam * (s_pts[idx - 1]'(by have := j.isLt; dsimp only [idx]; omega))) =
          12 - (x - x_out0) / 2 := by
    intro x hx
    let f_out : ℕ → ℝ := fun m => x_out' (m : ℤ)
    have hfout_step : ∀ m : ℕ, m < M_out → f_out m < f_out (m + 1) :=
      fun m _ => hMono_xout' (by omega)
    have hx_fout : x ∈ Set.Icc (f_out 0) (f_out M_out) := by
      dsimp only [f_out]
      rwa [show x_out' ((0 : ℕ) : ℤ) = x_out0 from rfl, hxout_M]
    obtain ⟨r, hrMout, lam, hlam, hx_eq⟩ := h_cover M_out hMout f_out hfout_step x hx_fout
    let j : Fin M_out := ⟨r, hrMout⟩
    have hx_eq' : x = (1 - lam) * x_out' (j.val : ℤ) + lam * x_out' ((j.val : ℤ) + 1) := by
      dsimp only [f_out, j] at hx_eq ⊢
      push_cast at hx_eq
      exact hx_eq
    refine ⟨j, lam, hlam, hx_eq', ?_⟩
    dsimp only
    set idx := M_in + k + M_out - j.val
    rw [ha_eq, ha_eq]
    have hidx_succ : idx - 1 + 1 = idx := by have := j.isLt; omega
    have hidx_lt : idx - 1 < L := by have := j.isLt; dsimp only [L]; omega
    have h1lam : 1 - lam ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hlam.2], by linarith [hlam.1]⟩
    have h_arg : (1 - lam) * a idx + lam * a (idx - 1) =
        (1 - (1 - lam)) * a (idx - 1) + (1 - lam) * a (idx - 1 + 1) := by
      rw [hidx_succ]; ring
    dsimp only [τ]
    rw [h_arg, h_seg L a b ha_mono (idx - 1) hidx_lt (1 - lam) h1lam, hidx_succ]
    have hidx_sub : idx - 1 = M_in + k + M_out - (j.val + 1) := by have := j.isLt; omega
    rw [hidx_sub,
        hb_zone3_rev (j.val + 1) (by have := j.isLt; omega),
        hb_zone3_rev j.val (by have := j.isLt; omega)]
    push_cast
    rw [hx_eq']
    ring

  
  have hCut_sync : ∀ (i : Fin k) (lam : ℝ), lam ∈ Set.Icc (0 : ℝ) 1 →
      let y := ((i.val : ℝ) + lam) / (k : ℝ)
      y ∈ Set.Icc (0 : ℝ) 1 ∧
      τ ((1 - lam) * (s_pts[M_in + i.val]'(by have := i.isLt; omega)) +
         lam * (s_pts[M_in + i.val + 1]'(by have := i.isLt; omega))) =
        8 + 2 * y ∧
      τ ((1 - lam) * (s_pts[L - i.val]'(by have := i.isLt; dsimp only [L]; omega)) +
         lam * (s_pts[L - 1 - i.val]'(by have := i.isLt; dsimp only [L]; omega))) =
        14 - 2 * y := by
    intro i lam hlam
    set y := ((i.val : ℝ) + lam) / (k : ℝ)
    have hi_nonneg : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg i.val
    have hi_succ_le : (i.val : ℝ) + 1 ≤ (k : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt i.isLt)
    have hy_Icc : y ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith [hlam.1]) (le_of_lt hk_pos),
       (div_le_one hk_pos).mpr (by linarith [hlam.2])⟩
    refine ⟨hy_Icc, ?_, ?_⟩
    · rw [ha_eq, ha_eq]
      dsimp only [τ]
      rw [h_seg L a b ha_mono (M_in + i.val) (by have := i.isLt; dsimp only [L]; omega) lam hlam]
      rw [show M_in + i.val + 1 = M_in + (i.val + 1) by omega]
      rw [hb_zone2 i.val (by have := i.isLt; omega),
          hb_zone2 (i.val + 1) (by have := i.isLt; omega)]
      dsimp only [y]
      push_cast
      field_simp [hk_ne]
      ring
    · rw [ha_eq, ha_eq]
      set rL := L - 1 - i.val
      have hrL_succ : rL + 1 = L - i.val := by have := i.isLt; dsimp only [L, rL]; omega
      have hrL_lt : rL < L := by have := i.isLt; dsimp only [L, rL]; omega
      have hrL_eq : rL = L - (i.val + 1) := by have := i.isLt; dsimp only [L, rL]; omega
      have h1lam : 1 - lam ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hlam.2], by linarith [hlam.1]⟩
      have h_argL : (1 - lam) * a (L - i.val) + lam * a rL =
          (1 - (1 - lam)) * a rL + (1 - lam) * a (rL + 1) := by
        rw [hrL_succ]; ring
      dsimp only [τ]
      rw [h_argL, h_seg L a b ha_mono rL hrL_lt (1 - lam) h1lam, hrL_succ, hrL_eq]
      rw [hb_zone4_rev (i.val + 1) (by have := i.isLt; omega),
          hb_zone4_rev i.val (by have := i.isLt; omega)]
      dsimp only [y]
      push_cast
      field_simp [hk_ne]
      ring

  have hCut_cover : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      ∃ (i : Fin k) (lam : ℝ), lam ∈ Set.Icc (0 : ℝ) 1 ∧
        y = ((i.val : ℝ) + lam) / (k : ℝ) := by
    intro y hy
    let f_k : ℕ → ℝ := fun m => (m : ℝ) / (k : ℝ)
    have hfk_step : ∀ m : ℕ, m < k → f_k m < f_k (m + 1) := by
      intro m _
      dsimp only [f_k]
      have hpos : 0 < 1 / (k : ℝ) := div_pos one_pos hk_pos
      have hdiff : (((m + 1 : ℕ) : ℝ) / (k : ℝ)) - ((m : ℝ) / (k : ℝ)) = 1 / (k : ℝ) := by
        push_cast
        field_simp [hk_ne]
        ring
      linarith
    have hy_fk : y ∈ Set.Icc (f_k 0) (f_k k) := by
      dsimp only [f_k]
      simpa [div_self hk_ne] using hy
    obtain ⟨r, hrk, lam, hlam, hy_eq⟩ := h_cover k hk f_k hfk_step y hy_fk
    refine ⟨⟨r, hrk⟩, lam, hlam, ?_⟩
    rw [hy_eq]
    dsimp only [f_k]
    push_cast
    field_simp [hk_ne]
    ring

  exact ⟨τ, τ_inv, ts, hs_Icc, hτ0, hτ8, hMono_τ, hMaps_τ, hMaps_τinv, hLeft_τ, hRight_τ,
    hLen2_ts, hts_first, hts_last, hMono_ts, h0_ts, h2_ts, h4_ts, h6_ts, h8_ts,
    hSectors, hBot_sync, hTop_sync, hCut_sync, hCut_cover⟩


theorem radial_sector_square_to_para_pl_homeo (x_in0 x_out0 : ℝ) (τ τ_inv : ℝ → ℝ) (ts : List ℝ)
    (hτ0 : τ 0 = 6) (hτ8 : τ 8 = 14)
    (hMono_τ : StrictMonoOn τ (Set.Icc (0 : ℝ) 8))
    (hMaps_τ : Set.MapsTo τ (Set.Icc (0 : ℝ) 8) (Set.Icc (6 : ℝ) 14))
    (hMaps_τinv : Set.MapsTo τ_inv (Set.Icc (6 : ℝ) 14) (Set.Icc (0 : ℝ) 8))
    (hLeft_τ : ∀ s ∈ Set.Icc (0 : ℝ) 8, τ_inv (τ s) = s)
    (hRight_τ : ∀ u ∈ Set.Icc (6 : ℝ) 14, τ (τ_inv u) = u)
    (hLen_ts : 2 ≤ ts.length)
    (hFirst_ts : ∀ h0 : 0 < ts.length, ts[0]'h0 = 0)
    (hLast_ts : ∀ hN : ts.length - 1 < ts.length, ts[ts.length - 1]'hN = 8)
    (hMono_ts : StrictMono (fun i : Fin ts.length => ts[i.val]'i.isLt))
    (hMem0 : (0 : ℝ) ∈ ts) (hMem2 : (2 : ℝ) ∈ ts)
    (hMem4 : (4 : ℝ) ∈ ts) (hMem6 : (6 : ℝ) ∈ ts) (hMem8 : (8 : ℝ) ∈ ts)
    (hSectors : ∀ m : ℕ, ∀ hm : m + 1 < ts.length,
      let tm := ts[m]'(Nat.lt_of_succ_lt hm)
      let tm1 := ts[m + 1]'hm
      ((0 ≤ tm ∧ tm1 ≤ 2) ∨ (2 ≤ tm ∧ tm1 ≤ 4) ∨
       (4 ≤ tm ∧ tm1 ≤ 6) ∨ (6 ≤ tm ∧ tm1 ≤ 8)) ∧
      ((6 ≤ τ tm ∧ τ tm1 ≤ 8) ∨ (8 ≤ τ tm ∧ τ tm1 ≤ 10) ∨
       (10 ≤ τ tm ∧ τ tm1 ≤ 12) ∨ (12 ≤ τ tm ∧ τ tm1 ≤ 14)) ∧
      (∀ lam ∈ Set.Icc (0 : ℝ) 1,
        τ ((1 - lam) * tm + lam * tm1) = (1 - lam) * τ tm + lam * τ tm1)) :
    let radPlanes : List (R3 × ℝ) :=
      ts.map (fun t => let p := sqPerimParam 1 t; (BraidClosure.mkR3 (-p.2) 0 p.1, (0 : ℝ)))
    ∃ (Φ_tilde Φ_tilde_inv : R3 → R3),
      ContinuousOn Φ_tilde (lift02 '' closedSquare2 1) ∧
      ContinuousOn Φ_tilde_inv (slantedPara3 x_in0 x_out0) ∧
      Set.MapsTo Φ_tilde (lift02 '' closedSquare2 1) (slantedPara3 x_in0 x_out0) ∧
      Set.MapsTo Φ_tilde_inv (slantedPara3 x_in0 x_out0) (lift02 '' closedSquare2 1) ∧
      (∀ u ∈ lift02 '' closedSquare2 1, Φ_tilde_inv (Φ_tilde u) = u) ∧
      (∀ v ∈ slantedPara3 x_in0 x_out0, Φ_tilde (Φ_tilde_inv v) = v) ∧
      Φ_tilde '' (lift02 '' {p : ℝ × ℝ | p ∈ closedSquare2 1 ∧ max (|p.1|) (|p.2|) = 1}) =
        slantedParaBdry3 x_in0 x_out0 ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 8, ∀ x ∈ Set.Icc x_in0 (x_in0 + 4),
        τ s = 6 + (x - x_in0) / 2 →
        Φ_tilde (lift02 (sqPerimParam 1 s)) = lift02 (x, 0)) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 8, ∀ x ∈ Set.Icc x_out0 (x_out0 + 4),
        τ s = 12 - (x - x_out0) / 2 →
        Φ_tilde (lift02 (sqPerimParam 1 s)) = lift02 (x, 1)) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 8, ∀ y ∈ Set.Icc (0 : ℝ) 1,
        (τ s = 8 + 2 * y →
          Φ_tilde (lift02 (sqPerimParam 1 s)) = lift02 (paraLeftPt x_in0 x_out0 y + (4, 0))) ∧
        (τ s = 14 - 2 * y →
          Φ_tilde (lift02 (sqPerimParam 1 s)) = lift02 (paraLeftPt x_in0 x_out0 y))) ∧
      (∀ d : AnnTri3,
        annTriSet d ⊆ lift02 '' closedSquare2 1 →
        0 < annTriDet02 d →
        (∀ pl ∈ radPlanes,
          (∀ y ∈ annTriSet d, inner ℝ pl.1 y ≤ pl.2) ∨
          (∀ y ∈ annTriSet d, pl.2 ≤ inner ℝ pl.1 y)) →
        let d' : AnnTri3 := (Φ_tilde d.1, Φ_tilde d.2.1, Φ_tilde d.2.2)
        0 < annTriDet02 d' ∧
        ∃ B B_inv : R3 →ᵃ[ℝ] R3,
          Set.EqOn Φ_tilde B (annTriSet d) ∧
          Set.EqOn Φ_tilde_inv B_inv (annTriSet d') ∧
          Set.MapsTo B_inv (annTriSet d') (annTriSet d)) :=
by
  classical
  intro radPlanes
  have _ : _ ∧ _ ∧ _ ∧ _ ∧ _ := ⟨hMaps_τ, hMem2, hMem4, hMem6, hMem8⟩
  
  
  
  have hr1 : ¬ ((1 : ℝ) ≤ 0) := by norm_num
  have hPer8q : ∀ (s : ℝ) (q : ℤ), sqPerimParam 1 (s + 8 * (q : ℝ)) = sqPerimParam 1 s := by
    intro s q
    have hdiv : (s + 8 * (q : ℝ)) / (8 * (1 : ℝ)) = s / (8 * (1 : ℝ)) + (q : ℝ) := by ring
    have hfl : Int.floor ((s + 8 * (q : ℝ)) / (8 * (1 : ℝ))) = Int.floor (s / (8 * (1 : ℝ))) + q := by
      rw [hdiv, Int.floor_add_intCast]
    have hu_eq : (s + 8 * (q : ℝ)) - (8 * (1 : ℝ)) *
        (Int.floor ((s + 8 * (q : ℝ)) / (8 * (1 : ℝ))) : ℝ) =
        s - (8 * (1 : ℝ)) * (Int.floor (s / (8 * (1 : ℝ))) : ℝ) := by
      rw [hfl]; push_cast; ring
    unfold sqPerimParam
    simp only [hr1, ↓reduceIte, hu_eq]
  have hPer8 : ∀ s : ℝ, sqPerimParam 1 (s + 8) = sqPerimParam 1 s := by
    intro s
    simpa using hPer8q s 1
  have hUnit : ∀ s : ℝ, sqPerimParam 1 s ∈ closedSquare2 1 ∧
      max (|(sqPerimParam 1 s).1|) (|(sqPerimParam 1 s).2|) = 1 := by
    intro s
    let u : ℝ := s - (8 * (1 : ℝ)) * (Int.floor (s / (8 * (1 : ℝ))) : ℝ)
    have hfl_le : (Int.floor (s / (8 * (1 : ℝ))) : ℝ) ≤ s / (8 * (1 : ℝ)) := Int.floor_le _
    have hlt_fl : s / (8 * (1 : ℝ)) < (Int.floor (s / (8 * (1 : ℝ))) : ℝ) + 1 :=
      Int.lt_floor_add_one _
    have hu0 : 0 ≤ u := by dsimp only [u]; linarith
    have hu8 : u < 8 := by dsimp only [u]; linarith
    unfold sqPerimParam closedSquare2
    simp only [hr1, ↓reduceIte]
    change (|(if u < 2 * 1 then ((1 : ℝ), -1 + u)
      else if u < 4 * 1 then (3 * 1 - u, 1)
      else if u < 6 * 1 then (-1, 5 * 1 - u)
      else (-7 * 1 + u, -1)).1| ≤ 1 ∧
      |(if u < 2 * 1 then ((1 : ℝ), -1 + u)
      else if u < 4 * 1 then (3 * 1 - u, 1)
      else if u < 6 * 1 then (-1, 5 * 1 - u)
      else (-7 * 1 + u, -1)).2| ≤ 1) ∧
      max (|(if u < 2 * 1 then ((1 : ℝ), -1 + u)
      else if u < 4 * 1 then (3 * 1 - u, 1)
      else if u < 6 * 1 then (-1, 5 * 1 - u)
      else (-7 * 1 + u, -1)).1|)
      (|(if u < 2 * 1 then ((1 : ℝ), -1 + u)
      else if u < 4 * 1 then (3 * 1 - u, 1)
      else if u < 6 * 1 then (-1, 5 * 1 - u)
      else (-7 * 1 + u, -1)).2|) = 1
    split_ifs with h2 h4 h6
    · have hb : |-1 + u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      exact ⟨⟨by norm_num, hb⟩, by rw [abs_one]; exact max_eq_left hb⟩
    · have hb : |3 * 1 - u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      exact ⟨⟨hb, by norm_num⟩, by rw [abs_one]; exact max_eq_right hb⟩
    · have hb : |5 * 1 - u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      exact ⟨⟨by norm_num, hb⟩, by rw [abs_neg, abs_one]; exact max_eq_left hb⟩
    · have hb : |-7 * 1 + u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      exact ⟨⟨hb, by norm_num⟩, by rw [abs_neg, abs_one]; exact max_eq_right hb⟩
  have hFloor0 : ∀ s : ℝ, 0 ≤ s → s < 8 → Int.floor (s / (8 * (1 : ℝ))) = 0 := by
    intro s hs0 hs8
    rw [Int.floor_eq_iff]
    exact ⟨by linarith, by linarith⟩
  have hSide0 : ∀ s ∈ Set.Icc (0 : ℝ) 2, sqPerimParam 1 s = (1, -1 + s) := by
    rintro s ⟨hs0, hs2⟩
    have hfl := hFloor0 s hs0 (by linarith)
    unfold sqPerimParam
    simp only [hr1, ↓reduceIte, hfl, Int.cast_zero, mul_zero, sub_zero]
    split_ifs with h2 h4 h6
    · rfl
    · have hs_eq : s = 2 := by linarith
      ext <;> dsimp <;> linarith
    · exfalso; linarith
    · exfalso; linarith
  have hSide1 : ∀ s ∈ Set.Icc (2 : ℝ) 4, sqPerimParam 1 s = (3 - s, 1) := by
    rintro s ⟨hs2, hs4⟩
    have hfl := hFloor0 s (by linarith) (by linarith)
    unfold sqPerimParam
    simp only [hr1, ↓reduceIte, hfl, Int.cast_zero, mul_zero, sub_zero]
    split_ifs with h2 h4 h6
    · exfalso; linarith
    · ext
      · dsimp; ring
      · rfl
    · have hs_eq : s = 4 := by linarith
      ext <;> dsimp <;> linarith
    · exfalso; linarith
  have hSide2 : ∀ s ∈ Set.Icc (4 : ℝ) 6, sqPerimParam 1 s = (-1, 5 - s) := by
    rintro s ⟨hs4, hs6⟩
    have hfl := hFloor0 s (by linarith) (by linarith)
    unfold sqPerimParam
    simp only [hr1, ↓reduceIte, hfl, Int.cast_zero, mul_zero, sub_zero]
    split_ifs with h2 h4 h6
    · exfalso; linarith
    · exfalso; linarith
    · ext
      · rfl
      · dsimp; ring
    · have hs_eq : s = 6 := by linarith
      ext <;> dsimp <;> linarith
  have hSide3 : ∀ s ∈ Set.Icc (6 : ℝ) 8, sqPerimParam 1 s = (-7 + s, -1) := by
    rintro s ⟨hs6, hs8⟩
    rcases lt_or_eq_of_le hs8 with hlt8 | rfl
    · have hfl := hFloor0 s (by linarith) hlt8
      unfold sqPerimParam
      simp only [hr1, ↓reduceIte, hfl, Int.cast_zero, mul_zero, sub_zero]
      split_ifs with h2 h4 h6
      · exfalso; linarith
      · exfalso; linarith
      · exfalso; linarith
      · ext
        · dsimp; ring
        · rfl
    · have h8 : sqPerimParam 1 8 = sqPerimParam 1 0 := by
        simpa using hPer8 0
      rw [h8, hSide0 0 ⟨by norm_num, by norm_num⟩]
      ext <;> norm_num
  have hConvIcc : ∀ {u v x y lam : ℝ}, x ∈ Set.Icc u v → y ∈ Set.Icc u v →
      lam ∈ Set.Icc (0 : ℝ) 1 → (1 - lam) * x + lam * y ∈ Set.Icc u v := by
    rintro u v x y lam ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ ⟨hl0, hl1⟩
    exact ⟨by nlinarith, by nlinarith⟩
  have hSideAffDet : ∀ (k : ℤ) (a b : ℝ),
      a ∈ Set.Icc (2 * (k : ℝ)) (2 * (k : ℝ) + 2) →
      b ∈ Set.Icc (2 * (k : ℝ)) (2 * (k : ℝ) + 2) →
      det2D (sqPerimParam 1 a) (sqPerimParam 1 b) = b - a ∧
      ∀ lam ∈ Set.Icc (0 : ℝ) 1,
        sqPerimParam 1 ((1 - lam) * a + lam * b) =
          (1 - lam) • sqPerimParam 1 a + lam • sqPerimParam 1 b := by
    intro k a b ha hb
    let q : ℤ := k / 4
    let m : ℤ := k % 4
    have hkm : k = 4 * q + m := by dsimp [q, m]; omega
    have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by dsimp [m]; omega
    let a' : ℝ := a - 8 * (q : ℝ)
    let b' : ℝ := b - 8 * (q : ℝ)
    have ha_eq : sqPerimParam 1 a = sqPerimParam 1 a' := by
      rw [show a = a' + 8 * (q : ℝ) by dsimp [a']; ring, hPer8q]
    have hb_eq : sqPerimParam 1 b = sqPerimParam 1 b' := by
      rw [show b = b' + 8 * (q : ℝ) by dsimp [b']; ring, hPer8q]
    have hkm_cast : (k : ℝ) = 4 * (q : ℝ) + (m : ℝ) := by exact_mod_cast hkm
    have ha' : a' ∈ Set.Icc (2 * (m : ℝ)) (2 * (m : ℝ) + 2) := by
      dsimp [a']; exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
    have hb' : b' ∈ Set.Icc (2 * (m : ℝ)) (2 * (m : ℝ) + 2) := by
      dsimp [b']; exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
    rcases hm_cases with hm | hm | hm | hm
    · rw [hm] at ha' hb'; norm_num at ha' hb'
      refine ⟨by rw [ha_eq, hb_eq, hSide0 a' ha', hSide0 b' hb']; dsimp [det2D, a', b']; ring, ?_⟩
      intro lam hlam
      have hc' : (1 - lam) * a' + lam * b' ∈ Set.Icc (0 : ℝ) 2 := hConvIcc ha' hb' hlam
      have hc_eq : sqPerimParam 1 ((1 - lam) * a + lam * b) =
          sqPerimParam 1 ((1 - lam) * a' + lam * b') := by
        rw [show (1 - lam) * a + lam * b = ((1 - lam) * a' + lam * b') + 8 * (q : ℝ) by
          dsimp [a', b']; ring, hPer8q]
      rw [hc_eq, ha_eq, hb_eq, hSide0 _ hc', hSide0 a' ha', hSide0 b' hb']
      ext <;> dsimp <;> ring
    · rw [hm] at ha' hb'; norm_num at ha' hb'
      refine ⟨by rw [ha_eq, hb_eq, hSide1 a' ha', hSide1 b' hb']; dsimp [det2D, a', b']; ring, ?_⟩
      intro lam hlam
      have hc' : (1 - lam) * a' + lam * b' ∈ Set.Icc (2 : ℝ) 4 := hConvIcc ha' hb' hlam
      have hc_eq : sqPerimParam 1 ((1 - lam) * a + lam * b) =
          sqPerimParam 1 ((1 - lam) * a' + lam * b') := by
        rw [show (1 - lam) * a + lam * b = ((1 - lam) * a' + lam * b') + 8 * (q : ℝ) by
          dsimp [a', b']; ring, hPer8q]
      rw [hc_eq, ha_eq, hb_eq, hSide1 _ hc', hSide1 a' ha', hSide1 b' hb']
      ext <;> dsimp <;> ring
    · rw [hm] at ha' hb'; norm_num at ha' hb'
      refine ⟨by rw [ha_eq, hb_eq, hSide2 a' ha', hSide2 b' hb']; dsimp [det2D, a', b']; ring, ?_⟩
      intro lam hlam
      have hc' : (1 - lam) * a' + lam * b' ∈ Set.Icc (4 : ℝ) 6 := hConvIcc ha' hb' hlam
      have hc_eq : sqPerimParam 1 ((1 - lam) * a + lam * b) =
          sqPerimParam 1 ((1 - lam) * a' + lam * b') := by
        rw [show (1 - lam) * a + lam * b = ((1 - lam) * a' + lam * b') + 8 * (q : ℝ) by
          dsimp [a', b']; ring, hPer8q]
      rw [hc_eq, ha_eq, hb_eq, hSide2 _ hc', hSide2 a' ha', hSide2 b' hb']
      ext <;> dsimp <;> ring
    · rw [hm] at ha' hb'; norm_num at ha' hb'
      refine ⟨by rw [ha_eq, hb_eq, hSide3 a' ha', hSide3 b' hb']; dsimp [det2D, a', b']; ring, ?_⟩
      intro lam hlam
      have hc' : (1 - lam) * a' + lam * b' ∈ Set.Icc (6 : ℝ) 8 := hConvIcc ha' hb' hlam
      have hc_eq : sqPerimParam 1 ((1 - lam) * a + lam * b) =
          sqPerimParam 1 ((1 - lam) * a' + lam * b') := by
        rw [show (1 - lam) * a + lam * b = ((1 - lam) * a' + lam * b') + 8 * (q : ℝ) by
          dsimp [a', b']; ring, hPer8q]
      rw [hc_eq, ha_eq, hb_eq, hSide3 _ hc', hSide3 a' ha', hSide3 b' hb']
      ext <;> dsimp <;> ring
  have hPolarFwd : ∀ w : ℝ × ℝ, 0 < max (|w.1|) (|w.2|) →
      let r := max (|w.1|) (|w.2|)
      let s := (sqPerimCoord w.1 w.2).2 / r
      s ∈ Set.Ico (0 : ℝ) 8 ∧ r • sqPerimParam 1 s = w := by
    intro w hr
    let r : ℝ := max (|w.1|) (|w.2|)
    have hr_pos : 0 < r := hr
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    have hw1_abs : |w.1| ≤ r := le_max_left _ _
    have hw2_abs : |w.2| ≤ r := le_max_right _ _
    rcases abs_le.mp hw1_abs with ⟨hw1_lo, hw1_hi⟩
    rcases abs_le.mp hw2_abs with ⟨hw2_lo, hw2_hi⟩
    dsimp only
    change (sqPerimCoord w.1 w.2).2 / r ∈ Set.Ico (0 : ℝ) 8 ∧
      r • sqPerimParam 1 ((sqPerimCoord w.1 w.2).2 / r) = w
    unfold sqPerimCoord
    dsimp only
    change (if r = 0 then ((0 : ℝ), (0 : ℝ))
      else if w.1 = r ∧ w.2 < r then (r, r + w.2)
      else if w.2 = r ∧ -r < w.1 then (r, 3 * r - w.1)
      else if w.1 = -r ∧ -r < w.2 then (r, 5 * r - w.2)
      else (r, 7 * r + w.1)).2 / r ∈ Set.Ico (0 : ℝ) 8 ∧
      r • sqPerimParam 1 ((if r = 0 then ((0 : ℝ), (0 : ℝ))
      else if w.1 = r ∧ w.2 < r then (r, r + w.2)
      else if w.2 = r ∧ -r < w.1 then (r, 3 * r - w.1)
      else if w.1 = -r ∧ -r < w.2 then (r, 5 * r - w.2)
      else (r, 7 * r + w.1)).2 / r) = w
    simp only [hr_ne, ↓reduceIte]
    split_ifs with hb1 hb2 hb3
    · have hs0 : 0 ≤ (r + w.2) / r := div_nonneg (by linarith) (le_of_lt hr_pos)
      have hs2 : (r + w.2) / r < 2 := (div_lt_iff₀ hr_pos).mpr (by linarith [hb1.2])
      refine ⟨⟨hs0, by linarith⟩, ?_⟩
      rw [hSide0 _ ⟨hs0, le_of_lt hs2⟩]
      ext
      · dsimp; linarith [hb1.1]
      · dsimp; field_simp [hr_ne]; ring
    · have hs2 : 2 ≤ (3 * r - w.1) / r := (le_div_iff₀ hr_pos).mpr (by linarith)
      have hs4 : (3 * r - w.1) / r < 4 := (div_lt_iff₀ hr_pos).mpr (by linarith [hb2.2])
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      rw [hSide1 _ ⟨hs2, le_of_lt hs4⟩]
      ext
      · dsimp; field_simp [hr_ne]; ring
      · dsimp; linarith [hb2.1]
    · have hs4 : 4 ≤ (5 * r - w.2) / r := (le_div_iff₀ hr_pos).mpr (by linarith)
      have hs6 : (5 * r - w.2) / r < 6 := (div_lt_iff₀ hr_pos).mpr (by linarith [hb3.2])
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      rw [hSide2 _ ⟨hs4, le_of_lt hs6⟩]
      ext
      · dsimp; linarith [hb3.1]
      · dsimp; field_simp [hr_ne]; ring
    · have hw1_lt : w.1 < r := by
        rcases lt_or_eq_of_le hw1_hi with hlt | heq
        · exact hlt
        · exfalso
          have hw2_ge : r ≤ w.2 := not_lt.mp (fun h => hb1 ⟨heq, h⟩)
          have hw2_eq : w.2 = r := le_antisymm hw2_hi hw2_ge
          exact hb2 ⟨hw2_eq, by linarith⟩
      have hw2_eq : w.2 = -r := by
        rcases max_choice (|w.1|) (|w.2|) with hm | hm
        · have habs1 : |w.1| = r := hm.symm
          rcases eq_or_eq_neg_of_abs_eq habs1 with hp | hn
          · exfalso; linarith
          · have hw2_le : w.2 ≤ -r := not_lt.mp (fun h => hb3 ⟨hn, h⟩)
            linarith
        · have habs2 : |w.2| = r := hm.symm
          rcases eq_or_eq_neg_of_abs_eq habs2 with hp | hn
          · exfalso
            have hw1_le : w.1 ≤ -r := not_lt.mp (fun h => hb2 ⟨hp, h⟩)
            have hw1_eq : w.1 = -r := le_antisymm hw1_le hw1_lo
            exact hb3 ⟨hw1_eq, by linarith⟩
          · exact hn
      have hs6 : 6 ≤ (7 * r + w.1) / r := (le_div_iff₀ hr_pos).mpr (by linarith)
      have hs8 : (7 * r + w.1) / r < 8 := (div_lt_iff₀ hr_pos).mpr (by linarith)
      refine ⟨⟨by linarith, hs8⟩, ?_⟩
      rw [hSide3 _ ⟨hs6, le_of_lt hs8⟩]
      ext
      · dsimp; field_simp [hr_ne]; ring
      · dsimp; linarith [hw2_eq]
  have hPolarInv : ∀ (r s : ℝ), 0 < r → s ∈ Set.Ico (0 : ℝ) 8 →
      let w := r • sqPerimParam 1 s
      (sqPerimCoord w.1 w.2).2 / max (|w.1|) (|w.2|) = s := by
    rintro r s hr ⟨hs0, hs8⟩
    have hr_ne : r ≠ 0 := ne_of_gt hr
    have hr_nonneg : 0 ≤ r := le_of_lt hr
    have hmax_w : max (|r * (sqPerimParam 1 s).1|) (|r * (sqPerimParam 1 s).2|) = r := by
      rw [abs_mul, abs_mul, abs_of_pos hr, ← mul_max_of_nonneg _ _ hr_nonneg, (hUnit s).2, mul_one]
    dsimp only
    change (sqPerimCoord (r * (sqPerimParam 1 s).1) (r * (sqPerimParam 1 s).2)).2 /
      max (|r * (sqPerimParam 1 s).1|) (|r * (sqPerimParam 1 s).2|) = s
    unfold sqPerimCoord
    dsimp only
    rw [hmax_w]
    simp only [hr_ne, ↓reduceIte]
    by_cases h2 : s < 2
    · have hb1 : r * 1 = r ∧ r * (-1 + s) < r := ⟨mul_one r, by nlinarith⟩
      rw [hSide0 s ⟨hs0, le_of_lt h2⟩]; dsimp only
      split_ifs
      dsimp only; field_simp [hr_ne]; ring
    · by_cases h4 : s < 4
      · have hb2 : r * 1 = r ∧ -r < r * (3 - s) := ⟨mul_one r, by nlinarith⟩
        rw [hSide1 s ⟨not_lt.mp h2, le_of_lt h4⟩]; dsimp only
        split_ifs with c1
        · exfalso; nlinarith [c1.2]
        · dsimp only; field_simp [hr_ne]; ring
      · by_cases h6 : s < 6
        · have hb3 : r * (-1) = -r ∧ -r < r * (5 - s) := ⟨by ring, by nlinarith⟩
          rw [hSide2 s ⟨not_lt.mp h4, le_of_lt h6⟩]; dsimp only
          split_ifs with c1 c2
          · exfalso; nlinarith [c1.1]
          · exfalso; nlinarith [c2.2]
          · dsimp only; field_simp [hr_ne]; ring
        · rw [hSide3 s ⟨not_lt.mp h6, le_of_lt hs8⟩]; dsimp only
          split_ifs <;> try (exfalso; nlinarith)
          dsimp only; field_simp [hr_ne]; ring

  
  
  
  let s08 : ℝ × ℝ → ℝ := fun w => (sqPerimCoord w.1 w.2).2 / max (|w.1|) (|w.2|)
  let u614 : ℝ × ℝ → ℝ := fun w' => if s08 w' < 6 then s08 w' + 8 else s08 w'
  let Φ_sq : ℝ × ℝ → ℝ × ℝ := fun w =>
    if max (|w.1|) (|w.2|) = 0 then (0, 0)
    else max (|w.1|) (|w.2|) • sqPerimParam 1 (τ (s08 w))
  let Φ_sq_inv : ℝ × ℝ → ℝ × ℝ := fun w' =>
    if max (|w'.1|) (|w'.2|) = 0 then (0, 0)
    else max (|w'.1|) (|w'.2|) • sqPerimParam 1 (τ_inv (u614 w'))
  have hMaxNonneg : ∀ w : ℝ × ℝ, 0 ≤ max (|w.1|) (|w.2|) :=
    fun w => le_trans (abs_nonneg _) (le_max_left _ _)
  have hMaxZero : ∀ w : ℝ × ℝ, max (|w.1|) (|w.2|) = 0 ↔ w = (0, 0) := by
    intro w
    constructor
    · intro hm
      have h1 : |w.1| ≤ 0 := hm ▸ le_max_left _ _
      have h2 : |w.2| ≤ 0 := hm ▸ le_max_right _ _
      have hw1 : w.1 = 0 := abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _))
      have hw2 : w.2 = 0 := abs_eq_zero.mp (le_antisymm h2 (abs_nonneg _))
      ext <;> assumption
    · rintro rfl; simp
  have hScaleNorm : ∀ (r s : ℝ), 0 ≤ r →
      max (|(r • sqPerimParam 1 s).1|) (|(r • sqPerimParam 1 s).2|) = r := by
    intro r s hr
    dsimp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [abs_mul, abs_mul, abs_of_nonneg hr, ← mul_max_of_nonneg _ _ hr, (hUnit s).2, mul_one]
  have hNorm_Φsq : ∀ w : ℝ × ℝ, max (|(Φ_sq w).1|) (|(Φ_sq w).2|) = max (|w.1|) (|w.2|) := by
    intro w
    dsimp only [Φ_sq]
    split_ifs with hr0
    · rw [hr0]; simp
    · exact hScaleNorm _ _ (hMaxNonneg w)
  have hNorm_Φsqinv : ∀ w' : ℝ × ℝ, max (|(Φ_sq_inv w').1|) (|(Φ_sq_inv w').2|) = max (|w'.1|) (|w'.2|) := by
    intro w'
    dsimp only [Φ_sq_inv]
    split_ifs with hr0
    · rw [hr0]; simp
    · exact hScaleNorm _ _ (hMaxNonneg w')
  have hMemSq_iff : ∀ w : ℝ × ℝ, w ∈ closedSquare2 1 ↔ max (|w.1|) (|w.2|) ≤ 1 := by
    intro w
    exact ⟨fun ⟨h1, h2⟩ => max_le h1 h2,
      fun hm => ⟨le_trans (le_max_left _ _) hm, le_trans (le_max_right _ _) hm⟩⟩
  have hMaps_Φsq : Set.MapsTo Φ_sq (closedSquare2 1) (closedSquare2 1) := by
    intro w hw
    rw [hMemSq_iff] at hw ⊢
    rwa [hNorm_Φsq]
  have hMaps_Φsqinv : Set.MapsTo Φ_sq_inv (closedSquare2 1) (closedSquare2 1) := by
    intro w' hw'
    rw [hMemSq_iff] at hw' ⊢
    rwa [hNorm_Φsqinv]
  have hU614_fwd : ∀ w' : ℝ × ℝ, 0 < max (|w'.1|) (|w'.2|) →
      u614 w' ∈ Set.Ico (6 : ℝ) 14 ∧ max (|w'.1|) (|w'.2|) • sqPerimParam 1 (u614 w') = w' := by
    intro w' hr'
    obtain ⟨⟨hs0, hs8⟩, hrec⟩ := hPolarFwd w' hr'
    dsimp only [u614, s08]
    split_ifs with hlt6
    · exact ⟨⟨by linarith, by linarith⟩, by rw [hPer8]; exact hrec⟩
    · exact ⟨⟨by linarith, by linarith⟩, hrec⟩
  have hU614_inv : ∀ (r' u : ℝ), 0 < r' → u ∈ Set.Ico (6 : ℝ) 14 →
      u614 (r' • sqPerimParam 1 u) = u := by
    rintro r' u hr' ⟨hu6, hu14⟩
    by_cases hlt8 : u < 8
    · have hs : s08 (r' • sqPerimParam 1 u) = u := hPolarInv r' u hr' ⟨by linarith, hlt8⟩
      have hn6 : ¬ (u < 6) := by linarith
      dsimp only [u614]
      simp only [hs, hn6, ↓reduceIte]
    · have hu' : u - 8 ∈ Set.Ico (0 : ℝ) 8 := ⟨by linarith, by linarith⟩
      have hp_eq : sqPerimParam 1 u = sqPerimParam 1 (u - 8) := by
        calc sqPerimParam 1 u = sqPerimParam 1 ((u - 8) + 8) := congr_arg _ (by ring)
          _ = sqPerimParam 1 (u - 8) := hPer8 (u - 8)
      have hs : s08 (r' • sqPerimParam 1 (u - 8)) = u - 8 := hPolarInv r' (u - 8) hr' hu'
      have hlt6 : u - 8 < 6 := by linarith
      dsimp only [u614]
      rw [hp_eq]
      simp only [hs, hlt6, ↓reduceIte]; ring
  have hLeft_Φsq : ∀ w : ℝ × ℝ, Φ_sq_inv (Φ_sq w) = w := by
    intro w
    by_cases hr0 : max (|w.1|) (|w.2|) = 0
    · have hw0 := (hMaxZero w).mp hr0
      subst hw0
      dsimp only [Φ_sq, Φ_sq_inv]
      simp
    · have hr_pos : 0 < max (|w.1|) (|w.2|) := lt_of_le_of_ne (hMaxNonneg w) (Ne.symm hr0)
      obtain ⟨⟨hs0, hs8⟩, hrec⟩ := hPolarFwd w hr_pos
      have hs_Icc : s08 w ∈ Set.Icc (0 : ℝ) 8 := ⟨hs0, le_of_lt hs8⟩
      have hτ_lo : 6 ≤ τ (s08 w) := by
        rw [← hτ0]
        exact hMono_τ.monotoneOn ⟨by norm_num, by norm_num⟩ hs_Icc hs0
      have hτ_hi : τ (s08 w) < 14 := by
        rw [← hτ8]
        exact hMono_τ hs_Icc ⟨by norm_num, by norm_num⟩ hs8
      have hΦ_eq : Φ_sq w = max (|w.1|) (|w.2|) • sqPerimParam 1 (τ (s08 w)) := by
        dsimp only [Φ_sq]; simp only [hr0, ↓reduceIte]
      have hmax_Φ := hNorm_Φsq w
      dsimp only [Φ_sq_inv]
      rw [hmax_Φ]
      simp only [hr0, ↓reduceIte]
      rw [hΦ_eq, hU614_inv _ _ hr_pos ⟨hτ_lo, hτ_hi⟩, hLeft_τ (s08 w) hs_Icc]
      exact hrec
  have hRight_Φsq : ∀ w' : ℝ × ℝ, Φ_sq (Φ_sq_inv w') = w' := by
    intro w'
    by_cases hr0 : max (|w'.1|) (|w'.2|) = 0
    · have hw0 := (hMaxZero w').mp hr0
      subst hw0
      dsimp only [Φ_sq, Φ_sq_inv]
      simp
    · have hr_pos : 0 < max (|w'.1|) (|w'.2|) := lt_of_le_of_ne (hMaxNonneg w') (Ne.symm hr0)
      obtain ⟨⟨hu6, hu14⟩, hrec⟩ := hU614_fwd w' hr_pos
      have hu_Icc : u614 w' ∈ Set.Icc (6 : ℝ) 14 := ⟨hu6, le_of_lt hu14⟩
      obtain ⟨hs0, hs8_le⟩ := hMaps_τinv hu_Icc
      have hs8_lt : τ_inv (u614 w') < 8 := by
        rcases lt_or_eq_of_le hs8_le with hlt | heq
        · exact hlt
        · exfalso
          have h := hRight_τ (u614 w') hu_Icc
          rw [heq, hτ8] at h
          linarith
      have hΦinv_eq : Φ_sq_inv w' = max (|w'.1|) (|w'.2|) • sqPerimParam 1 (τ_inv (u614 w')) := by
        dsimp only [Φ_sq_inv]; simp only [hr0, ↓reduceIte]
      have hmax_Φinv := hNorm_Φsqinv w'
      dsimp only [Φ_sq]
      rw [hmax_Φinv]
      simp only [hr0, ↓reduceIte]
      rw [hΦinv_eq]
      have hs_inv : s08 (max (|w'.1|) (|w'.2|) • sqPerimParam 1 (τ_inv (u614 w'))) =
          τ_inv (u614 w') := hPolarInv _ _ hr_pos ⟨hs0, hs8_lt⟩
      rw [hs_inv, hRight_τ (u614 w') hu_Icc]
      exact hrec
  have hΦ_rad : ∀ (r₀ s : ℝ), 0 < r₀ → s ∈ Set.Icc (0 : ℝ) 8 →
      Φ_sq (r₀ • sqPerimParam 1 s) = r₀ • sqPerimParam 1 (τ s) := by
    rintro r₀ s hr₀ ⟨hs0, hs8⟩
    have hr₀_ne : r₀ ≠ 0 := ne_of_gt hr₀
    have hcase_lt : ∀ t : ℝ, 0 ≤ t → t < 8 →
        Φ_sq (r₀ • sqPerimParam 1 t) = r₀ • sqPerimParam 1 (τ t) := by
      intro t ht0 ht8
      have hnorm : max (|(r₀ • sqPerimParam 1 t).1|) (|(r₀ • sqPerimParam 1 t).2|) = r₀ :=
        hScaleNorm r₀ t (le_of_lt hr₀)
      have hs_inv : s08 (r₀ • sqPerimParam 1 t) = t := hPolarInv r₀ t hr₀ ⟨ht0, ht8⟩
      dsimp only [Φ_sq]
      rw [hnorm]
      simp only [hr₀_ne, ↓reduceIte, hs_inv]
    rcases lt_or_eq_of_le hs8 with hlt8 | rfl
    · exact hcase_lt s hs0 hlt8
    · have hp8 : sqPerimParam 1 8 = sqPerimParam 1 0 := by simpa using hPer8 0
      have hq8 : sqPerimParam 1 (τ 8) = sqPerimParam 1 (τ 0) := by
        rw [hτ8, hτ0, show (14 : ℝ) = 6 + 8 by norm_num, hPer8]
      rw [hp8, hq8]
      exact hcase_lt 0 le_rfl (by norm_num)
  have hΦ_perim : ∀ s ∈ Set.Icc (0 : ℝ) 8, Φ_sq (sqPerimParam 1 s) = sqPerimParam 1 (τ s) := by
    intro s hs
    simpa only [one_smul] using hΦ_rad 1 s one_pos hs
  have hSectorHull : ∀ p q : ℝ × ℝ,
      convexHull ℝ ({(0, 0), p, q} : Set (ℝ × ℝ)) =
        {w : ℝ × ℝ | ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α + β ≤ 1 ∧ w = α • p + β • q} := by
    intro p q
    apply Set.Subset.antisymm
    · refine convexHull_min ?_ ?_
      · intro w hw
        rcases hw with rfl | rfl | rfl
        · exact ⟨0, 0, le_rfl, le_rfl, by norm_num, by simp⟩
        · exact ⟨1, 0, zero_le_one, le_rfl, by norm_num, by simp⟩
        · exact ⟨0, 1, le_rfl, zero_le_one, by norm_num, by simp⟩
      · rintro w₁ ⟨α₁, β₁, hα₁, hβ₁, hs₁, rfl⟩ w₂ ⟨α₂, β₂, hα₂, hβ₂, hs₂, rfl⟩ a b ha hb hab
        refine ⟨a * α₁ + b * α₂, a * β₁ + b * β₂, by nlinarith, by nlinarith, by nlinarith, ?_⟩
        ext <;> dsimp <;> ring
    · rintro w ⟨α, β, hα, hβ, hs, rfl⟩
      have h0_mem : ((0 : ℝ), (0 : ℝ)) ∈ convexHull ℝ ({(0, 0), p, q} : Set (ℝ × ℝ)) :=
        subset_convexHull ℝ _ (by simp)
      have hp_mem : p ∈ convexHull ℝ ({(0, 0), p, q} : Set (ℝ × ℝ)) :=
        subset_convexHull ℝ _ (by simp)
      have hq_mem : q ∈ convexHull ℝ ({(0, 0), p, q} : Set (ℝ × ℝ)) :=
        subset_convexHull ℝ _ (by simp)
      have hConv := convex_convexHull ℝ ({(0, 0), p, q} : Set (ℝ × ℝ))
      rcases eq_or_lt_of_le (add_nonneg hα hβ) with hr0 | hr_pos
      · have hα0 : α = 0 := by linarith
        have hβ0 : β = 0 := by linarith
        have hz_eq : α • p + β • q = ((0 : ℝ), (0 : ℝ)) := by rw [hα0, hβ0]; ext <;> simp
        rwa [hz_eq]
      · let r₀ := α + β
        have hr_ne : r₀ ≠ 0 := ne_of_gt hr_pos
        have hz_mem : (α / r₀) • p + (β / r₀) • q ∈ convexHull ℝ ({(0, 0), p, q} : Set (ℝ × ℝ)) :=
          hConv hp_mem hq_mem (div_nonneg hα (le_of_lt hr_pos)) (div_nonneg hβ (le_of_lt hr_pos))
            (by dsimp [r₀]; field_simp [hr_ne])
        have hw_mem : (1 - r₀) • ((0 : ℝ), (0 : ℝ)) + r₀ • ((α / r₀) • p + (β / r₀) • q) ∈
            convexHull ℝ ({(0, 0), p, q} : Set (ℝ × ℝ)) :=
          hConv h0_mem hz_mem (by dsimp [r₀]; linarith) (le_of_lt hr_pos) (by ring)
        have hw_eq : (1 - r₀) • ((0 : ℝ), (0 : ℝ)) + r₀ • ((α / r₀) • p + (β / r₀) • q) =
            α • p + β • q := by
          ext <;> dsimp <;> field_simp [hr_ne] <;> ring
        rwa [hw_eq] at hw_mem
  have hSectorLinear : ∀ m : ℕ, ∀ hm : m + 1 < ts.length,
      let tm := ts[m]'(Nat.lt_of_succ_lt hm)
      let tm1 := ts[m + 1]'hm
      let pm := sqPerimParam 1 tm
      let pm1 := sqPerimParam 1 tm1
      let Sig_m := convexHull ℝ ({(0, 0), pm, pm1} : Set (ℝ × ℝ))
      IsClosed Sig_m ∧
      IsClosed (Φ_sq '' Sig_m) ∧
      ContinuousOn Φ_sq Sig_m ∧
      ContinuousOn Φ_sq_inv (Φ_sq '' Sig_m) ∧
      ∃ (L_m L_m_inv : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) (κ : ℝ),
        0 < κ ∧
        (∀ x : ℝ × ℝ, L_m_inv (L_m x) = x) ∧
        Set.EqOn Φ_sq L_m Sig_m ∧
        (∀ x y : ℝ × ℝ, det2D (L_m x) (L_m y) = κ * det2D x y) := by
    intro m hm
    let tm := ts[m]'(Nat.lt_of_succ_lt hm)
    let tm1 := ts[m + 1]'hm
    let pm := sqPerimParam 1 tm
    let pm1 := sqPerimParam 1 tm1
    let qm := sqPerimParam 1 (τ tm)
    let qm1 := sqPerimParam 1 (τ tm1)
    let Sig_m := convexHull ℝ ({(0, 0), pm, pm1} : Set (ℝ × ℝ))
    have htm_lt : tm < tm1 :=
      hMono_ts (show (⟨m, Nat.lt_of_succ_lt hm⟩ : Fin ts.length) < ⟨m + 1, hm⟩ from Nat.lt_succ_self m)
    obtain ⟨hSec_src, hSec_tgt, hSec_aff⟩ := hSectors m hm
    have htm_Icc : tm ∈ Set.Icc (0 : ℝ) 8 ∧ tm1 ∈ Set.Icc (0 : ℝ) 8 := by
      rcases hSec_src with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hk_src : ∃ k : ℤ, tm ∈ Set.Icc (2 * (k : ℝ)) (2 * (k : ℝ) + 2) ∧
        tm1 ∈ Set.Icc (2 * (k : ℝ)) (2 * (k : ℝ) + 2) := by
      rcases hSec_src with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨0, ⟨by norm_num; linarith, by norm_num; linarith⟩, ⟨by norm_num; linarith, by norm_num; linarith⟩⟩
      · exact ⟨1, ⟨by norm_num; linarith, by norm_num; linarith⟩, ⟨by norm_num; linarith, by norm_num; linarith⟩⟩
      · exact ⟨2, ⟨by norm_num; linarith, by norm_num; linarith⟩, ⟨by norm_num; linarith, by norm_num; linarith⟩⟩
      · exact ⟨3, ⟨by norm_num; linarith, by norm_num; linarith⟩, ⟨by norm_num; linarith, by norm_num; linarith⟩⟩
    have hτ_lt : τ tm < τ tm1 := hMono_τ htm_Icc.1 htm_Icc.2 htm_lt
    have hk_tgt : ∃ k : ℤ, τ tm ∈ Set.Icc (2 * (k : ℝ)) (2 * (k : ℝ) + 2) ∧
        τ tm1 ∈ Set.Icc (2 * (k : ℝ)) (2 * (k : ℝ) + 2) := by
      rcases hSec_tgt with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨3, ⟨by norm_num; linarith, by norm_num; linarith⟩, ⟨by norm_num; linarith, by norm_num; linarith⟩⟩
      · exact ⟨4, ⟨by norm_num; linarith, by norm_num; linarith⟩, ⟨by norm_num; linarith, by norm_num; linarith⟩⟩
      · exact ⟨5, ⟨by norm_num; linarith, by norm_num; linarith⟩, ⟨by norm_num; linarith, by norm_num; linarith⟩⟩
      · exact ⟨6, ⟨by norm_num; linarith, by norm_num; linarith⟩, ⟨by norm_num; linarith, by norm_num; linarith⟩⟩
    obtain ⟨k_src, hsrc_m, hsrc_m1⟩ := hk_src
    obtain ⟨k_tgt, htgt_m, htgt_m1⟩ := hk_tgt
    let Dm := det2D pm pm1
    let Dm' := det2D qm qm1
    have hDm_eq : Dm = tm1 - tm := (hSideAffDet k_src tm tm1 hsrc_m hsrc_m1).1
    have hDm_pos : 0 < Dm := by linarith
    have hDm_ne : Dm ≠ 0 := ne_of_gt hDm_pos
    have hDm'_eq : Dm' = τ tm1 - τ tm := (hSideAffDet k_tgt (τ tm) (τ tm1) htgt_m htgt_m1).1
    have hDm'_pos : 0 < Dm' := by linarith
    have hDm'_ne : Dm' ≠ 0 := ne_of_gt hDm'_pos
    let κ : ℝ := Dm' / Dm
    have hκ_pos : 0 < κ := div_pos hDm'_pos hDm_pos
    let L_m : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) := {
      toFun := fun x => (det2D x pm1 / Dm) • qm + (det2D pm x / Dm) • qm1
      map_add' := fun x y => by ext <;> simp [det2D] <;> ring
      map_smul' := fun r x => by ext <;> simp [det2D] <;> ring
    }
    let L_m_inv : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) := {
      toFun := fun y => (det2D y qm1 / Dm') • pm + (det2D qm y / Dm') • pm1
      map_add' := fun x y => by ext <;> simp [det2D] <;> ring
      map_smul' := fun r x => by ext <;> simp [det2D] <;> ring
    }
    have hL_comb : ∀ a b : ℝ, L_m (a • pm + b • pm1) = a • qm + b • qm1 := by
      intro a b
      change (det2D (a • pm + b • pm1) pm1 / Dm) • qm +
        (det2D pm (a • pm + b • pm1) / Dm) • qm1 = _
      have h1 : det2D (a • pm + b • pm1) pm1 = a * Dm := by dsimp [Dm, det2D]; ring
      have h2 : det2D pm (a • pm + b • pm1) = b * Dm := by dsimp [Dm, det2D]; ring
      rw [h1, h2, mul_div_cancel_right₀ a hDm_ne, mul_div_cancel_right₀ b hDm_ne]
    have hLinv_comb : ∀ a b : ℝ, L_m_inv (a • qm + b • qm1) = a • pm + b • pm1 := by
      intro a b
      change (det2D (a • qm + b • qm1) qm1 / Dm') • pm +
        (det2D qm (a • qm + b • qm1) / Dm') • pm1 = _
      have h1 : det2D (a • qm + b • qm1) qm1 = a * Dm' := by dsimp [Dm', det2D]; ring
      have h2 : det2D qm (a • qm + b • qm1) = b * Dm' := by dsimp [Dm', det2D]; ring
      rw [h1, h2, mul_div_cancel_right₀ a hDm'_ne, mul_div_cancel_right₀ b hDm'_ne]
    have hLeft_Lm : ∀ x : ℝ × ℝ, L_m_inv (L_m x) = x := by
      intro x
      change L_m_inv ((det2D x pm1 / Dm) • qm + (det2D pm x / Dm) • qm1) = x
      rw [hLinv_comb]
      ext
      · change (det2D x pm1 / Dm) * pm.1 + (det2D pm x / Dm) * pm1.1 = x.1
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
          show det2D x pm1 * pm.1 + det2D pm x * pm1.1 = x.1 * Dm by dsimp [Dm, det2D]; ring,
          mul_div_cancel_right₀ _ hDm_ne]
      · change (det2D x pm1 / Dm) * pm.2 + (det2D pm x / Dm) * pm1.2 = x.2
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
          show det2D x pm1 * pm.2 + det2D pm x * pm1.2 = x.2 * Dm by dsimp [Dm, det2D]; ring,
          mul_div_cancel_right₀ _ hDm_ne]
    have hDet_Lm : ∀ x y : ℝ × ℝ, det2D (L_m x) (L_m y) = κ * det2D x y := by
      intro x y
      have hDet_q : ∀ a₁ b₁ a₂ b₂ : ℝ,
          det2D (a₁ • qm + b₁ • qm1) (a₂ • qm + b₂ • qm1) = (a₁ * b₂ - b₁ * a₂) * Dm' := by
        intros; dsimp [Dm', det2D]; ring
      change det2D ((det2D x pm1 / Dm) • qm + (det2D pm x / Dm) • qm1)
        ((det2D y pm1 / Dm) • qm + (det2D pm y / Dm) • qm1) = _
      rw [hDet_q]
      have hnum : (det2D x pm1 / Dm) * (det2D pm y / Dm) - (det2D pm x / Dm) * (det2D y pm1 / Dm) =
          det2D x y / Dm := by
        rw [div_mul_div_comm, div_mul_div_comm, ← sub_div,
          show det2D x pm1 * det2D pm y - det2D pm x * det2D y pm1 = det2D x y * Dm by
            dsimp [Dm, det2D]; ring,
          mul_div_mul_right _ _ hDm_ne]
      rw [hnum]; dsimp [κ]; ring
    have hEq_Lm : Set.EqOn Φ_sq L_m Sig_m := by
      intro w hw
      dsimp only [Sig_m] at hw
      rw [hSectorHull] at hw
      rcases hw with ⟨α, β, hα, hβ, hs, rfl⟩
      rw [hL_comb]
      rcases eq_or_lt_of_le (add_nonneg hα hβ) with hr0 | hr_pos
      · have hα0 : α = 0 := by linarith
        have hβ0 : β = 0 := by linarith
        rw [hα0, hβ0]
        dsimp only [Φ_sq]
        simp
      · let r₀ := α + β
        have hr_ne : r₀ ≠ 0 := ne_of_gt hr_pos
        let lam := β / r₀
        have hlam0 : 0 ≤ lam := div_nonneg hβ (le_of_lt hr_pos)
        have hlam1 : lam ≤ 1 := (div_le_one hr_pos).mpr (by linarith)
        have h1mlam : 1 - lam = α / r₀ := by dsimp [lam, r₀]; field_simp [hr_ne]; ring
        let s := (1 - lam) * tm + lam * tm1
        have hs_Icc : s ∈ Set.Icc (0 : ℝ) 8 := hConvIcc htm_Icc.1 htm_Icc.2 ⟨hlam0, hlam1⟩
        have hw_rad : α • pm + β • pm1 = r₀ • sqPerimParam 1 s := by
          rw [(hSideAffDet k_src tm tm1 hsrc_m hsrc_m1).2 lam ⟨hlam0, hlam1⟩, h1mlam]
          ext <;> (dsimp [lam, pm, pm1]; field_simp [hr_ne])
        rw [hw_rad, hΦ_rad r₀ s hr_pos hs_Icc,
          hSec_aff lam ⟨hlam0, hlam1⟩,
          (hSideAffDet k_tgt (τ tm) (τ tm1) htgt_m htgt_m1).2 lam ⟨hlam0, hlam1⟩, h1mlam]
        ext <;> (dsimp [lam, qm, qm1]; field_simp [hr_ne])
    have hComp_Sigm : IsCompact Sig_m := by
      let Δ : Set (ℝ × ℝ) :=
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ∩ {p : ℝ × ℝ | p.1 + p.2 ≤ 1}
      have hComp_Δ : IsCompact Δ :=
        (isCompact_Icc.prod isCompact_Icc).inter_right
          (isClosed_le (continuous_fst.add continuous_snd) continuous_const)
      have hEq_Δ : Sig_m = (fun p : ℝ × ℝ => p.1 • pm + p.2 • pm1) '' Δ := by
        dsimp only [Sig_m, Δ]
        rw [hSectorHull]
        ext w
        constructor
        · rintro ⟨α, β, hα, hβ, hs, rfl⟩
          exact ⟨(α, β), ⟨⟨⟨hα, by linarith⟩, ⟨hβ, by linarith⟩⟩, hs⟩, rfl⟩
        · rintro ⟨⟨α, β⟩, ⟨⟨⟨hα, _⟩, ⟨hβ, _⟩⟩, hs⟩, rfl⟩
          exact ⟨α, β, hα, hβ, hs, rfl⟩
      rw [hEq_Δ]
      exact hComp_Δ.image ((continuous_fst.smul continuous_const).add
        (continuous_snd.smul continuous_const))
    have hCl_Sigm : IsClosed Sig_m := hComp_Sigm.isClosed
    have hCont_Lm : Continuous L_m := L_m.continuous_of_finiteDimensional
    have hCont_Lminv : Continuous L_m_inv := L_m_inv.continuous_of_finiteDimensional
    have hImg_eq : Φ_sq '' Sig_m = L_m '' Sig_m := hEq_Lm.image_eq
    have hCl_Sig'm : IsClosed (Φ_sq '' Sig_m) := by
      rw [hImg_eq]
      exact (hComp_Sigm.image hCont_Lm).isClosed
    have hEq_Lminv : Set.EqOn Φ_sq_inv L_m_inv (Φ_sq '' Sig_m) := by
      rintro _ ⟨w, hw, rfl⟩
      rw [hLeft_Φsq w, hEq_Lm hw, hLeft_Lm w]
    exact ⟨hCl_Sigm, hCl_Sig'm, hCont_Lm.continuousOn.congr hEq_Lm,
      hCont_Lminv.continuousOn.congr hEq_Lminv,
      L_m, L_m_inv, κ, hκ_pos, hLeft_Lm, hEq_Lm, hDet_Lm⟩
  have hTs_cover_aux : ∀ k : ℕ, 1 ≤ k → ∀ hk : k < ts.length,
      ∀ s : ℝ, 0 ≤ s → s ≤ ts[k]'hk →
        ∃ (m : ℕ) (hm : m + 1 < ts.length),
          ts[m]'(Nat.lt_of_succ_lt hm) ≤ s ∧ s ≤ ts[m + 1]'hm := by
    intro k hk1
    induction k with
    | zero => omega
    | succ n ih =>
      intro hn1 s hs0 hsn1
      by_cases hn0 : n = 0
      · subst hn0
        refine ⟨0, hn1, ?_, hsn1⟩
        rw [hFirst_ts (Nat.zero_lt_of_lt hn1)]
        exact hs0
      · have hn_lt : n < ts.length := Nat.lt_of_succ_lt hn1
        rcases le_total s (ts[n]'hn_lt) with hle | hge
        · exact ih (by omega) hn_lt s hs0 hle
        · exact ⟨n, hn1, hge, hsn1⟩
  have hTs_cover : ∀ s ∈ Set.Icc (0 : ℝ) 8,
      ∃ (m : ℕ) (hm : m + 1 < ts.length),
        ts[m]'(Nat.lt_of_succ_lt hm) ≤ s ∧ s ≤ ts[m + 1]'hm := by
    rintro s ⟨hs0, hs8⟩
    have h1 : 1 ≤ ts.length - 1 := by omega
    have hN : ts.length - 1 < ts.length := by omega
    exact hTs_cover_aux (ts.length - 1) h1 hN s hs0 (by rw [hLast_ts hN]; exact hs8)
  let N_sec : ℕ := ts.length - 1
  let secSet : Fin N_sec → Set (ℝ × ℝ) := fun i =>
    have hm : i.val + 1 < ts.length := by have := i.isLt; dsimp [N_sec] at *; omega
    convexHull ℝ ({(0, 0), sqPerimParam 1 (ts[i.val]'(Nat.lt_of_succ_lt hm)),
      sqPerimParam 1 (ts[i.val + 1]'hm)} : Set (ℝ × ℝ))
  have hSq_union_src : closedSquare2 1 =
      ((List.finRange N_sec).map secSet).foldr (· ∪ ·) ∅ := by
    have hMemFold : ∀ (x : ℝ × ℝ) (L : List (Set (ℝ × ℝ))),
        x ∈ L.foldr (· ∪ ·) ∅ ↔ ∃ S ∈ L, x ∈ S := by
      intro x L
      induction L with
      | nil => simp
      | cons S rest ih => simp [ih]
    ext w
    rw [hMemFold]
    constructor
    · intro hw
      have hr_le : max (|w.1|) (|w.2|) ≤ 1 := (hMemSq_iff w).mp hw
      by_cases hr0 : max (|w.1|) (|w.2|) = 0
      · have hw0 := (hMaxZero w).mp hr0
        subst hw0
        have hN_pos : 0 < N_sec := by dsimp [N_sec]; omega
        let i0 : Fin N_sec := ⟨0, hN_pos⟩
        refine ⟨secSet i0, List.mem_map.mpr ⟨i0, List.mem_finRange i0, rfl⟩, ?_⟩
        exact subset_convexHull ℝ _ (by simp)
      · have hr_pos : 0 < max (|w.1|) (|w.2|) := lt_of_le_of_ne (hMaxNonneg w) (Ne.symm hr0)
        obtain ⟨⟨hs0, hs8⟩, hrec⟩ := hPolarFwd w hr_pos
        obtain ⟨m, hm, htm_le, hle_tm1⟩ := hTs_cover (s08 w) ⟨hs0, le_of_lt hs8⟩
        let idx : Fin N_sec := ⟨m, by dsimp [N_sec]; omega⟩
        refine ⟨secSet idx, List.mem_map.mpr ⟨idx, List.mem_finRange idx, rfl⟩, ?_⟩
        dsimp only [secSet, idx]
        rw [hSectorHull]
        let tm := ts[m]'(Nat.lt_of_succ_lt hm)
        let tm1 := ts[m + 1]'hm
        have htm_lt : tm < tm1 :=
          hMono_ts (show (⟨m, Nat.lt_of_succ_lt hm⟩ : Fin ts.length) < ⟨m + 1, hm⟩ from Nat.lt_succ_self m)
        have hSec_src := (hSectors m hm).1
        have hk_src : ∃ k : ℤ, tm ∈ Set.Icc (2 * (k : ℝ)) (2 * (k : ℝ) + 2) ∧
            tm1 ∈ Set.Icc (2 * (k : ℝ)) (2 * (k : ℝ) + 2) := by
          rcases hSec_src with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨0, ⟨by norm_num; linarith, by norm_num; linarith⟩, ⟨by norm_num; linarith, by norm_num; linarith⟩⟩
          · exact ⟨1, ⟨by norm_num; linarith, by norm_num; linarith⟩, ⟨by norm_num; linarith, by norm_num; linarith⟩⟩
          · exact ⟨2, ⟨by norm_num; linarith, by norm_num; linarith⟩, ⟨by norm_num; linarith, by norm_num; linarith⟩⟩
          · exact ⟨3, ⟨by norm_num; linarith, by norm_num; linarith⟩, ⟨by norm_num; linarith, by norm_num; linarith⟩⟩
        obtain ⟨k_src, hsrc_m, hsrc_m1⟩ := hk_src
        let lam := (s08 w - tm) / (tm1 - tm)
        have hsub_pos : 0 < tm1 - tm := by linarith
        have hsub_ne : tm1 - tm ≠ 0 := ne_of_gt hsub_pos
        have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (le_of_lt hsub_pos)
        have hlam1 : lam ≤ 1 := (div_le_one hsub_pos).mpr (by linarith)
        have hs_comb : (1 - lam) * tm + lam * tm1 = s08 w := by
          dsimp [lam]; field_simp [hsub_ne]; ring
        have hp_comb := (hSideAffDet k_src tm tm1 hsrc_m hsrc_m1).2 lam ⟨hlam0, hlam1⟩
        rw [hs_comb] at hp_comb
        let r := max (|w.1|) (|w.2|)
        refine ⟨r * (1 - lam), r * lam, mul_nonneg (le_of_lt hr_pos) (by linarith),
          mul_nonneg (le_of_lt hr_pos) hlam0, by nlinarith, ?_⟩
        calc w = r • sqPerimParam 1 (s08 w) := hrec.symm
          _ = r • ((1 - lam) • sqPerimParam 1 tm + lam • sqPerimParam 1 tm1) := by rw [hp_comb]
          _ = (r * (1 - lam)) • sqPerimParam 1 tm + (r * lam) • sqPerimParam 1 tm1 := by
            ext <;> dsimp <;> ring
    · rintro ⟨S, hS_mem, hwS⟩
      rcases List.mem_map.mp hS_mem with ⟨idx, _, rfl⟩
      dsimp only [secSet] at hwS
      rw [hSectorHull] at hwS
      rcases hwS with ⟨α, β, hα, hβ, hs, rfl⟩
      have hm : idx.val + 1 < ts.length := by have := idx.isLt; dsimp [N_sec] at *; omega
      let pm := sqPerimParam 1 (ts[idx.val]'(Nat.lt_of_succ_lt hm))
      let pm1 := sqPerimParam 1 (ts[idx.val + 1]'hm)
      have hpm := (hUnit (ts[idx.val]'(Nat.lt_of_succ_lt hm))).1
      have hpm1 := (hUnit (ts[idx.val + 1]'hm)).1
      refine ⟨?_, ?_⟩
      · calc |α * pm.1 + β * pm1.1|
            ≤ |α * pm.1| + |β * pm1.1| := abs_add_le _ _
          _ = α * |pm.1| + β * |pm1.1| := by rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hβ]
          _ ≤ α * 1 + β * 1 := add_le_add (mul_le_mul_of_nonneg_left hpm.1 hα) (mul_le_mul_of_nonneg_left hpm1.1 hβ)
          _ ≤ 1 := by linarith
      · calc |α * pm.2 + β * pm1.2|
            ≤ |α * pm.2| + |β * pm1.2| := abs_add_le _ _
          _ = α * |pm.2| + β * |pm1.2| := by rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hβ]
          _ ≤ α * 1 + β * 1 := add_le_add (mul_le_mul_of_nonneg_left hpm.2 hα) (mul_le_mul_of_nonneg_left hpm1.2 hβ)
          _ ≤ 1 := by linarith
  have hSq_union_tgt : closedSquare2 1 =
      ((List.finRange N_sec).map (fun i => Φ_sq '' secSet i)).foldr (· ∪ ·) ∅ := by
    have hMemFold : ∀ (x : ℝ × ℝ) (L : List (Set (ℝ × ℝ))),
        x ∈ L.foldr (· ∪ ·) ∅ ↔ ∃ S ∈ L, x ∈ S := by
      intro x L
      induction L with
      | nil => simp
      | cons S rest ih => simp [ih]
    ext w'
    rw [hMemFold]
    constructor
    · intro hw'
      have hw : Φ_sq_inv w' ∈ closedSquare2 1 := hMaps_Φsqinv hw'
      rw [hSq_union_src, hMemFold] at hw
      rcases hw with ⟨S, hS_mem, hw_S⟩
      rcases List.mem_map.mp hS_mem with ⟨idx, hidx, rfl⟩
      refine ⟨Φ_sq '' secSet idx, List.mem_map.mpr ⟨idx, hidx, rfl⟩,
        Φ_sq_inv w', hw_S, hRight_Φsq w'⟩
    · rintro ⟨_, hS_mem, hw'⟩
      rcases List.mem_map.mp hS_mem with ⟨idx, _, rfl⟩
      rcases hw' with ⟨w, hw_sec, rfl⟩
      have hw_sq : w ∈ closedSquare2 1 := by
        rw [hSq_union_src, hMemFold]
        exact ⟨secSet idx, List.mem_map.mpr ⟨idx, List.mem_finRange idx, rfl⟩, hw_sec⟩
      exact hMaps_Φsq hw_sq
  have hFoldCont : ∀ (f : ℝ × ℝ → ℝ × ℝ) (L : List (Set (ℝ × ℝ))),
      (∀ S ∈ L, IsClosed S ∧ ContinuousOn f S) →
      IsClosed (L.foldr (· ∪ ·) ∅) ∧ ContinuousOn f (L.foldr (· ∪ ·) ∅) := by
    intro f L hL
    induction L with
    | nil => exact ⟨isClosed_empty, continuousOn_empty f⟩
    | cons S rest ih =>
      obtain ⟨hCl_S, hCont_S⟩ := hL S List.mem_cons_self
      obtain ⟨hCl_rest, hCont_rest⟩ := ih (fun T hT => hL T (List.mem_cons_of_mem S hT))
      exact ⟨hCl_S.union hCl_rest, hCont_S.union_of_isClosed hCont_rest hCl_S hCl_rest⟩
  have hCont_Φsq : ContinuousOn Φ_sq (closedSquare2 1) := by
    rw [hSq_union_src]
    refine (hFoldCont Φ_sq _ ?_).2
    intro S hS
    rcases List.mem_map.mp hS with ⟨idx, _, rfl⟩
    have hm : idx.val + 1 < ts.length := by have := idx.isLt; dsimp [N_sec] at *; omega
    have hsec := hSectorLinear idx.val hm
    exact ⟨hsec.1, hsec.2.2.1⟩
  have hCont_Φsqinv : ContinuousOn Φ_sq_inv (closedSquare2 1) := by
    rw [hSq_union_tgt]
    refine (hFoldCont Φ_sq_inv _ ?_).2
    intro S hS
    rcases List.mem_map.mp hS with ⟨idx, _, rfl⟩
    have hm : idx.val + 1 < ts.length := by have := idx.isLt; dsimp [N_sec] at *; omega
    have hsec := hSectorLinear idx.val hm
    exact ⟨hsec.2.1, hsec.2.2.2.1⟩

  
  
  
  have hTriConfinement : ∀ T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      triHull2D T ⊆ closedSquare2 1 →
      0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
      (∀ t ∈ ts,
        (∀ x ∈ triHull2D T, det2D (sqPerimParam 1 t) x ≤ 0) ∨
        (∀ x ∈ triHull2D T, 0 ≤ det2D (sqPerimParam 1 t) x)) →
      ∃ (m : ℕ) (hm : m + 1 < ts.length),
        triHull2D T ⊆
          convexHull ℝ
            ({(0, 0), sqPerimParam 1 (ts[m]'(Nat.lt_of_succ_lt hm)),
              sqPerimParam 1 (ts[m + 1]'hm)} : Set (ℝ × ℝ)) := by
    intro T hSub hDet hSign
    let v₀ := T.1
    let v₁ := T.2.1
    let v₂ := T.2.2
    have hv₀_mem : v₀ ∈ triHull2D T := subset_convexHull ℝ _ (by simp [v₀])
    have hv₁_mem : v₁ ∈ triHull2D T := subset_convexHull ℝ _ (by simp [v₁])
    have hv₂_mem : v₂ ∈ triHull2D T := subset_convexHull ℝ _ (by simp [v₂])
    have hConvT := convex_convexHull ℝ ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ))
    let mid12 : ℝ × ℝ := (1 / 2 : ℝ) • v₁ + (1 / 2 : ℝ) • v₂
    have hmid_mem : mid12 ∈ triHull2D T :=
      hConvT hv₁_mem hv₂_mem (by norm_num) (by norm_num) (by norm_num)
    let c : ℝ × ℝ := (1 / 3 : ℝ) • v₀ + (2 / 3 : ℝ) • mid12
    have hc_mem : c ∈ triHull2D T :=
      hConvT hv₀_mem hmid_mem (by norm_num) (by norm_num) (by norm_num)
    have hc_sq : c ∈ closedSquare2 1 := hSub hc_mem
    have hRayNeZero : ∀ t ∈ ts, det2D (sqPerimParam 1 t) c ≠ 0 := by
      intro t ht hzero
      let p := sqPerimParam 1 t
      have hsum : det2D p v₀ + det2D p v₁ + det2D p v₂ = 3 * det2D p c := by
        dsimp [c, mid12, det2D]; ring
      rw [hzero, mul_zero] at hsum
      have hall0 : det2D p v₀ = 0 ∧ det2D p v₁ = 0 ∧ det2D p v₂ = 0 := by
        rcases hSign t ht with hle | hge
        · have h0 := hle v₀ hv₀_mem
          have h1 := hle v₁ hv₁_mem
          have h2 := hle v₂ hv₂_mem
          exact ⟨by linarith, by linarith, by linarith⟩
        · have h0 := hge v₀ hv₀_mem
          have h1 := hge v₁ hv₁_mem
          have h2 := hge v₂ hv₂_mem
          exact ⟨by linarith, by linarith, by linarith⟩
      let u := v₁ - v₀
      let w := v₂ - v₀
      have hpu : det2D p u = 0 := by
        have : det2D p u = det2D p v₁ - det2D p v₀ := by dsimp [u, det2D]; ring
        linarith [hall0.1, hall0.2.1]
      have hpw : det2D p w = 0 := by
        have : det2D p w = det2D p v₂ - det2D p v₀ := by dsimp [w, det2D]; ring
        linarith [hall0.1, hall0.2.2]
      have hid : (p.1 ^ 2 + p.2 ^ 2) * det2D u w =
          (p.1 * u.1 + p.2 * u.2) * det2D p w - (p.1 * w.1 + p.2 * w.2) * det2D p u := by
        dsimp [det2D]; ring
      rw [hpu, hpw, mul_zero, mul_zero, sub_self] at hid
      have hp_norm := (hUnit t).2
      have hp_sq_ge : 1 ≤ p.1 ^ 2 + p.2 ^ 2 := by
        rcases max_choice (|p.1|) (|p.2|) with hm | hm
        · have h1 : |p.1| = 1 := hm.symm.trans hp_norm
          have h1sq : p.1 ^ 2 = 1 := by rw [← sq_abs, h1, one_pow]
          nlinarith [sq_nonneg p.2]
        · have h2 : |p.2| = 1 := hm.symm.trans hp_norm
          have h2sq : p.2 ^ 2 = 1 := by rw [← sq_abs, h2, one_pow]
          nlinarith [sq_nonneg p.1]
      have hDet' : 0 < det2D u w := hDet
      nlinarith
    have hc_ne0 : max (|c.1|) (|c.2|) ≠ 0 := by
      intro hr0
      have hc0 := (hMaxZero c).mp hr0
      apply hRayNeZero 0 hMem0
      rw [hc0]; simp [det2D]
    have hrc_pos : 0 < max (|c.1|) (|c.2|) := lt_of_le_of_ne (hMaxNonneg c) (Ne.symm hc_ne0)
    have hrc_le1 : max (|c.1|) (|c.2|) ≤ 1 := (hMemSq_iff c).mp hc_sq
    obtain ⟨⟨hsc0, hsc8⟩, hrec_c⟩ := hPolarFwd c hrc_pos
    obtain ⟨m, hm, htm_le, hle_tm1⟩ := hTs_cover (s08 c) ⟨hsc0, le_of_lt hsc8⟩
    refine ⟨m, hm, ?_⟩
    let tm := ts[m]'(Nat.lt_of_succ_lt hm)
    let tm1 := ts[m + 1]'hm
    let pm := sqPerimParam 1 tm
    let pm1 := sqPerimParam 1 tm1
    have htm_lt : tm < tm1 :=
      hMono_ts (show (⟨m, Nat.lt_of_succ_lt hm⟩ : Fin ts.length) < ⟨m + 1, hm⟩ from Nat.lt_succ_self m)
    have hSec_src := (hSectors m hm).1
    have hk_src : ∃ k : ℤ, tm ∈ Set.Icc (2 * (k : ℝ)) (2 * (k : ℝ) + 2) ∧
        tm1 ∈ Set.Icc (2 * (k : ℝ)) (2 * (k : ℝ) + 2) := by
      rcases hSec_src with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨0, ⟨by norm_num; linarith, by norm_num; linarith⟩, ⟨by norm_num; linarith, by norm_num; linarith⟩⟩
      · exact ⟨1, ⟨by norm_num; linarith, by norm_num; linarith⟩, ⟨by norm_num; linarith, by norm_num; linarith⟩⟩
      · exact ⟨2, ⟨by norm_num; linarith, by norm_num; linarith⟩, ⟨by norm_num; linarith, by norm_num; linarith⟩⟩
      · exact ⟨3, ⟨by norm_num; linarith, by norm_num; linarith⟩, ⟨by norm_num; linarith, by norm_num; linarith⟩⟩
    obtain ⟨k_src, hsrc_m, hsrc_m1⟩ := hk_src
    let Dm := det2D pm pm1
    have hDm_eq : Dm = tm1 - tm := (hSideAffDet k_src tm tm1 hsrc_m hsrc_m1).1
    have hDm_pos : 0 < Dm := by linarith
    have hDm_ne : Dm ≠ 0 := ne_of_gt hDm_pos
    let lam_c := (s08 c - tm) / (tm1 - tm)
    have hsub_pos : 0 < tm1 - tm := by linarith
    have hsub_ne : tm1 - tm ≠ 0 := ne_of_gt hsub_pos
    have hlamc0 : 0 ≤ lam_c := div_nonneg (by linarith) (le_of_lt hsub_pos)
    have hlamc1 : lam_c ≤ 1 := (div_le_one hsub_pos).mpr (by linarith)
    have hsc_comb : (1 - lam_c) * tm + lam_c * tm1 = s08 c := by
      dsimp [lam_c]; field_simp [hsub_ne]; ring
    have hp_c := (hSideAffDet k_src tm tm1 hsrc_m hsrc_m1).2 lam_c ⟨hlamc0, hlamc1⟩
    rw [hsc_comb] at hp_c
    let rc := max (|c.1|) (|c.2|)
    have hc_comb : c = (rc * (1 - lam_c)) • pm + (rc * lam_c) • pm1 := by
      calc c = rc • sqPerimParam 1 (s08 c) := hrec_c.symm
        _ = rc • ((1 - lam_c) • pm + lam_c • pm1) := by rw [hp_c]
        _ = (rc * (1 - lam_c)) • pm + (rc * lam_c) • pm1 := by ext <;> dsimp <;> ring
    have hdet_pm_c_ge : 0 ≤ det2D pm c := by
      have hid : det2D pm c = (rc * lam_c) * Dm := by
        rw [hc_comb]; dsimp [Dm, det2D]; ring
      rw [hid]
      exact mul_nonneg (mul_nonneg (le_of_lt hrc_pos) hlamc0) (le_of_lt hDm_pos)
    have hdet_pm1_c_le : det2D pm1 c ≤ 0 := by
      have hid : det2D pm1 c = -(rc * (1 - lam_c)) * Dm := by
        rw [hc_comb]; dsimp [Dm, det2D]; ring
      rw [hid]
      have hnonneg : 0 ≤ (rc * (1 - lam_c)) * Dm :=
        mul_nonneg (mul_nonneg (le_of_lt hrc_pos) (by linarith)) (le_of_lt hDm_pos)
      linarith
    have htm_mem : tm ∈ ts := List.getElem_mem _
    have htm1_mem : tm1 ∈ ts := List.getElem_mem _
    have hdet_pm_c_pos : 0 < det2D pm c :=
      lt_of_le_of_ne hdet_pm_c_ge (Ne.symm (hRayNeZero tm htm_mem))
    have hdet_pm1_c_neg : det2D pm1 c < 0 :=
      lt_of_le_of_ne hdet_pm1_c_le (hRayNeZero tm1 htm1_mem)
    have hSign_m : ∀ x ∈ triHull2D T, 0 ≤ det2D pm x := by
      rcases hSign tm htm_mem with hle | hge
      · exfalso; linarith [hle c hc_mem]
      · exact hge
    have hSign_m1 : ∀ x ∈ triHull2D T, det2D pm1 x ≤ 0 := by
      rcases hSign tm1 htm1_mem with hle | hge
      · exact hle
      · exfalso; linarith [hge c hc_mem]
    intro x hx_T
    obtain ⟨hx1_abs, hx2_abs⟩ := hSub hx_T
    rw [hSectorHull]
    let b₁ := det2D x pm1 / Dm
    let b₂ := det2D pm x / Dm
    have hb₁_nonneg : 0 ≤ b₁ := by
      refine div_nonneg ?_ (le_of_lt hDm_pos)
      have hle := hSign_m1 x hx_T
      have hskew : det2D x pm1 = -det2D pm1 x := by dsimp [det2D]; ring
      linarith
    have hb₂_nonneg : 0 ≤ b₂ := div_nonneg (hSign_m x hx_T) (le_of_lt hDm_pos)
    have hx_eq : x = b₁ • pm + b₂ • pm1 := by
      ext
      · change x.1 = (det2D x pm1 / Dm) * pm.1 + (det2D pm x / Dm) * pm1.1
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
          show det2D x pm1 * pm.1 + det2D pm x * pm1.1 = x.1 * Dm by dsimp [Dm, det2D]; ring,
          mul_div_cancel_right₀ _ hDm_ne]
      · change x.2 = (det2D x pm1 / Dm) * pm.2 + (det2D pm x / Dm) * pm1.2
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
          show det2D x pm1 * pm.2 + det2D pm x * pm1.2 = x.2 * Dm by dsimp [Dm, det2D]; ring,
          mul_div_cancel_right₀ _ hDm_ne]
    have hb_sum : b₁ + b₂ ≤ 1 := by
      rcases hSec_src with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hp0 := hSide0 tm ⟨h1, by linarith⟩
        have hp1 := hSide0 tm1 ⟨by linarith, h2⟩
        have hx1 : x.1 = b₁ + b₂ := by
          have := congr_arg Prod.fst hx_eq
          dsimp [pm, pm1] at this
          rw [hp0, hp1] at this
          dsimp at this; linarith
        linarith [(abs_le.mp hx1_abs).2]
      · have hp0 := hSide1 tm ⟨h1, by linarith⟩
        have hp1 := hSide1 tm1 ⟨by linarith, h2⟩
        have hx2 : x.2 = b₁ + b₂ := by
          have := congr_arg Prod.snd hx_eq
          dsimp [pm, pm1] at this
          rw [hp0, hp1] at this
          dsimp at this; linarith
        linarith [(abs_le.mp hx2_abs).2]
      · have hp0 := hSide2 tm ⟨h1, by linarith⟩
        have hp1 := hSide2 tm1 ⟨by linarith, h2⟩
        have hx1 : x.1 = -(b₁ + b₂) := by
          have := congr_arg Prod.fst hx_eq
          dsimp [pm, pm1] at this
          rw [hp0, hp1] at this
          dsimp at this; linarith
        linarith [(abs_le.mp hx1_abs).1]
      · have hp0 := hSide3 tm ⟨h1, by linarith⟩
        have hp1 := hSide3 tm1 ⟨by linarith, h2⟩
        have hx2 : x.2 = -(b₁ + b₂) := by
          have := congr_arg Prod.snd hx_eq
          dsimp [pm, pm1] at this
          rw [hp0, hp1] at this
          dsimp at this; linarith
        linarith [(abs_le.mp hx2_abs).1]
    exact ⟨b₁, b₂, hb₁_nonneg, hb₂_nonneg, hb_sum, hx_eq⟩

  
  
  
  let L_P : R3 →ₗ[ℝ] R3 := {
    toFun := fun u =>
      BraidClosure.mkR3 (2 * u 0 + ((x_out0 - x_in0) / 2) * u 2) (u 1) ((1 / 2 : ℝ) * u 2)
    map_add' := fun x y => by ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
    map_smul' := fun r x => by ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
  }
  let c_P : R3 := BraidClosure.mkR3 ((x_in0 + x_out0) / 2 + 2) 0 (1 / 2)
  let L_P_inv : R3 →ₗ[ℝ] R3 := {
    toFun := fun v =>
      BraidClosure.mkR3 ((1 / 2 : ℝ) * v 0 + ((x_in0 - x_out0) / 2) * v 2) (v 1) (2 * v 2)
    map_add' := fun x y => by ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
    map_smul' := fun r x => by ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
  }
  let c_P_inv : R3 := BraidClosure.mkR3 (-x_in0 / 2 - 1) 0 (-1)
  let S_P : R3 →ᵃ[ℝ] R3 := L_P.toAffineMap + AffineMap.const ℝ R3 c_P
  let S_P_inv : R3 →ᵃ[ℝ] R3 := L_P_inv.toAffineMap + AffineMap.const ℝ R3 c_P_inv
  have hSP_c0 : ∀ u : R3, (S_P u) 0 =
      2 * u 0 + ((x_out0 - x_in0) / 2) * u 2 + ((x_in0 + x_out0) / 2 + 2) := fun _ => rfl
  have hSP_c1 : ∀ u : R3, (S_P u) 1 = u 1 + 0 := fun _ => rfl
  have hSP_c2 : ∀ u : R3, (S_P u) 2 = (1 / 2 : ℝ) * u 2 + 1 / 2 := fun _ => rfl
  have hSPinv_c0 : ∀ v : R3, (S_P_inv v) 0 =
      (1 / 2 : ℝ) * v 0 + ((x_in0 - x_out0) / 2) * v 2 + (-x_in0 / 2 - 1) := fun _ => rfl
  have hSPinv_c1 : ∀ v : R3, (S_P_inv v) 1 = v 1 + 0 := fun _ => rfl
  have hSPinv_c2 : ∀ v : R3, (S_P_inv v) 2 = 2 * v 2 + (-1) := fun _ => rfl
  have hLeft_SP : ∀ u : R3, S_P_inv (S_P u) = u := by
    intro u; ext i; fin_cases i
    · change (S_P_inv (S_P u)) 0 = u 0; rw [hSPinv_c0, hSP_c0, hSP_c2]; ring
    · change (S_P_inv (S_P u)) 1 = u 1; rw [hSPinv_c1, hSP_c1]; ring
    · change (S_P_inv (S_P u)) 2 = u 2; rw [hSPinv_c2, hSP_c2]; ring
  have hRight_SP : ∀ v : R3, S_P (S_P_inv v) = v := by
    intro v; ext i; fin_cases i
    · change (S_P (S_P_inv v)) 0 = v 0; rw [hSP_c0, hSPinv_c0, hSPinv_c2]; ring
    · change (S_P (S_P_inv v)) 1 = v 1; rw [hSP_c1, hSPinv_c1]; ring
    · change (S_P (S_P_inv v)) 2 = v 2; rw [hSP_c2, hSPinv_c2]; ring
  have hSP_1 : ∀ u : R3, (S_P u) 1 = u 1 := fun u => by rw [hSP_c1]; ring
  have hSPinv_1 : ∀ v : R3, (S_P_inv v) 1 = v 1 := fun v => by rw [hSPinv_c1]; ring
  have hMaps_SP : Set.MapsTo S_P (lift02 '' closedSquare2 1) (slantedPara3 x_in0 x_out0) := by
    rintro _ ⟨w, ⟨hw1, hw2⟩, rfl⟩
    rcases abs_le.mp hw1 with ⟨hw1_lo, hw1_hi⟩
    rcases abs_le.mp hw2 with ⟨hw2_lo, hw2_hi⟩
    have hl0 : (lift02 w) 0 = w.1 := rfl
    have hl1 : (lift02 w) 1 = 0 := rfl
    have hl2 : (lift02 w) 2 = w.2 := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hSP_1, hl1]
    · rw [hSP_c2, hl2]; linarith
    · rw [hSP_c2, hl2]; linarith
    · rw [hSP_c0, hSP_c2, hl0, hl2]; linarith
    · rw [hSP_c0, hSP_c2, hl0, hl2]; linarith
  have hMaps_SPinv : Set.MapsTo S_P_inv (slantedPara3 x_in0 x_out0) (lift02 '' closedSquare2 1) := by
    intro v ⟨hv1, hv2_lo, hv2_hi, hv0_lo, hv0_hi⟩
    let u := S_P_inv v
    refine ⟨(u 0, u 2), ⟨?_, ?_⟩, ?_⟩
    · dsimp only [u]; rw [hSPinv_c0]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    · dsimp only [u]; rw [hSPinv_c2]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    · ext i; fin_cases i
      · rfl
      · change 0 = (S_P_inv v) 1; rw [hSPinv_1, hv1]
      · rfl
  have hBdry_SP : S_P '' (lift02 '' {p : ℝ × ℝ | p ∈ closedSquare2 1 ∧ max (|p.1|) (|p.2|) = 1}) =
      slantedParaBdry3 x_in0 x_out0 := by
    apply Set.Subset.antisymm
    · rintro _ ⟨_, ⟨w, ⟨hw_sq, hw_max⟩, rfl⟩, rfl⟩
      refine ⟨hMaps_SP ⟨w, hw_sq, rfl⟩, ?_⟩
      have hl0 : (lift02 w) 0 = w.1 := rfl
      have hl2 : (lift02 w) 2 = w.2 := rfl
      rw [hSP_c0, hSP_c2, hl0, hl2]
      rcases max_choice (|w.1|) (|w.2|) with hm | hm
      · rcases eq_or_eq_neg_of_abs_eq (hm.symm.trans hw_max) with h1 | h1
        · right; right; right; linarith
        · right; right; left; linarith
      · rcases eq_or_eq_neg_of_abs_eq (hm.symm.trans hw_max) with h2 | h2
        · right; left; linarith
        · left; linarith
    · intro v ⟨hv_para, hv_bdry⟩
      obtain ⟨w, hw_sq, hw_eq⟩ := hMaps_SPinv hv_para
      refine ⟨lift02 w, ⟨w, ⟨hw_sq, ?_⟩, rfl⟩, ?_⟩
      · have hv_eq : S_P (lift02 w) = v := by rw [hw_eq, hRight_SP]
        have hl0 : (lift02 w) 0 = w.1 := rfl
        have hl2 : (lift02 w) 2 = w.2 := rfl
        have hc0 : v 0 = 2 * w.1 + ((x_out0 - x_in0) / 2) * w.2 + ((x_in0 + x_out0) / 2 + 2) := by
          rw [← hv_eq, hSP_c0, hl0, hl2]
        have hc2 : v 2 = (1 / 2 : ℝ) * w.2 + 1 / 2 := by
          rw [← hv_eq, hSP_c2, hl2]
        have hm_le : max (|w.1|) (|w.2|) ≤ 1 := max_le hw_sq.1 hw_sq.2
        have hm_ge : 1 ≤ max (|w.1|) (|w.2|) := by
          rcases hv_bdry with hb | hb | hb | hb
          · have hw2 : w.2 = -1 := by linarith
            calc (1 : ℝ) = |w.2| := by rw [hw2]; norm_num
              _ ≤ max (|w.1|) (|w.2|) := le_max_right _ _
          · have hw2 : w.2 = 1 := by linarith
            calc (1 : ℝ) = |w.2| := by rw [hw2]; norm_num
              _ ≤ max (|w.1|) (|w.2|) := le_max_right _ _
          · rw [hc0, hc2] at hb
            have hw1 : w.1 = -1 := by linarith
            calc (1 : ℝ) = |w.1| := by rw [hw1]; norm_num
              _ ≤ max (|w.1|) (|w.2|) := le_max_left _ _
          · rw [hc0, hc2] at hb
            have hw1 : w.1 = 1 := by linarith
            calc (1 : ℝ) = |w.1| := by rw [hw1]; norm_num
              _ ≤ max (|w.1|) (|w.2|) := le_max_left _ _
        exact le_antisymm hm_le hm_ge
      · rw [hw_eq, hRight_SP]
  have hSP_bot : ∀ x ∈ Set.Icc x_in0 (x_in0 + 4),
      S_P (lift02 (sqPerimParam 1 (6 + (x - x_in0) / 2))) = lift02 (x, 0) := by
    intro x ⟨hx0, hx4⟩
    have hu_mem : 6 + (x - x_in0) / 2 ∈ Set.Icc (6 : ℝ) 8 := ⟨by linarith, by linarith⟩
    rw [hSide3 _ hu_mem]
    ext i; fin_cases i
    · change (S_P _) 0 = x; rw [hSP_c0]; change 2 * (-7 + (6 + (x - x_in0) / 2)) + _ * (-1) + _ = x; ring
    · change (S_P _) 1 = 0; rw [hSP_1]; rfl
    · change (S_P _) 2 = 0; rw [hSP_c2]; change (1 / 2 : ℝ) * (-1) + 1 / 2 = 0; ring
  have hSP_top : ∀ x ∈ Set.Icc x_out0 (x_out0 + 4),
      S_P (lift02 (sqPerimParam 1 (12 - (x - x_out0) / 2))) = lift02 (x, 1) := by
    intro x ⟨hx0, hx4⟩
    have hsh : 12 - (x - x_out0) / 2 = (4 - (x - x_out0) / 2) + 8 := by ring
    have hu_mem : 4 - (x - x_out0) / 2 ∈ Set.Icc (2 : ℝ) 4 := ⟨by linarith, by linarith⟩
    rw [hsh, hPer8, hSide1 _ hu_mem]
    ext i; fin_cases i
    · change (S_P _) 0 = x; rw [hSP_c0]; change 2 * (3 - (4 - (x - x_out0) / 2)) + _ * 1 + _ = x; ring
    · change (S_P _) 1 = 0; rw [hSP_1]; rfl
    · change (S_P _) 2 = 1; rw [hSP_c2]; change (1 / 2 : ℝ) * 1 + 1 / 2 = 1; ring
  have hSP_cut : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      S_P (lift02 (sqPerimParam 1 (8 + 2 * y))) =
        lift02 (paraLeftPt x_in0 x_out0 y + (4, 0)) ∧
      S_P (lift02 (sqPerimParam 1 (14 - 2 * y))) =
        lift02 (paraLeftPt x_in0 x_out0 y) := by
    intro y ⟨hy0, hy1⟩
    refine ⟨?_, ?_⟩
    · have hsh : 8 + 2 * y = 2 * y + 8 := by ring
      have hu_mem : 2 * y ∈ Set.Icc (0 : ℝ) 2 := ⟨by linarith, by linarith⟩
      rw [hsh, hPer8, hSide0 _ hu_mem]
      ext i; fin_cases i
      · change (S_P _) 0 = (1 - y) * x_in0 + y * x_out0 + 4
        rw [hSP_c0]; change 2 * 1 + _ * (-1 + 2 * y) + _ = _; ring
      · change (S_P _) 1 = 0; rw [hSP_1]; rfl
      · change (S_P _) 2 = y + 0; rw [hSP_c2]; change (1 / 2 : ℝ) * (-1 + 2 * y) + 1 / 2 = y + 0; ring
    · have hsh : 14 - 2 * y = (6 - 2 * y) + 8 := by ring
      have hu_mem : 6 - 2 * y ∈ Set.Icc (4 : ℝ) 6 := ⟨by linarith, by linarith⟩
      rw [hsh, hPer8, hSide2 _ hu_mem]
      ext i; fin_cases i
      · change (S_P _) 0 = (1 - y) * x_in0 + y * x_out0
        rw [hSP_c0]; change 2 * (-1) + _ * (5 - (6 - 2 * y)) + _ = _; ring
      · change (S_P _) 1 = 0; rw [hSP_1]; rfl
      · change (S_P _) 2 = y; rw [hSP_c2]; change (1 / 2 : ℝ) * (5 - (6 - 2 * y)) + 1 / 2 = y; ring
  have hSP_det : ∀ d : AnnTri3, annTriDet02 (S_P d.1, S_P d.2.1, S_P d.2.2) = annTriDet02 d := by
    intro d
    dsimp only [annTriDet02, det2D]
    rw [hSP_c0, hSP_c0, hSP_c0, hSP_c2, hSP_c2, hSP_c2]
    ring

  
  
  
  let π02 : R3 → ℝ × ℝ := fun u => (u 0, u 2)
  have hCont_π02 : Continuous π02 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).prodMk
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2)
  have hCont_lift02 : Continuous lift02 := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> dsimp [lift02, BraidClosure.mkR3]
    · exact continuous_fst
    · exact continuous_const
    · exact continuous_snd
  have hCont_SP : Continuous S_P := S_P.continuous_of_finiteDimensional
  have hCont_SPinv : Continuous S_P_inv := S_P_inv.continuous_of_finiteDimensional
  have hLift02_eta : ∀ u ∈ lift02 '' closedSquare2 1,
      π02 u ∈ closedSquare2 1 ∧ lift02 (π02 u) = u := by
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨hp, ?_⟩
    ext i; fin_cases i <;> rfl
  let Φ_tilde : R3 → R3 := fun u => S_P (lift02 (Φ_sq (π02 u)))
  let Φ_tilde_inv : R3 → R3 := fun v => lift02 (Φ_sq_inv (π02 (S_P_inv v)))
  have hMaps_π02_sq : Set.MapsTo π02 (lift02 '' closedSquare2 1) (closedSquare2 1) :=
    fun u hu => (hLift02_eta u hu).1
  have hMaps_π02_SPinv : Set.MapsTo (fun v => π02 (S_P_inv v))
      (slantedPara3 x_in0 x_out0) (closedSquare2 1) :=
    fun v hv => (hLift02_eta (S_P_inv v) (hMaps_SPinv hv)).1
  have hCont_Φtilde : ContinuousOn Φ_tilde (lift02 '' closedSquare2 1) :=
    (hCont_SP.comp hCont_lift02).comp_continuousOn
      (hCont_Φsq.comp hCont_π02.continuousOn hMaps_π02_sq)
  have hCont_Φtilde_inv : ContinuousOn Φ_tilde_inv (slantedPara3 x_in0 x_out0) :=
    hCont_lift02.comp_continuousOn
      (hCont_Φsqinv.comp (hCont_π02.comp hCont_SPinv).continuousOn hMaps_π02_SPinv)
  have hMaps_Φtilde : Set.MapsTo Φ_tilde (lift02 '' closedSquare2 1) (slantedPara3 x_in0 x_out0) :=
    fun u hu => hMaps_SP ⟨Φ_sq (π02 u), hMaps_Φsq (hMaps_π02_sq hu), rfl⟩
  have hMaps_Φtilde_inv :
      Set.MapsTo Φ_tilde_inv (slantedPara3 x_in0 x_out0) (lift02 '' closedSquare2 1) :=
    fun v hv => ⟨Φ_sq_inv (π02 (S_P_inv v)), hMaps_Φsqinv (hMaps_π02_SPinv hv), rfl⟩
  have hLeft_Φtilde : ∀ u ∈ lift02 '' closedSquare2 1, Φ_tilde_inv (Φ_tilde u) = u := by
    intro u hu
    dsimp only [Φ_tilde, Φ_tilde_inv]
    rw [hLeft_SP]
    have hπ_lift : ∀ q : ℝ × ℝ, π02 (lift02 q) = q := fun q => rfl
    rw [hπ_lift, hLeft_Φsq, (hLift02_eta u hu).2]
  have hRight_Φtilde : ∀ v ∈ slantedPara3 x_in0 x_out0, Φ_tilde (Φ_tilde_inv v) = v := by
    intro v hv
    dsimp only [Φ_tilde, Φ_tilde_inv]
    have hπ_lift : ∀ q : ℝ × ℝ, π02 (lift02 q) = q := fun q => rfl
    rw [hπ_lift, hRight_Φsq, (hLift02_eta (S_P_inv v) (hMaps_SPinv hv)).2, hRight_SP]
  refine ⟨Φ_tilde, Φ_tilde_inv, hCont_Φtilde, hCont_Φtilde_inv,
    hMaps_Φtilde, hMaps_Φtilde_inv, hLeft_Φtilde, hRight_Φtilde, ?_, ?_, ?_, ?_, ?_⟩
  · 
    let B_sq : Set (ℝ × ℝ) := {p : ℝ × ℝ | p ∈ closedSquare2 1 ∧ max (|p.1|) (|p.2|) = 1}
    have hΦsq_bdry : Φ_sq '' B_sq = B_sq := by
      apply Set.Subset.antisymm
      · rintro _ ⟨p, ⟨hp_sq, hp_max⟩, rfl⟩
        exact ⟨hMaps_Φsq hp_sq, (hNorm_Φsq p).trans hp_max⟩
      · rintro q ⟨hq_sq, hq_max⟩
        refine ⟨Φ_sq_inv q, ⟨hMaps_Φsqinv hq_sq, (hNorm_Φsqinv q).trans hq_max⟩, hRight_Φsq q⟩
    have hImg_comp : Φ_tilde '' (lift02 '' B_sq) = S_P '' (lift02 '' (Φ_sq '' B_sq)) := by
      ext v
      simp only [Set.mem_image, Φ_tilde]
      constructor
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        exact ⟨lift02 (Φ_sq p), ⟨Φ_sq p, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩
        exact ⟨lift02 p, ⟨p, hp, rfl⟩, rfl⟩
    rw [hImg_comp, hΦsq_bdry, hBdry_SP]
  · 
    intro s hs x hx hτ_eq
    dsimp only [Φ_tilde]
    change S_P (lift02 (Φ_sq (sqPerimParam 1 s))) = lift02 (x, 0)
    rw [hΦ_perim s hs, hτ_eq]
    exact hSP_bot x hx
  · 
    intro s hs x hx hτ_eq
    dsimp only [Φ_tilde]
    change S_P (lift02 (Φ_sq (sqPerimParam 1 s))) = lift02 (x, 1)
    rw [hΦ_perim s hs, hτ_eq]
    exact hSP_top x hx
  · 
    intro s hs y hy
    refine ⟨?_, ?_⟩
    · intro hτ_eq
      dsimp only [Φ_tilde]
      change S_P (lift02 (Φ_sq (sqPerimParam 1 s))) = _
      rw [hΦ_perim s hs, hτ_eq]
      exact (hSP_cut y hy).1
    · intro hτ_eq
      dsimp only [Φ_tilde]
      change S_P (lift02 (Φ_sq (sqPerimParam 1 s))) = _
      rw [hΦ_perim s hs, hτ_eq]
      exact (hSP_cut y hy).2
  · 
    intro d hSub_d hDet_d hSign_d
    let ι02 : (ℝ × ℝ) →ₗ[ℝ] R3 := {
      toFun := lift02
      map_add' := fun p q => by ext i; fin_cases i <;> simp [lift02, BraidClosure.mkR3]
      map_smul' := fun r p => by ext i; fin_cases i <;> simp [lift02, BraidClosure.mkR3]
    }
    have hd1_mem : d.1 ∈ annTriSet d := subset_convexHull ℝ _ (by simp)
    have hd2_mem : d.2.1 ∈ annTriSet d := subset_convexHull ℝ _ (by simp)
    have hd3_mem : d.2.2 ∈ annTriSet d := subset_convexHull ℝ _ (by simp)
    let T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := (π02 d.1, π02 d.2.1, π02 d.2.2)
    have hι_T1 : ι02 T.1 = d.1 := (hLift02_eta d.1 (hSub_d hd1_mem)).2
    have hι_T2 : ι02 T.2.1 = d.2.1 := (hLift02_eta d.2.1 (hSub_d hd2_mem)).2
    have hι_T3 : ι02 T.2.2 = d.2.2 := (hLift02_eta d.2.2 (hSub_d hd3_mem)).2
    have hHull_eq : lift02 '' triHull2D T = annTriSet d := by
      change ι02 '' convexHull ℝ ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)) =
        convexHull ℝ ({d.1, d.2.1, d.2.2} : Set R3)
      rw [ι02.image_convexHull, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton,
        hι_T1, hι_T2, hι_T3]
    have hSub_T : triHull2D T ⊆ closedSquare2 1 := by
      intro x hx
      have hy : lift02 x ∈ annTriSet d := by rw [← hHull_eq]; exact ⟨x, hx, rfl⟩
      exact (hLift02_eta (lift02 x) (hSub_d hy)).1
    have hDet_T : 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) := hDet_d
    have hInnerDet : ∀ p x : ℝ × ℝ,
        inner ℝ (BraidClosure.mkR3 (-p.2) 0 p.1) (lift02 x) = det2D p x := by
      intro p x
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [BraidClosure.mkR3, lift02, det2D]; ring
    have hSign_T : ∀ t ∈ ts,
        (∀ x ∈ triHull2D T, det2D (sqPerimParam 1 t) x ≤ 0) ∨
        (∀ x ∈ triHull2D T, 0 ≤ det2D (sqPerimParam 1 t) x) := by
      intro t ht
      let p := sqPerimParam 1 t
      let pl : R3 × ℝ := (BraidClosure.mkR3 (-p.2) 0 p.1, 0)
      have hpl_mem : pl ∈ radPlanes := List.mem_map_of_mem ht
      rcases hSign_d pl hpl_mem with hle | hge
      · left
        intro x hx
        have hy : lift02 x ∈ annTriSet d := by rw [← hHull_eq]; exact ⟨x, hx, rfl⟩
        have h := hle (lift02 x) hy
        rwa [hInnerDet p x] at h
      · right
        intro x hx
        have hy : lift02 x ∈ annTriSet d := by rw [← hHull_eq]; exact ⟨x, hx, rfl⟩
        have h := hge (lift02 x) hy
        rwa [hInnerDet p x] at h
    obtain ⟨m, hm, hT_in_Sigm⟩ := hTriConfinement T hSub_T hDet_T hSign_T
    obtain ⟨_, _, _, _, L_m, L_m_inv, κ, hκ_pos, hLeft_Lm, hEq_Lm, hDet_Lm⟩ :=
      hSectorLinear m hm
    let L3_m : R3 →ₗ[ℝ] R3 := {
      toFun := fun u => BraidClosure.mkR3 (L_m (π02 u)).1 (u 1) (L_m (π02 u)).2
      map_add' := fun u v => by
        have hπ_add : π02 (u + v) = π02 u + π02 v := rfl
        ext i; fin_cases i <;> simp [BraidClosure.mkR3, hπ_add, map_add]
      map_smul' := fun r u => by
        have hπ_smul : π02 (r • u) = r • π02 u := rfl
        ext i; fin_cases i <;> simp [BraidClosure.mkR3, hπ_smul, map_smul]
    }
    let L3_m_inv : R3 →ₗ[ℝ] R3 := {
      toFun := fun v => BraidClosure.mkR3 (L_m_inv (π02 v)).1 (v 1) (L_m_inv (π02 v)).2
      map_add' := fun u v => by
        have hπ_add : π02 (u + v) = π02 u + π02 v := rfl
        ext i; fin_cases i <;> simp [BraidClosure.mkR3, hπ_add, map_add]
      map_smul' := fun r u => by
        have hπ_smul : π02 (r • u) = r • π02 u := rfl
        ext i; fin_cases i <;> simp [BraidClosure.mkR3, hπ_smul, map_smul]
    }
    have hLeft_L3 : ∀ u : R3, L3_m_inv (L3_m u) = u := by
      intro u
      have hπ : L_m_inv (π02 (L3_m u)) = π02 u := hLeft_Lm (π02 u)
      ext i; fin_cases i
      · change (L_m_inv (π02 (L3_m u))).1 = u 0; rw [hπ]
      · change (L3_m u) 1 = u 1; rfl
      · change (L_m_inv (π02 (L3_m u))).2 = u 2; rw [hπ]
    let B : R3 →ᵃ[ℝ] R3 := S_P.comp L3_m.toAffineMap
    let B_inv : R3 →ᵃ[ℝ] R3 := L3_m_inv.toAffineMap.comp S_P_inv
    have hLeft_B : ∀ u : R3, B_inv (B u) = u := by
      intro u
      change L3_m_inv (S_P_inv (S_P (L3_m u))) = u
      rw [hLeft_SP, hLeft_L3]
    have hEqOn_B : Set.EqOn Φ_tilde B (annTriSet d) := by
      intro y hy
      rw [← hHull_eq] at hy
      rcases hy with ⟨x, hx_T, rfl⟩
      have hx_Sigm := hT_in_Sigm hx_T
      have hL3_lift : L3_m (lift02 x) = lift02 (L_m x) := by
        ext i; fin_cases i <;> rfl
      change S_P (lift02 (Φ_sq x)) = S_P (L3_m (lift02 x))
      rw [hL3_lift, hEq_Lm hx_Sigm]
    let d' : AnnTri3 := (Φ_tilde d.1, Φ_tilde d.2.1, Φ_tilde d.2.2)
    have hd'_eq : d' = (B d.1, B d.2.1, B d.2.2) := by
      dsimp only [d']
      rw [hEqOn_B hd1_mem, hEqOn_B hd2_mem, hEqOn_B hd3_mem]
    have hHull_d' : annTriSet d' = B '' annTriSet d := by
      rw [hd'_eq]
      change convexHull ℝ ({B d.1, B d.2.1, B d.2.2} : Set R3) =
        B '' convexHull ℝ ({d.1, d.2.1, d.2.2} : Set R3)
      rw [B.image_convexHull, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]
    have hDet_d' : 0 < annTriDet02 d' := by
      rw [hd'_eq]
      change 0 < annTriDet02 (S_P (L3_m d.1), S_P (L3_m d.2.1), S_P (L3_m d.2.2))
      rw [hSP_det (L3_m d.1, L3_m d.2.1, L3_m d.2.2)]
      have hDet_L3 : annTriDet02 (L3_m d.1, L3_m d.2.1, L3_m d.2.2) =
          det2D (L_m (T.2.1 - T.1)) (L_m (T.2.2 - T.1)) := by
        rw [map_sub, map_sub]
        rfl
      rw [hDet_L3, hDet_Lm]
      exact mul_pos hκ_pos hDet_T
    refine ⟨hDet_d', B, B_inv, hEqOn_B, ?_, ?_⟩
    · intro z hz
      rw [hHull_d'] at hz
      rcases hz with ⟨y, hy, rfl⟩
      rw [← hEqOn_B hy, hLeft_Φtilde y (hSub_d hy), hEqOn_B hy, hLeft_B y]
    · intro z hz
      rw [hHull_d'] at hz
      rcases hz with ⟨y, hy, rfl⟩
      rw [hLeft_B y]
      exact hy

