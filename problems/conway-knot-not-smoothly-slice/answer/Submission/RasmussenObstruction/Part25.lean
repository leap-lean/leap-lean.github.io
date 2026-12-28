import ChallengeDeps
import Mathlib
import Submission.RasmussenObstruction.Part24

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem c2_left_disjunct_star_contraction (R : ℕ) (X : ℕ → R3 × ℝ) (v₀ L : ℕ) (w : ℕ → ℕ)
    (δ_win r_clr δ_pert : ℝ)
    (R_mid : List (ℕ × ℕ)) (extCycs : List (List (ℕ × ℕ)))
    (hδ_pos : 0 < δ_win) (hr_clr : 0 < r_clr) (hδ_pert : 0 < δ_pert)
    (hL : L ∈ Set.Icc 1 5)
    (hw_nd : ((List.range 6).map w).Nodup)
    (hw_lt : ∀ m < 6, w m < hexPolarNumVerts R ∧ w m ≠ v₀)
    (hw_lo : ∀ m < L, (X (w m)).2 < (X v₀).2 - δ_win)
    (hw_hi : ∀ m, L ≤ m → m < 6 → (X v₀).2 + δ_win < (X (w m)).2)
    (hTriNd : ∀ T ∈ hexPolarTriangles R, List.Nodup [T.1, T.2.1, T.2.2])
    (hStarMem : ∀ m < 6,
      (v₀, w m, w ((m + 1) % 6)) ∈ hexPolarTriangles R ∨
      (w ((m + 1) % 6), v₀, w m) ∈ hexPolarTriangles R ∨
      (w m, w ((m + 1) % 6), v₀) ∈ hexPolarTriangles R)
    (hExtEdges : ∀ e ∈ R_mid ++ [(w 5, w 0), (w L, w (L - 1))] ++ extCycs.flatMap id,
      (X v₀).2 + δ_win < (X e.1).2 ∧ (X e.2).2 < (X v₀).2 - δ_win)
    (hFlatXY : ∀ t₁ ∈ hexPolarTriangles R, v₀ ∈ [t₁.1, t₁.2.1, t₁.2.2] →
      ∀ w₁ : ℝ × ℝ × ℝ, IsBarycentric3 w₁ →
      ∀ t₂ ∈ hexPolarTriangles R, v₀ ∈ [t₂.1, t₂.2.1, t₂.2.2] →
      ∀ w₂ : ℝ × ℝ × ℝ, IsBarycentric3 w₂ →
        projXY (plEvalTri X t₁ w₁).1 = projXY (plEvalTri X t₂ w₂).1 →
        ∀ u : ℕ, plTriWeight t₁ w₁ u = plTriWeight t₂ w₂ u)
    (hEmb_cur : ∀ η ∈ Set.Ioo (0 : ℝ) δ_win,
      let e_in := (w 5, w 0)
      let e_out := (w L, w (L - 1))
      let t_m := (X v₀).2 - η
      let t_p := (X v₀).2 + η
      IsEmbeddedPolygonalLink (c2AssembleLink X R_mid e_in e_out extCycs t_m
        ((List.range L).map (fun m => plLevelPt X t_m (v₀, w m)))) ∧
      IsEmbeddedPolygonalLink (c2AssembleLink X R_mid e_in e_out extCycs t_p
        ((List.range (6 - L)).map (fun r => plLevelPt X t_p (w (5 - r), v₀)))))
    (hPertBall :
      let P_base := c2AssembleLink X R_mid (w 5, w 0) (w L, w (L - 1)) extCycs (X v₀).2 [(X v₀).1]
      ∀ polys' : List (List R3),
        polys'.length = P_base.length →
        (∀ c < P_base.length, (polys'.getD c []).length = (P_base.getD c []).length) →
        (∀ c < P_base.length, ∀ k < (P_base.getD c []).length,
          ‖(polys'.getD c []).getD k 0 - (P_base.getD c []).getD k 0‖ < δ_pert) →
        IsEmbeddedPolygonalLink polys' ∧ PLLinkIsotopic P_base polys')
    (hEarContract : ∀ (polys : List (List R3)) (h0 : 0 < polys.length)
        (L₁ : List R3) (A B C : R3) (L₂ : List R3),
      IsEmbeddedPolygonalLink polys →
      polys[0]'h0 = L₁ ++ [A, B, C] ++ L₂ →
      1 ≤ L₁.length + L₂.length →
      A ≠ C →
      (∀ k : Fin (polys[0]'h0).length,
        k.val ≠ L₁.length → k.val ≠ L₁.length + 1 →
        let P := polys[0]'h0
        let U := P[k.val]'k.isLt
        let W := P[(k.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
        if k.val = (L₁.length + P.length - 1) % P.length then
          segment ℝ U W ∩ convexHull ℝ ({A, B, C} : Set R3) ⊆ {A}
        else if k.val = L₁.length + 2 then
          segment ℝ U W ∩ convexHull ℝ ({A, B, C} : Set R3) ⊆ {C}
        else
          Disjoint (segment ℝ U W) (convexHull ℝ ({A, B, C} : Set R3))) →
      (∀ j : Fin polys.length, j.val ≠ 0 →
        Disjoint (plPolyImage (polys[j.val]'j.isLt)) (convexHull ℝ ({A, B, C} : Set R3))) →
      IsEmbeddedPolygonalLink (polys.set 0 (L₁ ++ [A, C] ++ L₂)) ∧
        ElementaryLinkStep polys (polys.set 0 (L₁ ++ [A, C] ++ L₂)))
    (hEarExpand : ∀ (polys : List (List R3)) (h0 : 0 < polys.length)
        (L₁ : List R3) (A B C N_vec : R3) (L₂ : List R3),
      IsEmbeddedPolygonalLink polys →
      polys[0]'h0 = L₁ ++ [A, C] ++ L₂ →
      inner ℝ N_vec (C - A) = 0 →
      inner ℝ N_vec (B - A) ≠ 0 →
      (∀ k : Fin (polys[0]'h0).length,
        k.val ≠ L₁.length →
        let P := polys[0]'h0
        let U := P[k.val]'k.isLt
        let W := P[(k.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
        if k.val = (L₁.length + P.length - 1) % P.length then
          segment ℝ U W ∩ convexHull ℝ ({A, B, C} : Set R3) ⊆ {A}
        else if k.val = (L₁.length + 1) % P.length then
          segment ℝ U W ∩ convexHull ℝ ({A, B, C} : Set R3) ⊆ {C}
        else
          Disjoint (segment ℝ U W) (convexHull ℝ ({A, B, C} : Set R3))) →
      (∀ j : Fin polys.length, j.val ≠ 0 →
        Disjoint (plPolyImage (polys[j.val]'j.isLt)) (convexHull ℝ ({A, B, C} : Set R3))) →
      IsEmbeddedPolygonalLink (polys.set 0 (L₁ ++ [A, B, C] ++ L₂)) ∧
        ElementaryLinkStep polys (polys.set 0 (L₁ ++ [A, B, C] ++ L₂)))
    (hClr :
      let t_star := (X v₀).2
      let R_base := R_mid.map (plLevelPt X t_star)
      let A_star := plLevelPt X t_star (w 5, w 0)
      let V_star := (X v₀).1
      let B_star := plLevelPt X t_star (w L, w (L - 1))
      let ext_base := extCycs.map (fun cyc => cyc.map (plLevelPt X t_star))
      ∀ (R_cur : List R3) (A_cur B_cur : R3) (ext_cur : List (List R3)),
        R_cur.length = R_base.length →
        (∀ i < R_base.length, ‖R_cur.getD i 0 - R_base.getD i 0‖ < r_clr) →
        ‖A_cur - A_star‖ < r_clr →
        ‖B_cur - B_star‖ < r_clr →
        ext_cur.length = ext_base.length →
        (∀ c < ext_base.length, (ext_cur.getD c []).length = (ext_base.getD c []).length) →
        (∀ c < ext_base.length, ∀ k < (ext_base.getD c []).length,
          ‖(ext_cur.getD c []).getD k 0 - (ext_base.getD c []).getD k 0‖ < r_clr) →
        let ch := [B_cur] ++ R_cur ++ [A_cur]
        (∀ P₁ P₂ P₃ : R3,
          ‖P₁ - V_star‖ < r_clr → ‖P₂ - V_star‖ < r_clr → ‖P₃ - V_star‖ < r_clr →
          (∀ r < R_cur.length + 1,
            Disjoint (segment ℝ (ch.getD r 0) (ch.getD (r + 1) 0))
              (convexHull ℝ ({P₁, P₂, P₃} : Set R3))) ∧
          (∀ c : Fin ext_cur.length,
            Disjoint (plPolyImage (ext_cur[c.val]'c.isLt))
              (convexHull ℝ ({P₁, P₂, P₃} : Set R3)))) ∧
        (∀ X_p Y_p : R3,
          ‖X_p - V_star‖ < r_clr → ‖Y_p - V_star‖ < r_clr →
          segment ℝ (ch.getD R_cur.length 0) (ch.getD (R_cur.length + 1) 0) ∩
            convexHull ℝ ({A_cur, X_p, Y_p} : Set R3) ⊆ {A_cur} ∧
          (∀ r < R_cur.length,
            Disjoint (segment ℝ (ch.getD r 0) (ch.getD (r + 1) 0))
              (convexHull ℝ ({A_cur, X_p, Y_p} : Set R3))) ∧
          (∀ c : Fin ext_cur.length,
            Disjoint (plPolyImage (ext_cur[c.val]'c.isLt))
              (convexHull ℝ ({A_cur, X_p, Y_p} : Set R3)))) ∧
        (∀ X_p Y_p : R3,
          ‖X_p - V_star‖ < r_clr → ‖Y_p - V_star‖ < r_clr →
          segment ℝ (ch.getD 0 0) (ch.getD 1 0) ∩
            convexHull ℝ ({X_p, Y_p, B_cur} : Set R3) ⊆ {B_cur} ∧
          (∀ r, 0 < r → r < R_cur.length + 1 →
            Disjoint (segment ℝ (ch.getD r 0) (ch.getD (r + 1) 0))
              (convexHull ℝ ({X_p, Y_p, B_cur} : Set R3))) ∧
          (∀ c : Fin ext_cur.length,
            Disjoint (plPolyImage (ext_cur[c.val]'c.isLt))
              (convexHull ℝ ({X_p, Y_p, B_cur} : Set R3))))) :
    let e_in := (w 5, w 0)
    let e_out := (w L, w (L - 1))
    let P_base := c2AssembleLink X R_mid e_in e_out extCycs (X v₀).2 [(X v₀).1]
    ∃ η ∈ Set.Ioo (0 : ℝ) δ_win,
      let t_m := (X v₀).2 - η
      let t_p := (X v₀).2 + η
      PLLinkIsotopic
        (c2AssembleLink X R_mid e_in e_out extCycs t_m
          ((List.range L).map (fun m => plLevelPt X t_m (v₀, w m))))
        P_base ∧
      PLLinkIsotopic
        (c2AssembleLink X R_mid e_in e_out extCycs t_p
          ((List.range (6 - L)).map (fun r => plLevelPt X t_p (w (5 - r), v₀))))
        P_base :=
by
  have _ := hTriNd
  intro e_in e_out P_base
  let t_star : ℝ := (X v₀).2
  let V_star : R3 := (X v₀).1
  obtain ⟨hL_lo, hL_hi⟩ := hL

  
  have elem_symm : ∀ {A B : List (List R3)}, ElementaryLinkStep A B → ElementaryLinkStep B A := by
    intro A B h
    rcases h with ⟨hEmbA, hEmbB, hlen, i, hOther, hCase⟩
    refine ⟨hEmbB, hEmbA, hlen.symm, ⟨i.val, hlen ▸ i.isLt⟩, ?_, ?_⟩
    · intro j hj
      have hjA : (⟨j.val, hlen.symm ▸ j.isLt⟩ : Fin A.length) ≠ i := by
        intro heq
        have hval : j.val = i.val := congrArg (fun x : Fin A.length => x.val) heq
        exact hj (Fin.ext hval)
      exact (hOther ⟨j.val, hlen.symm ▸ j.isLt⟩ hjA).symm
    · dsimp only at hCase ⊢
      rcases hCase with h1 | h2 | h3 | h4
      · exact Or.inr (Or.inl h1)
      · exact Or.inl h2
      · exact Or.inr (Or.inr (Or.inr h3))
      · exact Or.inr (Or.inr (Or.inl h4))

  have iso_symm : ∀ {A B : List (List R3)}, PLLinkIsotopic A B → PLLinkIsotopic B A := by
    intro A B h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
        exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single (elem_symm hbc)) ih

  have mem_convexHull_three : ∀ (P₁ P₂ P₃ x : R3),
      x ∈ convexHull ℝ ({P₁, P₂, P₃} : Set R3) →
      ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
        x = a • P₁ + b • P₂ + c • P₃ := by
    intro P₁ P₂ P₃ x hx
    let S : Set R3 := {y | ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
      y = a • P₁ + b • P₂ + c • P₃}
    have hsub : ({P₁, P₂, P₃} : Set R3) ⊆ S := by
      intro y hy
      rcases hy with rfl | rfl | rfl
      · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by norm_num, by simp⟩
      · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by norm_num, by simp⟩
      · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by norm_num, by simp⟩
    have hconv : Convex ℝ S := by
      rintro y ⟨a₁, b₁, c₁, ha₁, hb₁, hc₁, hsum₁, rfl⟩
             z ⟨a₂, b₂, c₂, ha₂, hb₂, hc₂, hsum₂, rfl⟩ u v hu hv huv
      refine ⟨u * a₁ + v * a₂, u * b₁ + v * b₂, u * c₁ + v * c₂,
        by positivity, by positivity, by positivity, by nlinarith, ?_⟩
      module
    exact convexHull_min hsub hconv hx

  
  let edgeSlope : ℕ × ℕ → R3 :=
    fun e => ((1 : ℝ) / ((X e.1).2 - (X e.2).2)) • ((X e.1).1 - (X e.2).1)

  have hLevelDiff : ∀ (u₁ u₂ : ℝ) (e : ℕ × ℕ),
      plLevelPt X u₁ e - plLevelPt X u₂ e = (u₁ - u₂) • edgeSlope e := by
    intro u₁ u₂ e
    unfold plLevelPt
    dsimp only [edgeSlope]
    set D_e : ℝ := (X e.1).2 - (X e.2).2
    set A : R3 := (X e.1).1
    set B : R3 := (X e.2).1
    set α₁ : ℝ := (u₁ - (X e.2).2) / D_e
    set α₂ : ℝ := (u₂ - (X e.2).2) / D_e
    have hα : α₁ - α₂ = (u₁ - u₂) * ((1 : ℝ) / D_e) := by
      dsimp only [α₁, α₂]
      simp only [div_eq_mul_inv]
      ring
    calc (α₁ • A + (1 - α₁) • B) - (α₂ • A + (1 - α₂) • B)
        = (α₁ - α₂) • (A - B) := by
            simp only [sub_smul, smul_sub, one_smul]
            abel
      _ = ((u₁ - u₂) * ((1 : ℝ) / D_e)) • (A - B) := by rw [hα]
      _ = (u₁ - u₂) • (((1 : ℝ) / D_e) • (A - B)) := mul_smul _ _ _

  have hLevelNorm : ∀ (u₁ u₂ : ℝ) (e : ℕ × ℕ),
      ‖plLevelPt X u₁ e - plLevelPt X u₂ e‖ = |u₁ - u₂| * ‖edgeSlope e‖ := by
    intro u₁ u₂ e
    rw [hLevelDiff u₁ u₂ e, norm_smul, Real.norm_eq_abs]

  let extList : List (ℕ × ℕ) := R_mid ++ [e_in, e_out] ++ extCycs.flatMap id
  let allEdges : List (ℕ × ℕ) :=
    extList ++ (List.range 6).map (fun m => (v₀, w m)) ++ (List.range 6).map (fun m => (w m, v₀))
  let M_all : ℝ := (allEdges.map (fun e => ‖edgeSlope e‖)).foldr max 1

  have hM_ge1 : 1 ≤ M_all := by
    dsimp only [M_all]
    suffices ∀ xs : List ℝ, 1 ≤ xs.foldr max 1 from this _
    intro xs
    induction xs with
    | nil => exact le_rfl
    | cons hd tl ih => exact le_trans ih (le_max_right hd _)

  have hM_pos : 0 < M_all := lt_of_lt_of_le zero_lt_one hM_ge1

  have hSlope_le : ∀ e ∈ allEdges, ‖edgeSlope e‖ ≤ M_all := by
    intro e he
    dsimp only [M_all]
    suffices ∀ xs : List (ℕ × ℕ), e ∈ xs →
        ‖edgeSlope e‖ ≤ (xs.map (fun x => ‖edgeSlope x‖)).foldr max 1 from this allEdges he
    intro xs hmem
    induction xs with
    | nil => cases hmem
    | cons hd tl ih =>
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | htl
        · exact le_max_left _ _
        · exact le_trans (ih htl) (le_max_right _ _)

  let r₀ : ℝ := min r_clr δ_pert
  have hr₀_pos : 0 < r₀ := lt_min hr_clr hδ_pert
  have hr₀_clr : r₀ ≤ r_clr := min_le_left _ _
  have hr₀_pert : r₀ ≤ δ_pert := min_le_right _ _

  let η : ℝ := min (δ_win / 2) (r₀ / (2 * M_all))
  have hη_pos : 0 < η := lt_min (half_pos hδ_pos) (div_pos hr₀_pos (by positivity))
  have hη_lt : η < δ_win := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  have hη_mem : η ∈ Set.Ioo (0 : ℝ) δ_win := ⟨hη_pos, hη_lt⟩

  have hη_slope_lt : ∀ e ∈ allEdges, η * ‖edgeSlope e‖ < r₀ := by
    intro e he
    have hle1 : η * ‖edgeSlope e‖ ≤ η * M_all :=
      mul_le_mul_of_nonneg_left (hSlope_le e he) (le_of_lt hη_pos)
    have hle2 : η * M_all ≤ (r₀ / (2 * M_all)) * M_all :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (le_of_lt hM_pos)
    have heq : (r₀ / (2 * M_all)) * M_all = r₀ / 2 := by
      have hne : M_all ≠ 0 := ne_of_gt hM_pos
      field_simp
    linarith

  have hExtEdgeAt : ∀ (t : ℝ), |t - t_star| = η → ∀ e ∈ extList,
      ‖plLevelPt X t e - plLevelPt X t_star e‖ < r₀ ∧
      ∃ γ ∈ Set.Ioo (0 : ℝ) 1, plLevelPt X t e = γ • (X e.1).1 + (1 - γ) • (X e.2).1 := by
    intro t htabs e he
    have he_all : e ∈ allEdges := by
      dsimp only [allEdges]
      exact List.mem_append_left _ (List.mem_append_left _ he)
    refine ⟨?_, ?_⟩
    · rw [hLevelNorm t t_star e, htabs]
      exact hη_slope_lt e he_all
    · obtain ⟨h1, h2⟩ := hExtEdges e he
      have habs_lt : |t - t_star| < δ_win := by linarith
      rw [abs_lt] at habs_lt
      have ht_lo : (X e.2).2 < t := by dsimp only [t_star] at habs_lt; linarith
      have ht_hi : t < (X e.1).2 := by dsimp only [t_star] at habs_lt; linarith
      have hD_pos : 0 < (X e.1).2 - (X e.2).2 := by linarith
      let γ : ℝ := (t - (X e.2).2) / ((X e.1).2 - (X e.2).2)
      refine ⟨γ, ⟨div_pos (by linarith) hD_pos, (div_lt_one hD_pos).mpr (by linarith)⟩, rfl⟩

  have hPertAt : ∀ (t : ℝ), |t - t_star| = η → ∀ (q₀ : R3), ‖q₀ - V_star‖ < δ_pert →
      PLLinkIsotopic (c2AssembleLink X R_mid e_in e_out extCycs t [q₀]) P_base := by
    intro t htabs q₀ hq₀
    let P_q := c2AssembleLink X R_mid e_in e_out extCycs t [q₀]
    apply iso_symm
    refine (hPertBall P_q ?_ ?_ ?_).2
    · simp [P_q, c2AssembleLink]
    · intro c hc
      cases c with
      | zero => simp [P_q, c2AssembleLink]
      | succ c' =>
          have hc' : c' < extCycs.length := by simpa [P_base, c2AssembleLink] using hc
          simp [P_q, c2AssembleLink, hc']
    · intro c hc k hk
      cases c with
      | zero =>
          have hk_len : k < R_mid.length + 3 := by simpa [P_base, c2AssembleLink] using hk
          let tail_q : List R3 := [plLevelPt X t e_in, q₀, plLevelPt X t e_out]
          let tail_b : List R3 := [plLevelPt X t_star e_in, V_star, plLevelPt X t_star e_out]
          have hPq0 : P_q.getD 0 [] = R_mid.map (plLevelPt X t) ++ tail_q := by
            simp [P_q, tail_q, c2AssembleLink, List.append_assoc]
          have hPb0 : P_base.getD 0 [] = R_mid.map (plLevelPt X t_star) ++ tail_b := by
            simp [P_base, tail_b, t_star, V_star, c2AssembleLink, List.append_assoc]
          rw [hPq0, hPb0]
          have hk_q : k < (R_mid.map (plLevelPt X t) ++ tail_q).length := by
            simp [tail_q]; omega
          have hk_b : k < (R_mid.map (plLevelPt X t_star) ++ tail_b).length := by
            simp [tail_b]; omega
          rw [List.getD_eq_getElem _ 0 hk_q, List.getD_eq_getElem _ 0 hk_b]
          by_cases hkr : k < R_mid.length
          · have hkr_q : k < (R_mid.map (plLevelPt X t)).length := by simp [hkr]
            have hkr_b : k < (R_mid.map (plLevelPt X t_star)).length := by simp [hkr]
            rw [List.getElem_append_left hkr_q, List.getElem_append_left hkr_b,
              List.getElem_map, List.getElem_map]
            have hmem : R_mid[k]'hkr ∈ extList :=
              List.mem_append_left _ (List.mem_append_left _ (List.getElem_mem hkr))
            exact lt_of_lt_of_le (hExtEdgeAt t htabs _ hmem).1 hr₀_pert
          · have hge_q : (R_mid.map (plLevelPt X t)).length ≤ k := by simp; omega
            have hge_b : (R_mid.map (plLevelPt X t_star)).length ≤ k := by simp; omega
            rw [List.getElem_append_right hge_q, List.getElem_append_right hge_b]
            simp only [List.length_map]
            have hd : k - R_mid.length = 0 ∨ k - R_mid.length = 1 ∨ k - R_mid.length = 2 := by
              omega
            rcases hd with hd0 | hd1 | hd2
            · simp only [hd0, tail_q, tail_b, List.getElem_cons_zero]
              have hmem : e_in ∈ extList :=
                List.mem_append_left _ (List.mem_append_right _ (by simp))
              exact lt_of_lt_of_le (hExtEdgeAt t htabs e_in hmem).1 hr₀_pert
            · simp only [hd1, tail_q, tail_b, List.getElem_cons_succ, List.getElem_cons_zero]
              exact hq₀
            · simp only [hd2, tail_q, tail_b, List.getElem_cons_succ, List.getElem_cons_zero]
              have hmem : e_out ∈ extList :=
                List.mem_append_left _ (List.mem_append_right _ (by simp))
              exact lt_of_lt_of_le (hExtEdgeAt t htabs e_out hmem).1 hr₀_pert
      | succ c' =>
          have hc' : c' < extCycs.length := by simpa [P_base, c2AssembleLink] using hc
          have hk' : k < (extCycs[c']'hc').length := by
            simpa [P_base, c2AssembleLink, List.getD_eq_getElem, hc'] using hk
          have hPq_c : P_q.getD (c' + 1) [] = (extCycs[c']'hc').map (plLevelPt X t) := by
            simp [P_q, c2AssembleLink, hc']
          have hPb_c : P_base.getD (c' + 1) [] = (extCycs[c']'hc').map (plLevelPt X t_star) := by
            simp [P_base, t_star, c2AssembleLink, hc']
          rw [hPq_c, hPb_c]
          have hkq : k < ((extCycs[c']'hc').map (plLevelPt X t)).length := by simp [hk']
          have hkb : k < ((extCycs[c']'hc').map (plLevelPt X t_star)).length := by simp [hk']
          rw [List.getD_eq_getElem _ 0 hkq, List.getD_eq_getElem _ 0 hkb,
            List.getElem_map, List.getElem_map]
          have hmem : (extCycs[c']'hc')[k]'hk' ∈ extList :=
            List.mem_append_right _
              (List.mem_flatMap.mpr ⟨extCycs[c']'hc', List.getElem_mem hc', List.getElem_mem hk'⟩)
          exact lt_of_lt_of_le (hExtEdgeAt t htabs _ hmem).1 hr₀_pert

  
  let StarSpan (a b : ℕ) : Prop :=
    ∃ T ∈ hexPolarTriangles R,
      v₀ ∈ [T.1, T.2.1, T.2.2] ∧ a ∈ [T.1, T.2.1, T.2.2] ∧ b ∈ [T.1, T.2.1, T.2.2]

  have starSpan_symm : ∀ a b : ℕ, StarSpan a b → StarSpan b a := by
    rintro a b ⟨T, hT, hv, ha, hb⟩
    exact ⟨T, hT, hv, hb, ha⟩

  have starSpan_of_adj : ∀ m < 6, StarSpan (w m) (w ((m + 1) % 6)) := by
    intro m hm
    rcases hStarMem m hm with h | h | h
    · exact ⟨_, h, by simp, by simp, by simp⟩
    · exact ⟨_, h, by simp, by simp, by simp⟩
    · exact ⟨_, h, by simp, by simp, by simp⟩

  have star_bary_realize :
      ∀ (a b : ℕ) (c₀ c₁ c₂ : ℝ),
        StarSpan a b → v₀ ≠ a → v₀ ≠ b → a ≠ b →
        0 ≤ c₀ → 0 ≤ c₁ → 0 ≤ c₂ → c₀ + c₁ + c₂ = 1 →
        ∃ T ∈ hexPolarTriangles R, v₀ ∈ [T.1, T.2.1, T.2.2] ∧
          ∃ w_T : ℝ × ℝ × ℝ, IsBarycentric3 w_T ∧
            (plEvalTri X T w_T).1 = c₀ • V_star + c₁ • (X a).1 + c₂ • (X b).1 ∧
            ∀ z : ℕ, plTriWeight T w_T z =
              (if z = v₀ then c₀ else 0) + (if z = a then c₁ else 0) + (if z = b then c₂ else 0) := by
    intro a b c₀ c₁ c₂ ⟨⟨x, y, z⟩, hT, hv, ha, hb⟩ hva hvb hab hc₀ hc₁ hc₂ hsum
    refine ⟨(x, y, z), hT, hv, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv ha hb
    rcases hv with rfl | rfl | rfl <;>
      rcases ha with ha | ha | ha <;>
      rcases hb with hb | hb | hb
    all_goals try (exfalso; exact hva ha.symm)
    all_goals try (exfalso; exact hvb hb.symm)
    all_goals try (exfalso; exact hab (ha.trans hb.symm))
    · subst ha; subst hb
      refine ⟨(c₀, c₁, c₂), ⟨hc₀, hc₁, hc₂, hsum⟩, ?_, ?_⟩
      · simp [plEvalTri, V_star]
      · intro u; simp [plTriWeight]
    · subst ha; subst hb
      refine ⟨(c₀, c₂, c₁), ⟨hc₀, hc₂, hc₁, by linarith⟩, ?_, ?_⟩
      · simp [plEvalTri, V_star]; abel
      · intro u; simp [plTriWeight]; ring
    · subst ha; subst hb
      refine ⟨(c₁, c₀, c₂), ⟨hc₁, hc₀, hc₂, by linarith⟩, ?_, ?_⟩
      · simp [plEvalTri, V_star]; abel
      · intro u; simp [plTriWeight]; ring
    · subst ha; subst hb
      refine ⟨(c₂, c₀, c₁), ⟨hc₂, hc₀, hc₁, by linarith⟩, ?_, ?_⟩
      · simp [plEvalTri, V_star]; abel
      · intro u; simp [plTriWeight]; ring
    · subst ha; subst hb
      refine ⟨(c₁, c₂, c₀), ⟨hc₁, hc₂, hc₀, by linarith⟩, ?_, ?_⟩
      · simp [plEvalTri, V_star]; abel
      · intro u; simp [plTriWeight]; ring
    · subst ha; subst hb
      refine ⟨(c₂, c₁, c₀), ⟨hc₂, hc₁, hc₀, by linarith⟩, ?_, ?_⟩
      · simp [plEvalTri, V_star]; abel
      · intro u; simp [plTriWeight]; ring

  let OnStar (a b : ℕ) (c₀ c₁ c₂ : ℝ) (P : R3) : Prop :=
    0 ≤ c₀ ∧ 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ c₀ + c₁ + c₂ = 1 ∧
    P = c₀ • V_star + c₁ • (X a).1 + c₂ • (X b).1

  have star_weight_eq :
      ∀ {a₁ b₁ a₂ b₂ : ℕ} {c₀ c₁ c₂ d₀ d₁ d₂ : ℝ} {P Q : R3},
        StarSpan a₁ b₁ → v₀ ≠ a₁ → v₀ ≠ b₁ → a₁ ≠ b₁ → OnStar a₁ b₁ c₀ c₁ c₂ P →
        StarSpan a₂ b₂ → v₀ ≠ a₂ → v₀ ≠ b₂ → a₂ ≠ b₂ → OnStar a₂ b₂ d₀ d₁ d₂ Q →
        projXY P = projXY Q →
        ∀ z : ℕ,
          (if z = v₀ then c₀ else 0) + (if z = a₁ then c₁ else 0) + (if z = b₁ then c₂ else 0) =
          (if z = v₀ then d₀ else 0) + (if z = a₂ then d₁ else 0) + (if z = b₂ then d₂ else 0) := by
    rintro a₁ b₁ a₂ b₂ c₀ c₁ c₂ d₀ d₁ d₂ P Q
      hS₁ hv₁a hv₁b hab₁ ⟨hc₀, hc₁, hc₂, hcsum, rfl⟩
      hS₂ hv₂a hv₂b hab₂ ⟨hd₀, hd₁, hd₂, hdsum, rfl⟩ hxy z
    obtain ⟨T₁, hT₁, hv₁, w₁, hw₁, hev₁, hwt₁⟩ :=
      star_bary_realize a₁ b₁ c₀ c₁ c₂ hS₁ hv₁a hv₁b hab₁ hc₀ hc₁ hc₂ hcsum
    obtain ⟨T₂, hT₂, hv₂, w₂, hw₂, hev₂, hwt₂⟩ :=
      star_bary_realize a₂ b₂ d₀ d₁ d₂ hS₂ hv₂a hv₂b hab₂ hd₀ hd₁ hd₂ hdsum
    have hxy' : projXY (plEvalTri X T₁ w₁).1 = projXY (plEvalTri X T₂ w₂).1 := by
      rw [hev₁, hev₂]; exact hxy
    have heq := hFlatXY T₁ hT₁ hv₁ w₁ hw₁ T₂ hT₂ hv₂ w₂ hw₂ hxy' z
    rwa [hwt₁ z, hwt₂ z] at heq

  have onStar_seg :
      ∀ {a b : ℕ} {u₀ u₁ u₂ w₀ w₁ w₂ s : ℝ} {U W x : R3},
        OnStar a b u₀ u₁ u₂ U → OnStar a b w₀ w₁ w₂ W →
        0 ≤ s → s ≤ 1 → (1 - s) • U + s • W = x →
        OnStar a b ((1 - s) * u₀ + s * w₀) ((1 - s) * u₁ + s * w₁) ((1 - s) * u₂ + s * w₂) x := by
    rintro a b u₀ u₁ u₂ w₀ w₁ w₂ s U W x
      ⟨hu₀, hu₁, hu₂, husum, rfl⟩ ⟨hw₀, hw₁, hw₂, hwsum, rfl⟩ hs0 hs1 rfl
    have h1s : 0 ≤ 1 - s := by linarith
    refine ⟨by positivity, by positivity, by positivity, by nlinarith, ?_⟩
    module

  have onStar_hull :
      ∀ {a b : ℕ} {p₁₀ p₁₁ p₁₂ p₂₀ p₂₁ p₂₂ p₃₀ p₃₁ p₃₂ : ℝ} {P₁ P₂ P₃ x : R3},
        OnStar a b p₁₀ p₁₁ p₁₂ P₁ → OnStar a b p₂₀ p₂₁ p₂₂ P₂ → OnStar a b p₃₀ p₃₁ p₃₂ P₃ →
        x ∈ convexHull ℝ ({P₁, P₂, P₃} : Set R3) →
        ∃ d₀ d₁ d₂ : ℝ, OnStar a b d₀ d₁ d₂ x := by
    intro a b p₁₀ p₁₁ p₁₂ p₂₀ p₂₁ p₂₂ p₃₀ p₃₁ p₃₂ P₁ P₂ P₃ x hP₁ hP₂ hP₃ hx
    obtain ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩ := mem_convexHull_three P₁ P₂ P₃ x hx
    rcases hP₁ with ⟨hp₁₀, hp₁₁, hp₁₂, hpsum₁, rfl⟩
    rcases hP₂ with ⟨hp₂₀, hp₂₁, hp₂₂, hpsum₂, rfl⟩
    rcases hP₃ with ⟨hp₃₀, hp₃₁, hp₃₂, hpsum₃, rfl⟩
    refine ⟨α * p₁₀ + β * p₂₀ + γ * p₃₀,
            α * p₁₁ + β * p₂₁ + γ * p₃₁,
            α * p₁₂ + β * p₂₂ + γ * p₃₂,
            by positivity, by positivity, by positivity, by nlinarith, ?_⟩
    module

  have convex_pos_ne_zero : ∀ {s a b : ℝ}, 0 ≤ s → s ≤ 1 → 0 < a → 0 < b →
      (1 - s) * a + s * b ≠ 0 := by
    intro s a b hs0 hs1 ha hb heq
    have h1 : 0 ≤ (1 - s) * a := mul_nonneg (by linarith) (le_of_lt ha)
    have h2 : 0 ≤ s * b := mul_nonneg hs0 (le_of_lt hb)
    have ha0 : (1 - s) * a = 0 := by linarith
    have hb0 : s * b = 0 := by linarith
    rcases mul_eq_zero.mp ha0 with hs_one | ha_z
    · rcases mul_eq_zero.mp hb0 with hs_zero | hb_z <;> linarith
    · linarith

  have seg_hull_weight :
      ∀ {a₁ b₁ a₂ b₂ : ℕ}
        {u₀ u₁ u₂ w₀ w₁ w₂ p₁₀ p₁₁ p₁₂ p₂₀ p₂₁ p₂₂ p₃₀ p₃₁ p₃₂ : ℝ}
        {U W P₁ P₂ P₃ x : R3},
        StarSpan a₁ b₁ → v₀ ≠ a₁ → v₀ ≠ b₁ → a₁ ≠ b₁ →
        OnStar a₁ b₁ u₀ u₁ u₂ U → OnStar a₁ b₁ w₀ w₁ w₂ W →
        StarSpan a₂ b₂ → v₀ ≠ a₂ → v₀ ≠ b₂ → a₂ ≠ b₂ →
        OnStar a₂ b₂ p₁₀ p₁₁ p₁₂ P₁ → OnStar a₂ b₂ p₂₀ p₂₁ p₂₂ P₂ → OnStar a₂ b₂ p₃₀ p₃₁ p₃₂ P₃ →
        x ∈ segment ℝ U W → x ∈ convexHull ℝ ({P₁, P₂, P₃} : Set R3) →
        ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ (1 - s) • U + s • W = x ∧
          ∃ d₀ d₁ d₂ : ℝ,
            ∀ z : ℕ,
              (if z = v₀ then (1 - s) * u₀ + s * w₀ else 0) +
              (if z = a₁ then (1 - s) * u₁ + s * w₁ else 0) +
              (if z = b₁ then (1 - s) * u₂ + s * w₂ else 0) =
              (if z = v₀ then d₀ else 0) + (if z = a₂ then d₁ else 0) + (if z = b₂ then d₂ else 0) := by
    intro a₁ b₁ a₂ b₂ u₀ u₁ u₂ w₀ w₁ w₂ p₁₀ p₁₁ p₁₂ p₂₀ p₂₁ p₂₂ p₃₀ p₃₁ p₃₂
      U W P₁ P₂ P₃ x
      hS₁ hv₁a hv₁b hab₁ hU hW hS₂ hv₂a hv₂b hab₂ hP₁ hP₂ hP₃ hx_seg hx_hull
    rw [segment_eq_image] at hx_seg
    rcases hx_seg with ⟨s, ⟨hs0, hs1⟩, hxs⟩
    have hx_left := onStar_seg hU hW hs0 hs1 hxs
    obtain ⟨d₀, d₁, d₂, hx_right⟩ := onStar_hull hP₁ hP₂ hP₃ hx_hull
    exact ⟨s, hs0, hs1, hxs, d₀, d₁, d₂,
      star_weight_eq hS₁ hv₁a hv₁b hab₁ hx_left hS₂ hv₂a hv₂b hab₂ hx_right rfl⟩

  
  have contract_side :
      ∀ (t : ℝ) (M_s u_in u_out : ℕ) (u : ℕ → ℕ) (q : ℕ → R3) (β : ℕ → ℝ),
        |t - t_star| = η →
        1 ≤ M_s → M_s ≤ 5 →
        IsEmbeddedPolygonalLink (c2AssembleLink X R_mid e_in e_out extCycs t ((List.range M_s).map q)) →
        (∀ m < M_s, ‖q m - V_star‖ < r_clr ∧ ‖q m - V_star‖ < δ_pert) →
        (∀ m < M_s, β m ∈ Set.Ioo (0 : ℝ) 1 ∧ q m = (1 - β m) • V_star + β m • (X (u m)).1) →
        u_in ≠ v₀ → u_out ≠ v₀ →
        (∀ i < M_s, ∀ j < M_s, u i = u j → i = j) →
        (∀ m < M_s, u m ≠ v₀ ∧ u m ≠ u_in ∧ u m ≠ u_out) →
        StarSpan u_in (u 0) →
        (∀ m, m + 1 < M_s → StarSpan (u m) (u (m + 1))) →
        StarSpan (u (M_s - 1)) u_out →
        (∃ γ_in ∈ Set.Ioo (0 : ℝ) 1,
          plLevelPt X t e_in = γ_in • (X u_in).1 + (1 - γ_in) • (X (u 0)).1) →
        (∃ γ_out ∈ Set.Ioo (0 : ℝ) 1,
          plLevelPt X t e_out = γ_out • (X u_out).1 + (1 - γ_out) • (X (u (M_s - 1))).1) →
        PLLinkIsotopic (c2AssembleLink X R_mid e_in e_out extCycs t ((List.range M_s).map q)) P_base := by
    intro t M_s u_in u_out u q β htabs hMs_lo _hMs_hi hEmb_init hq_ball hβ
      hu_in_ne hu_out_ne hu_inj hu_sep hTri_in hTri_mid hTri_out hA_conv hB_conv
    by_cases hMs1 : M_s = 1
    · subst hMs1
      have hmap1 : (List.range 1).map q = [q 0] := rfl
      rw [hmap1]
      exact hPertAt t htabs (q 0) (hq_ball 0 zero_lt_one).2
    · have hMs : 2 ≤ M_s := by omega
      let R_cur : List R3 := R_mid.map (plLevelPt X t)
      let A_cur : R3 := plLevelPt X t e_in
      let B_cur : R3 := plLevelPt X t e_out
      let ext_cur : List (List R3) := extCycs.map (fun cyc => cyc.map (plLevelPt X t))
      let K : ℕ := R_cur.length
      let ch : List R3 := [B_cur] ++ R_cur ++ [A_cur]

      have hClr_cur := hClr R_cur A_cur B_cur ext_cur
        (by simp [R_cur])
        (by
          intro i hi
          have hi' : i < R_mid.length := by simpa using hi
          have hi_c : i < R_cur.length := by simp [R_cur, hi']
          rw [List.getD_eq_getElem _ 0 hi_c, List.getD_eq_getElem _ 0 hi,
            List.getElem_map, List.getElem_map]
          have hmem : R_mid[i]'hi' ∈ extList :=
            List.mem_append_left _ (List.mem_append_left _ (List.getElem_mem hi'))
          exact lt_of_lt_of_le (hExtEdgeAt t htabs _ hmem).1 hr₀_clr)
        (by
          have hmem : e_in ∈ extList :=
            List.mem_append_left _ (List.mem_append_right _ (by simp))
          exact lt_of_lt_of_le (hExtEdgeAt t htabs e_in hmem).1 hr₀_clr)
        (by
          have hmem : e_out ∈ extList :=
            List.mem_append_left _ (List.mem_append_right _ (by simp))
          exact lt_of_lt_of_le (hExtEdgeAt t htabs e_out hmem).1 hr₀_clr)
        (by simp [ext_cur])
        (by
          intro c hc
          have hc' : c < extCycs.length := by simpa using hc
          simp [ext_cur, hc'])
        (by
          intro c hc k hk
          have hc' : c < extCycs.length := by simpa using hc
          have hk' : k < (extCycs[c]'hc').length := by
            simpa [List.getD_eq_getElem, hc'] using hk
          have hce : c < ext_cur.length := by simp [ext_cur, hc']
          rw [List.getD_eq_getElem ext_cur [] hce, List.getD_eq_getElem _ [] hc,
            List.getElem_map, List.getElem_map]
          have hke1 : k < ((extCycs[c]'hc').map (plLevelPt X t)).length := by simp [hk']
          have hke2 : k < ((extCycs[c]'hc').map (plLevelPt X t_star)).length := by simp [hk']
          rw [List.getD_eq_getElem _ 0 hke1, List.getD_eq_getElem _ 0 hke2,
            List.getElem_map, List.getElem_map]
          have hmem : (extCycs[c]'hc')[k]'hk' ∈ extList :=
            List.mem_append_right _
              (List.mem_flatMap.mpr ⟨extCycs[c]'hc', List.getElem_mem hc', List.getElem_mem hk'⟩)
          exact lt_of_lt_of_le (hExtEdgeAt t htabs _ hmem).1 hr₀_clr)

      have hV_ball : ‖V_star - V_star‖ < r_clr := by simpa using hr_clr

      obtain ⟨γ_in, ⟨hγ_in0, hγ_in1⟩, hA_eq⟩ := hA_conv
      obtain ⟨γ_out, ⟨hγ_out0, hγ_out1⟩, hB_eq⟩ := hB_conv
      have hA_on : OnStar u_in (u 0) 0 γ_in (1 - γ_in) A_cur := by
        refine ⟨le_rfl, le_of_lt hγ_in0, by linarith, by ring, ?_⟩
        change plLevelPt X t e_in = _
        rw [hA_eq]; simp
      have hB_on : OnStar (u (M_s - 1)) u_out 0 (1 - γ_out) γ_out B_cur := by
        refine ⟨le_rfl, by linarith, le_of_lt hγ_out0, by ring, ?_⟩
        change plLevelPt X t e_out = _
        rw [hB_eq]; simp; abel
      have hV_on : ∀ a b : ℕ, OnStar a b 1 0 0 V_star :=
        fun a b => ⟨zero_le_one, le_rfl, le_rfl, by ring, by simp⟩
      have hqL_on : ∀ (m b : ℕ), m < M_s → OnStar (u m) b (1 - β m) (β m) 0 (q m) := by
        intro m b hm
        obtain ⟨⟨hb0, hb1⟩, hqm⟩ := hβ m hm
        exact ⟨by linarith, le_of_lt hb0, le_rfl, by ring, by rw [hqm]; simp⟩
      have hqR_on : ∀ (a m : ℕ), m < M_s → OnStar a (u m) (1 - β m) 0 (β m) (q m) := by
        intro a m hm
        obtain ⟨⟨hb0, hb1⟩, hqm⟩ := hβ m hm
        exact ⟨by linarith, le_rfl, le_of_lt hb0, by ring, by rw [hqm]; simp⟩

      
      have h0_lt : 0 < M_s := by omega
      have h1_lt : 1 < M_s := by omega
      have hTri01 : StarSpan (u 0) (u 1) := hTri_mid 0 hMs
      have hv_u0 : v₀ ≠ u 0 := (hu_sep 0 h0_lt).1.symm
      have hv_u1 : v₀ ≠ u 1 := (hu_sep 1 h1_lt).1.symm
      have hu01_ne : u 0 ≠ u 1 := fun h => by have := hu_inj 0 h0_lt 1 h1_lt h; omega
      obtain ⟨⟨hβ0_pos, hβ0_lt⟩, _⟩ := hβ 0 h0_lt
      obtain ⟨⟨hβ1_pos, hβ1_lt⟩, _⟩ := hβ 1 h1_lt

      let N_vec : R3 := BraidClosure.mkR3 (-(q 1 1 - q 0 1)) (q 1 0 - q 0 0) 0
      have hN_orth : inner ℝ N_vec (q 1 - q 0) = 0 := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        simp [N_vec, BraidClosure.mkR3]
        ring
      have hN_sep : inner ℝ N_vec (V_star - q 0) ≠ 0 := by
        intro hzero
        rw [PiLp.inner_apply, Fin.sum_univ_three] at hzero
        simp only [N_vec, BraidClosure.mkR3, Fin.isValue, Fin.val_zero, ↓reduceIte,
          PiLp.sub_apply, RCLike.inner_apply, conj_trivial, Fin.val_one, one_ne_zero,
          Fin.val_two, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, mul_zero, add_zero] at hzero
        set dx : ℝ := q 1 0 - q 0 0
        set dy : ℝ := q 1 1 - q 0 1
        set vx : ℝ := V_star 0 - q 0 0
        set vy : ℝ := V_star 1 - q 0 1
        have hdet : dx * vy - dy * vx = 0 := by linarith
        set D : ℝ := dx ^ 2 + dy ^ 2
        have hD_pos : 0 < D := by
          by_contra hD_le
          have hdx0 : dx = 0 := by dsimp [D] at hD_le; nlinarith [sq_nonneg dx, sq_nonneg dy]
          have hdy0 : dy = 0 := by dsimp [D] at hD_le; nlinarith [sq_nonneg dx, sq_nonneg dy]
          have hxy01 : projXY (q 0) = projXY (q 1) := by
            unfold projXY
            ext <;> dsimp [dx, dy] at hdx0 hdy0 <;> linarith
          have hwt := star_weight_eq hTri01 hv_u0 hv_u1 hu01_ne (hqL_on 0 (u 1) h0_lt)
            hTri01 hv_u0 hv_u1 hu01_ne (hqR_on (u 0) 1 h1_lt) hxy01 (u 0)
          simp only [hv_u0.symm, ↓reduceIte, hu01_ne, zero_add, add_zero] at hwt
          linarith
        have hD_ne : D ≠ 0 := ne_of_gt hD_pos
        let s : ℝ := (dx * vx + dy * vy) / D
        have hsD : s * D = dx * vx + dy * vy := div_mul_cancel₀ _ hD_ne
        have hsx : (1 - s) * q 0 0 + s * q 1 0 = V_star 0 := by
          have hmul : (s * dx - vx) * D = 0 := by
            calc (s * dx - vx) * D = (s * D) * dx - vx * D := by ring
              _ = (dx * vx + dy * vy) * dx - vx * (dx ^ 2 + dy ^ 2) := by rw [hsD]
              _ = dy * (dx * vy - dy * vx) := by ring
              _ = 0 := by rw [hdet, mul_zero]
          have hsub0 : s * dx - vx = 0 := (mul_eq_zero.mp hmul).resolve_right hD_ne
          dsimp [dx, vx] at hsub0
          linarith
        have hsy : (1 - s) * q 0 1 + s * q 1 1 = V_star 1 := by
          have hmul : (s * dy - vy) * D = 0 := by
            calc (s * dy - vy) * D = (s * D) * dy - vy * D := by ring
              _ = (dx * vx + dy * vy) * dy - vy * (dx ^ 2 + dy ^ 2) := by rw [hsD]
              _ = -dx * (dx * vy - dy * vx) := by ring
              _ = 0 := by rw [hdet, mul_zero]
          have hsub0 : s * dy - vy = 0 := (mul_eq_zero.mp hmul).resolve_right hD_ne
          dsimp [dy, vy] at hsub0
          linarith
        by_cases hs_lo : s < 0
        · let θ : ℝ := 1 / (1 - s)
          have h1s_pos : 0 < 1 - s := by linarith
          have hθ_pos : 0 < θ := div_pos zero_lt_one h1s_pos
          have hθ_lt : θ < 1 := (div_lt_one h1s_pos).mpr (by linarith)
          have hθ_mul : θ * (1 - s) = 1 := one_div_mul_cancel (ne_of_gt h1s_pos)
          have h1θ : -θ * s = 1 - θ := by
            calc -θ * s = θ * (1 - s) - θ := by ring
              _ = 1 - θ := by rw [hθ_mul]
          have hxy : projXY (q 0) = projXY (θ • V_star + (1 - θ) • q 1) := by
            unfold projXY
            ext <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            · calc q 0 0 = (θ * (1 - s)) * q 0 0 := by rw [hθ_mul, one_mul]
                _ = θ * ((1 - s) * q 0 0 + s * q 1 0) + (-θ * s) * q 1 0 := by ring
                _ = θ * V_star 0 + (1 - θ) * q 1 0 := by rw [hsx, h1θ]
            · calc q 0 1 = (θ * (1 - s)) * q 0 1 := by rw [hθ_mul, one_mul]
                _ = θ * ((1 - s) * q 0 1 + s * q 1 1) + (-θ * s) * q 1 1 := by ring
                _ = θ * V_star 1 + (1 - θ) * q 1 1 := by rw [hsy, h1θ]
          have hcomb := onStar_seg (s := 1 - θ) (x := θ • V_star + (1 - θ) • q 1)
            (hV_on (u 0) (u 1)) (hqR_on (u 0) 1 h1_lt)
            (by linarith) (by linarith) (by module)
          have hwt := star_weight_eq hTri01 hv_u0 hv_u1 hu01_ne (hqL_on 0 (u 1) h0_lt)
            hTri01 hv_u0 hv_u1 hu01_ne hcomb hxy (u 0)
          simp only [hv_u0.symm, ↓reduceIte, hu01_ne, zero_add, add_zero, mul_zero] at hwt
          linarith
        · by_cases hs_hi : 1 < s
          · let θ : ℝ := 1 / s
            have hs_pos : 0 < s := by linarith
            have hθ_pos : 0 < θ := div_pos zero_lt_one hs_pos
            have hθ_lt : θ < 1 := (div_lt_one hs_pos).mpr hs_hi
            have hθ_mul : θ * s = 1 := one_div_mul_cancel (ne_of_gt hs_pos)
            have h1θ : θ * (s - 1) = 1 - θ := by
              calc θ * (s - 1) = θ * s - θ := by ring
                _ = 1 - θ := by rw [hθ_mul]
            have hxy : projXY (q 1) = projXY (θ • V_star + (1 - θ) • q 0) := by
              unfold projXY
              ext <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
              · calc q 1 0 = (θ * s) * q 1 0 := by rw [hθ_mul, one_mul]
                  _ = θ * ((1 - s) * q 0 0 + s * q 1 0) + (θ * (s - 1)) * q 0 0 := by ring
                  _ = θ * V_star 0 + (1 - θ) * q 0 0 := by rw [hsx, h1θ]
              · calc q 1 1 = (θ * s) * q 1 1 := by rw [hθ_mul, one_mul]
                  _ = θ * ((1 - s) * q 0 1 + s * q 1 1) + (θ * (s - 1)) * q 0 1 := by ring
                  _ = θ * V_star 1 + (1 - θ) * q 0 1 := by rw [hsy, h1θ]
            have hcomb := onStar_seg (s := 1 - θ) (x := θ • V_star + (1 - θ) • q 0)
              (hV_on (u 0) (u 1)) (hqL_on 0 (u 1) h0_lt)
              (by linarith) (by linarith) (by module)
            have hwt := star_weight_eq hTri01 hv_u0 hv_u1 hu01_ne (hqR_on (u 0) 1 h1_lt)
              hTri01 hv_u0 hv_u1 hu01_ne hcomb hxy (u 1)
            simp only [hv_u1.symm, ↓reduceIte, Ne.symm hu01_ne, zero_add, add_zero, mul_zero] at hwt
            linarith
          · have hs0 : 0 ≤ s := le_of_not_gt hs_lo
            have hs1 : s ≤ 1 := le_of_not_gt hs_hi
            have hxy : projXY V_star = projXY ((1 - s) • q 0 + s • q 1) := by
              unfold projXY
              ext <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
              · exact hsx.symm
              · exact hsy.symm
            have hcomb := onStar_seg (hqL_on 0 (u 1) h0_lt) (hqR_on (u 0) 1 h1_lt) hs0 hs1 rfl
            have hwt0 := star_weight_eq hTri01 hv_u0 hv_u1 hu01_ne (hV_on (u 0) (u 1))
              hTri01 hv_u0 hv_u1 hu01_ne hcomb hxy (u 0)
            have hwt1 := star_weight_eq hTri01 hv_u0 hv_u1 hu01_ne (hV_on (u 0) (u 1))
              hTri01 hv_u0 hv_u1 hu01_ne hcomb hxy (u 1)
            simp only [hv_u0.symm, hv_u1.symm, ↓reduceIte, hu01_ne, Ne.symm hu01_ne,
              zero_add, add_zero, mul_zero] at hwt0 hwt1
            nlinarith

      
      have hNe_Vm : ∀ m, m + 1 < M_s → V_star ≠ q (m + 1) := by
        intro m hm heq
        have hm0 : m < M_s := by omega
        have hm1 : m + 1 < M_s := hm
        have hne_mm1 : u m ≠ u (m + 1) := fun h => by have := hu_inj m hm0 (m + 1) hm1 h; omega
        obtain ⟨⟨hβm1, _⟩, _⟩ := hβ (m + 1) hm1
        have hwt := star_weight_eq (hTri_mid m hm) (hu_sep m hm0).1.symm (hu_sep (m + 1) hm1).1.symm
          hne_mm1 (hV_on (u m) (u (m + 1)))
          (hTri_mid m hm) (hu_sep m hm0).1.symm (hu_sep (m + 1) hm1).1.symm
          hne_mm1 (hqR_on (u m) (m + 1) hm1) (congrArg projXY heq) v₀
        simp only [↓reduceIte, (hu_sep m hm0).1.symm, (hu_sep (m + 1) hm1).1.symm, add_zero] at hwt
        linarith
      have hNe_AV : A_cur ≠ V_star := by
        intro heq
        have hwt := star_weight_eq hTri_in hu_in_ne.symm hv_u0 (hu_sep 0 h0_lt).2.1.symm hA_on
          hTri_in hu_in_ne.symm hv_u0 (hu_sep 0 h0_lt).2.1.symm (hV_on u_in (u 0))
          (congrArg projXY heq) v₀
        simp only [↓reduceIte, hu_in_ne.symm, hv_u0, add_zero] at hwt
        linarith
      have hNe_VB : V_star ≠ B_cur := by
        intro heq
        have hlast : M_s - 1 < M_s := by omega
        have hwt := star_weight_eq hTri_out (hu_sep _ hlast).1.symm hu_out_ne.symm
          (hu_sep _ hlast).2.2 (hV_on (u (M_s - 1)) u_out)
          hTri_out (hu_sep _ hlast).1.symm hu_out_ne.symm (hu_sep _ hlast).2.2 hB_on
          (congrArg projXY heq) v₀
        simp only [↓reduceIte, (hu_sep _ hlast).1.symm, hu_out_ne.symm, add_zero] at hwt
        linarith

      
      have hlast_lt : M_s - 1 < M_s := by omega
      have hv_in : v₀ ≠ u_in := hu_in_ne.symm
      have hv_out : v₀ ≠ u_out := hu_out_ne.symm
      have hv_last : v₀ ≠ u (M_s - 1) := (hu_sep (M_s - 1) hlast_lt).1.symm
      have hin_u0 : u_in ≠ u 0 := (hu_sep 0 h0_lt).2.1.symm
      have hlast_out : u (M_s - 1) ≠ u_out := (hu_sep (M_s - 1) hlast_lt).2.2

      have hExp_prev : segment ℝ A_cur (q 0) ∩
          convexHull ℝ ({q 0, V_star, q 1} : Set R3) ⊆ {q 0} := by
        rintro x ⟨hx_seg, hx_hull⟩
        obtain ⟨s, hs0, hs1, hxs, d₀, d₁, d₂, hwt⟩ :=
          seg_hull_weight hTri_in hv_in hv_u0 hin_u0 hA_on (hqR_on u_in 0 h0_lt)
            hTri01 hv_u0 hv_u1 hu01_ne (hqL_on 0 (u 1) h0_lt) (hV_on (u 0) (u 1))
            (hqR_on (u 0) 1 h1_lt) hx_seg hx_hull
        have hz := hwt u_in
        have hu1_in : u_in ≠ u 1 := (hu_sep 1 h1_lt).2.1.symm
        simp only [hu_in_ne, ↓reduceIte, hin_u0, hu1_in, zero_add, add_zero, mul_zero] at hz
        have hs_eq1 : s = 1 := by nlinarith
        rw [Set.mem_singleton_iff, ← hxs, hs_eq1]
        simp

      have hExp_next : segment ℝ (q 1) (if 2 < M_s then q 2 else B_cur) ∩
          convexHull ℝ ({q 0, V_star, q 1} : Set R3) ⊆ {q 1} := by
        rintro x ⟨hx_seg, hx_hull⟩
        split_ifs at hx_seg with h2
        · have hv_u2 : v₀ ≠ u 2 := (hu_sep 2 h2).1.symm
          have hu12 : u 1 ≠ u 2 := fun h => by have := hu_inj 1 h1_lt 2 h2 h; omega
          have hu20 : u 2 ≠ u 0 := fun h => by have := hu_inj 2 h2 0 h0_lt h; omega
          obtain ⟨⟨hβ2_pos, _⟩, _⟩ := hβ 2 h2
          obtain ⟨s, hs0, hs1, hxs, d₀, d₁, d₂, hwt⟩ :=
            seg_hull_weight (hTri_mid 1 h2) hv_u1 hv_u2 hu12
              (hqL_on 1 (u 2) h1_lt) (hqR_on (u 1) 2 h2)
              hTri01 hv_u0 hv_u1 hu01_ne (hqL_on 0 (u 1) h0_lt) (hV_on (u 0) (u 1))
              (hqR_on (u 0) 1 h1_lt) hx_seg hx_hull
          have hz := hwt (u 2)
          simp only [hv_u2.symm, ↓reduceIte, hu12.symm, hu20, zero_add, add_zero, mul_zero] at hz
          have hs_eq0 : s = 0 := by nlinarith
          rw [Set.mem_singleton_iff, ← hxs, hs_eq0]
          simp
        · have hMs2 : M_s - 1 = 1 := by omega
          have hTri_out1 : StarSpan (u 1) u_out := by rwa [hMs2] at hTri_out
          have hB_on1 : OnStar (u 1) u_out 0 (1 - γ_out) γ_out B_cur := by rwa [hMs2] at hB_on
          have h1_out : u 1 ≠ u_out := (hu_sep 1 h1_lt).2.2
          obtain ⟨s, hs0, hs1, hxs, d₀, d₁, d₂, hwt⟩ :=
            seg_hull_weight hTri_out1 hv_u1 hv_out h1_out (hqL_on 1 u_out h1_lt) hB_on1
              hTri01 hv_u0 hv_u1 hu01_ne (hqL_on 0 (u 1) h0_lt) (hV_on (u 0) (u 1))
              (hqR_on (u 0) 1 h1_lt) hx_seg hx_hull
          have hz := hwt u_out
          have hout0 : u_out ≠ u 0 := (hu_sep 0 h0_lt).2.2.symm
          have hout1 : u_out ≠ u 1 := h1_out.symm
          simp only [hu_out_ne, ↓reduceIte, hout1, hout0,
            zero_add, add_zero, mul_zero] at hz
          have hs_eq0 : s = 0 := by nlinarith
          rw [Set.mem_singleton_iff, ← hxs, hs_eq0]
          simp

      have hExp_spoke : ∀ k, 2 ≤ k → k + 1 < M_s →
          Disjoint (segment ℝ (q k) (q (k + 1)))
            (convexHull ℝ ({q 0, V_star, q 1} : Set R3)) := by
        intro k hk2 hk1
        rw [Set.disjoint_left]
        intro x hx_seg hx_hull
        have hk0 : k < M_s := by omega
        have hv_uk : v₀ ≠ u k := (hu_sep k hk0).1.symm
        have hv_uk1 : v₀ ≠ u (k + 1) := (hu_sep (k + 1) hk1).1.symm
        have huk_k1 : u k ≠ u (k + 1) := fun h => by have := hu_inj k hk0 (k + 1) hk1 h; omega
        have huk0 : u k ≠ u 0 := fun h => by have := hu_inj k hk0 0 h0_lt h; omega
        have huk1 : u k ≠ u 1 := fun h => by have := hu_inj k hk0 1 h1_lt h; omega
        have huk1_0 : u (k + 1) ≠ u 0 := fun h => by have := hu_inj (k + 1) hk1 0 h0_lt h; omega
        have huk1_1 : u (k + 1) ≠ u 1 := fun h => by have := hu_inj (k + 1) hk1 1 h1_lt h; omega
        obtain ⟨⟨hβk_pos, _⟩, _⟩ := hβ k hk0
        obtain ⟨⟨hβk1_pos, _⟩, _⟩ := hβ (k + 1) hk1
        obtain ⟨s, hs0, hs1, _, d₀, d₁, d₂, hwt⟩ :=
          seg_hull_weight (hTri_mid k hk1) hv_uk hv_uk1 huk_k1
            (hqL_on k (u (k + 1)) hk0) (hqR_on (u k) (k + 1) hk1)
            hTri01 hv_u0 hv_u1 hu01_ne (hqL_on 0 (u 1) h0_lt) (hV_on (u 0) (u 1))
            (hqR_on (u 0) 1 h1_lt) hx_seg hx_hull
        have hz1 := hwt (u k)
        have hz2 := hwt (u (k + 1))
        simp only [hv_uk.symm, hv_uk1.symm, ↓reduceIte, huk_k1, huk_k1.symm,
          huk0, huk1, huk1_0, huk1_1, zero_add, add_zero, mul_zero] at hz1 hz2
        nlinarith

      have hExp_out : 3 ≤ M_s →
          Disjoint (segment ℝ (q (M_s - 1)) B_cur)
            (convexHull ℝ ({q 0, V_star, q 1} : Set R3)) := by
        intro hMs3
        rw [Set.disjoint_left]
        intro x hx_seg hx_hull
        have hlast0 : u (M_s - 1) ≠ u 0 := fun h => by
          have := hu_inj (M_s - 1) hlast_lt 0 h0_lt h; omega
        have hlast1 : u (M_s - 1) ≠ u 1 := fun h => by
          have := hu_inj (M_s - 1) hlast_lt 1 h1_lt h; omega
        obtain ⟨⟨hβl_pos, _⟩, _⟩ := hβ (M_s - 1) hlast_lt
        obtain ⟨s, hs0, hs1, _, d₀, d₁, d₂, hwt⟩ :=
          seg_hull_weight hTri_out hv_last hv_out hlast_out
            (hqL_on (M_s - 1) u_out hlast_lt) hB_on
            hTri01 hv_u0 hv_u1 hu01_ne (hqL_on 0 (u 1) h0_lt) (hV_on (u 0) (u 1))
            (hqR_on (u 0) 1 h1_lt) hx_seg hx_hull
        have hz := hwt (u (M_s - 1))
        simp only [hv_last.symm, ↓reduceIte, hlast_out, hlast0, hlast1, zero_add, add_zero] at hz
        exact convex_pos_ne_zero hs0 hs1 hβl_pos (by linarith) hz

      have hMidGeo : ∀ m, 1 ≤ m → m + 1 < M_s →
          Disjoint (segment ℝ A_cur (q 0)) (convexHull ℝ ({V_star, q m, q (m + 1)} : Set R3)) ∧
          segment ℝ (q 0) V_star ∩ convexHull ℝ ({V_star, q m, q (m + 1)} : Set R3) ⊆ {V_star} ∧
          segment ℝ (q (m + 1)) (if m + 2 < M_s then q (m + 2) else B_cur) ∩
            convexHull ℝ ({V_star, q m, q (m + 1)} : Set R3) ⊆ {q (m + 1)} ∧
          (∀ k, m + 2 ≤ k → k + 1 < M_s →
            Disjoint (segment ℝ (q k) (q (k + 1)))
              (convexHull ℝ ({V_star, q m, q (m + 1)} : Set R3))) ∧
          (m + 2 < M_s →
            Disjoint (segment ℝ (q (M_s - 1)) B_cur)
              (convexHull ℝ ({V_star, q m, q (m + 1)} : Set R3))) := by
        intro m hm_lo hm1
        have hm0 : m < M_s := by omega
        have hv_um : v₀ ≠ u m := (hu_sep m hm0).1.symm
        have hv_um1 : v₀ ≠ u (m + 1) := (hu_sep (m + 1) hm1).1.symm
        have hum_m1 : u m ≠ u (m + 1) := fun h => by have := hu_inj m hm0 (m + 1) hm1 h; omega
        have hu0_m : u 0 ≠ u m := fun h => by have := hu_inj 0 h0_lt m hm0 h; omega
        have hu0_m1 : u 0 ≠ u (m + 1) := fun h => by have := hu_inj 0 h0_lt (m + 1) hm1 h; omega
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [Set.disjoint_left]
          intro x hx_seg hx_hull
          obtain ⟨s, hs0, hs1, _, d₀, d₁, d₂, hwt⟩ :=
            seg_hull_weight hTri_in hv_in hv_u0 hin_u0 hA_on (hqR_on u_in 0 h0_lt)
              (hTri_mid m hm1) hv_um hv_um1 hum_m1
              (hV_on (u m) (u (m + 1))) (hqL_on m (u (m + 1)) hm0) (hqR_on (u m) (m + 1) hm1)
              hx_seg hx_hull
          have hz := hwt (u 0)
          simp only [hv_u0.symm, ↓reduceIte, hin_u0.symm, hu0_m, hu0_m1, zero_add, add_zero] at hz
          exact convex_pos_ne_zero hs0 hs1 (by linarith) hβ0_pos hz
        · rintro x ⟨hx_seg, hx_hull⟩
          obtain ⟨s, hs0, hs1, hxs, d₀, d₁, d₂, hwt⟩ :=
            seg_hull_weight hTri_in hv_in hv_u0 hin_u0 (hqR_on u_in 0 h0_lt) (hV_on u_in (u 0))
              (hTri_mid m hm1) hv_um hv_um1 hum_m1
              (hV_on (u m) (u (m + 1))) (hqL_on m (u (m + 1)) hm0) (hqR_on (u m) (m + 1) hm1)
              hx_seg hx_hull
          have hz := hwt (u 0)
          simp only [hv_u0.symm, ↓reduceIte, hin_u0.symm, hu0_m, hu0_m1,
            zero_add, add_zero, mul_zero] at hz
          have hs_eq1 : s = 1 := by nlinarith
          rw [Set.mem_singleton_iff, ← hxs, hs_eq1]
          simp
        · rintro x ⟨hx_seg, hx_hull⟩
          split_ifs at hx_seg with hm2
          · have hv_um2 : v₀ ≠ u (m + 2) := (hu_sep (m + 2) hm2).1.symm
            have hum1_2 : u (m + 1) ≠ u (m + 2) := fun h => by
              have := hu_inj (m + 1) hm1 (m + 2) hm2 h; omega
            have hum2_m : u (m + 2) ≠ u m := fun h => by
              have := hu_inj (m + 2) hm2 m hm0 h; omega
            obtain ⟨⟨hβm2_pos, _⟩, _⟩ := hβ (m + 2) hm2
            obtain ⟨s, hs0, hs1, hxs, d₀, d₁, d₂, hwt⟩ :=
              seg_hull_weight (hTri_mid (m + 1) hm2) hv_um1 hv_um2 hum1_2
                (hqL_on (m + 1) (u (m + 2)) hm1) (hqR_on (u (m + 1)) (m + 2) hm2)
                (hTri_mid m hm1) hv_um hv_um1 hum_m1
                (hV_on (u m) (u (m + 1))) (hqL_on m (u (m + 1)) hm0) (hqR_on (u m) (m + 1) hm1)
                hx_seg hx_hull
            have hz := hwt (u (m + 2))
            simp only [hv_um2.symm, ↓reduceIte, hum1_2.symm, hum2_m,
              zero_add, add_zero, mul_zero] at hz
            have hs_eq0 : s = 0 := by nlinarith
            rw [Set.mem_singleton_iff, ← hxs, hs_eq0]
            simp
          · have hm_last : M_s - 1 = m + 1 := by omega
            have hTri_out_m : StarSpan (u (m + 1)) u_out := by rwa [hm_last] at hTri_out
            have hB_on_m : OnStar (u (m + 1)) u_out 0 (1 - γ_out) γ_out B_cur := by
              rwa [hm_last] at hB_on
            have hm1_out : u (m + 1) ≠ u_out := (hu_sep (m + 1) hm1).2.2
            obtain ⟨s, hs0, hs1, hxs, d₀, d₁, d₂, hwt⟩ :=
              seg_hull_weight hTri_out_m hv_um1 hv_out hm1_out
                (hqL_on (m + 1) u_out hm1) hB_on_m
                (hTri_mid m hm1) hv_um hv_um1 hum_m1
                (hV_on (u m) (u (m + 1))) (hqL_on m (u (m + 1)) hm0) (hqR_on (u m) (m + 1) hm1)
                hx_seg hx_hull
            have hz := hwt u_out
            have hout_m : u_out ≠ u m := (hu_sep m hm0).2.2.symm
            have hout_m1 : u_out ≠ u (m + 1) := hm1_out.symm
            simp only [hu_out_ne, ↓reduceIte, hout_m1, hout_m,
              zero_add, add_zero, mul_zero] at hz
            have hs_eq0 : s = 0 := by nlinarith
            rw [Set.mem_singleton_iff, ← hxs, hs_eq0]
            simp
        · intro k hmk hk1
          rw [Set.disjoint_left]
          intro x hx_seg hx_hull
          have hk0 : k < M_s := by omega
          have hv_uk : v₀ ≠ u k := (hu_sep k hk0).1.symm
          have hv_uk1 : v₀ ≠ u (k + 1) := (hu_sep (k + 1) hk1).1.symm
          have huk_k1 : u k ≠ u (k + 1) := fun h => by have := hu_inj k hk0 (k + 1) hk1 h; omega
          have huk_m : u k ≠ u m := fun h => by have := hu_inj k hk0 m hm0 h; omega
          have huk_m1 : u k ≠ u (m + 1) := fun h => by have := hu_inj k hk0 (m + 1) hm1 h; omega
          have huk1_m : u (k + 1) ≠ u m := fun h => by have := hu_inj (k + 1) hk1 m hm0 h; omega
          have huk1_m1 : u (k + 1) ≠ u (m + 1) := fun h => by
            have := hu_inj (k + 1) hk1 (m + 1) hm1 h; omega
          obtain ⟨⟨hβk_pos, _⟩, _⟩ := hβ k hk0
          obtain ⟨⟨hβk1_pos, _⟩, _⟩ := hβ (k + 1) hk1
          obtain ⟨s, hs0, hs1, _, d₀, d₁, d₂, hwt⟩ :=
            seg_hull_weight (hTri_mid k hk1) hv_uk hv_uk1 huk_k1
              (hqL_on k (u (k + 1)) hk0) (hqR_on (u k) (k + 1) hk1)
              (hTri_mid m hm1) hv_um hv_um1 hum_m1
              (hV_on (u m) (u (m + 1))) (hqL_on m (u (m + 1)) hm0) (hqR_on (u m) (m + 1) hm1)
              hx_seg hx_hull
          have hz1 := hwt (u k)
          have hz2 := hwt (u (k + 1))
          simp only [hv_uk.symm, hv_uk1.symm, ↓reduceIte, huk_k1, huk_k1.symm,
            huk_m, huk_m1, huk1_m, huk1_m1, zero_add, add_zero, mul_zero] at hz1 hz2
          nlinarith
        · intro hm2
          rw [Set.disjoint_left]
          intro x hx_seg hx_hull
          have hlast_m : u (M_s - 1) ≠ u m := fun h => by
            have := hu_inj (M_s - 1) hlast_lt m hm0 h; omega
          have hlast_m1 : u (M_s - 1) ≠ u (m + 1) := fun h => by
            have := hu_inj (M_s - 1) hlast_lt (m + 1) hm1 h; omega
          obtain ⟨⟨hβl_pos, _⟩, _⟩ := hβ (M_s - 1) hlast_lt
          obtain ⟨s, hs0, hs1, _, d₀, d₁, d₂, hwt⟩ :=
            seg_hull_weight hTri_out hv_last hv_out hlast_out
              (hqL_on (M_s - 1) u_out hlast_lt) hB_on
              (hTri_mid m hm1) hv_um hv_um1 hum_m1
              (hV_on (u m) (u (m + 1))) (hqL_on m (u (m + 1)) hm0) (hqR_on (u m) (m + 1) hm1)
              hx_seg hx_hull
          have hz := hwt (u (M_s - 1))
          simp only [hv_last.symm, ↓reduceIte, hlast_out, hlast_m, hlast_m1,
            zero_add, add_zero] at hz
          exact convex_pos_ne_zero hs0 hs1 hβl_pos (by linarith) hz

      have hLeft_next : segment ℝ V_star (q (M_s - 1)) ∩
          convexHull ℝ ({A_cur, q 0, V_star} : Set R3) ⊆ {V_star} := by
        rintro x ⟨hx_seg, hx_hull⟩
        have hlast_0 : u (M_s - 1) ≠ u 0 := fun h => by
          have := hu_inj (M_s - 1) hlast_lt 0 h0_lt h; omega
        have hlast_in : u (M_s - 1) ≠ u_in := (hu_sep (M_s - 1) hlast_lt).2.1
        obtain ⟨⟨hβl_pos, _⟩, _⟩ := hβ (M_s - 1) hlast_lt
        obtain ⟨s, hs0, hs1, hxs, d₀, d₁, d₂, hwt⟩ :=
          seg_hull_weight hTri_out hv_last hv_out hlast_out
            (hV_on (u (M_s - 1)) u_out) (hqL_on (M_s - 1) u_out hlast_lt)
            hTri_in hv_in hv_u0 hin_u0 hA_on (hqR_on u_in 0 h0_lt) (hV_on u_in (u 0))
            hx_seg hx_hull
        have hz := hwt (u (M_s - 1))
        simp only [hv_last.symm, ↓reduceIte, hlast_out, hlast_in, hlast_0,
          zero_add, add_zero, mul_zero] at hz
        have hs_eq0 : s = 0 := by nlinarith
        rw [Set.mem_singleton_iff, ← hxs, hs_eq0]
        simp

      have hLeft_out : Disjoint (segment ℝ (q (M_s - 1)) B_cur)
          (convexHull ℝ ({A_cur, q 0, V_star} : Set R3)) := by
        rw [Set.disjoint_left]
        intro x hx_seg hx_hull
        have hlast_0 : u (M_s - 1) ≠ u 0 := fun h => by
          have := hu_inj (M_s - 1) hlast_lt 0 h0_lt h; omega
        have hlast_in : u (M_s - 1) ≠ u_in := (hu_sep (M_s - 1) hlast_lt).2.1
        obtain ⟨⟨hβl_pos, _⟩, _⟩ := hβ (M_s - 1) hlast_lt
        obtain ⟨s, hs0, hs1, _, d₀, d₁, d₂, hwt⟩ :=
          seg_hull_weight hTri_out hv_last hv_out hlast_out
            (hqL_on (M_s - 1) u_out hlast_lt) hB_on
            hTri_in hv_in hv_u0 hin_u0 hA_on (hqR_on u_in 0 h0_lt) (hV_on u_in (u 0))
            hx_seg hx_hull
        have hz := hwt (u (M_s - 1))
        simp only [hv_last.symm, ↓reduceIte, hlast_out, hlast_in, hlast_0,
          zero_add, add_zero] at hz
        exact convex_pos_ne_zero hs0 hs1 hβl_pos (by linarith) hz

      have hRight_prev : segment ℝ A_cur V_star ∩
          convexHull ℝ ({V_star, q (M_s - 1), B_cur} : Set R3) ⊆ {V_star} := by
        rintro x ⟨hx_seg, hx_hull⟩
        have hu0_last : u 0 ≠ u (M_s - 1) := fun h => by
          have := hu_inj 0 h0_lt (M_s - 1) hlast_lt h; omega
        have hu0_out : u 0 ≠ u_out := (hu_sep 0 h0_lt).2.2
        obtain ⟨s, hs0, hs1, hxs, d₀, d₁, d₂, hwt⟩ :=
          seg_hull_weight hTri_in hv_in hv_u0 hin_u0 hA_on (hV_on u_in (u 0))
            hTri_out hv_last hv_out hlast_out
            (hV_on (u (M_s - 1)) u_out) (hqL_on (M_s - 1) u_out hlast_lt) hB_on
            hx_seg hx_hull
        have hz := hwt (u 0)
        simp only [hv_u0.symm, ↓reduceIte, hin_u0.symm, hu0_last, hu0_out,
          zero_add, add_zero, mul_zero] at hz
        have hs_eq1 : s = 1 := by nlinarith
        rw [Set.mem_singleton_iff, ← hxs, hs_eq1]
        simp

      
      have hch_0 : ch.getD 0 0 = B_cur := rfl
      have hch_mid : ∀ j (hj : j < K), ch.getD (j + 1) 0 = R_cur[j]'hj := by
        intro j hj
        change (R_cur ++ [A_cur]).getD j 0 = _
        have hj' : j < (R_cur ++ [A_cur]).length := by simp [K] at hj ⊢; omega
        rw [List.getD_eq_getElem _ 0 hj', List.getElem_append_left hj]
      have hch_last : ch.getD (K + 1) 0 = A_cur := by
        change (R_cur ++ [A_cur]).getD K 0 = A_cur
        have hK' : K < (R_cur ++ [A_cur]).length := by simp [K]
        rw [List.getD_eq_getElem _ 0 hK', List.getElem_append_right (le_refl K)]
        simp [K]

      let mkPoly (S : List R3) : List R3 := R_cur ++ [A_cur] ++ S ++ [B_cur]

      have mkPoly_len : ∀ S : List R3, (mkPoly S).length = K + S.length + 2 := by
        intro S; simp [mkPoly, K]; omega

      have mkPoly_at_R : ∀ (S : List R3) (k : ℕ) (hk : k < K) (hkP : k < (mkPoly S).length),
          (mkPoly S)[k]'hkP = ch.getD (k + 1) 0 := by
        intro S k hk hkP
        dsimp only [mkPoly]
        rw [List.getElem_append_left (by simp; dsimp [K] at hk; omega),
            List.getElem_append_left (by simp; dsimp [K] at hk; omega),
            List.getElem_append_left hk, hch_mid k hk]

      have mkPoly_at_A : ∀ (S : List R3) (hkP : K < (mkPoly S).length),
          (mkPoly S)[K]'hkP = A_cur := by
        intro S hkP
        dsimp only [mkPoly]
        rw [List.getElem_append_left (by simp [K]),
            List.getElem_append_left (by simp [K]),
            List.getElem_append_right (le_refl K)]
        simp [K]

      have mkPoly_at_S : ∀ (S : List R3) (j : ℕ) (hj : j < S.length)
          (hkP : K + 1 + j < (mkPoly S).length),
          (mkPoly S)[K + 1 + j]'hkP = S[j]'hj := by
        intro S j hj hkP
        dsimp only [mkPoly]
        rw [List.getElem_append_left (by simp [K]; omega),
            List.getElem_append_right (by simp [K])]
        congr 1
        simp [K]

      have mkPoly_at_B : ∀ (S : List R3) (hkP : K + 1 + S.length < (mkPoly S).length),
          (mkPoly S)[K + 1 + S.length]'hkP = B_cur := by
        intro S hkP
        dsimp only [mkPoly]
        rw [List.getElem_append_right (by simp [K]; omega)]
        simp

      have mkPoly_at_zero : ∀ (S : List R3), 1 ≤ S.length → ∀ h0 : 0 < (mkPoly S).length,
          (mkPoly S)[0]'h0 = ch.getD 1 0 := by
        intro S _ h0
        by_cases hK : 0 < K
        · exact mkPoly_at_R S 0 hK h0
        · have hK0 : K = 0 := by omega
          have hidx : (mkPoly S)[0]'h0 = (mkPoly S)[K]'(by omega) := by congr 1; omega
          rw [hidx, mkPoly_at_A S, ← hch_last, hK0]

      have mkPoly_edge_wrap : ∀ (S : List R3), 1 ≤ S.length →
          ∀ (k : ℕ) (hkP : k < (mkPoly S).length),
          k = K + 1 + S.length →
          (mkPoly S)[k]'hkP = ch.getD 0 0 ∧
          (mkPoly S)[(k + 1) % (mkPoly S).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hkP)) =
            ch.getD 1 0 := by
        intro S hS k hkP hk_eq
        refine ⟨?_, ?_⟩
        · subst hk_eq; rw [mkPoly_at_B S hkP, hch_0]
        · have hmod : (k + 1) % (mkPoly S).length = 0 := by
            have h1 : k + 1 = (mkPoly S).length := by rw [mkPoly_len]; omega
            simp [h1]
          have h0 : 0 < (mkPoly S).length := Nat.zero_lt_of_lt hkP
          conv_lhs => simp only [hmod]
          exact mkPoly_at_zero S hS h0

      have mkPoly_edge_R : ∀ (S : List R3), 1 ≤ S.length →
          ∀ (k : ℕ) (hk : k < K) (hkP : k < (mkPoly S).length),
          (mkPoly S)[k]'hkP = ch.getD (k + 1) 0 ∧
          (mkPoly S)[(k + 1) % (mkPoly S).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hkP)) =
            ch.getD (k + 2) 0 := by
        intro S _ k hk hkP
        refine ⟨mkPoly_at_R S k hk hkP, ?_⟩
        have hk1_lt : k + 1 < (mkPoly S).length := by rw [mkPoly_len]; omega
        have hmod : (k + 1) % (mkPoly S).length = k + 1 := Nat.mod_eq_of_lt hk1_lt
        conv_lhs => simp only [hmod]
        by_cases hk1K : k + 1 < K
        · exact mkPoly_at_R S (k + 1) hk1K hk1_lt
        · have hk1_eq : k + 1 = K := by omega
          have hidx : (mkPoly S)[k + 1]'hk1_lt = (mkPoly S)[K]'(by omega) := by congr 1
          have hk2_eq : k + 2 = K + 1 := by omega
          rw [hidx, mkPoly_at_A S, ← hch_last, hk2_eq]

      have mkPoly_edge_A : ∀ (S : List R3) (hS : 1 ≤ S.length)
          (k : ℕ) (hkP : k < (mkPoly S).length),
          k = K →
          (mkPoly S)[k]'hkP = A_cur ∧
          (mkPoly S)[(k + 1) % (mkPoly S).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hkP)) =
            S[0]'(by omega) := by
        intro S hS k hkP hk_eq
        subst hk_eq
        refine ⟨mkPoly_at_A S hkP, ?_⟩
        have hk1_lt : K + 1 < (mkPoly S).length := by rw [mkPoly_len]; omega
        have hmod : (K + 1) % (mkPoly S).length = K + 1 + 0 := Nat.mod_eq_of_lt hk1_lt
        conv_lhs => simp only [hmod]
        exact mkPoly_at_S S 0 (by omega) (by simpa using hk1_lt)

      have mkPoly_edge_S : ∀ (S : List R3) (j : ℕ) (hj1 : j + 1 < S.length)
          (k : ℕ) (hkP : k < (mkPoly S).length),
          k = K + 1 + j →
          (mkPoly S)[k]'hkP = S[j]'(by omega) ∧
          (mkPoly S)[(k + 1) % (mkPoly S).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hkP)) =
            S[j + 1]'hj1 := by
        intro S j hj1 k hkP hk_eq
        subst hk_eq
        refine ⟨mkPoly_at_S S j (by omega) hkP, ?_⟩
        have hk1_lt : K + 1 + j + 1 < (mkPoly S).length := by rw [mkPoly_len]; omega
        have hmod : (K + 1 + j + 1) % (mkPoly S).length = K + 1 + (j + 1) := by
          rw [Nat.mod_eq_of_lt hk1_lt]; omega
        conv_lhs => simp only [hmod]
        exact mkPoly_at_S S (j + 1) hj1 (by omega)

      have mkPoly_edge_lastS : ∀ (S : List R3) (hS : 1 ≤ S.length)
          (k : ℕ) (hkP : k < (mkPoly S).length),
          k = K + S.length →
          (mkPoly S)[k]'hkP = S[S.length - 1]'(by omega) ∧
          (mkPoly S)[(k + 1) % (mkPoly S).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hkP)) =
            B_cur := by
        intro S hS k hkP hk_eq
        subst hk_eq
        refine ⟨?_, ?_⟩
        · have hidx : K + S.length = K + 1 + (S.length - 1) := by omega
          conv_lhs => simp only [hidx]
          exact mkPoly_at_S S (S.length - 1) (by omega) (by omega)
        · have hk1_lt : K + S.length + 1 < (mkPoly S).length := by rw [mkPoly_len]; omega
          have hmod : (K + S.length + 1) % (mkPoly S).length = K + 1 + S.length := by
            rw [Nat.mod_eq_of_lt hk1_lt]; omega
          conv_lhs => simp only [hmod]
          exact mkPoly_at_B S (by omega)

      have ext_comp_disj : ∀ (P₀ : List R3) (T_set : Set R3),
          (∀ c : Fin ext_cur.length,
            Disjoint (plPolyImage (ext_cur[c.val]'c.isLt)) T_set) →
          ∀ j : Fin (P₀ :: ext_cur).length, j.val ≠ 0 →
            Disjoint (plPolyImage ((P₀ :: ext_cur)[j.val]'j.isLt)) T_set := by
        intro P₀ T_set hDisj ⟨j_val, hj_lt⟩ hj0
        cases j_val with
        | zero => exact absurd rfl hj0
        | succ d => exact hDisj ⟨d, Nat.lt_of_succ_lt_succ hj_lt⟩

      
      let S₀ : List R3 := (List.range M_s).map q
      let S_m_fn (m : ℕ) : List R3 :=
        [q 0, V_star] ++ (List.range (M_s - m)).map (fun j => q (m + j))
      let polys_init : List (List R3) := mkPoly S₀ :: ext_cur
      let polys_m (m : ℕ) : List (List R3) := mkPoly (S_m_fn m) :: ext_cur

      have hEmb0 : IsEmbeddedPolygonalLink polys_init := hEmb_init

      have hStep1 : IsEmbeddedPolygonalLink (polys_m 1) ∧ PLLinkIsotopic polys_init (polys_m 1) := by
        let tail₀ : List R3 := (List.range (M_s - 2)).map (fun j => q (2 + j))
        let L₁ : List R3 := R_cur ++ [A_cur]
        let L₂ : List R3 := tail₀ ++ [B_cur]
        have hS₀_split : S₀ = [q 0, q 1] ++ tail₀ := by
          dsimp only [S₀, tail₀]
          have hM_eq : M_s = 2 + (M_s - 2) := by omega
          conv_lhs => rw [hM_eq, List.range_add, List.map_append, List.map_map]
          rfl
        have hP₀_eq : mkPoly S₀ = L₁ ++ [q 0, q 1] ++ L₂ := by
          dsimp only [mkPoly, L₁, L₂]
          rw [hS₀_split]
          simp [List.append_assoc]
        have hS1_eq : L₁ ++ [q 0, V_star, q 1] ++ L₂ = mkPoly (S_m_fn 1) := by
          dsimp only [mkPoly, S_m_fn, L₁, L₂, tail₀]
          have hM1_eq : M_s - 1 = 1 + (M_s - 2) := by omega
          rw [hM1_eq, List.range_add, List.map_append, List.map_map]
          have hmap_eq : List.map (fun j => q (1 + j)) (List.range 1) = [q 1] := rfl
          have htail_eq :
              List.map ((fun j => q (1 + j)) ∘ fun x => 1 + x) (List.range (M_s - 2)) =
                List.map (fun j => q (2 + j)) (List.range (M_s - 2)) := by
            apply List.map_congr_left
            intro j _; dsimp [Function.comp]; congr 1; omega
          rw [hmap_eq, htail_eq]
          simp [List.append_assoc]
        have hClr_exp := hClr_cur.1 (q 0) V_star (q 1) (hq_ball 0 h0_lt).1 hV_ball (hq_ball 1 h1_lt).1
        have hS₀_len : S₀.length = M_s := by simp [S₀]
        have hL₁_len : L₁.length = K + 1 := by simp [L₁, K]
        have hPlen : (mkPoly S₀).length = K + M_s + 2 := by rw [mkPoly_len, hS₀_len]
        have hExp := hEarExpand polys_init (by simp [polys_init]) L₁ (q 0) V_star (q 1) N_vec L₂
          hEmb0 hP₀_eq hN_orth hN_sep
          (by
            intro k hk_ne
            change let P := mkPoly S₀
              let U := P[k.val]'k.isLt
              let W := P[(k.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
              if k.val = (L₁.length + P.length - 1) % P.length then
                segment ℝ U W ∩ convexHull ℝ ({q 0, V_star, q 1} : Set R3) ⊆ {q 0}
              else if k.val = (L₁.length + 1) % P.length then
                segment ℝ U W ∩ convexHull ℝ ({q 0, V_star, q 1} : Set R3) ⊆ {q 1}
              else
                Disjoint (segment ℝ U W) (convexHull ℝ ({q 0, V_star, q 1} : Set R3))
            dsimp only
            have hprev_idx : (L₁.length + (mkPoly S₀).length - 1) % (mkPoly S₀).length = K := by
              rw [hL₁_len, hPlen]
              have heq : K + 1 + (K + M_s + 2) - 1 = K + (K + M_s + 2) := by omega
              rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have hnext_idx : (L₁.length + 1) % (mkPoly S₀).length = K + 2 := by
              rw [hL₁_len, hPlen]
              exact Nat.mod_eq_of_lt (by omega)
            rw [hprev_idx, hnext_idx]
            rw [hL₁_len] at hk_ne
            have hk_lt : k.val < K + M_s + 2 := hPlen ▸ k.isLt
            split_ifs with hkp hkn
            · obtain ⟨hU, hW⟩ := mkPoly_edge_A S₀ (by rw [hS₀_len]; omega) k.val k.isLt hkp
              have hS0_0 : S₀[0]'(by rw [hS₀_len]; omega) = q 0 := by simp [S₀]
              rw [hU, hW, hS0_0]
              exact hExp_prev
            · by_cases h2 : 2 < M_s
              · obtain ⟨hU, hW⟩ := mkPoly_edge_S S₀ 1 (by rw [hS₀_len]; omega) k.val k.isLt
                  (by omega)
                have hS1 : S₀[1]'(by rw [hS₀_len]; omega) = q 1 := by simp [S₀]
                have hS2 : S₀[2]'(by rw [hS₀_len]; omega) = q 2 := by simp [S₀]
                rw [hU, hW, hS1, hS2]
                simpa [h2] using hExp_next
              · have hMs_eq2 : M_s = 2 := by omega
                obtain ⟨hU, hW⟩ := mkPoly_edge_lastS S₀ (by rw [hS₀_len]; omega) k.val k.isLt
                  (by rw [hS₀_len]; omega)
                have hSlast : S₀[S₀.length - 1]'(by rw [hS₀_len]; omega) = q 1 := by
                  simp [S₀, hMs_eq2]
                rw [hU, hW, hSlast]
                simpa [h2] using hExp_next
            · by_cases hk_wrap : k.val = K + 1 + S₀.length
              · obtain ⟨hU, hW⟩ := mkPoly_edge_wrap S₀ (by rw [hS₀_len]; omega) k.val k.isLt hk_wrap
                rw [hU, hW]
                exact hClr_exp.1 0 (by omega)
              · by_cases hkR : k.val < K
                · obtain ⟨hU, hW⟩ := mkPoly_edge_R S₀ (by rw [hS₀_len]; omega) k.val hkR k.isLt
                  rw [hU, hW]
                  exact hClr_exp.1 (k.val + 1) (by omega)
                · by_cases hk_endS : k.val = K + S₀.length
                  · obtain ⟨hU, hW⟩ := mkPoly_edge_lastS S₀ (by rw [hS₀_len]; omega) k.val k.isLt
                      hk_endS
                    have hMs3 : 3 ≤ M_s := by rw [hS₀_len] at hk_endS; omega
                    have hSlast : S₀[S₀.length - 1]'(by rw [hS₀_len]; omega) = q (M_s - 1) := by
                      simp [S₀, hS₀_len]
                    rw [hU, hW, hSlast]
                    exact hExp_out hMs3
                  · let j := k.val - (K + 1)
                    have hj2 : 2 ≤ j := by rw [hS₀_len] at hk_wrap hk_endS; omega
                    have hj1 : j + 1 < M_s := by rw [hS₀_len] at hk_wrap hk_endS; omega
                    obtain ⟨hU, hW⟩ := mkPoly_edge_S S₀ j (by rwa [hS₀_len]) k.val k.isLt (by omega)
                    have hSj : S₀[j]'(by rw [hS₀_len]; omega) = q j := by simp [S₀]
                    have hSj1 : S₀[j + 1]'(by rw [hS₀_len]; omega) = q (j + 1) := by simp [S₀]
                    rw [hU, hW, hSj, hSj1]
                    exact hExp_spoke j hj2 hj1)
          (ext_comp_disj (mkPoly S₀) _ hClr_exp.2)
        have hset_eq : polys_init.set 0 (L₁ ++ [q 0, V_star, q 1] ++ L₂) = polys_m 1 := by
          dsimp only [polys_init, polys_m]
          rw [List.set_cons_zero, hS1_eq]
        rw [hset_eq] at hExp
        exact ⟨hExp.1, Relation.ReflTransGen.single hExp.2⟩

      
      have hStep2 : ∀ d : ℕ, 1 + d ≤ M_s - 1 →
          IsEmbeddedPolygonalLink (polys_m (1 + d)) ∧ PLLinkIsotopic polys_init (polys_m (1 + d)) := by
        intro d
        induction d with
        | zero =>
            intro _
            simpa using hStep1
        | succ d ih =>
            intro hd_le
            let m : ℕ := 1 + d
            have hm_lo : 1 ≤ m := by omega
            have hm1 : m + 1 < M_s := by omega
            have hm0 : m < M_s := by omega
            obtain ⟨hEmb_m, hIso_m⟩ := ih (by omega)
            let tail_m : List R3 := (List.range (M_s - m - 2)).map (fun j => q (m + 2 + j))
            let L₁ : List R3 := R_cur ++ [A_cur, q 0]
            let L₂ : List R3 := tail_m ++ [B_cur]
            have hSm_split : S_m_fn m = [q 0, V_star, q m, q (m + 1)] ++ tail_m := by
              dsimp only [S_m_fn, tail_m]
              have hsub_eq : M_s - m = 2 + (M_s - m - 2) := by omega
              rw [hsub_eq, List.range_add, List.map_append, List.map_map]
              have hhead : List.map (fun j => q (m + j)) (List.range 2) = [q m, q (m + 1)] := by
                change [q (m + 0), q (m + 1)] = [q m, q (m + 1)]
                rw [Nat.add_zero]
              have htail :
                  List.map ((fun j => q (m + j)) ∘ fun x => 2 + x) (List.range (M_s - m - 2)) =
                    List.map (fun j => q (m + 2 + j)) (List.range (M_s - m - 2)) := by
                apply List.map_congr_left
                intro j _; dsimp [Function.comp]; congr 1; omega
              rw [hhead, htail]
              simp
            have hPm_eq : mkPoly (S_m_fn m) = L₁ ++ [V_star, q m, q (m + 1)] ++ L₂ := by
              dsimp only [mkPoly, L₁, L₂]
              rw [hSm_split]
              simp [List.append_assoc]
            have hSm1_eq : L₁ ++ [V_star, q (m + 1)] ++ L₂ = mkPoly (S_m_fn (m + 1)) := by
              dsimp only [mkPoly, S_m_fn, L₁, L₂, tail_m]
              have hsub1 : M_s - (m + 1) = 1 + (M_s - m - 2) := by omega
              rw [hsub1, List.range_add, List.map_append, List.map_map]
              have hhead1 : List.map (fun j => q (m + 1 + j)) (List.range 1) = [q (m + 1)] := by
                change [q (m + 1 + 0)] = [q (m + 1)]
                rw [Nat.add_zero]
              have htail1 :
                  List.map ((fun j => q (m + 1 + j)) ∘ fun x => 1 + x) (List.range (M_s - m - 2)) =
                    List.map (fun j => q (m + 2 + j)) (List.range (M_s - m - 2)) := by
                apply List.map_congr_left
                intro j _; dsimp [Function.comp]; congr 1; omega
              rw [hhead1, htail1]
              simp [List.append_assoc]
            have hSm_len : (S_m_fn m).length = 2 + (M_s - m) := by simp [S_m_fn]; omega
            have hL₁_len : L₁.length = K + 2 := by simp [L₁, K]
            have hPlen : (mkPoly (S_m_fn m)).length = K + (2 + (M_s - m)) + 2 := by
              rw [mkPoly_len, hSm_len]
            have hClr_mid := hClr_cur.1 V_star (q m) (q (m + 1))
              hV_ball (hq_ball m hm0).1 (hq_ball (m + 1) hm1).1
            obtain ⟨hMid_A, hMid_prev, hMid_next, hMid_sp, hMid_out⟩ := hMidGeo m hm_lo hm1
            have hSm_at : ∀ (j : ℕ) (hj : j < (S_m_fn m).length),
                (S_m_fn m)[j]'hj =
                  if j = 0 then q 0 else if j = 1 then V_star else q (m + (j - 2)) := by
              intro j hj
              cases j with
              | zero => rfl
              | succ j1 =>
                  cases j1 with
                  | zero => rfl
                  | succ j2 =>
                      dsimp only [S_m_fn]
                      change ([q 0, V_star] ++
                        (List.range (M_s - m)).map (fun r => q (m + r)))[j2 + 2]'hj = _
                      rw [List.getElem_append_right (by simp)]
                      simp [List.getElem_map]
            have hCon := hEarContract (polys_m m) (by simp [polys_m]) L₁ V_star (q m) (q (m + 1)) L₂
              hEmb_m hPm_eq (by simp [L₁, L₂]; omega) (hNe_Vm m hm1)
              (by
                intro k hk_ne0 hk_ne1
                change let P := mkPoly (S_m_fn m)
                  let U := P[k.val]'k.isLt
                  let W := P[(k.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
                  if k.val = (L₁.length + P.length - 1) % P.length then
                    segment ℝ U W ∩ convexHull ℝ ({V_star, q m, q (m + 1)} : Set R3) ⊆ {V_star}
                  else if k.val = L₁.length + 2 then
                    segment ℝ U W ∩ convexHull ℝ ({V_star, q m, q (m + 1)} : Set R3) ⊆ {q (m + 1)}
                  else
                    Disjoint (segment ℝ U W) (convexHull ℝ ({V_star, q m, q (m + 1)} : Set R3))
                dsimp only
                have hprev_idx :
                    (L₁.length + (mkPoly (S_m_fn m)).length - 1) % (mkPoly (S_m_fn m)).length =
                      K + 1 := by
                  rw [hL₁_len, hPlen]
                  have heq :
                      K + 2 + (K + (2 + (M_s - m)) + 2) - 1 =
                        (K + 1) + (K + (2 + (M_s - m)) + 2) := by omega
                  rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                rw [hprev_idx, hL₁_len]
                rw [hL₁_len] at hk_ne0 hk_ne1
                have hk_lt : k.val < K + (2 + (M_s - m)) + 2 := hPlen ▸ k.isLt
                have hSm_ge1 : 1 ≤ (S_m_fn m).length := by rw [hSm_len]; omega
                split_ifs with hkp hkn
                · obtain ⟨hU, hW⟩ := mkPoly_edge_S (S_m_fn m) 0 (by rw [hSm_len]; omega)
                    k.val k.isLt (by omega)
                  rw [hU, hW, hSm_at 0 (by rw [hSm_len]; omega), hSm_at 1 (by rw [hSm_len]; omega)]
                  simpa using hMid_prev
                · by_cases hm2 : m + 2 < M_s
                  · obtain ⟨hU, hW⟩ := mkPoly_edge_S (S_m_fn m) 3 (by rw [hSm_len]; omega)
                      k.val k.isLt (by omega)
                    rw [hU, hW, hSm_at 3 (by rw [hSm_len]; omega),
                      hSm_at 4 (by rw [hSm_len]; omega)]
                    have h3 : m + (3 - 2) = m + 1 := by omega
                    have h4 : m + (4 - 2) = m + 2 := by omega
                    simpa [hm2, h3, h4] using hMid_next
                  · obtain ⟨hU, hW⟩ := mkPoly_edge_lastS (S_m_fn m) hSm_ge1 k.val k.isLt
                      (by rw [hSm_len]; omega)
                    rw [hU, hW, hSm_at ((S_m_fn m).length - 1) (by omega)]
                    have hidx : (S_m_fn m).length - 1 = 3 := by rw [hSm_len]; omega
                    have h3 : m + (3 - 2) = m + 1 := by omega
                    simpa [hm2, hidx, h3] using hMid_next
                · by_cases hk_wrap : k.val = K + 1 + (S_m_fn m).length
                  · obtain ⟨hU, hW⟩ := mkPoly_edge_wrap (S_m_fn m) hSm_ge1 k.val k.isLt hk_wrap
                    rw [hU, hW]
                    exact hClr_mid.1 0 (by omega)
                  · by_cases hkR : k.val < K
                    · obtain ⟨hU, hW⟩ := mkPoly_edge_R (S_m_fn m) hSm_ge1 k.val hkR k.isLt
                      rw [hU, hW]
                      exact hClr_mid.1 (k.val + 1) (by omega)
                    · by_cases hkA : k.val = K
                      · obtain ⟨hU, hW⟩ := mkPoly_edge_A (S_m_fn m) hSm_ge1 k.val k.isLt hkA
                        rw [hU, hW, hSm_at 0 (by rw [hSm_len]; omega)]
                        simpa using hMid_A
                      · by_cases hk_endS : k.val = K + (S_m_fn m).length
                        · obtain ⟨hU, hW⟩ := mkPoly_edge_lastS (S_m_fn m) hSm_ge1 k.val k.isLt
                            hk_endS
                          have hm2 : m + 2 < M_s := by rw [hSm_len] at hk_endS; omega
                          rw [hU, hW, hSm_at ((S_m_fn m).length - 1) (by omega)]
                          have hne0 : (S_m_fn m).length - 1 ≠ 0 := by rw [hSm_len]; omega
                          have hne1 : (S_m_fn m).length - 1 ≠ 1 := by rw [hSm_len]; omega
                          have hidx : m + ((S_m_fn m).length - 1 - 2) = M_s - 1 := by
                            rw [hSm_len]; omega
                          simpa [hne0, hne1, hidx] using hMid_out hm2
                        · let j := k.val - (K + 1)
                          have hj4 : 4 ≤ j := by rw [hSm_len] at hk_wrap hk_endS; omega
                          have hj1 : j + 1 < (S_m_fn m).length := by
                            rw [hSm_len] at hk_wrap hk_endS; omega
                          obtain ⟨hU, hW⟩ := mkPoly_edge_S (S_m_fn m) j hj1 k.val k.isLt (by omega)
                          rw [hU, hW, hSm_at j (by omega), hSm_at (j + 1) hj1]
                          have hj_ne0 : j ≠ 0 := by omega
                          have hj_ne1 : j ≠ 1 := by omega
                          have hj1_ne0 : j + 1 ≠ 0 := by omega
                          have hj1_ne1 : j + 1 ≠ 1 := by omega
                          have hidx1 : m + (j + 1 - 2) = (m + (j - 2)) + 1 := by omega
                          simp only [hj_ne0, hj_ne1, hj1_ne0, hj1_ne1, ↓reduceIte, hidx1]
                          exact hMid_sp (m + (j - 2)) (by omega)
                            (by rw [hSm_len] at hj1; omega))
              (ext_comp_disj (mkPoly (S_m_fn m)) _ hClr_mid.2)
            have hset_eq : (polys_m m).set 0 (L₁ ++ [V_star, q (m + 1)] ++ L₂) =
                polys_m (1 + (d + 1)) := by
              have hm_succ : m + 1 = 1 + (d + 1) := by omega
              dsimp only [polys_m]
              rw [List.set_cons_zero, hSm1_eq, hm_succ]
            rw [hset_eq] at hCon
            exact ⟨hCon.1, Relation.ReflTransGen.tail hIso_m hCon.2⟩

      have h_end_d : 1 + (M_s - 2) = M_s - 1 := by omega
      obtain ⟨hEmb_last, hIso_last⟩ := hStep2 (M_s - 2) (by omega)
      rw [h_end_d] at hEmb_last hIso_last
      let S_left : List R3 := [q 0, V_star, q (M_s - 1)]
      have hSm_last_eq : S_m_fn (M_s - 1) = S_left := by
        dsimp only [S_m_fn, S_left]
        have h1 : M_s - (M_s - 1) = 1 := by omega
        rw [h1]
        change [q 0, V_star] ++ [q (M_s - 1 + 0)] = [q 0, V_star, q (M_s - 1)]
        rw [Nat.add_zero]; rfl
      let polys_left0 : List (List R3) := mkPoly S_left :: ext_cur
      have hEmb_l0 : IsEmbeddedPolygonalLink polys_left0 := by
        simpa [polys_m, polys_left0, hSm_last_eq] using hEmb_last
      have hIso_l0 : PLLinkIsotopic polys_init polys_left0 := by
        simpa [polys_m, polys_left0, hSm_last_eq] using hIso_last

      
      let S_right : List R3 := [V_star, q (M_s - 1)]
      let polys_right0 : List (List R3) := mkPoly S_right :: ext_cur
      have hStep3 : IsEmbeddedPolygonalLink polys_right0 ∧ PLLinkIsotopic polys_init polys_right0 := by
        let L₁ : List R3 := R_cur
        let L₂ : List R3 := [q (M_s - 1), B_cur]
        have hP_eq : mkPoly S_left = L₁ ++ [A_cur, q 0, V_star] ++ L₂ := by
          simp [mkPoly, S_left, L₁, L₂, List.append_assoc]
        have hOut_eq : L₁ ++ [A_cur, V_star] ++ L₂ = mkPoly S_right := by
          simp [mkPoly, S_right, L₁, L₂, List.append_assoc]
        have hClr_L := hClr_cur.2.1 (q 0) V_star (hq_ball 0 h0_lt).1 hV_ball
        have hPlen : (mkPoly S_left).length = K + 5 := by simp [mkPoly_len, S_left]
        have hL₁_len : L₁.length = K := rfl
        have hCon := hEarContract polys_left0 (by simp [polys_left0]) L₁ A_cur (q 0) V_star L₂
          hEmb_l0 hP_eq (by simp [L₂]) hNe_AV
          (by
            intro k hk_ne0 hk_ne1
            change let P := mkPoly S_left
              let U := P[k.val]'k.isLt
              let W := P[(k.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
              if k.val = (L₁.length + P.length - 1) % P.length then
                segment ℝ U W ∩ convexHull ℝ ({A_cur, q 0, V_star} : Set R3) ⊆ {A_cur}
              else if k.val = L₁.length + 2 then
                segment ℝ U W ∩ convexHull ℝ ({A_cur, q 0, V_star} : Set R3) ⊆ {V_star}
              else
                Disjoint (segment ℝ U W) (convexHull ℝ ({A_cur, q 0, V_star} : Set R3))
            dsimp only
            rw [hL₁_len]
            rw [hL₁_len] at hk_ne0 hk_ne1
            have hk_lt : k.val < K + 5 := hPlen ▸ k.isLt
            split_ifs with hkp hkn
            · rw [hPlen] at hkp
              by_cases hK0 : K = 0
              · have hk4 : k.val = K + 1 + S_left.length := by simp [S_left, hK0] at hkp ⊢; omega
                obtain ⟨hU, hW⟩ := mkPoly_edge_wrap S_left (by simp [S_left]) k.val k.isLt hk4
                rw [hU, hW]
                have hK0' : R_cur.length = 0 := hK0
                rw [hK0'] at hClr_L
                exact hClr_L.1
              · have hprev_eq : (K + (K + 5) - 1) % (K + 5) = K - 1 := by
                  have heq : K + (K + 5) - 1 = (K - 1) + (K + 5) := by omega
                  rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                rw [hprev_eq] at hkp
                obtain ⟨hU, hW⟩ := mkPoly_edge_R S_left (by simp [S_left]) k.val (by omega) k.isLt
                have hidx1 : k.val + 1 = R_cur.length := by dsimp [K] at hkp hK0; omega
                have hidx2 : k.val + 2 = R_cur.length + 1 := by dsimp [K] at hkp hK0; omega
                rw [hU, hW, hidx1, hidx2]
                exact hClr_L.1
            · obtain ⟨hU, hW⟩ := mkPoly_edge_S S_left 1 (by simp [S_left]) k.val k.isLt (by omega)
              rw [hU, hW]
              exact hLeft_next
            · rw [hPlen] at hkp
              by_cases hk3 : k.val = K + 3
              · obtain ⟨hU, hW⟩ := mkPoly_edge_lastS S_left (by simp [S_left]) k.val k.isLt
                  (by simp [S_left, hk3])
                rw [hU, hW]
                exact hLeft_out
              · by_cases hk4 : k.val = K + 4
                · have hK_pos : 0 < K := by
                    by_contra hK_le
                    have hK0 : K = 0 := by omega
                    simp [hK0] at hk4 hkp
                    exact hkp hk4
                  obtain ⟨hU, hW⟩ := mkPoly_edge_wrap S_left (by simp [S_left]) k.val k.isLt
                    (by simp [S_left]; omega)
                  rw [hU, hW]
                  exact hClr_L.2.1 0 hK_pos
                · have hk_ltK : k.val < K := by omega
                  have hprev_eq : (K + (K + 5) - 1) % (K + 5) = K - 1 := by
                    have heq : K + (K + 5) - 1 = (K - 1) + (K + 5) := by omega
                    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                  rw [hprev_eq] at hkp
                  obtain ⟨hU, hW⟩ := mkPoly_edge_R S_left (by simp [S_left]) k.val hk_ltK k.isLt
                  rw [hU, hW]
                  exact hClr_L.2.1 (k.val + 1) (by dsimp [K] at hk_ltK hkp ⊢; omega))
          (ext_comp_disj (mkPoly S_left) _ hClr_L.2.2)
        have hset_eq : polys_left0.set 0 (L₁ ++ [A_cur, V_star] ++ L₂) = polys_right0 := by
          dsimp only [polys_left0, polys_right0]
          rw [List.set_cons_zero, hOut_eq]
        rw [hset_eq] at hCon
        exact ⟨hCon.1, Relation.ReflTransGen.tail hIso_l0 hCon.2⟩

      
      obtain ⟨hEmb_r0, hIso_r0⟩ := hStep3
      let polys_end : List (List R3) := mkPoly [V_star] :: ext_cur
      have hStep4 : PLLinkIsotopic polys_init polys_end := by
        let L₁ : List R3 := R_cur ++ [A_cur]
        let L₂ : List R3 := []
        have hP_eq : mkPoly S_right = L₁ ++ [V_star, q (M_s - 1), B_cur] ++ L₂ := by
          simp [mkPoly, S_right, L₁, L₂, List.append_assoc]
        have hOut_eq : L₁ ++ [V_star, B_cur] ++ L₂ = mkPoly [V_star] := by
          simp [mkPoly, L₁, L₂, List.append_assoc]
        have hClr_R := hClr_cur.2.2 V_star (q (M_s - 1)) hV_ball (hq_ball (M_s - 1) hlast_lt).1
        have hPlen : (mkPoly S_right).length = K + 4 := by simp [mkPoly_len, S_right]
        have hL₁_len : L₁.length = K + 1 := by simp [L₁, K]
        have hCon := hEarContract polys_right0 (by simp [polys_right0]) L₁ V_star (q (M_s - 1)) B_cur L₂
          hEmb_r0 hP_eq (by simp [L₁, L₂]) hNe_VB
          (by
            intro k hk_ne0 hk_ne1
            change let P := mkPoly S_right
              let U := P[k.val]'k.isLt
              let W := P[(k.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
              if k.val = (L₁.length + P.length - 1) % P.length then
                segment ℝ U W ∩ convexHull ℝ ({V_star, q (M_s - 1), B_cur} : Set R3) ⊆ {V_star}
              else if k.val = L₁.length + 2 then
                segment ℝ U W ∩ convexHull ℝ ({V_star, q (M_s - 1), B_cur} : Set R3) ⊆ {B_cur}
              else
                Disjoint (segment ℝ U W) (convexHull ℝ ({V_star, q (M_s - 1), B_cur} : Set R3))
            dsimp only
            have hprev_idx :
                (L₁.length + (mkPoly S_right).length - 1) % (mkPoly S_right).length = K := by
              rw [hL₁_len, hPlen]
              have heq : K + 1 + (K + 4) - 1 = K + (K + 4) := by omega
              rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hprev_idx, hL₁_len]
            rw [hL₁_len] at hk_ne0 hk_ne1
            have hk_lt : k.val < K + 4 := hPlen ▸ k.isLt
            split_ifs with hkp hkn
            · obtain ⟨hU, hW⟩ := mkPoly_edge_A S_right (by simp [S_right]) k.val k.isLt hkp
              rw [hU, hW]
              exact hRight_prev
            · obtain ⟨hU, hW⟩ := mkPoly_edge_wrap S_right (by simp [S_right]) k.val k.isLt
                (by simp [S_right]; omega)
              rw [hU, hW]
              exact hClr_R.1
            · have hk_ltK : k.val < K := by omega
              obtain ⟨hU, hW⟩ := mkPoly_edge_R S_right (by simp [S_right]) k.val hk_ltK k.isLt
              rw [hU, hW]
              exact hClr_R.2.1 (k.val + 1) (by omega) (by dsimp [K] at hk_ltK ⊢; omega))
          (ext_comp_disj (mkPoly S_right) _ hClr_R.2.2)
        have hset_eq : polys_right0.set 0 (L₁ ++ [V_star, B_cur] ++ L₂) = polys_end := by
          dsimp only [polys_right0, polys_end]
          rw [List.set_cons_zero, hOut_eq]
        rw [hset_eq] at hCon
        exact Relation.ReflTransGen.tail hIso_r0 hCon.2

      exact Relation.ReflTransGen.trans hStep4 (hPertAt t htabs V_star (by simpa using hδ_pert))

  
  have hw_inj : ∀ i < 6, ∀ j < 6, w i = w j → i = j := by
    intro i hi j hj hij
    exact (List.nodup_map_iff_inj_on List.nodup_range).mp hw_nd
      i (List.mem_range.mpr hi) j (List.mem_range.mpr hj) hij

  refine ⟨η, hη_mem, ?_⟩
  dsimp only
  let t_m : ℝ := t_star - η
  let t_p : ℝ := t_star + η
  have htm_abs : |t_m - t_star| = η := by
    have hsub : t_m - t_star = -η := by dsimp [t_m]; ring
    rw [hsub, abs_neg, abs_of_pos hη_pos]
  have htp_abs : |t_p - t_star| = η := by
    have hsub : t_p - t_star = η := by dsimp [t_p]; ring
    rw [hsub, abs_of_pos hη_pos]
  obtain ⟨hEmb_m, hEmb_p⟩ := hEmb_cur η hη_mem

  have hmem_in : e_in ∈ extList :=
    List.mem_append_left _ (List.mem_append_right _ (by simp))
  have hmem_out : e_out ∈ extList :=
    List.mem_append_left _ (List.mem_append_right _ (by simp))

  refine ⟨?_, ?_⟩
  · 
    let q_m : ℕ → R3 := fun m => plLevelPt X t_m (v₀, w m)
    let β_m : ℕ → ℝ := fun m => η / (t_star - (X (w m)).2)
    have hSpoke_m : ∀ m < L,
        (‖q_m m - V_star‖ < r_clr ∧ ‖q_m m - V_star‖ < δ_pert) ∧
        (β_m m ∈ Set.Ioo (0 : ℝ) 1 ∧ q_m m = (1 - β_m m) • V_star + β_m m • (X (w m)).1) := by
      intro m hm
      have hm6 : m < 6 := by omega
      have hlo := hw_lo m hm
      have hD_gt : δ_win < t_star - (X (w m)).2 := by dsimp [t_star]; linarith
      have hD_pos : 0 < t_star - (X (w m)).2 := lt_trans hδ_pos hD_gt
      have hD_ne : t_star - (X (w m)).2 ≠ 0 := ne_of_gt hD_pos
      have hbase_pt : plLevelPt X t_star (v₀, w m) = V_star := by
        unfold plLevelPt
        dsimp only [t_star, V_star]
        rw [div_self hD_ne]
        simp
      have he_all : (v₀, w m) ∈ allEdges := by
        dsimp only [allEdges]
        exact List.mem_append_left _
          (List.mem_append_right _ (List.mem_map.mpr ⟨m, List.mem_range.mpr hm6, rfl⟩))
      have hnorm_r0 : ‖q_m m - V_star‖ < r₀ := by
        dsimp only [q_m]
        rw [← hbase_pt, hLevelNorm t_m t_star (v₀, w m), htm_abs]
        exact hη_slope_lt (v₀, w m) he_all
      refine ⟨⟨lt_of_lt_of_le hnorm_r0 hr₀_clr, lt_of_lt_of_le hnorm_r0 hr₀_pert⟩,
        ⟨div_pos hη_pos hD_pos, (div_lt_one hD_pos).mpr (lt_trans hη_lt hD_gt)⟩, ?_⟩
      dsimp only [q_m, β_m]
      unfold plLevelPt
      dsimp only
      have hα_eq : (t_m - (X (w m)).2) / ((X v₀).2 - (X (w m)).2) =
          1 - η / (t_star - (X (w m)).2) := by
        have hD_ne' : (X v₀).2 - (X (w m)).2 ≠ 0 := hD_ne
        dsimp only [t_m, t_star]
        calc ((X v₀).2 - η - (X (w m)).2) / ((X v₀).2 - (X (w m)).2)
            = (((X v₀).2 - (X (w m)).2) - η) / ((X v₀).2 - (X (w m)).2) := by ring
          _ = ((X v₀).2 - (X (w m)).2) / ((X v₀).2 - (X (w m)).2) -
                η / ((X v₀).2 - (X (w m)).2) := sub_div _ _ _
          _ = 1 - η / ((X v₀).2 - (X (w m)).2) := by rw [div_self hD_ne']
      rw [hα_eq]
      have h1α : 1 - (1 - η / (t_star - (X (w m)).2)) = η / (t_star - (X (w m)).2) := by ring
      rw [h1α]
    exact contract_side t_m L (w 5) (w L) w q_m β_m htm_abs hL_lo hL_hi hEmb_m
      (fun m hm => (hSpoke_m m hm).1)
      (fun m hm => (hSpoke_m m hm).2)
      (hw_lt 5 (by omega)).2
      (hw_lt L (by omega)).2
      (fun i hi j hj hij => hw_inj i (by omega) j (by omega) hij)
      (fun m hm =>
        ⟨(hw_lt m (by omega)).2,
         fun h => by have := hw_inj m (by omega) 5 (by omega) h; omega,
         fun h => by have := hw_inj m (by omega) L (by omega) h; omega⟩)
      (by simpa using starSpan_of_adj 5 (by omega))
      (fun m hm1 => by
        have hmod : (m + 1) % 6 = m + 1 := Nat.mod_eq_of_lt (by omega)
        simpa [hmod] using starSpan_of_adj m (by omega))
      (by
        have hmod : (L - 1 + 1) % 6 = L := by
          have : L - 1 + 1 = L := by omega
          rw [this]; exact Nat.mod_eq_of_lt (by omega)
        simpa [hmod] using starSpan_of_adj (L - 1) (by omega))
      (hExtEdgeAt t_m htm_abs e_in hmem_in).2
      (hExtEdgeAt t_m htm_abs e_out hmem_out).2
  · 
    let u_p : ℕ → ℕ := fun r => w (5 - r)
    let q_p : ℕ → R3 := fun r => plLevelPt X t_p (w (5 - r), v₀)
    let β_p : ℕ → ℝ := fun r => η / ((X (w (5 - r))).2 - t_star)
    have hSpoke_p : ∀ r < 6 - L,
        (‖q_p r - V_star‖ < r_clr ∧ ‖q_p r - V_star‖ < δ_pert) ∧
        (β_p r ∈ Set.Ioo (0 : ℝ) 1 ∧ q_p r = (1 - β_p r) • V_star + β_p r • (X (u_p r)).1) := by
      intro r hr
      have h5r_lo : L ≤ 5 - r := by omega
      have h5r_hi : 5 - r < 6 := by omega
      have hhi := hw_hi (5 - r) h5r_lo h5r_hi
      have hD_gt : δ_win < (X (w (5 - r))).2 - t_star := by dsimp [t_star]; linarith
      have hD_pos : 0 < (X (w (5 - r))).2 - t_star := lt_trans hδ_pos hD_gt
      have hbase_pt : plLevelPt X t_star (w (5 - r), v₀) = V_star := by
        unfold plLevelPt
        dsimp only [t_star, V_star]
        simp
      have he_all : (w (5 - r), v₀) ∈ allEdges := by
        dsimp only [allEdges]
        exact List.mem_append_right _ (List.mem_map.mpr ⟨5 - r, List.mem_range.mpr h5r_hi, rfl⟩)
      have hnorm_r0 : ‖q_p r - V_star‖ < r₀ := by
        dsimp only [q_p]
        rw [← hbase_pt, hLevelNorm t_p t_star (w (5 - r), v₀), htp_abs]
        exact hη_slope_lt (w (5 - r), v₀) he_all
      refine ⟨⟨lt_of_lt_of_le hnorm_r0 hr₀_clr, lt_of_lt_of_le hnorm_r0 hr₀_pert⟩,
        ⟨div_pos hη_pos hD_pos, (div_lt_one hD_pos).mpr (lt_trans hη_lt hD_gt)⟩, ?_⟩
      dsimp only [q_p, β_p, u_p]
      unfold plLevelPt
      have hα_eq : (t_p - (X v₀).2) / ((X (w (5 - r))).2 - (X v₀).2) =
          η / ((X (w (5 - r))).2 - t_star) := by
        dsimp only [t_p, t_star]
        congr 1; ring
      rw [hα_eq, add_comm]
    obtain ⟨γ₁, ⟨hγ₁_0, hγ₁_1⟩, hA_p⟩ := (hExtEdgeAt t_p htp_abs e_in hmem_in).2
    obtain ⟨γ₂, ⟨hγ₂_0, hγ₂_1⟩, hB_p⟩ := (hExtEdgeAt t_p htp_abs e_out hmem_out).2
    exact contract_side t_p (6 - L) (w 0) (w (L - 1)) u_p q_p β_p htp_abs
      (by omega) (by omega) hEmb_p
      (fun r hr => (hSpoke_p r hr).1)
      (fun r hr => (hSpoke_p r hr).2)
      (hw_lt 0 (by omega)).2
      (hw_lt (L - 1) (by omega)).2
      (fun i hi j hj hij => by
        have h5 := hw_inj (5 - i) (by omega) (5 - j) (by omega) hij
        omega)
      (fun r hr =>
        ⟨(hw_lt (5 - r) (by omega)).2,
         fun h => by have := hw_inj (5 - r) (by omega) 0 (by omega) h; omega,
         fun h => by have := hw_inj (5 - r) (by omega) (L - 1) (by omega) h; omega⟩)
      (by simpa [u_p] using starSpan_symm _ _ (starSpan_of_adj 5 (by omega)))
      (fun r hr1 => by
        dsimp only [u_p]
        have hm6 : 5 - (r + 1) < 6 := by omega
        have hmod : (5 - (r + 1) + 1) % 6 = 5 - r := by
          have : 5 - (r + 1) + 1 = 5 - r := by omega
          rw [this]; exact Nat.mod_eq_of_lt (by omega)
        have h := starSpan_of_adj (5 - (r + 1)) hm6
        rw [hmod] at h
        exact starSpan_symm _ _ h)
      (by
        dsimp only [u_p]
        have hidx : 5 - (6 - L - 1) = L := by omega
        rw [hidx]
        have hmod : (L - 1 + 1) % 6 = L := by
          have : L - 1 + 1 = L := by omega
          rw [this]; exact Nat.mod_eq_of_lt (by omega)
        have h := starSpan_of_adj (L - 1) (by omega)
        rw [hmod] at h
        exact starSpan_symm _ _ h)
      ⟨1 - γ₁, ⟨by linarith, by linarith⟩, by
        dsimp only [u_p]
        rw [hA_p]
        have hsub : 1 - (1 - γ₁) = γ₁ := by ring
        rw [hsub, add_comm]⟩
      ⟨1 - γ₂, ⟨by linarith, by linarith⟩, by
        dsimp only [u_p]
        have hidx : 5 - (6 - L - 1) = L := by omega
        rw [hidx, hB_p]
        have hsub : 1 - (1 - γ₂) = γ₂ := by ring
        rw [hsub, add_comm]⟩


theorem c2_right_disjunct_monotone_contraction (R : ℕ) (X : ℕ → R3 × ℝ) (v₀ L : ℕ) (w : ℕ → ℕ)
    (δ_win r_clr δ_pert : ℝ)
    (R_mid : List (ℕ × ℕ)) (extCycs : List (List (ℕ × ℕ)))
    (hδ_pos : 0 < δ_win) (hr_clr : 0 < r_clr) (hδ_pert : 0 < δ_pert)
    (hL : L ∈ Set.Icc 1 5)
    (hw_lo : ∀ m < L, (X (w m)).2 < (X v₀).2 - δ_win)
    (hw_hi : ∀ m, L ≤ m → m < 6 → (X v₀).2 + δ_win < (X (w m)).2)
    (hStarMem : ∀ m < 6,
      (v₀, w m, w ((m + 1) % 6)) ∈ hexPolarTriangles R ∨
      (w ((m + 1) % 6), v₀, w m) ∈ hexPolarTriangles R ∨
      (w m, w ((m + 1) % 6), v₀) ∈ hexPolarTriangles R)
    (hExtEdges : ∀ e ∈ R_mid ++ [(w 5, w 0), (w L, w (L - 1))] ++ extCycs.flatMap id,
      (X v₀).2 + δ_win < (X e.1).2 ∧ (X e.2).2 < (X v₀).2 - δ_win)
    (hFlatCoord : ∃ i : Fin 3, ∃ sv : ℝ, (sv = 1 ∨ sv = -1) ∧
      ∀ t ∈ hexPolarTriangles R, v₀ ∈ [t.1, t.2.1, t.2.2] →
        0 < sv * (((X t.2.1).1 i - (X t.1).1 i) * ((X t.2.2).2 - (X t.1).2) -
                  ((X t.2.1).2 - (X t.1).2) * ((X t.2.2).1 i - (X t.1).1 i)))
    (hEmb_cur : ∀ η ∈ Set.Ioo (0 : ℝ) δ_win,
      let e_in := (w 5, w 0)
      let e_out := (w L, w (L - 1))
      let t_m := (X v₀).2 - η
      let t_p := (X v₀).2 + η
      IsEmbeddedPolygonalLink (c2AssembleLink X R_mid e_in e_out extCycs t_m
        ((List.range L).map (fun m => plLevelPt X t_m (v₀, w m)))) ∧
      IsEmbeddedPolygonalLink (c2AssembleLink X R_mid e_in e_out extCycs t_p
        ((List.range (6 - L)).map (fun r => plLevelPt X t_p (w (5 - r), v₀)))))
    (hPertBall :
      let P_base := c2AssembleLink X R_mid (w 5, w 0) (w L, w (L - 1)) extCycs (X v₀).2 [(X v₀).1]
      ∀ polys' : List (List R3),
        polys'.length = P_base.length →
        (∀ c < P_base.length, (polys'.getD c []).length = (P_base.getD c []).length) →
        (∀ c < P_base.length, ∀ k < (P_base.getD c []).length,
          ‖(polys'.getD c []).getD k 0 - (P_base.getD c []).getD k 0‖ < δ_pert) →
        IsEmbeddedPolygonalLink polys' ∧ PLLinkIsotopic P_base polys')
    (hEarContract : ∀ (polys : List (List R3)) (h0 : 0 < polys.length)
        (L₁ : List R3) (A B C : R3) (L₂ : List R3),
      IsEmbeddedPolygonalLink polys →
      polys[0]'h0 = L₁ ++ [A, B, C] ++ L₂ →
      1 ≤ L₁.length + L₂.length →
      A ≠ C →
      (∀ k : Fin (polys[0]'h0).length,
        k.val ≠ L₁.length → k.val ≠ L₁.length + 1 →
        let P := polys[0]'h0
        let U := P[k.val]'k.isLt
        let W := P[(k.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
        if k.val = (L₁.length + P.length - 1) % P.length then
          segment ℝ U W ∩ convexHull ℝ ({A, B, C} : Set R3) ⊆ {A}
        else if k.val = L₁.length + 2 then
          segment ℝ U W ∩ convexHull ℝ ({A, B, C} : Set R3) ⊆ {C}
        else
          Disjoint (segment ℝ U W) (convexHull ℝ ({A, B, C} : Set R3))) →
      (∀ j : Fin polys.length, j.val ≠ 0 →
        Disjoint (plPolyImage (polys[j.val]'j.isLt)) (convexHull ℝ ({A, B, C} : Set R3))) →
      IsEmbeddedPolygonalLink (polys.set 0 (L₁ ++ [A, C] ++ L₂)) ∧
        ElementaryLinkStep polys (polys.set 0 (L₁ ++ [A, C] ++ L₂)))
    (hClr :
      let t_star := (X v₀).2
      let R_base := R_mid.map (plLevelPt X t_star)
      let A_star := plLevelPt X t_star (w 5, w 0)
      let V_star := (X v₀).1
      let B_star := plLevelPt X t_star (w L, w (L - 1))
      let ext_base := extCycs.map (fun cyc => cyc.map (plLevelPt X t_star))
      ∀ (R_cur : List R3) (A_cur B_cur : R3) (ext_cur : List (List R3)),
        R_cur.length = R_base.length →
        (∀ i < R_base.length, ‖R_cur.getD i 0 - R_base.getD i 0‖ < r_clr) →
        ‖A_cur - A_star‖ < r_clr →
        ‖B_cur - B_star‖ < r_clr →
        ext_cur.length = ext_base.length →
        (∀ c < ext_base.length, (ext_cur.getD c []).length = (ext_base.getD c []).length) →
        (∀ c < ext_base.length, ∀ k < (ext_base.getD c []).length,
          ‖(ext_cur.getD c []).getD k 0 - (ext_base.getD c []).getD k 0‖ < r_clr) →
        let ch := [B_cur] ++ R_cur ++ [A_cur]
        (∀ P₁ P₂ P₃ : R3,
          ‖P₁ - V_star‖ < r_clr → ‖P₂ - V_star‖ < r_clr → ‖P₃ - V_star‖ < r_clr →
          (∀ r < R_cur.length + 1,
            Disjoint (segment ℝ (ch.getD r 0) (ch.getD (r + 1) 0))
              (convexHull ℝ ({P₁, P₂, P₃} : Set R3))) ∧
          (∀ c : Fin ext_cur.length,
            Disjoint (plPolyImage (ext_cur[c.val]'c.isLt))
              (convexHull ℝ ({P₁, P₂, P₃} : Set R3)))) ∧
        (∀ X_p Y_p : R3,
          ‖X_p - V_star‖ < r_clr → ‖Y_p - V_star‖ < r_clr →
          segment ℝ (ch.getD 0 0) (ch.getD 1 0) ∩
            convexHull ℝ ({X_p, Y_p, B_cur} : Set R3) ⊆ {B_cur} ∧
          (∀ r, 0 < r → r < R_cur.length + 1 →
            Disjoint (segment ℝ (ch.getD r 0) (ch.getD (r + 1) 0))
              (convexHull ℝ ({X_p, Y_p, B_cur} : Set R3))) ∧
          (∀ c : Fin ext_cur.length,
            Disjoint (plPolyImage (ext_cur[c.val]'c.isLt))
              (convexHull ℝ ({X_p, Y_p, B_cur} : Set R3))))) :
    let e_in := (w 5, w 0)
    let e_out := (w L, w (L - 1))
    let P_base := c2AssembleLink X R_mid e_in e_out extCycs (X v₀).2 [(X v₀).1]
    ∃ η ∈ Set.Ioo (0 : ℝ) δ_win,
      let t_m := (X v₀).2 - η
      let t_p := (X v₀).2 + η
      PLLinkIsotopic
        (c2AssembleLink X R_mid e_in e_out extCycs t_m
          ((List.range L).map (fun m => plLevelPt X t_m (v₀, w m))))
        P_base ∧
      PLLinkIsotopic
        (c2AssembleLink X R_mid e_in e_out extCycs t_p
          ((List.range (6 - L)).map (fun r => plLevelPt X t_p (w (5 - r), v₀))))
        P_base :=
by
  have _ := hExtEdges
  rcases hFlatCoord with ⟨i, sv, _hsv, hDet⟩
  rcases hL with ⟨hL1, hL5⟩
  let e_in : ℕ × ℕ := (w 5, w 0)
  let e_out : ℕ × ℕ := (w L, w (L - 1))
  let t_star : ℝ := (X v₀).2
  let V_star : R3 := (X v₀).1
  let P_base : List (List R3) := c2AssembleLink X R_mid e_in e_out extCycs t_star [V_star]

  
  
  
  have getD_append_left : ∀ (xs ys : List R3) (d : R3) (n : ℕ),
      n < xs.length → (xs ++ ys).getD n d = xs.getD n d := by
    intro xs ys d n hn
    induction xs generalizing n with
    | nil => simp at hn
    | cons hd tl ih =>
        cases n with
        | zero => rfl
        | succ k =>
            simp only [List.length_cons] at hn
            exact ih k (by omega)

  have getD_append_right : ∀ (xs ys : List R3) (d : R3) (n : ℕ),
      xs.length ≤ n → (xs ++ ys).getD n d = ys.getD (n - xs.length) d := by
    intro xs ys d n hn
    induction xs generalizing n with
    | nil => simp
    | cons hd tl ih =>
        cases n with
        | zero => simp at hn
        | succ k =>
            simp only [List.length_cons] at hn ⊢
            have hsub : k + 1 - (tl.length + 1) = k - tl.length := by omega
            rw [hsub]
            exact ih k (by omega)

  have elem_symm : ∀ {A B : List (List R3)}, ElementaryLinkStep A B → ElementaryLinkStep B A := by
    intro A B h
    rcases h with ⟨hEmbA, hEmbB, hlen, idx, hOther, hCase⟩
    refine ⟨hEmbB, hEmbA, hlen.symm, ⟨idx.val, hlen ▸ idx.isLt⟩, ?_, ?_⟩
    · intro j hj
      have hjA : (⟨j.val, hlen.symm ▸ j.isLt⟩ : Fin A.length) ≠ idx := by
        intro heq
        have hval : j.val = idx.val := congrArg (fun x : Fin A.length => x.val) heq
        exact hj (Fin.ext hval)
      exact (hOther ⟨j.val, hlen.symm ▸ j.isLt⟩ hjA).symm
    · dsimp only at hCase ⊢
      rcases hCase with h1 | h2 | h3 | h4
      · exact Or.inr (Or.inl h1)
      · exact Or.inl h2
      · exact Or.inr (Or.inr (Or.inr h3))
      · exact Or.inr (Or.inr (Or.inl h4))

  have iso_symm : ∀ {A B : List (List R3)}, PLLinkIsotopic A B → PLLinkIsotopic B A := by
    intro A B h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
        exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single (elem_symm hbc)) ih

  
  
  
  let D_i : (R3 × ℝ) → (R3 × ℝ) → (R3 × ℝ) → ℝ :=
    fun P Q S => (Q.1 i - P.1 i) * (S.2 - P.2) - (Q.2 - P.2) * (S.1 i - P.1 i)
  let f : R3 → ℝ := fun x => sv * x i

  have hD_cyc1 : ∀ P Q S : R3 × ℝ, D_i Q S P = D_i P Q S := by
    intro P Q S; dsimp only [D_i]; ring
  have hD_cyc2 : ∀ P Q S : R3 × ℝ, D_i S P Q = D_i P Q S := by
    intro P Q S; dsimp only [D_i]; ring

  have hD_star : ∀ m < 6, 0 < sv * D_i (X v₀) (X (w m)) (X (w ((m + 1) % 6))) := by
    intro m hm
    rcases hStarMem m hm with h1 | h2 | h3
    · exact hDet _ h1 (by simp)
    · have h := hDet _ h2 (by simp)
      change 0 < sv * D_i (X (w ((m + 1) % 6))) (X v₀) (X (w m)) at h
      rwa [hD_cyc2] at h
    · have h := hDet _ h3 (by simp)
      change 0 < sv * D_i (X (w m)) (X (w ((m + 1) % 6))) (X v₀) at h
      rwa [hD_cyc1] at h

  have hHighStep : ∀ (a b c : ℕ) (t : ℝ),
      (X b).2 < t → (X c).2 < t → t < (X a).2 →
      0 < sv * D_i (X a) (X b) (X c) →
      f (plLevelPt X t (a, b)) < f (plLevelPt X t (a, c)) := by
    intro a b c t hb hc ha hpos
    have hdb_pos : 0 < (X a).2 - (X b).2 := by linarith
    have hdc_pos : 0 < (X a).2 - (X c).2 := by linarith
    have hdb_ne : (X a).2 - (X b).2 ≠ 0 := ne_of_gt hdb_pos
    have hdc_ne : (X a).2 - (X c).2 ≠ 0 := ne_of_gt hdc_pos
    have hid : ((X a).2 - (X b).2) * ((X a).2 - (X c).2) *
        (f (plLevelPt X t (a, c)) - f (plLevelPt X t (a, b))) =
        ((X a).2 - t) * (sv * D_i (X a) (X b) (X c)) := by
      dsimp only [f, plLevelPt, D_i]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hdb_ne, hdc_ne]
      ring
    have hrhs_pos : 0 < ((X a).2 - t) * (sv * D_i (X a) (X b) (X c)) :=
      mul_pos (by linarith) hpos
    have hprod_pos : 0 < ((X a).2 - (X b).2) * ((X a).2 - (X c).2) := mul_pos hdb_pos hdc_pos
    nlinarith

  have hLowStep : ∀ (a b c : ℕ) (t : ℝ),
      (X a).2 < t → t < (X b).2 → t < (X c).2 →
      0 < sv * D_i (X a) (X b) (X c) →
      f (plLevelPt X t (c, a)) < f (plLevelPt X t (b, a)) := by
    intro a b c t ha hb hc hpos
    have hdb_pos : 0 < (X b).2 - (X a).2 := by linarith
    have hdc_pos : 0 < (X c).2 - (X a).2 := by linarith
    have hdb_ne : (X b).2 - (X a).2 ≠ 0 := ne_of_gt hdb_pos
    have hdc_ne : (X c).2 - (X a).2 ≠ 0 := ne_of_gt hdc_pos
    have hid : ((X b).2 - (X a).2) * ((X c).2 - (X a).2) *
        (f (plLevelPt X t (b, a)) - f (plLevelPt X t (c, a))) =
        (t - (X a).2) * (sv * D_i (X a) (X b) (X c)) := by
      dsimp only [f, plLevelPt, D_i]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hdb_ne, hdc_ne]
      ring
    have hrhs_pos : 0 < (t - (X a).2) * (sv * D_i (X a) (X b) (X c)) :=
      mul_pos (by linarith) hpos
    have hprod_pos : 0 < ((X b).2 - (X a).2) * ((X c).2 - (X a).2) := mul_pos hdb_pos hdc_pos
    nlinarith

  have pairwise_of_adj : ∀ (ys : List R3),
      (∀ k : ℕ, k + 1 < ys.length → f (ys.getD k 0) < f (ys.getD (k + 1) 0)) →
      List.Pairwise (fun x y : R3 => f x < f y) ys := by
    intro ys hadj
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    rw [← List.getD_eq_getElem ys 0 ha, ← List.getD_eq_getElem ys 0 hb]
    induction b with
    | zero => omega
    | succ b' ih =>
        by_cases heq : a = b'
        · subst heq
          exact hadj a hb
        · have hab' : a < b' := by omega
          have hb' : b' < ys.length := by omega
          exact lt_trans (ih hb' hab') (hadj b' hb)

  have hChainMono : ∀ η ∈ Set.Ioo (0 : ℝ) δ_win,
      let t_m := t_star - η
      let t_p := t_star + η
      List.Pairwise (fun x y : R3 => f x < f y)
        ([plLevelPt X t_m e_in] ++
          ((List.range L).map (fun m => plLevelPt X t_m (v₀, w m))) ++
          [plLevelPt X t_m e_out]) ∧
      List.Pairwise (fun x y : R3 => f x < f y)
        ([plLevelPt X t_p e_in] ++
          ((List.range (6 - L)).map (fun r => plLevelPt X t_p (w (5 - r), v₀))) ++
          [plLevelPt X t_p e_out]) := by
    rintro η ⟨hη_pos, hη_lt⟩
    let t_m := t_star - η
    let t_p := t_star + η
    let qs_m := (List.range L).map (fun m => plLevelPt X t_m (v₀, w m))
    let qs_p := (List.range (6 - L)).map (fun r => plLevelPt X t_p (w (5 - r), v₀))
    have hqsm_len : qs_m.length = L := by simp [qs_m]
    have hqsp_len : qs_p.length = 6 - L := by simp [qs_p]
    have hqsm_get : ∀ m < L, qs_m.getD m 0 = plLevelPt X t_m (v₀, w m) := by
      intro m hm
      have hm' : m < qs_m.length := by simp [qs_m, hm]
      rw [List.getD_eq_getElem _ 0 hm']
      simp [qs_m]
    have hqsp_get : ∀ r < 6 - L, qs_p.getD r 0 = plLevelPt X t_p (w (5 - r), v₀) := by
      intro r hr
      have hr' : r < qs_p.length := by simp [qs_p, hr]
      rw [List.getD_eq_getElem _ 0 hr']
      simp [qs_p]
    constructor
    · apply pairwise_of_adj
      intro k hk
      have hlen1_m : ([plLevelPt X t_m e_in] ++ qs_m).length = L + 1 := by simp [hqsm_len]
      have hlen_m : ([plLevelPt X t_m e_in] ++ qs_m ++ [plLevelPt X t_m e_out]).length = L + 2 := by
        simp [hqsm_len]
      rw [hlen_m] at hk
      by_cases hk0 : k = 0
      · rw [hk0]
        have hg0 : ([plLevelPt X t_m e_in] ++ qs_m ++ [plLevelPt X t_m e_out]).getD 0 0 =
            plLevelPt X t_m e_in := rfl
        have hg1 : ([plLevelPt X t_m e_in] ++ qs_m ++ [plLevelPt X t_m e_out]).getD 1 0 =
            plLevelPt X t_m (v₀, w 0) := by
          rw [getD_append_left ([plLevelPt X t_m e_in] ++ qs_m) [plLevelPt X t_m e_out] 0 1 (by rw [hlen1_m]; omega),
              getD_append_right [plLevelPt X t_m e_in] qs_m 0 1 (by simp),
              List.length_singleton, Nat.sub_self, hqsm_get 0 (by omega)]
        rw [hg0, hg1]
        apply hLowStep (w 0) v₀ (w 5) t_m
        · have := hw_lo 0 (by omega); dsimp [t_m, t_star]; linarith
        · dsimp [t_m, t_star]; linarith
        · have := hw_hi 5 (by omega) (by omega); dsimp [t_m, t_star]; linarith
        · have hd := hD_star 5 (by omega)
          have hmod : (5 + 1) % 6 = 0 := by decide
          rw [hmod, ← hD_cyc2] at hd
          exact hd
      · by_cases hkL : k = L
        · rw [hkL]
          have hgL : ([plLevelPt X t_m e_in] ++ qs_m ++ [plLevelPt X t_m e_out]).getD L 0 =
              plLevelPt X t_m (v₀, w (L - 1)) := by
            rw [getD_append_left ([plLevelPt X t_m e_in] ++ qs_m) [plLevelPt X t_m e_out] 0 L (by rw [hlen1_m]; omega),
                getD_append_right [plLevelPt X t_m e_in] qs_m 0 L (by simp; omega),
                List.length_singleton, hqsm_get (L - 1) (by omega)]
          have hgL1 : ([plLevelPt X t_m e_in] ++ qs_m ++ [plLevelPt X t_m e_out]).getD (L + 1) 0 =
              plLevelPt X t_m e_out := by
            rw [getD_append_right ([plLevelPt X t_m e_in] ++ qs_m) [plLevelPt X t_m e_out] 0 (L + 1) (by rw [hlen1_m]),
                hlen1_m, Nat.sub_self]
            rfl
          rw [hgL, hgL1]
          apply hLowStep (w (L - 1)) (w L) v₀ t_m
          · have := hw_lo (L - 1) (by omega); dsimp [t_m, t_star]; linarith
          · have := hw_hi L le_rfl (by omega); dsimp [t_m, t_star]; linarith
          · dsimp [t_m, t_star]; linarith
          · have hd := hD_star (L - 1) (by omega)
            have hmod : (L - 1 + 1) % 6 = L := by omega
            rw [hmod, ← hD_cyc1] at hd
            exact hd
        · have hk_lt : k < L := by omega
          have hgk : ([plLevelPt X t_m e_in] ++ qs_m ++ [plLevelPt X t_m e_out]).getD k 0 =
              plLevelPt X t_m (v₀, w (k - 1)) := by
            rw [getD_append_left ([plLevelPt X t_m e_in] ++ qs_m) [plLevelPt X t_m e_out] 0 k (by rw [hlen1_m]; omega),
                getD_append_right [plLevelPt X t_m e_in] qs_m 0 k (by simp; omega),
                List.length_singleton, hqsm_get (k - 1) (by omega)]
          have hgk1 : ([plLevelPt X t_m e_in] ++ qs_m ++ [plLevelPt X t_m e_out]).getD (k + 1) 0 =
              plLevelPt X t_m (v₀, w ((k - 1) + 1)) := by
            rw [getD_append_left ([plLevelPt X t_m e_in] ++ qs_m) [plLevelPt X t_m e_out] 0 (k + 1) (by rw [hlen1_m]; omega),
                getD_append_right [plLevelPt X t_m e_in] qs_m 0 (k + 1) (by simp),
                List.length_singleton, show k + 1 - 1 = (k - 1) + 1 by omega,
                hqsm_get ((k - 1) + 1) (by omega)]
          rw [hgk, hgk1]
          apply hHighStep v₀ (w (k - 1)) (w ((k - 1) + 1)) t_m
          · have := hw_lo (k - 1) (by omega); dsimp [t_m, t_star]; linarith
          · have := hw_lo ((k - 1) + 1) (by omega); dsimp [t_m, t_star]; linarith
          · dsimp [t_m, t_star]; linarith
          · have hd := hD_star (k - 1) (by omega)
            have hmod : ((k - 1) + 1) % 6 = (k - 1) + 1 := by omega
            rwa [hmod] at hd
    · apply pairwise_of_adj
      intro k hk
      let M := 6 - L
      have hM1 : 1 ≤ M := by dsimp [M]; omega
      have hlen1_p : ([plLevelPt X t_p e_in] ++ qs_p).length = M + 1 := by simp [hqsp_len, M]
      have hlen_p : ([plLevelPt X t_p e_in] ++ qs_p ++ [plLevelPt X t_p e_out]).length = M + 2 := by
        simp [hqsp_len, M]
      rw [hlen_p] at hk
      by_cases hk0 : k = 0
      · rw [hk0]
        have hg0 : ([plLevelPt X t_p e_in] ++ qs_p ++ [plLevelPt X t_p e_out]).getD 0 0 =
            plLevelPt X t_p e_in := rfl
        have hg1 : ([plLevelPt X t_p e_in] ++ qs_p ++ [plLevelPt X t_p e_out]).getD 1 0 =
            plLevelPt X t_p (w 5, v₀) := by
          rw [getD_append_left ([plLevelPt X t_p e_in] ++ qs_p) [plLevelPt X t_p e_out] 0 1 (by rw [hlen1_p]; omega),
              getD_append_right [plLevelPt X t_p e_in] qs_p 0 1 (by simp),
              List.length_singleton, Nat.sub_self, hqsp_get 0 (by omega)]
        rw [hg0, hg1]
        apply hHighStep (w 5) (w 0) v₀ t_p
        · have := hw_lo 0 (by omega); dsimp [t_p, t_star]; linarith
        · dsimp [t_p, t_star]; linarith
        · have := hw_hi 5 (by omega) (by omega); dsimp [t_p, t_star]; linarith
        · have hd := hD_star 5 (by omega)
          have hmod : (5 + 1) % 6 = 0 := by decide
          rw [hmod, ← hD_cyc1] at hd
          exact hd
      · by_cases hkM : k = M
        · rw [hkM]
          have hgM : ([plLevelPt X t_p e_in] ++ qs_p ++ [plLevelPt X t_p e_out]).getD M 0 =
              plLevelPt X t_p (w L, v₀) := by
            rw [getD_append_left ([plLevelPt X t_p e_in] ++ qs_p) [plLevelPt X t_p e_out] 0 M (by rw [hlen1_p]; omega),
                getD_append_right [plLevelPt X t_p e_in] qs_p 0 M (by simp; omega),
                List.length_singleton, hqsp_get (M - 1) (by omega),
                show 5 - (M - 1) = L by dsimp [M]; omega]
          have hgM1 : ([plLevelPt X t_p e_in] ++ qs_p ++ [plLevelPt X t_p e_out]).getD (M + 1) 0 =
              plLevelPt X t_p e_out := by
            rw [getD_append_right ([plLevelPt X t_p e_in] ++ qs_p) [plLevelPt X t_p e_out] 0 (M + 1) (by rw [hlen1_p]),
                hlen1_p, Nat.sub_self]
            rfl
          rw [hgM, hgM1]
          apply hHighStep (w L) v₀ (w (L - 1)) t_p
          · dsimp [t_p, t_star]; linarith
          · have := hw_lo (L - 1) (by omega); dsimp [t_p, t_star]; linarith
          · have := hw_hi L le_rfl (by omega); dsimp [t_p, t_star]; linarith
          · have hd := hD_star (L - 1) (by omega)
            have hmod : (L - 1 + 1) % 6 = L := by omega
            rw [hmod, ← hD_cyc2] at hd
            exact hd
        · have hk_lt : k < M := by omega
          have hgk : ([plLevelPt X t_p e_in] ++ qs_p ++ [plLevelPt X t_p e_out]).getD k 0 =
              plLevelPt X t_p (w (5 - (k - 1)), v₀) := by
            rw [getD_append_left ([plLevelPt X t_p e_in] ++ qs_p) [plLevelPt X t_p e_out] 0 k (by rw [hlen1_p]; omega),
                getD_append_right [plLevelPt X t_p e_in] qs_p 0 k (by simp; omega),
                List.length_singleton, hqsp_get (k - 1) (by omega)]
          have hgk1 : ([plLevelPt X t_p e_in] ++ qs_p ++ [plLevelPt X t_p e_out]).getD (k + 1) 0 =
              plLevelPt X t_p (w (5 - k), v₀) := by
            rw [getD_append_left ([plLevelPt X t_p e_in] ++ qs_p) [plLevelPt X t_p e_out] 0 (k + 1) (by rw [hlen1_p]; omega),
                getD_append_right [plLevelPt X t_p e_in] qs_p 0 (k + 1) (by simp),
                List.length_singleton, show k + 1 - 1 = k by omega,
                hqsp_get k (by omega)]
          rw [hgk, hgk1]
          let m_idx := 5 - k
          have hm_ge : L ≤ m_idx := by dsimp [m_idx, M] at *; omega
          have hm_lt : m_idx < 6 := by dsimp [m_idx]; omega
          have hm_succ : m_idx + 1 = 5 - (k - 1) := by dsimp [m_idx]; omega
          rw [← hm_succ]
          apply hLowStep v₀ (w m_idx) (w (m_idx + 1)) t_p
          · dsimp [t_p, t_star]; linarith
          · have := hw_hi m_idx hm_ge hm_lt; dsimp [t_p, t_star]; linarith
          · have := hw_hi (m_idx + 1) (by omega) (by dsimp [m_idx]; omega); dsimp [t_p, t_star]; linarith
          · have hd := hD_star m_idx hm_lt
            have hmod : (m_idx + 1) % 6 = m_idx + 1 := by dsimp [m_idx]; omega
            rwa [hmod] at hd

  
  
  
  have f_lin : ∀ (a b : ℝ) (x y : R3), f (a • x + b • y) = a * f x + b * f y := by
    intro a b x y
    dsimp only [f]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

  have conv_ge : ∀ c : ℝ, Convex ℝ {z : R3 | c ≤ f z} := by
    intro c x hx y hy a b ha hb hab
    change c ≤ f x at hx
    change c ≤ f y at hy
    change c ≤ f (a • x + b • y)
    rw [f_lin]
    have h1 : a * c ≤ a * f x := mul_le_mul_of_nonneg_left hx ha
    have h2 : b * c ≤ b * f y := mul_le_mul_of_nonneg_left hy hb
    have h3 : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
    linarith

  have conv_le : ∀ c : ℝ, Convex ℝ {z : R3 | f z ≤ c} := by
    intro c x hx y hy a b ha hb hab
    change f x ≤ c at hx
    change f y ≤ c at hy
    change f (a • x + b • y) ≤ c
    rw [f_lin]
    have h1 : a * f x ≤ a * c := mul_le_mul_of_nonneg_left hx ha
    have h2 : b * f y ≤ b * c := mul_le_mul_of_nonneg_left hy hb
    have h3 : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
    linarith

  have hull_bounds : ∀ A B C : R3, f A ≤ f B → f B ≤ f C →
      (∀ z ∈ convexHull ℝ ({A, B, C} : Set R3), f A ≤ f z) ∧
      (∀ z ∈ convexHull ℝ ({A, B, C} : Set R3), f z ≤ f C) := by
    intro A B C hAB hBC
    have hSubGe : ({A, B, C} : Set R3) ⊆ {z : R3 | f A ≤ f z} := by
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      change f A ≤ f z
      rcases hz with rfl | rfl | rfl
      · exact le_rfl
      · exact hAB
      · exact le_trans hAB hBC
    have hSubLe : ({A, B, C} : Set R3) ⊆ {z : R3 | f z ≤ f C} := by
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      change f z ≤ f C
      rcases hz with rfl | rfl | rfl
      · exact le_trans hAB hBC
      · exact hBC
      · exact le_rfl
    exact ⟨fun z hz => convexHull_min hSubGe (conv_ge (f A)) hz,
           fun z hz => convexHull_min hSubLe (conv_le (f C)) hz⟩

  have hSegLeft : ∀ U A B C : R3, f U < f A → f A ≤ f B → f B ≤ f C →
      segment ℝ U A ∩ convexHull ℝ ({A, B, C} : Set R3) ⊆ {A} := by
    intro U A B C hUA hAB hBC x ⟨hx_seg, hx_hull⟩
    have hx_ge : f A ≤ f x := (hull_bounds A B C hAB hBC).1 x hx_hull
    rw [segment_eq_image] at hx_seg
    rcases hx_seg with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
    rw [f_lin] at hx_ge
    have hθ_eq : θ = 1 := by
      by_contra hne
      have hpos : 0 < 1 - θ := by
        have hlt : θ < 1 := lt_of_le_of_ne hθ1 hne
        linarith
      have hstrict : (1 - θ) * f U < (1 - θ) * f A := mul_lt_mul_of_pos_left hUA hpos
      have hsum : (1 - θ) * f A + θ * f A = f A := by ring
      linarith
    subst hθ_eq
    simp

  have hSegRight : ∀ A B C W : R3, f A ≤ f B → f B ≤ f C → f C < f W →
      segment ℝ C W ∩ convexHull ℝ ({A, B, C} : Set R3) ⊆ {C} := by
    intro A B C W hAB hBC hCW x ⟨hx_seg, hx_hull⟩
    have hx_le : f x ≤ f C := (hull_bounds A B C hAB hBC).2 x hx_hull
    rw [segment_eq_image] at hx_seg
    rcases hx_seg with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
    rw [f_lin] at hx_le
    have hθ_eq : θ = 0 := by
      by_contra hne
      have hpos : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm hne)
      have hstrict : θ * f C < θ * f W := mul_lt_mul_of_pos_left hCW hpos
      have hsum : (1 - θ) * f C + θ * f C = f C := by ring
      linarith
    subst hθ_eq
    simp

  have hSegDisjGt : ∀ A B C U W : R3, f A ≤ f B → f B ≤ f C → f C < f U → f C < f W →
      Disjoint (segment ℝ U W) (convexHull ℝ ({A, B, C} : Set R3)) := by
    intro A B C U W hAB hBC hCU hCW
    rw [Set.disjoint_left]
    intro x hx_seg hx_hull
    have hx_le : f x ≤ f C := (hull_bounds A B C hAB hBC).2 x hx_hull
    rw [segment_eq_image] at hx_seg
    rcases hx_seg with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
    rw [f_lin] at hx_le
    have h1 : (1 - θ) * f C ≤ (1 - θ) * f U :=
      mul_le_mul_of_nonneg_left (le_of_lt hCU) (by linarith)
    have h2 : θ * f C ≤ θ * f W :=
      mul_le_mul_of_nonneg_left (le_of_lt hCW) hθ0
    have hstrict : (1 - θ) * f C + θ * f C < (1 - θ) * f U + θ * f W := by
      by_cases hθ_pos : 0 < θ
      · have h2' : θ * f C < θ * f W := mul_lt_mul_of_pos_left hCW hθ_pos
        linarith
      · have h1' : (1 - θ) * f C < (1 - θ) * f U :=
          mul_lt_mul_of_pos_left hCU (by linarith)
        linarith
    have hsum : (1 - θ) * f C + θ * f C = f C := by ring
    linarith

  have hSpokeContract : ∀ (R_cur : List R3) (A_cur B_cur : R3) (ext_cur : List (List R3)),
      (let ch := [B_cur] ++ R_cur ++ [A_cur]
       ∀ P₁ P₂ P₃ : R3,
         ‖P₁ - V_star‖ < r_clr → ‖P₂ - V_star‖ < r_clr → ‖P₃ - V_star‖ < r_clr →
         (∀ r < R_cur.length + 1,
           Disjoint (segment ℝ (ch.getD r 0) (ch.getD (r + 1) 0))
             (convexHull ℝ ({P₁, P₂, P₃} : Set R3))) ∧
         (∀ c : Fin ext_cur.length,
           Disjoint (plPolyImage (ext_cur[c.val]'c.isLt))
             (convexHull ℝ ({P₁, P₂, P₃} : Set R3)))) →
      (let ch := [B_cur] ++ R_cur ++ [A_cur]
       ∀ X_p Y_p : R3,
         ‖X_p - V_star‖ < r_clr → ‖Y_p - V_star‖ < r_clr →
         segment ℝ (ch.getD 0 0) (ch.getD 1 0) ∩
           convexHull ℝ ({X_p, Y_p, B_cur} : Set R3) ⊆ {B_cur} ∧
         (∀ r, 0 < r → r < R_cur.length + 1 →
           Disjoint (segment ℝ (ch.getD r 0) (ch.getD (r + 1) 0))
             (convexHull ℝ ({X_p, Y_p, B_cur} : Set R3))) ∧
         (∀ c : Fin ext_cur.length,
           Disjoint (plPolyImage (ext_cur[c.val]'c.isLt))
             (convexHull ℝ ({X_p, Y_p, B_cur} : Set R3)))) →
      ∀ (m : ℕ) (qs : List R3),
        qs.length = m + 1 →
        IsEmbeddedPolygonalLink ((R_cur ++ [A_cur] ++ qs ++ [B_cur]) :: ext_cur) →
        (∀ q ∈ qs, ‖q - V_star‖ < r_clr) →
        List.Pairwise (fun x y : R3 => f x < f y) ([A_cur] ++ qs ++ [B_cur]) →
        PLLinkIsotopic
          ((R_cur ++ [A_cur] ++ qs ++ [B_cur]) :: ext_cur)
          ((R_cur ++ [A_cur] ++ [qs.getD 0 0] ++ [B_cur]) :: ext_cur) := by
    intro R_cur A_cur B_cur ext_cur hBallClr hSliverClr
    let L₁ : List R3 := R_cur ++ [A_cur]
    let K : ℕ := R_cur.length
    let ch : List R3 := [B_cur] ++ R_cur ++ [A_cur]
    have hL₁_len : L₁.length = K + 1 := by simp [L₁, K]
    have hch_0 : ch.getD 0 0 = B_cur := rfl
    have hch_succ : ∀ r : ℕ, ch.getD (r + 1) 0 = L₁.getD r 0 := fun _ => rfl
    have hL₁_last : L₁.getD K 0 = A_cur := by
      dsimp only [L₁, K]
      rw [getD_append_right R_cur [A_cur] 0 R_cur.length le_rfl, Nat.sub_self]
      rfl
    intro m
    induction m with
    | zero =>
        intro qs hlen _ _ _
        match qs with
        | [] => simp at hlen
        | [q₀] => exact Relation.ReflTransGen.refl
        | _ :: _ :: _ => simp at hlen
    | succ m' ih =>
        intro qs hlen hEmb hqs_ball hMono
        match qs with
        | [] => simp at hlen
        | [_] => simp at hlen
        | [q₀, q₁] =>
            have hMono' : List.Pairwise (fun x y : R3 => f x < f y) [A_cur, q₀, q₁, B_cur] := by
              simpa using hMono
            rw [List.pairwise_cons, List.pairwise_cons, List.pairwise_cons] at hMono'
            rcases hMono' with ⟨hAq, hq0_all, hq1_all, _⟩
            have hfAq₀ : f A_cur < f q₀ := hAq q₀ (by simp)
            have hfq₀q₁ : f q₀ < f q₁ := hq0_all q₁ (by simp)
            have hfq₁B : f q₁ < f B_cur := hq1_all B_cur (by simp)
            have hfq₀B : f q₀ < f B_cur := lt_trans hfq₀q₁ hfq₁B
            have hq₀_ne_B : q₀ ≠ B_cur := fun heq => (ne_of_lt hfq₀B) (congrArg f heq)
            have hq₀_ball : ‖q₀ - V_star‖ < r_clr := hqs_ball q₀ (by simp)
            have hq₁_ball : ‖q₁ - V_star‖ < r_clr := hqs_ball q₁ (by simp)
            obtain ⟨hSliv0, hSlivMid, hSlivExt⟩ := hSliverClr q₀ q₁ hq₀_ball hq₁_ball
            let P₀ : List R3 := R_cur ++ [A_cur] ++ [q₀, q₁] ++ [B_cur]
            let polys : List (List R3) := P₀ :: ext_cur
            have hP₀_eq : P₀ = L₁ ++ [q₀, q₁, B_cur] ++ [] := by
              simp [P₀, L₁, List.append_assoc]
            have hP₀_len : P₀.length = K + 4 := by
              rw [hP₀_eq, List.append_nil, List.length_append, hL₁_len]; rfl
            have hStep := (hEarContract polys (Nat.succ_pos _) L₁ q₀ q₁ B_cur [] hEmb
              hP₀_eq (by rw [hL₁_len]; omega) hq₀_ne_B ?_ ?_).2
            · have hset : polys.set 0 (L₁ ++ [q₀, B_cur] ++ []) =
                  (R_cur ++ [A_cur] ++ [[q₀, q₁].getD 0 0] ++ [B_cur]) :: ext_cur := by
                simp [polys, L₁, List.append_assoc]
              rw [hset] at hStep
              exact Relation.ReflTransGen.single hStep
            · intro k hk1 hk2
              change let U := P₀[k.val]'k.isLt
                let W := P₀[(k.val + 1) % P₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
                if k.val = (L₁.length + P₀.length - 1) % P₀.length then
                  segment ℝ U W ∩ convexHull ℝ ({q₀, q₁, B_cur} : Set R3) ⊆ {q₀}
                else if k.val = L₁.length + 2 then
                  segment ℝ U W ∩ convexHull ℝ ({q₀, q₁, B_cur} : Set R3) ⊆ {B_cur}
                else
                  Disjoint (segment ℝ U W) (convexHull ℝ ({q₀, q₁, B_cur} : Set R3))
              dsimp only
              rw [← List.getD_eq_getElem P₀ 0 k.isLt,
                  ← List.getD_eq_getElem P₀ 0 (Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))]
              have hmod_prev : (L₁.length + P₀.length - 1) % P₀.length = K := by
                rw [hL₁_len, hP₀_len]
                have hsum : K + 1 + (K + 4) - 1 = K + (K + 4) := by omega
                rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              have hnext_idx : L₁.length + 2 = K + 3 := by rw [hL₁_len]
              rw [hmod_prev, hnext_idx]
              have hk_lt : k.val < K + 4 := by simpa [polys, hP₀_len] using k.isLt
              rw [hL₁_len] at hk1 hk2
              split_ifs with hif1 hif2
              · rw [hif1]
                have hm1 : (K + 1) % P₀.length = K + 1 := by
                  rw [hP₀_len]; exact Nat.mod_eq_of_lt (by omega)
                rw [hm1, hP₀_eq]
                simp only [List.append_nil]
                rw [getD_append_left L₁ [q₀, q₁, B_cur] 0 K (by rw [hL₁_len]; omega), hL₁_last,
                    getD_append_right L₁ [q₀, q₁, B_cur] 0 (K + 1) (by rw [hL₁_len]),
                    hL₁_len, Nat.sub_self]
                exact hSegLeft A_cur q₀ q₁ B_cur hfAq₀ (le_of_lt hfq₀q₁) (le_of_lt hfq₁B)
              · rw [hif2]
                have hm1 : (K + 3 + 1) % P₀.length = 0 := by
                  rw [hP₀_len]; simp
                rw [hm1, hP₀_eq]
                simp only [List.append_nil]
                rw [getD_append_right L₁ [q₀, q₁, B_cur] 0 (K + 3) (by rw [hL₁_len]; omega),
                    hL₁_len, show K + 3 - (K + 1) = 2 by omega,
                    getD_append_left L₁ [q₀, q₁, B_cur] 0 0 (by rw [hL₁_len]; omega)]
                exact hSliv0
              · have hk_lt_K : k.val < K := by omega
                have hm1 : (k.val + 1) % P₀.length = k.val + 1 := by
                  rw [hP₀_len]; exact Nat.mod_eq_of_lt (by omega)
                rw [hm1, hP₀_eq]
                simp only [List.append_nil]
                rw [getD_append_left L₁ [q₀, q₁, B_cur] 0 k.val (by rw [hL₁_len]; omega),
                    getD_append_left L₁ [q₀, q₁, B_cur] 0 (k.val + 1) (by rw [hL₁_len]; omega),
                    ← hch_succ k.val, ← hch_succ (k.val + 1)]
                exact hSlivMid (k.val + 1) (by omega) (by dsimp [K] at hk_lt_K; omega)
            · rintro ⟨j_val, hj_lt⟩ hj0
              cases j_val with
              | zero => exact False.elim (hj0 rfl)
              | succ c =>
                  have hc : c < ext_cur.length := by simpa [polys] using hj_lt
                  exact hSlivExt ⟨c, hc⟩
        | q₀ :: q₁ :: q₂ :: rest =>
            have hMono_cons :
                List.Pairwise (fun x y : R3 => f x < f y)
                  (A_cur :: q₀ :: q₁ :: q₂ :: (rest ++ [B_cur])) := by
              simpa [List.append_assoc] using hMono
            rw [List.pairwise_cons, List.pairwise_cons, List.pairwise_cons, List.pairwise_cons] at hMono_cons
            rcases hMono_cons with ⟨hA_all, hq0_all, hq1_all, hq2_all, hrest_pw⟩
            have hfAq₀ : f A_cur < f q₀ := hA_all q₀ (by simp)
            have hfq₀q₁ : f q₀ < f q₁ := hq0_all q₁ (by simp)
            have hfq₁q₂ : f q₁ < f q₂ := hq1_all q₂ (by simp)
            have hfq₀q₂ : f q₀ < f q₂ := lt_trans hfq₀q₁ hfq₁q₂
            have hq₀_ne_q₂ : q₀ ≠ q₂ := fun heq => (ne_of_lt hfq₀q₂) (congrArg f heq)
            have hq₀_ball : ‖q₀ - V_star‖ < r_clr := hqs_ball q₀ (by simp)
            have hq₁_ball : ‖q₁ - V_star‖ < r_clr := hqs_ball q₁ (by simp)
            have hq₂_ball : ‖q₂ - V_star‖ < r_clr := hqs_ball q₂ (by simp)
            obtain ⟨hB_ch, hB_ext⟩ := hBallClr q₀ q₁ q₂ hq₀_ball hq₁_ball hq₂_ball
            let L₂ : List R3 := rest ++ [B_cur]
            have hL₂_len : L₂.length = rest.length + 1 := by simp [L₂]
            let P₀ : List R3 := R_cur ++ [A_cur] ++ (q₀ :: q₁ :: q₂ :: rest) ++ [B_cur]
            let polys : List (List R3) := P₀ :: ext_cur
            have hP₀_eq : P₀ = L₁ ++ [q₀, q₁, q₂] ++ L₂ := by
              simp [P₀, L₁, L₂, List.append_assoc]
            have hP₀_len : P₀.length = K + rest.length + 5 := by
              rw [hP₀_eq]; simp [hL₁_len, hL₂_len]; omega
            have hEarRes := hEarContract polys (Nat.succ_pos _) L₁ q₀ q₁ q₂ L₂ hEmb
              hP₀_eq (by rw [hL₁_len]; omega) hq₀_ne_q₂ ?_ ?_
            · obtain ⟨hEmb', hStep⟩ := hEarRes
              let qs' : List R3 := q₀ :: q₂ :: rest
              have hset : polys.set 0 (L₁ ++ [q₀, q₂] ++ L₂) =
                  (R_cur ++ [A_cur] ++ qs' ++ [B_cur]) :: ext_cur := by
                simp [polys, L₁, L₂, qs', List.append_assoc]
              rw [hset] at hEmb' hStep
              have hqs'_len : qs'.length = m' + 1 := by
                simp [qs'] at hlen ⊢; omega
              have hqs'_ball : ∀ q ∈ qs', ‖q - V_star‖ < r_clr := by
                intro q hq
                simp only [qs', List.mem_cons] at hq
                rcases hq with rfl | rfl | hmem
                · exact hq₀_ball
                · exact hq₂_ball
                · exact hqs_ball q (by simp [hmem])
              have hMono' : List.Pairwise (fun x y : R3 => f x < f y) ([A_cur] ++ qs' ++ [B_cur]) := by
                have htarget : [A_cur] ++ qs' ++ [B_cur] = A_cur :: q₀ :: q₂ :: (rest ++ [B_cur]) := by
                  simp [qs']
                rw [htarget, List.pairwise_cons, List.pairwise_cons, List.pairwise_cons]
                refine ⟨?_, ?_, hq2_all, hrest_pw⟩
                · intro z hz
                  apply hA_all z
                  simp only [List.mem_cons] at hz ⊢
                  rcases hz with rfl | rfl | hz'
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inr (Or.inl rfl))
                  · exact Or.inr (Or.inr (Or.inr hz'))
                · intro z hz
                  apply hq0_all z
                  simp only [List.mem_cons] at hz ⊢
                  rcases hz with rfl | hz'
                  · exact Or.inr (Or.inl rfl)
                  · exact Or.inr (Or.inr hz')
              have hRestIso := ih qs' hqs'_len hEmb' hqs'_ball hMono'
              exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single hStep) hRestIso
            · intro k hk1 hk2
              change let U := P₀[k.val]'k.isLt
                let W := P₀[(k.val + 1) % P₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
                if k.val = (L₁.length + P₀.length - 1) % P₀.length then
                  segment ℝ U W ∩ convexHull ℝ ({q₀, q₁, q₂} : Set R3) ⊆ {q₀}
                else if k.val = L₁.length + 2 then
                  segment ℝ U W ∩ convexHull ℝ ({q₀, q₁, q₂} : Set R3) ⊆ {q₂}
                else
                  Disjoint (segment ℝ U W) (convexHull ℝ ({q₀, q₁, q₂} : Set R3))
              dsimp only
              rw [← List.getD_eq_getElem P₀ 0 k.isLt,
                  ← List.getD_eq_getElem P₀ 0 (Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))]
              have hmod_prev : (L₁.length + P₀.length - 1) % P₀.length = K := by
                rw [hL₁_len, hP₀_len]
                have hsum : K + 1 + (K + rest.length + 5) - 1 = K + (K + rest.length + 5) := by omega
                rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              have hnext_idx : L₁.length + 2 = K + 3 := by rw [hL₁_len]
              rw [hmod_prev, hnext_idx]
              have hk_lt : k.val < K + rest.length + 5 := by simpa [polys, hP₀_len] using k.isLt
              rw [hL₁_len] at hk1 hk2
              have hL₁q_len : (L₁ ++ [q₀, q₁, q₂]).length = K + 4 := by
                rw [List.length_append, hL₁_len]; rfl
              split_ifs with hif1 hif2
              · rw [hif1]
                have hm1 : (K + 1) % P₀.length = K + 1 := by
                  rw [hP₀_len]; exact Nat.mod_eq_of_lt (by omega)
                rw [hm1, hP₀_eq,
                    getD_append_left (L₁ ++ [q₀, q₁, q₂]) L₂ 0 K (by rw [hL₁q_len]; omega),
                    getD_append_left L₁ [q₀, q₁, q₂] 0 K (by rw [hL₁_len]; omega), hL₁_last,
                    getD_append_left (L₁ ++ [q₀, q₁, q₂]) L₂ 0 (K + 1) (by rw [hL₁q_len]; omega),
                    getD_append_right L₁ [q₀, q₁, q₂] 0 (K + 1) (by rw [hL₁_len]),
                    hL₁_len, Nat.sub_self]
                exact hSegLeft A_cur q₀ q₁ q₂ hfAq₀ (le_of_lt hfq₀q₁) (le_of_lt hfq₁q₂)
              · rw [hif2]
                have hm1 : (K + 3 + 1) % P₀.length = K + 4 := by
                  rw [hP₀_len]; exact Nat.mod_eq_of_lt (by omega)
                rw [hm1, hP₀_eq,
                    getD_append_left (L₁ ++ [q₀, q₁, q₂]) L₂ 0 (K + 3) (by rw [hL₁q_len]; omega),
                    getD_append_right L₁ [q₀, q₁, q₂] 0 (K + 3) (by rw [hL₁_len]; omega),
                    hL₁_len, show K + 3 - (K + 1) = 2 by omega,
                    getD_append_right (L₁ ++ [q₀, q₁, q₂]) L₂ 0 (K + 4) (by rw [hL₁q_len]),
                    hL₁q_len, Nat.sub_self]
                have hL₂0_mem : L₂.getD 0 0 ∈ rest ++ [B_cur] := by
                  have h0lt : 0 < L₂.length := by rw [hL₂_len]; omega
                  rw [List.getD_eq_getElem L₂ 0 h0lt]
                  exact List.getElem_mem h0lt
                exact hSegRight q₀ q₁ q₂ (L₂.getD 0 0) (le_of_lt hfq₀q₁) (le_of_lt hfq₁q₂)
                  (hq2_all _ hL₂0_mem)
              · by_cases hk_lt_K : k.val < K
                · have hm1 : (k.val + 1) % P₀.length = k.val + 1 := by
                    rw [hP₀_len]; exact Nat.mod_eq_of_lt (by omega)
                  rw [hm1, hP₀_eq,
                      getD_append_left (L₁ ++ [q₀, q₁, q₂]) L₂ 0 k.val (by rw [hL₁q_len]; omega),
                      getD_append_left L₁ [q₀, q₁, q₂] 0 k.val (by rw [hL₁_len]; omega),
                      getD_append_left (L₁ ++ [q₀, q₁, q₂]) L₂ 0 (k.val + 1) (by rw [hL₁q_len]; omega),
                      getD_append_left L₁ [q₀, q₁, q₂] 0 (k.val + 1) (by rw [hL₁_len]; omega),
                      ← hch_succ k.val, ← hch_succ (k.val + 1)]
                  exact hB_ch (k.val + 1) (by dsimp [K] at hk_lt_K; omega)
                · by_cases hk_last : k.val = K + rest.length + 4
                  · rw [hk_last]
                    have hm1 : (K + rest.length + 4 + 1) % P₀.length = 0 := by
                      rw [hP₀_len]
                      have hsum : K + rest.length + 4 + 1 = K + rest.length + 5 := by omega
                      rw [hsum, Nat.mod_self]
                    rw [hm1, hP₀_eq,
                        getD_append_right (L₁ ++ [q₀, q₁, q₂]) L₂ 0 (K + rest.length + 4) (by rw [hL₁q_len]; omega),
                        hL₁q_len, show K + rest.length + 4 - (K + 4) = rest.length by omega,
                        getD_append_left (L₁ ++ [q₀, q₁, q₂]) L₂ 0 0 (by rw [hL₁q_len]; omega),
                        getD_append_left L₁ [q₀, q₁, q₂] 0 0 (by rw [hL₁_len]; omega)]
                    dsimp only [L₂]
                    rw [getD_append_right rest [B_cur] 0 rest.length le_rfl, Nat.sub_self]
                    exact hB_ch 0 (by omega)
                  · have hk_ge : K + 4 ≤ k.val := by omega
                    have hk_lt_last : k.val < K + rest.length + 4 := by omega
                    have hm1 : (k.val + 1) % P₀.length = k.val + 1 := by
                      rw [hP₀_len]; exact Nat.mod_eq_of_lt (by omega)
                    rw [hm1, hP₀_eq,
                        getD_append_right (L₁ ++ [q₀, q₁, q₂]) L₂ 0 k.val (by rw [hL₁q_len]; omega),
                        getD_append_right (L₁ ++ [q₀, q₁, q₂]) L₂ 0 (k.val + 1) (by rw [hL₁q_len]; omega),
                        hL₁q_len]
                    have hd1 : k.val - (K + 4) < L₂.length := by rw [hL₂_len]; omega
                    have hd2 : k.val + 1 - (K + 4) < L₂.length := by rw [hL₂_len]; omega
                    have hmem1 : L₂.getD (k.val - (K + 4)) 0 ∈ rest ++ [B_cur] := by
                      rw [List.getD_eq_getElem L₂ 0 hd1]
                      exact List.getElem_mem hd1
                    have hmem2 : L₂.getD (k.val + 1 - (K + 4)) 0 ∈ rest ++ [B_cur] := by
                      rw [List.getD_eq_getElem L₂ 0 hd2]
                      exact List.getElem_mem hd2
                    exact hSegDisjGt q₀ q₁ q₂ _ _ (le_of_lt hfq₀q₁) (le_of_lt hfq₁q₂)
                      (hq2_all _ hmem1) (hq2_all _ hmem2)
            · rintro ⟨j_val, hj_lt⟩ hj0
              cases j_val with
              | zero => exact False.elim (hj0 rfl)
              | succ c =>
                  have hc : c < ext_cur.length := by simpa [polys] using hj_lt
                  exact hB_ext ⟨c, hc⟩

  
  
  
  let edgeSlope : ℕ × ℕ → R3 :=
    fun e => ((1 : ℝ) / ((X e.1).2 - (X e.2).2)) • ((X e.1).1 - (X e.2).1)

  have hLevelDiff : ∀ (u₁ u₂ : ℝ) (e : ℕ × ℕ),
      plLevelPt X u₁ e - plLevelPt X u₂ e = (u₁ - u₂) • edgeSlope e := by
    intro u₁ u₂ e
    unfold plLevelPt
    dsimp only [edgeSlope]
    set D_e : ℝ := (X e.1).2 - (X e.2).2
    set A : R3 := (X e.1).1
    set B : R3 := (X e.2).1
    set α₁ : ℝ := (u₁ - (X e.2).2) / D_e
    set α₂ : ℝ := (u₂ - (X e.2).2) / D_e
    have hα : α₁ - α₂ = (u₁ - u₂) * ((1 : ℝ) / D_e) := by
      dsimp only [α₁, α₂]
      simp only [div_eq_mul_inv]
      ring
    calc (α₁ • A + (1 - α₁) • B) - (α₂ • A + (1 - α₂) • B)
        = (α₁ - α₂) • (A - B) := by
            simp only [sub_smul, smul_sub, one_smul]
            abel
      _ = ((u₁ - u₂) * ((1 : ℝ) / D_e)) • (A - B) := by rw [hα]
      _ = (u₁ - u₂) • (((1 : ℝ) / D_e) • (A - B)) := mul_smul _ _ _

  have hLevelNorm : ∀ (u₁ u₂ : ℝ) (e : ℕ × ℕ),
      ‖plLevelPt X u₁ e - plLevelPt X u₂ e‖ = |u₁ - u₂| * ‖edgeSlope e‖ := by
    intro u₁ u₂ e
    rw [hLevelDiff u₁ u₂ e, norm_smul, Real.norm_eq_abs]

  have hSpokeStarLo : ∀ m < L, plLevelPt X t_star (v₀, w m) = V_star := by
    intro m hm
    unfold plLevelPt
    have hlo := hw_lo m hm
    have hne : t_star - (X (w m)).2 ≠ 0 := by dsimp [t_star]; linarith
    change ((t_star - (X (w m)).2) / (t_star - (X (w m)).2)) • V_star +
      (1 - (t_star - (X (w m)).2) / (t_star - (X (w m)).2)) • (X (w m)).1 = V_star
    rw [div_self hne]
    simp

  have hSpokeStarHi : ∀ u : ℕ, plLevelPt X t_star (u, v₀) = V_star := by
    intro u
    unfold plLevelPt
    change ((t_star - t_star) / ((X u).2 - t_star)) • (X u).1 +
      (1 - (t_star - t_star) / ((X u).2 - t_star)) • V_star = V_star
    simp

  let allEdges : List (ℕ × ℕ) :=
    R_mid ++ [e_in, e_out] ++ extCycs.flatMap id ++
      (List.range L).map (fun m => (v₀, w m)) ++
      (List.range (6 - L)).map (fun r => (w (5 - r), v₀))

  let M_all : ℝ := (allEdges.map (fun e => ‖edgeSlope e‖)).foldr max 1
  have hM_ge1 : 1 ≤ M_all := by
    dsimp only [M_all]
    suffices ∀ xs : List ℝ, 1 ≤ xs.foldr max 1 from this _
    intro xs
    induction xs with
    | nil => exact le_rfl
    | cons hd tl ih => exact le_trans ih (le_max_right hd _)
  have hM_pos : 0 < M_all := lt_of_lt_of_le zero_lt_one hM_ge1

  have hSlope_le : ∀ e ∈ allEdges, ‖edgeSlope e‖ ≤ M_all := by
    intro e he
    dsimp only [M_all]
    suffices ∀ xs : List (ℕ × ℕ), e ∈ xs →
        ‖edgeSlope e‖ ≤ (xs.map (fun x => ‖edgeSlope x‖)).foldr max 1 from this allEdges he
    intro xs hmem
    induction xs with
    | nil => cases hmem
    | cons hd tl ih =>
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | htl
        · exact le_max_left _ _
        · exact le_trans (ih htl) (le_max_right _ _)

  let r₀ : ℝ := min r_clr δ_pert
  have hr₀_pos : 0 < r₀ := lt_min hr_clr hδ_pert
  have hr₀_clr : r₀ ≤ r_clr := min_le_left _ _
  have hr₀_pert : r₀ ≤ δ_pert := min_le_right _ _

  let η : ℝ := min (δ_win / 2) (r₀ / (2 * M_all))
  have hη_pos : 0 < η := lt_min (by linarith) (div_pos hr₀_pos (by linarith))
  have hη_lt : η < δ_win := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hη_mem : η ∈ Set.Ioo (0 : ℝ) δ_win := ⟨hη_pos, hη_lt⟩

  have hηM_lt : η * M_all < r₀ := by
    have hη_le : η ≤ r₀ / (2 * M_all) := min_le_right _ _
    have h1 : η * M_all ≤ (r₀ / (2 * M_all)) * M_all :=
      mul_le_mul_of_nonneg_right hη_le (le_of_lt hM_pos)
    have h2 : (r₀ / (2 * M_all)) * M_all = r₀ / 2 := by
      have hne : M_all ≠ 0 := ne_of_gt hM_pos
      field_simp [hne]
    linarith

  have hEdgeClose : ∀ t : ℝ, |t - t_star| = η →
      ∀ e ∈ allEdges, ‖plLevelPt X t e - plLevelPt X t_star e‖ < r₀ := by
    intro t habs e he
    rw [hLevelNorm t t_star e, habs]
    have hle : η * ‖edgeSlope e‖ ≤ η * M_all :=
      mul_le_mul_of_nonneg_left (hSlope_le e he) (le_of_lt hη_pos)
    linarith

  have hAtSlice : ∀ t : ℝ, |t - t_star| = η →
      let R_cur := R_mid.map (plLevelPt X t)
      let A_cur := plLevelPt X t e_in
      let B_cur := plLevelPt X t e_out
      let ext_cur := extCycs.map (fun cyc => cyc.map (plLevelPt X t))
      let ch := [B_cur] ++ R_cur ++ [A_cur]
      ((∀ P₁ P₂ P₃ : R3,
          ‖P₁ - V_star‖ < r_clr → ‖P₂ - V_star‖ < r_clr → ‖P₃ - V_star‖ < r_clr →
          (∀ r < R_cur.length + 1,
            Disjoint (segment ℝ (ch.getD r 0) (ch.getD (r + 1) 0))
              (convexHull ℝ ({P₁, P₂, P₃} : Set R3))) ∧
          (∀ c : Fin ext_cur.length,
            Disjoint (plPolyImage (ext_cur[c.val]'c.isLt))
              (convexHull ℝ ({P₁, P₂, P₃} : Set R3)))) ∧
        (∀ X_p Y_p : R3,
          ‖X_p - V_star‖ < r_clr → ‖Y_p - V_star‖ < r_clr →
          segment ℝ (ch.getD 0 0) (ch.getD 1 0) ∩
            convexHull ℝ ({X_p, Y_p, B_cur} : Set R3) ⊆ {B_cur} ∧
          (∀ r, 0 < r → r < R_cur.length + 1 →
            Disjoint (segment ℝ (ch.getD r 0) (ch.getD (r + 1) 0))
              (convexHull ℝ ({X_p, Y_p, B_cur} : Set R3))) ∧
          (∀ c : Fin ext_cur.length,
            Disjoint (plPolyImage (ext_cur[c.val]'c.isLt))
              (convexHull ℝ ({X_p, Y_p, B_cur} : Set R3))))) ∧
      (∀ q₀ : R3, ‖q₀ - V_star‖ < δ_pert →
        PLLinkIsotopic (c2AssembleLink X R_mid e_in e_out extCycs t [q₀]) P_base) := by
    intro t habs
    let R_cur := R_mid.map (plLevelPt X t)
    let R_base := R_mid.map (plLevelPt X t_star)
    let A_cur := plLevelPt X t e_in
    let A_star := plLevelPt X t_star e_in
    let B_cur := plLevelPt X t e_out
    let B_star := plLevelPt X t_star e_out
    let ext_cur := extCycs.map (fun cyc => cyc.map (plLevelPt X t))
    let ext_base := extCycs.map (fun cyc => cyc.map (plLevelPt X t_star))
    have hR_dist : ∀ idx < R_mid.length, ‖R_cur.getD idx 0 - R_base.getD idx 0‖ < r₀ := by
      intro idx hidx
      have hidx_c : idx < R_cur.length := by simp [R_cur, hidx]
      have hidx_b : idx < R_base.length := by simp [R_base, hidx]
      rw [List.getD_eq_getElem R_cur 0 hidx_c, List.getD_eq_getElem R_base 0 hidx_b]
      simp only [R_cur, R_base, List.getElem_map]
      apply hEdgeClose t habs (R_mid[idx]'hidx)
      have hmem : R_mid[idx]'hidx ∈ R_mid := List.getElem_mem hidx
      simp [allEdges, hmem]
    have hA_dist : ‖A_cur - A_star‖ < r₀ :=
      hEdgeClose t habs e_in (by simp [allEdges])
    have hB_dist : ‖B_cur - B_star‖ < r₀ :=
      hEdgeClose t habs e_out (by simp [allEdges])
    have hext_cur_get : ∀ (c : ℕ) (hc : c < extCycs.length),
        ext_cur.getD c [] = (extCycs[c]'hc).map (plLevelPt X t) := by
      intro c hc
      have hc' : c < ext_cur.length := by simp [ext_cur, hc]
      rw [List.getD_eq_getElem ext_cur [] hc']
      simp [ext_cur]
    have hext_base_get : ∀ (c : ℕ) (hc : c < extCycs.length),
        ext_base.getD c [] = (extCycs[c]'hc).map (plLevelPt X t_star) := by
      intro c hc
      have hc' : c < ext_base.length := by simp [ext_base, hc]
      rw [List.getD_eq_getElem ext_base [] hc']
      simp [ext_base]
    have hext_dist : ∀ (c : ℕ) (hc : c < extCycs.length)
        (k : ℕ) (hk : k < (extCycs[c]'hc).length),
        ‖(ext_cur.getD c []).getD k 0 - (ext_base.getD c []).getD k 0‖ < r₀ := by
      intro c hc k hk
      rw [hext_cur_get c hc, hext_base_get c hc]
      have hk_c : k < ((extCycs[c]'hc).map (plLevelPt X t)).length := by simp [hk]
      have hk_b : k < ((extCycs[c]'hc).map (plLevelPt X t_star)).length := by simp [hk]
      rw [List.getD_eq_getElem _ 0 hk_c, List.getD_eq_getElem _ 0 hk_b]
      simp only [List.getElem_map]
      apply hEdgeClose t habs ((extCycs[c]'hc)[k]'hk)
      simp only [allEdges, List.mem_append]
      left; left; right
      exact List.mem_flatMap.mpr ⟨extCycs[c]'hc, List.getElem_mem hc, List.getElem_mem hk⟩
    refine ⟨?_, ?_⟩
    · exact hClr R_cur A_cur B_cur ext_cur
        (by simp [R_cur])
        (fun idx hidx => lt_of_lt_of_le (hR_dist idx (by simpa [R_base] using hidx)) hr₀_clr)
        (lt_of_lt_of_le hA_dist hr₀_clr)
        (lt_of_lt_of_le hB_dist hr₀_clr)
        (by simp [ext_cur])
        (by
          intro c hc
          have hc' : c < extCycs.length := by simpa [ext_base] using hc
          rw [hext_cur_get c hc', hext_base_get c hc', List.length_map, List.length_map])
        (by
          intro c hc k hk
          have hc' : c < extCycs.length := by simpa [ext_base] using hc
          have hk' : k < (extCycs[c]'hc').length := by
            rwa [hext_base_get c hc', List.length_map] at hk
          exact lt_of_lt_of_le (hext_dist c hc' k hk') hr₀_clr)
    · intro q₀ hq₀
      let polys' := c2AssembleLink X R_mid e_in e_out extCycs t [q₀]
      have hFwd : PLLinkIsotopic P_base polys' := by
        refine (hPertBall polys' (by simp [polys', c2AssembleLink]) ?_ ?_).2
        · intro c hc
          have hc_len : c < extCycs.length + 1 := by simpa [P_base, c2AssembleLink] using hc
          cases c with
          | zero => simp [polys', c2AssembleLink]
          | succ c' =>
              have hc' : c' < extCycs.length := by omega
              change (ext_cur.getD c' []).length = (ext_base.getD c' []).length
              rw [hext_cur_get c' hc', hext_base_get c' hc', List.length_map, List.length_map]
        · intro c hc k hk
          have hc_len : c < extCycs.length + 1 := by simpa [P_base, c2AssembleLink] using hc
          cases c with
          | zero =>
              have hk_len : k < R_mid.length + 3 := by
                simpa [P_base, c2AssembleLink] using hk
              have hp0 : polys'.getD 0 [] = R_cur ++ [A_cur, q₀, B_cur] := by
                simp [polys', c2AssembleLink, R_cur, A_cur, B_cur, List.append_assoc]
              have hb0 : P_base.getD 0 [] = R_base ++ [A_star, V_star, B_star] := by
                simp [P_base, c2AssembleLink, R_base, A_star, V_star, B_star, List.append_assoc]
              have hlenR : R_cur.length = R_mid.length := by simp [R_cur]
              have hlenB : R_base.length = R_mid.length := by simp [R_base]
              rw [hp0, hb0]
              by_cases hkR : k < R_mid.length
              · rw [getD_append_left R_cur [A_cur, q₀, B_cur] 0 k (by omega),
                    getD_append_left R_base [A_star, V_star, B_star] 0 k (by omega)]
                exact lt_of_lt_of_le (hR_dist k hkR) hr₀_pert
              · rw [getD_append_right R_cur [A_cur, q₀, B_cur] 0 k (by omega),
                    getD_append_right R_base [A_star, V_star, B_star] 0 k (by omega),
                    hlenR, hlenB]
                rcases (by omega : k - R_mid.length = 0 ∨ k - R_mid.length = 1 ∨ k - R_mid.length = 2) with h0 | h1 | h2
                · rw [h0]; exact lt_of_lt_of_le hA_dist hr₀_pert
                · rw [h1]; exact hq₀
                · rw [h2]; exact lt_of_lt_of_le hB_dist hr₀_pert
          | succ c' =>
              have hc' : c' < extCycs.length := by omega
              change ‖(ext_cur.getD c' []).getD k 0 - (ext_base.getD c' []).getD k 0‖ < δ_pert
              have hk_base : k < (ext_base.getD c' []).length := by
                simpa [P_base, c2AssembleLink, ext_base] using hk
              have hk' : k < (extCycs[c']'hc').length := by
                rwa [hext_base_get c' hc', List.length_map] at hk_base
              exact lt_of_lt_of_le (hext_dist c' hc' k hk') hr₀_pert
      exact iso_symm hFwd

  
  
  
  refine ⟨η, hη_mem, ?_⟩
  let t_m := t_star - η
  let t_p := t_star + η
  obtain ⟨hMono_m, hMono_p⟩ := hChainMono η hη_mem
  obtain ⟨hEmb_m, hEmb_p⟩ := hEmb_cur η hη_mem
  have habs_m : |t_m - t_star| = η := by
    have hsub : t_m - t_star = -η := by dsimp [t_m]; ring
    rw [hsub, abs_neg, abs_of_pos hη_pos]
  have habs_p : |t_p - t_star| = η := by
    have hsub : t_p - t_star = η := by dsimp [t_p]; ring
    rw [hsub, abs_of_pos hη_pos]
  obtain ⟨⟨hBall_m, hSliv_m⟩, hClose_m⟩ := hAtSlice t_m habs_m
  obtain ⟨⟨hBall_p, hSliv_p⟩, hClose_p⟩ := hAtSlice t_p habs_p

  have hSpokeDist_m : ∀ m < L, ‖plLevelPt X t_m (v₀, w m) - V_star‖ < r₀ := by
    intro m hm
    rw [← hSpokeStarLo m hm]
    apply hEdgeClose t_m habs_m (v₀, w m)
    have hmem : (v₀, w m) ∈ (List.range L).map (fun k => (v₀, w k)) :=
      List.mem_map.mpr ⟨m, List.mem_range.mpr hm, rfl⟩
    simp [allEdges, hmem]

  have hSpokeDist_p : ∀ r < 6 - L, ‖plLevelPt X t_p (w (5 - r), v₀) - V_star‖ < r₀ := by
    intro r hr
    rw [← hSpokeStarHi (w (5 - r))]
    apply hEdgeClose t_p habs_p (w (5 - r), v₀)
    have hmem : (w (5 - r), v₀) ∈ (List.range (6 - L)).map (fun k => (w (5 - k), v₀)) :=
      List.mem_map.mpr ⟨r, List.mem_range.mpr hr, rfl⟩
    simp [allEdges, hmem]

  constructor
  · let qs_m := (List.range L).map (fun m => plLevelPt X t_m (v₀, w m))
    have hContract_m := hSpokeContract
      (R_mid.map (plLevelPt X t_m)) (plLevelPt X t_m e_in) (plLevelPt X t_m e_out)
      (extCycs.map (fun cyc => cyc.map (plLevelPt X t_m)))
      hBall_m hSliv_m (L - 1) qs_m
      (by simp [qs_m]; omega)
      hEmb_m
      (by
        intro q hq
        rcases List.mem_map.mp hq with ⟨m, hm, rfl⟩
        exact lt_of_lt_of_le (hSpokeDist_m m (List.mem_range.mp hm)) hr₀_clr)
      hMono_m
    have hq0_m : ‖qs_m.getD 0 0 - V_star‖ < δ_pert := by
      have h0lt : 0 < qs_m.length := by simp [qs_m]; omega
      rw [List.getD_eq_getElem qs_m 0 h0lt]
      simp only [qs_m, List.getElem_map, List.getElem_range]
      exact lt_of_lt_of_le (hSpokeDist_m 0 (by omega)) hr₀_pert
    exact Relation.ReflTransGen.trans hContract_m (hClose_m (qs_m.getD 0 0) hq0_m)
  · let qs_p := (List.range (6 - L)).map (fun r => plLevelPt X t_p (w (5 - r), v₀))
    have hContract_p := hSpokeContract
      (R_mid.map (plLevelPt X t_p)) (plLevelPt X t_p e_in) (plLevelPt X t_p e_out)
      (extCycs.map (fun cyc => cyc.map (plLevelPt X t_p)))
      hBall_p hSliv_p (6 - L - 1) qs_p
      (by simp [qs_p]; omega)
      hEmb_p
      (by
        intro q hq
        rcases List.mem_map.mp hq with ⟨r, hr, rfl⟩
        exact lt_of_lt_of_le (hSpokeDist_p r (List.mem_range.mp hr)) hr₀_clr)
      hMono_p
    have hq0_p : ‖qs_p.getD 0 0 - V_star‖ < δ_pert := by
      have h0lt : 0 < qs_p.length := by simp [qs_p]; omega
      rw [List.getD_eq_getElem qs_p 0 h0lt]
      simp only [qs_p, List.getElem_map, List.getElem_range]
      exact lt_of_lt_of_le (hSpokeDist_p 0 (by omega)) hr₀_pert
    exact Relation.ReflTransGen.trans hContract_p (hClose_p (qs_p.getD 0 0) hq0_p)


theorem locally_flat_c2_vertex_transition (D : PlanarDiagram) (R : ℕ) (X : ℕ → R3 × ℝ)
    (hPL : IsLocallyFlatPLSliceDisk D R X)
    (hDirNd : (hexPolarDirEdges R).Nodup)
    (hDirRev : ∀ e ∈ hexPolarDirEdges R,
      (hexPolarNumIntVerts R ≤ e.1 ∧ hexPolarNumIntVerts R ≤ e.2) ∨
      (e.2, e.1) ∈ hexPolarDirEdges R)
    (hDesc : ∀ u : ℕ, 0 < u → u < hexPolarNumVerts R →
      ∃ u' < u, ∃ T ∈ hexPolarTriangles R,
        u ∈ [T.1, T.2.1, T.2.2] ∧ u' ∈ [T.1, T.2.1, T.2.2])
    (hLink : ∀ v < hexPolarNumIntVerts R,
      (hexPolarLink R v).length = 6 ∧ (hexPolarLink R v).Nodup)
    (hRegSlice : ∀ t : ℝ, 0 < t →
      (∀ v < hexPolarNumIntVerts R, t ≠ (X v).2) →
      (∃ v < hexPolarNumIntVerts R, t < (X v).2) →
      IsEmbeddedPolygonalLink (rawSlicePolys R X t) ∧
        IsValidSurfLabeling
          (rawSlicePolys R X t) (rawSliceSurfComps R X t) (rawSliceNumSecond R X t))
    (hPert : ∀ polys : List (List R3),
      IsEmbeddedPolygonalLink polys →
      ∃ δ_pert : ℝ, 0 < δ_pert ∧
        ∀ polys' : List (List R3),
          polys'.length = polys.length →
          (∀ c < polys.length, (polys'.getD c []).length = (polys.getD c []).length) →
          (∀ c < polys.length, ∀ k < (polys.getD c []).length,
            ‖(polys'.getD c []).getD k 0 - (polys.getD c []).getD k 0‖ < δ_pert) →
          IsEmbeddedPolygonalLink polys' ∧ PLLinkIsotopic polys polys')
    (v₀ : ℕ) (hv₀ : v₀ < hexPolarNumIntVerts R)
    (hc : plSignChanges R X v₀ = 2)
    (h_hi : ∃ v_hi < hexPolarNumIntVerts R, (X v₀).2 < (X v_hi).2)
    (δ_win : ℝ) (hδ_pos : 0 < δ_win) (hδ_lt : δ_win < (X v₀).2)
    (h_sep : ∀ u < hexPolarNumIntVerts R, u ≠ v₀ → δ_win < |(X u).2 - (X v₀).2|) :
    ∃ η ∈ Set.Ioo (0 : ℝ) δ_win,
      ∃ (P_base : List (List R3)) (scs_base : List ℕ),
        rawSliceNumSecond R X ((X v₀).2 - η) = rawSliceNumSecond R X ((X v₀).2 + η) ∧
        IsEmbeddedPolygonalLink P_base ∧
        IsValidSurfLabeling P_base scs_base (rawSliceNumSecond R X ((X v₀).2 - η)) ∧
        PermutedLinkEquiv
          (rawSlicePolys R X ((X v₀).2 - η))
          (rawSliceSurfComps R X ((X v₀).2 - η))
          (rawSliceNumSecond R X ((X v₀).2 - η))
          P_base scs_base (rawSliceNumSecond R X ((X v₀).2 - η)) ∧
        PermutedLinkEquiv
          (rawSlicePolys R X ((X v₀).2 + η))
          (rawSliceSurfComps R X ((X v₀).2 + η))
          (rawSliceNumSecond R X ((X v₀).2 + η))
          P_base scs_base (rawSliceNumSecond R X ((X v₀).2 + η)) :=
by
  rcases hPL.1 with ⟨hR, _hSingle, hBdy, _hIntPos, _hIntDist, hInj4, _hStarCrit, _hCollar⟩
  have hTriBounds := (hex_polar_ring_and_triangle_bounds R hR).2.2.2
  have hTriV : ∀ T ∈ hexPolarTriangles R,
      T.1 < hexPolarNumVerts R ∧ T.2.1 < hexPolarNumVerts R ∧
      T.2.2 < hexPolarNumVerts R ∧ List.Nodup [T.1, T.2.1, T.2.2] := by
    intro T hT
    rcases hTriBounds T hT with ⟨h1, h2, h3, h4, _⟩
    exact ⟨h1, h2, h3, h4⟩
  have hTriNd : ∀ T ∈ hexPolarTriangles R, List.Nodup [T.1, T.2.1, T.2.2] :=
    fun T hT => (hTriV T hT).2.2.2
  have hTriDet : ∀ T ∈ hexPolarTriangles R,
      0 < ((hexPolarPoint R 0 T.2.1).1 - (hexPolarPoint R 0 T.1).1) *
            ((hexPolarPoint R 0 T.2.2).2 - (hexPolarPoint R 0 T.1).2) -
          ((hexPolarPoint R 0 T.2.1).2 - (hexPolarPoint R 0 T.1).2) *
            ((hexPolarPoint R 0 T.2.2).1 - (hexPolarPoint R 0 T.1).1) := by
    intro T hT
    rcases hTriBounds T hT with ⟨_, _, _, _, _, _, _, _, _, _, hArea⟩
    have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
    have hpos : (0 : ℝ) < 3 / (4 * (R : ℝ) ^ 2) := by positivity
    exact lt_of_lt_of_le hpos hArea
  have hLinkTri := (hex_polar_link_six_cycle R hR v₀ hv₀).2
  obtain ⟨k₀, L, _hk₀, hL, hw_nd, hw_lt, hw_lo, hw_hi, hStarMem, hStarChar, hTransComp, hSubEq⟩ :=
    c2_star_arcs_and_sublevel_bijection R X v₀ δ_win hR hBdy hTriV hDirNd hv₀
      (hLink v₀ hv₀) hLinkTri hc hδ_pos hδ_lt h_sep
  let w : ℕ → ℕ := fun m => (hexPolarLink R v₀).getD ((k₀ + m) % 6) 0
  obtain ⟨R_mid, extCycs, hExtEdgesFull, hEmb_base, hSliceSplit⟩ :=
    c2_slice_cycle_split_and_base_embedded R X v₀ L w δ_win
      hR hBdy hInj4 hDirNd hDirRev hDesc hTriV hTriDet hRegSlice
      hv₀ h_hi hδ_pos hδ_lt h_sep hL hw_nd hw_lt hw_lo hw_hi hStarMem hStarChar hTransComp
  let e_in : ℕ × ℕ := (w 5, w 0)
  let e_out : ℕ × ℕ := (w L, w (L - 1))
  let P_base : List (List R3) := c2AssembleLink X R_mid e_in e_out extCycs (X v₀).2 [(X v₀).1]
  have hExtEdges : ∀ e ∈ R_mid ++ [e_in, e_out] ++ extCycs.flatMap id,
      (X v₀).2 + δ_win < (X e.1).2 ∧ (X e.2).2 < (X v₀).2 - δ_win :=
    fun e he => (hExtEdgesFull e he).2.2.2.2
  have hEmb_cur : ∀ η ∈ Set.Ioo (0 : ℝ) δ_win,
      let t_m := (X v₀).2 - η
      let t_p := (X v₀).2 + η
      IsEmbeddedPolygonalLink (c2AssembleLink X R_mid e_in e_out extCycs t_m
        ((List.range L).map (fun m => plLevelPt X t_m (v₀, w m)))) ∧
      IsEmbeddedPolygonalLink (c2AssembleLink X R_mid e_in e_out extCycs t_p
        ((List.range (6 - L)).map (fun r => plLevelPt X t_p (w (5 - r), v₀)))) :=
    fun η hη => ⟨(hSliceSplit η hη).1, (hSliceSplit η hη).2.1⟩
  obtain ⟨δ_pert, hδ_pert, hPertBall⟩ := hPert P_base hEmb_base
  obtain ⟨hEarContract, hEarExpand, hClrEx⟩ := pl_ear_move_and_sliver_clearance
  have hEmb_base_form :
      IsEmbeddedPolygonalLink
        (((R_mid.map (plLevelPt X (X v₀).2)) ++
            [plLevelPt X (X v₀).2 e_in, (X v₀).1, plLevelPt X (X v₀).2 e_out]) ::
          extCycs.map (fun cyc => cyc.map (plLevelPt X (X v₀).2))) := by
    simpa [P_base, c2AssembleLink, List.append_assoc] using hEmb_base
  obtain ⟨r_clr, hr_clr, hClr⟩ :=
    hClrEx (R_mid.map (plLevelPt X (X v₀).2))
      (plLevelPt X (X v₀).2 e_in) (X v₀).1 (plLevelPt X (X v₀).2 e_out)
      (extCycs.map (fun cyc => cyc.map (plLevelPt X (X v₀).2)))
      hEmb_base_form
  have hContr : ∃ η ∈ Set.Ioo (0 : ℝ) δ_win,
      let t_m := (X v₀).2 - η
      let t_p := (X v₀).2 + η
      PLLinkIsotopic
        (c2AssembleLink X R_mid e_in e_out extCycs t_m
          ((List.range L).map (fun m => plLevelPt X t_m (v₀, w m))))
        P_base ∧
      PLLinkIsotopic
        (c2AssembleLink X R_mid e_in e_out extCycs t_p
          ((List.range (6 - L)).map (fun r => plLevelPt X t_p (w (5 - r), v₀))))
        P_base := by
    rcases hPL.2 v₀ hv₀ hc with hFlatXY | hFlatCoord
    · exact c2_left_disjunct_star_contraction R X v₀ L w δ_win r_clr δ_pert R_mid extCycs
        hδ_pos hr_clr hδ_pert hL hw_nd hw_lt hw_lo hw_hi hTriNd hStarMem hExtEdges
        hFlatXY hEmb_cur hPertBall hEarContract hEarExpand hClr
    · exact c2_right_disjunct_monotone_contraction R X v₀ L w δ_win r_clr δ_pert R_mid extCycs
        hδ_pos hr_clr hδ_pert hL hw_lo hw_hi hStarMem hExtEdges
        hFlatCoord hEmb_cur hPertBall hEarContract
        (fun R_cur A_cur B_cur ext_cur h1 h2 h3 h4 h5 h6 h7 =>
          let h := hClr R_cur A_cur B_cur ext_cur h1 h2 h3 h4 h5 h6 h7
          ⟨h.1, h.2.2⟩)
  obtain ⟨η, hη, hIso_m, hIso_p⟩ := hContr
  obtain ⟨hq_eq, τ_inv, hτ0, hτbij, hτ_u, hτ_v0⟩ := hSubEq η hη
  obtain ⟨scs_base, σ_m, σ_p, hSurf_base, hScs_m, hScs_p, hRot_m, hRot_p⟩ :=
    (hSliceSplit η hη).2.2 τ_inv hτ0 hτbij hτ_u hτ_v0
  refine ⟨η, hη, P_base, scs_base, hq_eq, hEmb_base, hSurf_base, ?_, ?_⟩
  · refine ⟨rfl, σ_m, id, rfl, Set.bijOn_id _,
      Relation.ReflTransGen.trans hRot_m hIso_m, ?_⟩
    simpa only [id_eq] using hScs_m
  · exact ⟨rfl, σ_p, τ_inv, hτ0, hτbij,
      Relation.ReflTransGen.trans hRot_p hIso_p, hScs_p⟩


theorem isolated_free_circle_extraction (P_ext : List (List R3)) (C_star : List R3) (p_star : ℝ × ℝ) (r₀ : ℝ)
    (hReg : IsRegularPolygonalLink P_ext)
    (hLen : 3 ≤ C_star.length)
    (hXYInj : ∀ s₁ ∈ Set.Ico (0 : ℝ) (C_star.length : ℝ),
      ∀ s₂ ∈ Set.Ico (0 : ℝ) (C_star.length : ℝ),
        projXY (plCurve C_star s₁) = projXY (plCurve C_star s₂) → s₁ = s₂)
    (hr₀ : 0 < r₀)
    (hExtOut : ∀ P ∈ P_ext, ∀ x ∈ plPolyImage P, r₀ ≤ dist (projXY x) p_star)
    (hStarIn : ∀ q ∈ C_star, dist (projXY q) p_star < r₀ / 2) :
    IsRegularPolygonalLink (P_ext ++ [C_star]) ∧
    ∀ (scs_ext : List ℕ) (α q_base q_aug : ℕ),
      scs_ext.length = P_ext.length →
      ∃ cR : Bool,
        extractCheckerboardLink (P_ext ++ [C_star]) (scs_ext ++ [α]) q_aug =
          { extractCheckerboardLink P_ext scs_ext q_base with
            numFree := (extractCheckerboardLink P_ext scs_ext q_base).numFree + 1
            freeRightColor := (extractCheckerboardLink P_ext scs_ext q_base).freeRightColor ++ [cR]
            numSecondComps := q_aug
            freeSurfComp := (extractCheckerboardLink P_ext scs_ext q_base).freeSurfComp ++ [α] } :=
by
  
  
  
  have hProjXY_lin : ∀ (a b : ℝ) (u v : R3),
      projXY (a • u + b • v) = a • projXY u + b • projXY v := by
    intro a b u v
    unfold projXY
    ext <;> simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

  have hPlCurve_edge : ∀ (P : List R3), 0 < P.length → ∀ k < P.length,
      ∀ β ∈ Set.Ico (0 : ℝ) 1,
        plCurve P ((k : ℝ) + β) =
          (1 - β) • (P.getD k 0) + β • (P.getD ((k + 1) % P.length) 0) := by
    intro P hPpos k hk β hβ
    have hne : P.length ≠ 0 := Nat.ne_of_gt hPpos
    have hn_pos : (0 : ℝ) < (P.length : ℝ) := Nat.cast_pos.mpr hPpos
    have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have ht_nonneg : 0 ≤ (k : ℝ) + β := by linarith [hβ.1]
    have ht_lt : (k : ℝ) + β < (P.length : ℝ) := by
      have hk1 : (k : ℝ) + 1 ≤ (P.length : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
      linarith [hβ.2]
    have hdiv_floor : Int.floor (((k : ℝ) + β) / (P.length : ℝ)) = 0 := by
      rw [Int.floor_eq_iff]
      refine ⟨?_, ?_⟩
      · simpa using div_nonneg ht_nonneg (le_of_lt hn_pos)
      · simpa using (div_lt_one hn_pos).mpr ht_lt
    have hs_floor : Int.floor ((k : ℝ) + β) = (k : ℤ) := by
      rw [Int.floor_eq_iff]
      exact ⟨by simp [hβ.1], by simp [hβ.2]⟩
    unfold plCurve
    rw [dif_neg hne]
    dsimp only
    rw [← List.getD_eq_getElem P 0 _, ← List.getD_eq_getElem P 0 _]
    rw [hdiv_floor]
    simp only [Int.cast_zero, mul_zero, sub_zero]
    rw [hs_floor, Int.toNat_natCast, Nat.mod_eq_of_lt hk]
    have hα : (k : ℝ) + β - (k : ℝ) = β := by ring
    rw [hα]

  have hPlCurve_vert : ∀ (P : List R3) (k : ℕ) (hk : k < P.length),
      plCurve P (k : ℝ) = P[k]'hk ∧ P[k]'hk ∈ plPolyImage P := by
    intro P k hk
    have hPpos : 0 < P.length := Nat.zero_lt_of_lt hk
    have heq := hPlCurve_edge P hPpos k hk 0 ⟨le_rfl, zero_lt_one⟩
    rw [add_zero, sub_zero, one_smul, zero_smul, add_zero, List.getD_eq_getElem P 0 hk] at heq
    refine ⟨heq, ?_⟩
    exact ⟨(k : ℝ), ⟨Nat.cast_nonneg k, Nat.cast_lt.mpr hk⟩, heq⟩

  have hStarBall : ∀ y ∈ plPolyImage C_star, dist (projXY y) p_star < r₀ / 2 := by
    rintro _ ⟨s, hs, rfl⟩
    have hLpos : 0 < C_star.length := by omega
    have hs_fl_nn : 0 ≤ Int.floor s := Int.floor_nonneg.mpr hs.1
    set k : ℕ := (Int.floor s).toNat
    have hk_int : (k : ℤ) = Int.floor s := Int.toNat_of_nonneg hs_fl_nn
    have hk_real : (k : ℝ) = (Int.floor s : ℝ) := by exact_mod_cast hk_int
    have hk_lt : k < C_star.length := by
      have h1 : (Int.floor s : ℝ) ≤ s := Int.floor_le s
      have h2 : (k : ℝ) < (C_star.length : ℝ) := by linarith [hs.2]
      exact Nat.cast_lt.mp h2
    set β : ℝ := s - (k : ℝ)
    have hβ : β ∈ Set.Ico (0 : ℝ) 1 := by
      refine ⟨?_, ?_⟩
      · dsimp only [β]; rw [hk_real]; linarith [Int.floor_le s]
      · dsimp only [β]; rw [hk_real]; linarith [Int.lt_floor_add_one s]
    have hs_eq : s = (k : ℝ) + β := by dsimp only [β]; ring
    rw [hs_eq, hPlCurve_edge C_star hLpos k hk_lt β hβ, hProjXY_lin]
    have hk1_lt : (k + 1) % C_star.length < C_star.length := Nat.mod_lt _ hLpos
    rw [List.getD_eq_getElem C_star 0 hk_lt, List.getD_eq_getElem C_star 0 hk1_lt]
    have hqa : projXY (C_star[k]'hk_lt) ∈ Metric.ball p_star (r₀ / 2) :=
      Metric.mem_ball.mpr (hStarIn _ (List.getElem_mem hk_lt))
    have hqb : projXY (C_star[(k + 1) % C_star.length]'hk1_lt) ∈ Metric.ball p_star (r₀ / 2) :=
      Metric.mem_ball.mpr (hStarIn _ (List.getElem_mem hk1_lt))
    have hconv := @convex_ball (ℝ × ℝ) _ _ p_star (r₀ / 2)
      _ hqa _ hqb (1 - β) β (by linarith [hβ.2]) hβ.1 (by ring)
    exact Metric.mem_ball.mp hconv

  have hSepXY : ∀ P ∈ P_ext, ∀ x ∈ plPolyImage P, ∀ y ∈ plPolyImage C_star,
      projXY x ≠ projXY y := by
    intro P hP x hx y hy heq
    have h1 := hExtOut P hP x hx
    have h2 := hStarBall y hy
    rw [heq] at h1
    linarith

  
  
  
  let M : ℕ := P_ext.length
  let polys' : List (List R3) := P_ext ++ [C_star]
  have hPolysLen : polys'.length = M + 1 := by simp [polys', M]

  have getElem_congr_list : ∀ {U V : List R3} (hUV : U = V) (idx : ℕ)
      (hU : idx < U.length) (hV : idx < V.length),
      U[idx]'hU = V[idx]'hV := by
    intro U V hUV idx hU hV
    subst hUV
    rfl

  have edgeVec_congr : ∀ {U V : List R3} (hUV : U = V) (idx : ℕ)
      (hU : idx < U.length) (hV : idx < V.length),
      projXY (U[(idx + 1) % U.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hU))) - projXY (U[idx]'hU) =
      projXY (V[(idx + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hV))) - projXY (V[idx]'hV) := by
    intro U V hUV idx hU hV
    subst hUV
    rfl

  have hPolysAt_lt : ∀ (i : Fin polys'.length) (hi : i.val < M),
      polys'[i.val]'i.isLt = P_ext[i.val]'hi := by
    intro i hi
    exact List.getElem_append_left hi

  have hPolysAt_eq : ∀ (i : Fin polys'.length), ¬ (i.val < M) →
      i.val = M ∧ polys'[i.val]'i.isLt = C_star := by
    intro i hnot
    have hiM : i.val = M := by omega
    refine ⟨hiM, ?_⟩
    have hge : P_ext.length ≤ i.val := by dsimp [M] at hiM; omega
    dsimp only [polys']
    rw [List.getElem_append_right hge]
    have h0 : i.val - P_ext.length = 0 := by dsimp [M] at hiM; omega
    simp [h0]

  have hRegAug : IsRegularPolygonalLink polys' := by
    refine ⟨⟨by omega, ?_, ?_⟩, ?_, ?_, ?_⟩
    · 
      intro P hP
      dsimp only [polys'] at hP
      rw [List.mem_append, List.mem_singleton] at hP
      rcases hP with hP_ext | rfl
      · exact hReg.1.2.1 P hP_ext
      · refine ⟨hLen, ?_⟩
        intro s hs t ht heq
        exact hXYInj s hs t ht (congrArg projXY heq)
    · 
      intro i j hij
      rw [Set.disjoint_left]
      intro x hxi hxj
      by_cases hi : i.val < M
      · rw [hPolysAt_lt i hi] at hxi
        by_cases hj : j.val < M
        · rw [hPolysAt_lt j hj] at hxj
          have hij' : (⟨i.val, hi⟩ : Fin P_ext.length) ≠ ⟨j.val, hj⟩ := by
            intro heq
            exact hij (Fin.ext (congrArg (fun z : Fin P_ext.length => z.val) heq))
          exact Set.disjoint_left.mp (hReg.1.2.2 ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij') hxi hxj
        · obtain ⟨_, hjC⟩ := hPolysAt_eq j hj
          rw [hjC] at hxj
          exact hSepXY _ (List.getElem_mem hi) x hxi x hxj rfl
      · obtain ⟨hiM, hiC⟩ := hPolysAt_eq i hi
        rw [hiC] at hxi
        by_cases hj : j.val < M
        · rw [hPolysAt_lt j hj] at hxj
          exact hSepXY _ (List.getElem_mem hj) x hxj x hxi rfl
        · obtain ⟨hjM, _⟩ := hPolysAt_eq j hj
          exact hij (Fin.ext (hiM.trans hjM.symm))
    · 
      have hStarNoDeg : ∀ k : Fin C_star.length,
          projXY (C_star[(k.val + 1) % C_star.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) ≠
            projXY (C_star[k.val]'k.isLt) := by
        intro k heq
        have hk1_lt : (k.val + 1) % C_star.length < C_star.length :=
          Nat.mod_lt _ (by omega)
        have hc1 := (hPlCurve_vert C_star k.val k.isLt).1
        have hc2 := (hPlCurve_vert C_star ((k.val + 1) % C_star.length) hk1_lt).1
        rw [← hc2, ← hc1] at heq
        have h_eq_real := hXYInj (((k.val + 1) % C_star.length : ℕ) : ℝ)
          ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr hk1_lt⟩
          (k.val : ℝ) ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr k.isLt⟩ heq
        have h_eq_nat : (k.val + 1) % C_star.length = k.val := Nat.cast_inj.mp h_eq_real
        by_cases hlt : k.val + 1 < C_star.length
        · rw [Nat.mod_eq_of_lt hlt] at h_eq_nat; omega
        · have heqL : k.val + 1 = C_star.length := by omega
          rw [heqL, Nat.mod_self] at h_eq_nat; omega
      intro P hP k
      dsimp only [polys'] at hP
      rw [List.mem_append, List.mem_singleton] at hP
      rcases hP with hP_ext | rfl
      · exact hReg.2.1 P hP_ext k
      · exact hStarNoDeg k
    · 
      intro i k j s hs hproj
      have hsj_mem : plCurve (polys'[j.val]'j.isLt) s ∈ plPolyImage (polys'[j.val]'j.isLt) :=
        ⟨s, hs, rfl⟩
      by_cases hi : i.val < M
      · have hi_eq := hPolysAt_lt i hi
        by_cases hj : j.val < M
        · have hj_eq := hPolysAt_lt j hj
          let iL : Fin P_ext.length := ⟨i.val, hi⟩
          let jL : Fin P_ext.length := ⟨j.val, hj⟩
          let kL : Fin (P_ext[i.val]'hi).length := ⟨k.val, hi_eq ▸ k.isLt⟩
          have hsL : s ∈ Set.Ico (0 : ℝ) ((P_ext[j.val]'hj).length : ℝ) := by rwa [← hj_eq]
          have hprojL : projXY ((P_ext[i.val]'hi)[kL.val]'kL.isLt) =
              projXY (plCurve (P_ext[j.val]'hj) s) := by
            have h1 := getElem_congr_list hi_eq k.val k.isLt kL.isLt
            rw [← h1, ← hj_eq]
            exact hproj
          obtain ⟨hijL, hs_eq⟩ := hReg.2.2.1 iL kL jL s hsL hprojL
          exact ⟨Fin.ext (congrArg (fun z : Fin P_ext.length => z.val) hijL), hs_eq⟩
        · obtain ⟨_, hj_eq⟩ := hPolysAt_eq j hj
          have hk_ext : k.val < (P_ext[i.val]'hi).length := hi_eq ▸ k.isLt
          have hvi_ext : (P_ext[i.val]'hi)[k.val]'hk_ext ∈ plPolyImage (P_ext[i.val]'hi) :=
            (hPlCurve_vert _ k.val hk_ext).2
          have h1 := getElem_congr_list hi_eq k.val k.isLt hk_ext
          rw [h1, hj_eq] at hproj
          rw [hj_eq] at hsj_mem
          exact False.elim (hSepXY _ (List.getElem_mem hi) _ hvi_ext _ hsj_mem hproj)
      · obtain ⟨hiM, hi_eq⟩ := hPolysAt_eq i hi
        have hkC : k.val < C_star.length := hi_eq ▸ k.isLt
        have h1 := getElem_congr_list hi_eq k.val k.isLt hkC
        by_cases hj : j.val < M
        · have hj_eq := hPolysAt_lt j hj
          have hvi_C : C_star[k.val]'hkC ∈ plPolyImage C_star :=
            (hPlCurve_vert C_star k.val hkC).2
          rw [h1, hj_eq] at hproj
          rw [hj_eq] at hsj_mem
          exact False.elim (hSepXY _ (List.getElem_mem hj) _ hsj_mem _ hvi_C hproj.symm)
        · obtain ⟨hjM, hj_eq⟩ := hPolysAt_eq j hj
          refine ⟨Fin.ext (hiM.trans hjM.symm), ?_⟩
          have hsC : s ∈ Set.Ico (0 : ℝ) (C_star.length : ℝ) := by rwa [← hj_eq]
          rw [h1, ← (hPlCurve_vert C_star k.val hkC).1, hj_eq] at hproj
          exact (hXYInj (k.val : ℝ) ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr hkC⟩ s hsC hproj).symm
    · 
      intro i₁ i₂ k₁ k₂ s₁ hs₁ s₂ hs₂ hne hproj
      have hs₁_ico : s₁ ∈ Set.Ico (0 : ℝ) ((polys'[i₁.val]'i₁.isLt).length : ℝ) := by
        have hk0 : (0 : ℝ) ≤ (k₁.val : ℝ) := Nat.cast_nonneg k₁.val
        refine ⟨by linarith [hs₁.1], ?_⟩
        have hk1 : (k₁.val : ℝ) + 1 ≤ ((polys'[i₁.val]'i₁.isLt).length : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt k₁.isLt
        linarith [hs₁.2]
      have hs₂_ico : s₂ ∈ Set.Ico (0 : ℝ) ((polys'[i₂.val]'i₂.isLt).length : ℝ) := by
        have hk0 : (0 : ℝ) ≤ (k₂.val : ℝ) := Nat.cast_nonneg k₂.val
        refine ⟨by linarith [hs₂.1], ?_⟩
        have hk2 : (k₂.val : ℝ) + 1 ≤ ((polys'[i₂.val]'i₂.isLt).length : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt k₂.isLt
        linarith [hs₂.2]
      have hx₁_mem : plCurve (polys'[i₁.val]'i₁.isLt) s₁ ∈ plPolyImage (polys'[i₁.val]'i₁.isLt) :=
        ⟨s₁, hs₁_ico, rfl⟩
      have hx₂_mem : plCurve (polys'[i₂.val]'i₂.isLt) s₂ ∈ plPolyImage (polys'[i₂.val]'i₂.isLt) :=
        ⟨s₂, hs₂_ico, rfl⟩
      by_cases hi₁ : i₁.val < M
      · have hi₁_eq := hPolysAt_lt i₁ hi₁
        by_cases hi₂ : i₂.val < M
        · have hi₂_eq := hPolysAt_lt i₂ hi₂
          let i₁L : Fin P_ext.length := ⟨i₁.val, hi₁⟩
          let i₂L : Fin P_ext.length := ⟨i₂.val, hi₂⟩
          let k₁L : Fin (P_ext[i₁.val]'hi₁).length := ⟨k₁.val, hi₁_eq ▸ k₁.isLt⟩
          let k₂L : Fin (P_ext[i₂.val]'hi₂).length := ⟨k₂.val, hi₂_eq ▸ k₂.isLt⟩
          have hprojL : projXY (plCurve (P_ext[i₁.val]'hi₁) s₁) =
              projXY (plCurve (P_ext[i₂.val]'hi₂) s₂) := by
            rwa [← hi₁_eq, ← hi₂_eq]
          obtain ⟨hdetL, h3rd⟩ := hReg.2.2.2 i₁L i₂L k₁L k₂L s₁ hs₁ s₂ hs₂ hne hprojL
          dsimp only
          have hd₁_eq := edgeVec_congr hi₁_eq k₁.val k₁.isLt k₁L.isLt
          have hd₂_eq := edgeVec_congr hi₂_eq k₂.val k₂.isLt k₂L.isLt
          refine ⟨by rwa [hd₁_eq, hd₂_eq], ?_⟩
          intro i₃ s₃ hs₃ hproj₃
          by_cases hi₃ : i₃.val < M
          · have hi₃_eq := hPolysAt_lt i₃ hi₃
            let i₃L : Fin P_ext.length := ⟨i₃.val, hi₃⟩
            have hs₃L : s₃ ∈ Set.Ico (0 : ℝ) ((P_ext[i₃.val]'hi₃).length : ℝ) := by
              rwa [← hi₃_eq]
            have hproj₃L : projXY (plCurve (P_ext[i₃.val]'hi₃) s₃) =
                projXY (plCurve (P_ext[i₁.val]'hi₁) s₁) := by
              rwa [← hi₃_eq, ← hi₁_eq]
            rcases h3rd i₃L s₃ hs₃L hproj₃L with ⟨heqL, hs_eq⟩ | ⟨heqL, hs_eq⟩
            · exact Or.inl ⟨Fin.ext (congrArg (fun z : Fin P_ext.length => z.val) heqL), hs_eq⟩
            · exact Or.inr ⟨Fin.ext (congrArg (fun z : Fin P_ext.length => z.val) heqL), hs_eq⟩
          · obtain ⟨_, hi₃_eq⟩ := hPolysAt_eq i₃ hi₃
            have hx₃_mem : plCurve C_star s₃ ∈ plPolyImage C_star := by
              rw [← hi₃_eq]; exact ⟨s₃, hs₃, rfl⟩
            rw [hi₁_eq] at hx₁_mem
            rw [hi₃_eq, hi₁_eq] at hproj₃
            exact False.elim (hSepXY _ (List.getElem_mem hi₁) _ hx₁_mem _ hx₃_mem hproj₃.symm)
        · obtain ⟨_, hi₂_eq⟩ := hPolysAt_eq i₂ hi₂
          rw [hi₁_eq] at hx₁_mem
          rw [hi₂_eq] at hx₂_mem
          rw [hi₁_eq, hi₂_eq] at hproj
          exact False.elim (hSepXY _ (List.getElem_mem hi₁) _ hx₁_mem _ hx₂_mem hproj)
      · obtain ⟨hi₁M, hi₁_eq⟩ := hPolysAt_eq i₁ hi₁
        by_cases hi₂ : i₂.val < M
        · have hi₂_eq := hPolysAt_lt i₂ hi₂
          rw [hi₁_eq] at hx₁_mem
          rw [hi₂_eq] at hx₂_mem
          rw [hi₁_eq, hi₂_eq] at hproj
          exact False.elim (hSepXY _ (List.getElem_mem hi₂) _ hx₂_mem _ hx₁_mem hproj.symm)
        · obtain ⟨hi₂M, hi₂_eq⟩ := hPolysAt_eq i₂ hi₂
          rw [hi₁_eq] at hs₁_ico hproj
          rw [hi₂_eq] at hs₂_ico hproj
          have hs_eq := hXYInj s₁ hs₁_ico s₂ hs₂_ico hproj
          exact False.elim (hne (Prod.ext (hi₁M.trans hi₂M.symm) hs_eq))

  
  
  
  have hFilterMod2 : ∀ {α : Type} (p : α → Bool) (xs : List α),
      ((xs.filter p).length % 2 == 1) = (xs.map p).foldr bne false := by
    intro α p xs
    induction xs with
    | nil => rfl
    | cons hd tl ih =>
        simp only [List.filter_cons, List.map_cons, List.foldr_cons]
        cases hpx : p hd
        · simp only [Bool.false_eq_true, ↓reduceIte, ih]
          cases ((tl.map p).foldr bne false) <;> rfl
        · simp only [↓reduceIte, List.length_cons]
          have hmod : (((tl.filter p).length + 1) % 2 == 1) =
              !((tl.filter p).length % 2 == 1) := by
            have hrem : (tl.filter p).length % 2 = 0 ∨ (tl.filter p).length % 2 = 1 := by omega
            rcases hrem with h0 | h1
            · have h0' : ((tl.filter p).length + 1) % 2 = 1 := by omega
              rw [h0, h0']; rfl
            · have h1' : ((tl.filter p).length + 1) % 2 = 0 := by omega
              rw [h1, h1']; rfl
          rw [hmod, ih]
          cases ((tl.map p).foldr bne false) <;> rfl

  have hFoldrBneAppend : ∀ (bs₁ bs₂ : List Bool),
      (bs₁ ++ bs₂).foldr bne false = bne (bs₁.foldr bne false) (bs₂.foldr bne false) := by
    intro bs₁ bs₂
    induction bs₁ with
    | nil =>
        simp only [List.nil_append, List.foldr_nil]
        cases (bs₂.foldr bne false) <;> rfl
    | cons b tl ih =>
        simp only [List.cons_append, List.foldr_cons, ih]
        cases b <;> cases (tl.foldr bne false) <;> cases (bs₂.foldr bne false) <;> rfl

  have decide_true_of : ∀ {P : Prop} {inst : Decidable P}, P → @decide P inst = true := by
    intro P inst hP
    cases inst with
    | isTrue _ => rfl
    | isFalse hn => exact False.elim (hn hP)

  have of_decide_true : ∀ {P : Prop} {inst : Decidable P}, @decide P inst = true → P := by
    intro P inst h
    cases inst with
    | isTrue hP => exact hP
    | isFalse _ => cases h

  have hFoldrFalse : ∀ {α : Type} (xs : List α) (f : α → Bool),
      (∀ x ∈ xs, f x = false) → (xs.map f).foldr bne false = false := by
    intro α xs f hf
    induction xs with
    | nil => rfl
    | cons hd tl ih =>
        simp only [List.map_cons, List.foldr_cons]
        rw [hf hd List.mem_cons_self, ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))]
        rfl

  have hBneTele : ∀ (g : ℕ → Bool) (m : ℕ),
      ((List.range m).map (fun k => bne (g k) (g (k + 1)))).foldr bne false = bne (g 0) (g m) := by
    intro g m
    induction m with
    | zero =>
        simp only [List.range_zero, List.map_nil, List.foldr_nil]
        cases (g 0) <;> rfl
    | succ m ih =>
        rw [List.range_succ, List.map_append, hFoldrBneAppend, ih]
        simp only [List.map_singleton, List.foldr_cons, List.foldr_nil]
        cases (g 0) <;> cases (g m) <;> cases (g (m + 1)) <;> rfl

  have hStarVertBounds : ∀ k < C_star.length,
      let vk := projXY (C_star.getD k 0)
      p_star.1 - r₀ / 2 < vk.1 ∧ vk.1 < p_star.1 + r₀ / 2 ∧
      p_star.2 - r₀ / 2 < vk.2 ∧ vk.2 < p_star.2 + r₀ / 2 := by
    intro k hk
    dsimp only
    rw [List.getD_eq_getElem C_star 0 hk]
    have hd := hStarIn _ (List.getElem_mem hk)
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff, abs_lt, abs_lt] at hd
    exact ⟨by linarith [hd.1.1], by linarith [hd.1.2], by linarith [hd.2.1], by linarith [hd.2.2]⟩

  have hStradInterp : ∀ (qa qb pt : ℝ × ℝ),
      ((qa.2 ≤ pt.2 ∧ pt.2 < qb.2) ∨ (qb.2 ≤ pt.2 ∧ pt.2 < qa.2)) →
      ∃ t ∈ Set.Icc (0 : ℝ) 1,
        qa.1 + (pt.2 - qa.2) * (qb.1 - qa.1) / (qb.2 - qa.2) = (1 - t) * qa.1 + t * qb.1 := by
    intro qa qb pt hStrad
    let t : ℝ := (pt.2 - qa.2) / (qb.2 - qa.2)
    have hdy_ne : qb.2 - qa.2 ≠ 0 := by
      rcases hStrad with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
    have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := by
      rcases hStrad with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hpos : 0 < qb.2 - qa.2 := by linarith
        exact ⟨div_nonneg (by linarith) (le_of_lt hpos), (div_le_one hpos).mpr (by linarith)⟩
      · have hpos : 0 < qa.2 - qb.2 := by linarith
        have ht_eq : t = (qa.2 - pt.2) / (qa.2 - qb.2) := by
          dsimp only [t]; field_simp [hdy_ne, ne_of_gt hpos]; ring
        rw [ht_eq]
        exact ⟨div_nonneg (by linarith) (le_of_lt hpos), (div_le_one hpos).mpr (by linarith)⟩
    refine ⟨t, ht_mem, ?_⟩
    dsimp only [t]
    field_simp [hdy_ne]
    ring

  have hStarRayXorZero : ∀ pt : ℝ × ℝ, r₀ / 2 ≤ dist pt p_star →
      ((polyEdges2D C_star).map (fun e => rayEdgeCross e.1 e.2 pt)).foldr bne false = false := by
    intro pt hdist
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, le_max_iff, le_abs, le_abs] at hdist
    have hEdgeBounds : ∀ e ∈ polyEdges2D C_star,
        p_star.1 - r₀ / 2 < e.1.1 ∧ e.1.1 < p_star.1 + r₀ / 2 ∧
        p_star.2 - r₀ / 2 < e.1.2 ∧ e.1.2 < p_star.2 + r₀ / 2 ∧
        p_star.1 - r₀ / 2 < e.2.1 ∧ e.2.1 < p_star.1 + r₀ / 2 ∧
        p_star.2 - r₀ / 2 < e.2.2 ∧ e.2.2 < p_star.2 + r₀ / 2 := by
      intro e he
      unfold polyEdges2D at he
      rw [List.mem_map] at he
      rcases he with ⟨k, hk_mem, rfl⟩
      rw [List.mem_range] at hk_mem
      have hk1 : (k + 1) % C_star.length < C_star.length := Nat.mod_lt _ (by omega)
      obtain ⟨xa1, xa2, ya1, ya2⟩ := hStarVertBounds k hk_mem
      obtain ⟨xb1, xb2, yb1, yb2⟩ := hStarVertBounds ((k + 1) % C_star.length) hk1
      exact ⟨xa1, xa2, ya1, ya2, xb1, xb2, yb1, yb2⟩
    rcases hdist with (hEast | hWest) | (hNorth | hSouth)
    · 
      apply hFoldrFalse
      intro e he
      obtain ⟨_, hxa2, _, _, _, hxb2, _, _⟩ := hEdgeBounds e he
      unfold rayEdgeCross
      rw [decide_eq_false_iff_not]
      rintro ⟨hStrad, hx_lt⟩
      obtain ⟨t, ⟨ht0, ht1⟩, hxeq⟩ := hStradInterp e.1 e.2 pt hStrad
      rw [hxeq] at hx_lt
      have ha_lt : e.1.1 < pt.1 := by linarith
      have hb_lt : e.2.1 < pt.1 := by linarith
      rcases eq_or_lt_of_le ht0 with rfl | ht_pos
      · linarith
      · have h1 : (1 - t) * e.1.1 ≤ (1 - t) * pt.1 :=
          mul_le_mul_of_nonneg_left (le_of_lt ha_lt) (by linarith)
        have h2 : t * e.2.1 < t * pt.1 := mul_lt_mul_of_pos_left hb_lt ht_pos
        have hsum : (1 - t) * pt.1 + t * pt.1 = pt.1 := by ring
        linarith
    · 
      let L : ℕ := C_star.length
      let v : ℕ → ℝ × ℝ := fun k => projXY (C_star.getD k 0)
      let g : ℕ → Bool := fun k => @decide (pt.2 < (v k).2) (Classical.propDecidable _)
      have hWestEdge : ∀ k < L,
          rayEdgeCross (v k) (v ((k + 1) % L)) pt = bne (g k) (g ((k + 1) % L)) := by
        intro k hk
        have hk1 : (k + 1) % L < L := Nat.mod_lt _ (by omega)
        obtain ⟨hxa1, _, _, _⟩ := hStarVertBounds k hk
        obtain ⟨hxb1, _, _, _⟩ := hStarVertBounds ((k + 1) % L) hk1
        have hpt_lt_a : pt.1 < (v k).1 := by dsimp [v]; linarith
        have hpt_lt_b : pt.1 < (v ((k + 1) % L)).1 := by dsimp [v]; linarith
        have hAutoX : (((v k).2 ≤ pt.2 ∧ pt.2 < (v ((k + 1) % L)).2) ∨
            ((v ((k + 1) % L)).2 ≤ pt.2 ∧ pt.2 < (v k).2)) →
            pt.1 < (v k).1 + (pt.2 - (v k).2) * ((v ((k + 1) % L)).1 - (v k).1) /
              ((v ((k + 1) % L)).2 - (v k).2) := by
          intro hStrad
          obtain ⟨t, ⟨ht0, ht1⟩, hxeq⟩ := hStradInterp (v k) (v ((k + 1) % L)) pt hStrad
          rw [hxeq]
          rcases eq_or_lt_of_le ht0 with rfl | ht_pos
          · linarith
          · have h1 : (1 - t) * pt.1 ≤ (1 - t) * (v k).1 :=
              mul_le_mul_of_nonneg_left (le_of_lt hpt_lt_a) (by linarith)
            have h2 : t * pt.1 < t * (v ((k + 1) % L)).1 :=
              mul_lt_mul_of_pos_left hpt_lt_b ht_pos
            have hsum : (1 - t) * pt.1 + t * pt.1 = pt.1 := by ring
            linarith
        unfold rayEdgeCross
        dsimp only [g]
        by_cases ha : pt.2 < (v k).2 <;> by_cases hb : pt.2 < (v ((k + 1) % L)).2
        · rw [decide_eq_true ha, decide_eq_true hb]
          change _ = false
          rw [decide_eq_false_iff_not]
          rintro ⟨⟨h1, _⟩ | ⟨h1, _⟩, _⟩ <;> linarith
        · rw [decide_true_of ha, decide_eq_false hb]
          change _ = true
          have hStrad : ((v k).2 ≤ pt.2 ∧ pt.2 < (v ((k + 1) % L)).2) ∨
              ((v ((k + 1) % L)).2 ≤ pt.2 ∧ pt.2 < (v k).2) := Or.inr ⟨by linarith, ha⟩
          exact decide_true_of ⟨hStrad, hAutoX hStrad⟩
        · rw [decide_eq_false ha, decide_true_of hb]
          change _ = true
          have hStrad : ((v k).2 ≤ pt.2 ∧ pt.2 < (v ((k + 1) % L)).2) ∨
              ((v ((k + 1) % L)).2 ≤ pt.2 ∧ pt.2 < (v k).2) := Or.inl ⟨by linarith, hb⟩
          exact decide_true_of ⟨hStrad, hAutoX hStrad⟩
        · rw [decide_eq_false ha, decide_eq_false hb]
          change _ = false
          rw [decide_eq_false_iff_not]
          rintro ⟨⟨_, h2⟩ | ⟨_, h2⟩, _⟩ <;> linarith
      unfold polyEdges2D
      rw [List.map_map]
      have hMapEq : (List.range C_star.length).map
          ((fun e => rayEdgeCross e.1 e.2 pt) ∘
            (fun k => (projXY (C_star.getD k 0), projXY (C_star.getD ((k + 1) % C_star.length) 0)))) =
          (List.range L).map (fun k => bne (g k) (g ((k + 1) % L))) := by
        dsimp only [L, Function.comp]
        apply List.map_congr_left
        intro k hk_mem
        exact hWestEdge k (List.mem_range.mp hk_mem)
      rw [hMapEq]
      let m : ℕ := L - 1
      have hm : L = m + 1 := by dsimp [m, L]; omega
      have hSplitRange : (List.range L).map (fun k => bne (g k) (g ((k + 1) % L))) =
          (List.range m).map (fun k => bne (g k) (g (k + 1))) ++ [bne (g m) (g 0)] := by
        conv_lhs => rw [hm, List.range_succ, List.map_append, List.map_singleton]
        congr 1
        · apply List.map_congr_left
          intro k hk_mem
          have hk_lt : k + 1 < m + 1 := by rw [List.mem_range] at hk_mem; omega
          rw [Nat.mod_eq_of_lt hk_lt]
        · rw [Nat.mod_self]
      rw [hSplitRange, hFoldrBneAppend, hBneTele g m]
      simp only [List.foldr_cons, List.foldr_nil]
      cases (g 0) <;> cases (g m) <;> rfl
    · 
      apply hFoldrFalse
      intro e he
      obtain ⟨_, _, _, hya2, _, _, _, hyb2⟩ := hEdgeBounds e he
      unfold rayEdgeCross
      rw [decide_eq_false_iff_not]
      rintro ⟨⟨_, h2⟩ | ⟨_, h2⟩, _⟩ <;> linarith
    · 
      apply hFoldrFalse
      intro e he
      obtain ⟨_, _, hya1, _, _, _, hyb1, _⟩ := hEdgeBounds e he
      unfold rayEdgeCross
      rw [decide_eq_false_iff_not]
      rintro ⟨⟨h1, _⟩ | ⟨h1, _⟩, _⟩ <;> linarith

  have hRayColorEq : ∀ pt : ℝ × ℝ, r₀ / 2 ≤ dist pt p_star →
      rayColor polys' pt = rayColor P_ext pt := by
    intro pt hdist
    unfold rayColor linkEdges2D
    dsimp only [polys']
    rw [List.flatMap_append, List.flatMap_singleton, hFilterMod2, hFilterMod2,
        List.map_append, hFoldrBneAppend, hStarRayXorZero pt hdist]
    cases (((P_ext.flatMap polyEdges2D).map (fun e => rayEdgeCross e.1 e.2 pt)).foldr bne false) <;> rfl

  have hGermColorEq : ∀ (x₀ v : ℝ × ℝ), r₀ ≤ dist x₀ p_star →
      rayGermColor polys' x₀ v = rayGermColor P_ext x₀ v := by
    intro x₀ v hx₀
    let M_v : ℝ := max |v.1| |v.2| + 1
    have hMv_ge1 : 1 ≤ M_v := by
      dsimp only [M_v]
      have : 0 ≤ max |v.1| |v.2| := le_trans (abs_nonneg v.1) (le_max_left _ _)
      linarith
    have hMv_pos : 0 < M_v := lt_of_lt_of_le zero_lt_one hMv_ge1
    let δ₀ : ℝ := (r₀ / 2) / M_v
    have hδ₀_pos : 0 < δ₀ := div_pos (by linarith) hMv_pos
    have hStepRay : ∀ ε ∈ Set.Ioo (0 : ℝ) δ₀,
        rayColor polys' (x₀.1 + ε * v.1, x₀.2 + ε * v.2) =
          rayColor P_ext (x₀.1 + ε * v.1, x₀.2 + ε * v.2) := by
      intro ε hε
      apply hRayColorEq
      let q_ε : ℝ × ℝ := (x₀.1 + ε * v.1, x₀.2 + ε * v.2)
      have hdist_step : dist x₀ q_ε < r₀ / 2 := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]
        have hmul_lt : ε * M_v < r₀ / 2 := by
          have h1 := mul_lt_mul_of_pos_right hε.2 hMv_pos
          rwa [div_mul_cancel₀ (r₀ / 2) (ne_of_gt hMv_pos)] at h1
        have hv1 : |v.1| < M_v := by
          dsimp only [M_v]; have := le_max_left |v.1| |v.2|; linarith
        have hv2 : |v.2| < M_v := by
          dsimp only [M_v]; have := le_max_right |v.1| |v.2|; linarith
        refine ⟨?_, ?_⟩
        · have heq1 : x₀.1 - q_ε.1 = -(ε * v.1) := by dsimp [q_ε]; ring
          rw [heq1, abs_neg, abs_mul, abs_of_pos hε.1]
          exact lt_trans (mul_lt_mul_of_pos_left hv1 hε.1) hmul_lt
        · have heq2 : x₀.2 - q_ε.2 = -(ε * v.2) := by dsimp [q_ε]; ring
          rw [heq2, abs_neg, abs_mul, abs_of_pos hε.1]
          exact lt_trans (mul_lt_mul_of_pos_left hv2 hε.1) hmul_lt
      have htri : dist x₀ p_star ≤ dist x₀ q_ε + dist q_ε p_star := dist_triangle x₀ q_ε p_star
      change r₀ / 2 ≤ dist q_ε p_star
      linarith
    have hPropEq :
        (∃ δ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) δ,
          rayColor polys' (x₀.1 + ε * v.1, x₀.2 + ε * v.2) = true) =
        (∃ δ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) δ,
          rayColor P_ext (x₀.1 + ε * v.1, x₀.2 + ε * v.2) = true) := by
      apply propext
      constructor
      · rintro ⟨δ, hδ_pos, hδ⟩
        refine ⟨min δ δ₀, lt_min hδ_pos hδ₀_pos, ?_⟩
        intro ε hε
        rw [← hStepRay ε ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_right _ _)⟩]
        exact hδ ε ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩
      · rintro ⟨δ, hδ_pos, hδ⟩
        refine ⟨min δ δ₀, lt_min hδ_pos hδ₀_pos, ?_⟩
        intro ε hε
        rw [hStepRay ε ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_right _ _)⟩]
        exact hδ ε ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩
    unfold rayGermColor
    rw [hPropEq]

  
  
  
  have hCramer2D : ∀ (a1 a2 b1 b2 : ℝ × ℝ),
      let dx1 := a2.1 - a1.1
      let dy1 := a2.2 - a1.2
      let dx2 := b2.1 - b1.1
      let dy2 := b2.2 - b1.2
      let det := dx1 * dy2 - dy1 * dx2
      det ≠ 0 →
      let rx := b1.1 - a1.1
      let ry := b1.2 - a1.2
      let s := (rx * dy2 - ry * dx2) / det
      let t := (rx * dy1 - ry * dx1) / det
      (a1 = b1 ∧ a2 = b2 → False) ∧
      (a1.1 + s * dx1, a1.2 + s * dy1) = (1 - s) • a1 + s • a2 ∧
      (1 - s) • a1 + s • a2 = (1 - t) • b1 + t • b2 := by
    intro a1 a2 b1 b2 dx1 dy1 dx2 dy2 det hdet rx ry s t
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨rfl, rfl⟩
      apply hdet
      dsimp only [det, dx1, dy1, dx2, dy2]
      ring
    · ext <;> { dsimp only [dx1, dy1]; simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul]; ring }
    · ext <;> {
        dsimp only [s, t, rx, ry, dx1, dy1, dx2, dy2]
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        field_simp [hdet]
        dsimp only [det, dx1, dy1, dx2, dy2]
        ring }

  have hEdgePairSpec : ∀ (polys : List (List R3)) (cU kU cO kO : ℕ) (cr : RawPolyCrossing),
      edgePairCrossingOpt polys cU kU cO kO = some cr →
      let PU := polys.getD cU []
      let PO := polys.getD cO []
      let a1 := projXY (PU.getD kU 0)
      let a2 := projXY (PU.getD ((kU + 1) % PU.length) 0)
      let b1 := projXY (PO.getD kO 0)
      let b2 := projXY (PO.getD ((kO + 1) % PO.length) 0)
      cr.cU = cU ∧ cr.kU = kU ∧ cr.cO = cO ∧ cr.kO = kO ∧
      cr.sU ∈ Set.Ioo (0 : ℝ) 1 ∧ cr.sO ∈ Set.Ioo (0 : ℝ) 1 ∧
      (cU, kU) ≠ (cO, kO) ∧
      cr.pt = (1 - cr.sU) • a1 + cr.sU • a2 ∧
      (1 - cr.sU) • a1 + cr.sU • a2 = (1 - cr.sO) • b1 + cr.sO • b2 := by
    intro polys cU kU cO kO cr hOpt
    let PU := polys.getD cU []
    let PO := polys.getD cO []
    let p1 := PU.getD kU 0
    let p2 := PU.getD ((kU + 1) % PU.length) 0
    let q1 := PO.getD kO 0
    let q2 := PO.getD ((kO + 1) % PO.length) 0
    let a1 := projXY p1
    let a2 := projXY p2
    let b1 := projXY q1
    let b2 := projXY q2
    let dx1 := a2.1 - a1.1
    let dy1 := a2.2 - a1.2
    let dx2 := b2.1 - b1.1
    let dy2 := b2.2 - b1.2
    let det := dx1 * dy2 - dy1 * dx2
    let rx := b1.1 - a1.1
    let ry := b1.2 - a1.2
    let s := (rx * dy2 - ry * dx2) / det
    let t := (rx * dy1 - ry * dx1) / det
    let zU := projZ p1 + s * (projZ p2 - projZ p1)
    let zO := projZ q1 + t * (projZ q2 - projZ q1)
    let detOU := dx2 * dy1 - dy2 * dx1
    change (if @decide (det = 0) (Classical.propDecidable _) then none
      else if @decide (0 < s ∧ s < 1 ∧ 0 < t ∧ t < 1 ∧ zU < zO) (Classical.propDecidable _) then
        some {
          cU := cU, kU := kU, sU := s,
          cO := cO, kO := kO, sO := t,
          pt := (a1.1 + s * dx1, a1.2 + s * dy1),
          du := (dx1, dy1),
          doVec := (dx2, dy2),
          isPos := @decide (0 < detOU) (Classical.propDecidable _)
        }
      else none) = some cr at hOpt
    split_ifs at hOpt with hdet_dec hcond_dec
    have hdet_ne : det ≠ 0 := fun h0 => hdet_dec (decide_true_of h0)
    have hcond := of_decide_true hcond_dec
    have hcr_eq := (Option.some.inj hOpt).symm
    obtain ⟨hneq_ab, hpt_eq, hinter⟩ := hCramer2D a1 a2 b1 b2 hdet_ne
    subst hcr_eq
    refine ⟨rfl, rfl, rfl, rfl, ⟨hcond.1, hcond.2.1⟩, ⟨hcond.2.2.1, hcond.2.2.2.1⟩, ?_, hpt_eq, hinter⟩
    intro hpair
    rcases Prod.mk.inj hpair with ⟨hc_eq, hk_eq⟩
    subst hc_eq; subst hk_eq
    exact hneq_ab ⟨rfl, rfl⟩

  have hEdgePairCongr : ∀ (polys₁ polys₂ : List (List R3)) (cU kU cO kO : ℕ),
      polys₁.getD cU [] = polys₂.getD cU [] →
      polys₁.getD cO [] = polys₂.getD cO [] →
      edgePairCrossingOpt polys₁ cU kU cO kO = edgePairCrossingOpt polys₂ cU kU cO kO := by
    intro polys₁ polys₂ cU kU cO kO hU hO
    unfold edgePairCrossingOpt
    rw [hU, hO]

  have hPolysGetD_lt : ∀ c < M, polys'.getD c [] = P_ext.getD c [] := by
    intro c hc
    have hc1 : c < P_ext.length := hc
    have hc2 : c < polys'.length := by omega
    rw [List.getD_eq_getElem polys' [] hc2, List.getD_eq_getElem P_ext [] hc1]
    exact List.getElem_append_left hc1

  have hPolysGetD_M : polys'.getD M [] = C_star := by
    have hM_lt : M < polys'.length := by omega
    rw [List.getD_eq_getElem polys' [] hM_lt]
    dsimp only [polys']
    rw [List.getElem_append_right (by dsimp [M]; exact le_rfl)]
    simp [M]

  have hEdgeSegMem : ∀ (P : List R3) (k : ℕ) (s : ℝ),
      k < P.length → s ∈ Set.Ioo (0 : ℝ) 1 →
      (1 - s) • projXY (P.getD k 0) + s • projXY (P.getD ((k + 1) % P.length) 0) =
        projXY (plCurve P ((k : ℝ) + s)) ∧
      plCurve P ((k : ℝ) + s) ∈ plPolyImage P := by
    intro P k s hk hs
    have hPpos : 0 < P.length := Nat.zero_lt_of_lt hk
    have heq := hPlCurve_edge P hPpos k hk s ⟨le_of_lt hs.1, hs.2⟩
    have hproj : (1 - s) • projXY (P.getD k 0) + s • projXY (P.getD ((k + 1) % P.length) 0) =
        projXY (plCurve P ((k : ℝ) + s)) := by
      rw [heq, hProjXY_lin]
    have hmem : plCurve P ((k : ℝ) + s) ∈ plPolyImage P := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      refine ⟨(k : ℝ) + s, ⟨by linarith [hs.1], ?_⟩, rfl⟩
      have hk1 : (k : ℝ) + 1 ≤ (P.length : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
      linarith [hs.2]
    exact ⟨hproj, hmem⟩

  have hNoCross_rightM : ∀ cU < M, ∀ kU < (P_ext.getD cU []).length, ∀ kO < C_star.length,
      edgePairCrossingOpt polys' cU kU M kO = none := by
    intro cU hcU kU hkU kO hkO
    cases hOpt : edgePairCrossingOpt polys' cU kU M kO with
    | none => rfl
    | some cr =>
        obtain ⟨_, _, _, _, hsU, hsO, _, _, hinter⟩ := hEdgePairSpec polys' cU kU M kO cr hOpt
        rw [hPolysGetD_lt cU hcU, hPolysGetD_M] at hinter
        have hPU_mem : P_ext.getD cU [] ∈ P_ext := by
          rw [List.getD_eq_getElem P_ext [] hcU]; exact List.getElem_mem hcU
        obtain ⟨hpU, hmU⟩ := hEdgeSegMem (P_ext.getD cU []) kU cr.sU hkU hsU
        obtain ⟨hpO, hmO⟩ := hEdgeSegMem C_star kO cr.sO hkO hsO
        rw [hpU, hpO] at hinter
        exact False.elim (hSepXY _ hPU_mem _ hmU _ hmO hinter)

  have hNoCross_leftM : ∀ kU < C_star.length, ∀ cO < M, ∀ kO < (P_ext.getD cO []).length,
      edgePairCrossingOpt polys' M kU cO kO = none := by
    intro kU hkU cO hcO kO hkO
    cases hOpt : edgePairCrossingOpt polys' M kU cO kO with
    | none => rfl
    | some cr =>
        obtain ⟨_, _, _, _, hsU, hsO, _, _, hinter⟩ := hEdgePairSpec polys' M kU cO kO cr hOpt
        rw [hPolysGetD_M, hPolysGetD_lt cO hcO] at hinter
        have hPO_mem : P_ext.getD cO [] ∈ P_ext := by
          rw [List.getD_eq_getElem P_ext [] hcO]; exact List.getElem_mem hcO
        obtain ⟨hpU, hmU⟩ := hEdgeSegMem C_star kU cr.sU hkU hsU
        obtain ⟨hpO, hmO⟩ := hEdgeSegMem (P_ext.getD cO []) kO cr.sO hkO hsO
        rw [hpU, hpO] at hinter
        exact False.elim (hSepXY _ hPO_mem _ hmO _ hmU hinter.symm)

  have hNoCross_bothM : ∀ kU < C_star.length, ∀ kO < C_star.length,
      edgePairCrossingOpt polys' M kU M kO = none := by
    intro kU hkU kO hkO
    cases hOpt : edgePairCrossingOpt polys' M kU M kO with
    | none => rfl
    | some cr =>
        obtain ⟨_, _, _, _, hsU, hsO, hne_pair, _, hinter⟩ :=
          hEdgePairSpec polys' M kU M kO cr hOpt
        rw [hPolysGetD_M] at hinter
        obtain ⟨hpU, _⟩ := hEdgeSegMem C_star kU cr.sU hkU hsU
        obtain ⟨hpO, _⟩ := hEdgeSegMem C_star kO cr.sO hkO hsO
        rw [hpU, hpO] at hinter
        have hs1_ico : (kU : ℝ) + cr.sU ∈ Set.Ico (0 : ℝ) (C_star.length : ℝ) := by
          have hk0 : (0 : ℝ) ≤ (kU : ℝ) := Nat.cast_nonneg kU
          refine ⟨by linarith [hsU.1], ?_⟩
          have : (kU : ℝ) + 1 ≤ (C_star.length : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hkU
          linarith [hsU.2]
        have hs2_ico : (kO : ℝ) + cr.sO ∈ Set.Ico (0 : ℝ) (C_star.length : ℝ) := by
          have hk0 : (0 : ℝ) ≤ (kO : ℝ) := Nat.cast_nonneg kO
          refine ⟨by linarith [hsO.1], ?_⟩
          have : (kO : ℝ) + 1 ≤ (C_star.length : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hkO
          linarith [hsO.2]
        have heq_param := hXYInj _ hs1_ico _ hs2_ico hinter
        have hflU : Int.floor ((kU : ℝ) + cr.sU) = (kU : ℤ) :=
          Int.floor_eq_iff.mpr ⟨by simp [le_of_lt hsU.1], by simp [hsU.2]⟩
        have hflO : Int.floor ((kO : ℝ) + cr.sO) = (kO : ℤ) :=
          Int.floor_eq_iff.mpr ⟨by simp [le_of_lt hsO.1], by simp [hsO.2]⟩
        have hk_eq_int : (kU : ℤ) = (kO : ℤ) := by
          rw [← hflU, ← hflO, heq_param]
        have hk_eq : kU = kO := Int.ofNat.inj hk_eq_int
        exact False.elim (hne_pair (congrArg (Prod.mk M) hk_eq))

  have hRawCrsEq : rawPolyCrossings polys' = rawPolyCrossings P_ext := by
    unfold rawPolyCrossings
    dsimp only
    apply congrArg (fun L : List RawPolyCrossing => L.mergeSort rawCrossingLe)
    rw [hPolysLen, List.range_succ, List.flatMap_append]
    have hTailNil : ([M] : List ℕ).flatMap (fun cU =>
        (List.range (polys'.getD cU []).length).flatMap (fun kU =>
          (List.range M ++ [M]).flatMap (fun cO =>
            (List.range (polys'.getD cO []).length).filterMap (fun kO =>
              edgePairCrossingOpt polys' cU kU cO kO)))) = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro cU hcU
      rw [List.mem_singleton] at hcU
      subst hcU
      rw [hPolysGetD_M, List.flatMap_eq_nil_iff]
      intro kU hkU
      rw [List.mem_range] at hkU
      rw [List.flatMap_eq_nil_iff]
      intro cO hcO
      rw [List.mem_append, List.mem_range, List.mem_singleton] at hcO
      rw [List.filterMap_eq_nil_iff]
      intro kO hkO
      rw [List.mem_range] at hkO
      rcases hcO with hcO_lt | rfl
      · rw [hPolysGetD_lt cO hcO_lt] at hkO
        exact hNoCross_leftM kU hkU cO hcO_lt kO hkO
      · rw [hPolysGetD_M] at hkO
        exact hNoCross_bothM kU hkU kO hkO
    rw [hTailNil, List.append_nil]
    change (List.range M).flatMap _ = (List.range M).flatMap _
    apply List.flatMap_congr
    intro cU hcU_mem
    have hcU : cU < M := List.mem_range.mp hcU_mem
    rw [hPolysGetD_lt cU hcU]
    apply List.flatMap_congr
    intro kU hkU_mem
    have hkU : kU < (P_ext.getD cU []).length := List.mem_range.mp hkU_mem
    rw [List.flatMap_append]
    have hInnerTailNil : ([M] : List ℕ).flatMap (fun cO =>
        (List.range (polys'.getD cO []).length).filterMap (fun kO =>
          edgePairCrossingOpt polys' cU kU cO kO)) = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro cO hcO
      rw [List.mem_singleton] at hcO
      subst hcO
      rw [hPolysGetD_M, List.filterMap_eq_nil_iff]
      intro kO hkO
      exact hNoCross_rightM cU hcU kU hkU kO (List.mem_range.mp hkO)
    rw [hInnerTailNil, List.append_nil]
    apply List.flatMap_congr
    intro cO hcO_mem
    have hcO : cO < M := List.mem_range.mp hcO_mem
    rw [hPolysGetD_lt cO hcO]
    apply List.filterMap_congr
    intro kO _
    exact hEdgePairCongr polys' P_ext cU kU cO kO (hPolysGetD_lt cU hcU) (hPolysGetD_lt cO hcO)

  refine ⟨hRegAug, ?_⟩
  intro scs_ext α q_base q_aug hScsLen
  let crs := rawPolyCrossings P_ext

  have hCrProps : ∀ cr ∈ crs, cr.cU < M ∧ cr.cO < M ∧ r₀ ≤ dist cr.pt p_star := by
    intro cr hcr
    dsimp only [crs, rawPolyCrossings] at hcr
    rw [List.mem_mergeSort, List.mem_flatMap] at hcr
    rcases hcr with ⟨cU, hcU_mem, hcr1⟩
    rw [List.mem_flatMap] at hcr1
    rcases hcr1 with ⟨kU, hkU_mem, hcr2⟩
    rw [List.mem_flatMap] at hcr2
    rcases hcr2 with ⟨cO, hcO_mem, hcr3⟩
    rw [List.mem_filterMap] at hcr3
    rcases hcr3 with ⟨kO, _, hOpt⟩
    have hcU : cU < M := List.mem_range.mp hcU_mem
    have hkU : kU < (P_ext.getD cU []).length := List.mem_range.mp hkU_mem
    have hcO : cO < M := List.mem_range.mp hcO_mem
    obtain ⟨hcU_eq, _, hcO_eq, _, hsU, _, _, hpt_eq, _⟩ :=
      hEdgePairSpec P_ext cU kU cO kO cr hOpt
    obtain ⟨hpU, hmU⟩ := hEdgeSegMem (P_ext.getD cU []) kU cr.sU hkU hsU
    have hPU_mem : P_ext.getD cU [] ∈ P_ext := by
      rw [List.getD_eq_getElem P_ext [] hcU]; exact List.getElem_mem hcU
    refine ⟨hcU_eq ▸ hcU, hcO_eq ▸ hcO, ?_⟩
    rw [hpt_eq, hpU]
    exact hExtOut _ hPU_mem _ hmU

  have hEvsM : compCrossingEvents crs M = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro ev hev
    unfold compCrossingEvents at hev
    dsimp only at hev
    rw [List.mem_mergeSort, List.mem_flatMap] at hev
    rcases hev with ⟨r, hr_mem, hev_r⟩
    have hr : r < crs.length := List.mem_range.mp hr_mem
    rw [List.getElem?_eq_getElem hr] at hev_r
    dsimp only at hev_r
    obtain ⟨hcU_lt, hcO_lt, _⟩ := hCrProps (crs[r]'hr) (List.getElem_mem hr)
    have hneU : (crs[r]'hr).cU ≠ M := ne_of_lt hcU_lt
    have hneO : (crs[r]'hr).cO ≠ M := ne_of_lt hcO_lt
    simp [hneU, hneO] at hev_r

  have hScsGetD_lt : ∀ c < M, (scs_ext ++ [α]).getD c 0 = scs_ext.getD c 0 := by
    intro c hc
    have hc1 : c < scs_ext.length := by rw [hScsLen]; exact hc
    have hc2 : c < (scs_ext ++ [α]).length := by simp; omega
    rw [List.getD_eq_getElem _ 0 hc2, List.getD_eq_getElem scs_ext 0 hc1]
    exact List.getElem_append_left hc1

  have hScsGetD_M : (scs_ext ++ [α]).getD M 0 = α := by
    have hM_lt : M < (scs_ext ++ [α]).length := by simp [hScsLen, M]
    rw [List.getD_eq_getElem _ 0 hM_lt, List.getElem_append_right (by rw [hScsLen])]
    simp [hScsLen]

  let a_star := projXY (C_star.getD 0 0)
  let b_star := projXY (C_star.getD 1 0)
  let cR : Bool :=
    rayGermColor polys' ((a_star.1 + b_star.1) / 2, (a_star.2 + b_star.2) / 2)
      (b_star.2 - a_star.2, -(b_star.1 - a_star.1))

  refine ⟨cR, ?_⟩
  let freeComps := (List.range P_ext.length).filter (fun c => (compCrossingEvents crs c).isEmpty)

  have hFreeCompsAug :
      (List.range polys'.length).filter (fun c => (compCrossingEvents crs c).isEmpty) =
        freeComps ++ [M] := by
    rw [hPolysLen, List.range_succ, List.filter_append]
    change freeComps ++ ([M].filter (fun c => (compCrossingEvents crs c).isEmpty)) = freeComps ++ [M]
    congr 1
    simp [hEvsM]

  let mkDirArcs : ℕ → List RawPolyCrossing → List ℕ → List (ℕ × ℕ × ℕ) :=
    fun numPolys crs0 scs0 =>
      (List.range numPolys).flatMap (fun c =>
        let evs := compCrossingEvents crs0 c
        if evs.isEmpty then []
        else
          (List.range evs.length).map (fun idx =>
            let evOut := evs.getD idx (0, 0, 0, 0)
            let evIn := evs.getD ((idx + 1) % evs.length) (0, 0, 0, 0)
            (4 * evOut.2.1 + evOut.2.2.2, 4 * evIn.2.1 + evIn.2.2.1, scs0.getD c 0)))

  let mkCrossingsAndPortSurf : List RawPolyCrossing → List (ℕ × ℕ × ℕ) → PlanarDiagram × List ℕ :=
    fun crs0 arcs0 =>
      let n := crs0.length
      let portArc := fun (p : ℕ) =>
        match (List.range arcs0.length).find? (fun k =>
          let e := arcs0.getD k (0, 0, 0)
          (e.1 == p) || (e.2.1 == p)) with
        | some k => k + 1
        | none => 0
      let portSurf := fun (p : ℕ) =>
        match arcs0.find? (fun e => (e.1 == p) || (e.2.1 == p)) with
        | some e => e.2.2
        | none => 0
      ((List.range n).map (fun r =>
        let isPos := match crs0[r]? with | some cr => cr.isPos | none => true
        (portArc (4 * r), portArc (4 * r + 1), portArc (4 * r + 2), portArc (4 * r + 3), isPos)),
       (List.range (4 * n)).map portSurf)

  have hAllDirArcsEq :
      mkDirArcs polys'.length crs (scs_ext ++ [α]) = mkDirArcs P_ext.length crs scs_ext := by
    dsimp only [mkDirArcs]
    rw [hPolysLen, List.range_succ, List.flatMap_append]
    have hArcTail : ([M] : List ℕ).flatMap (fun c =>
        let evs := compCrossingEvents crs c
        if evs.isEmpty then ([] : List (ℕ × ℕ × ℕ))
        else
          (List.range evs.length).map (fun idx =>
            let evOut := evs.getD idx (0, 0, 0, 0)
            let evIn := evs.getD ((idx + 1) % evs.length) (0, 0, 0, 0)
            (4 * evOut.2.1 + evOut.2.2.2, 4 * evIn.2.1 + evIn.2.2.1,
              (scs_ext ++ [α]).getD c 0))) = [] := by
      simp [hEvsM]
    rw [hArcTail, List.append_nil]
    apply List.flatMap_congr
    intro c hc_mem
    have hc : c < M := List.mem_range.mp hc_mem
    rw [hScsGetD_lt c hc]

  have hCornerEq :
      crs.flatMap (fun cr =>
        let r0 := (-cr.du.1, -cr.du.2)
        let r2 := cr.du
        let r1 := if cr.isPos then cr.doVec else (-cr.doVec.1, -cr.doVec.2)
        let r3 := if cr.isPos then (-cr.doVec.1, -cr.doVec.2) else cr.doVec
        let rays := [r0, r1, r2, r3]
        (List.range 4).map (fun j =>
          let u := rays.getD j (0, 0)
          let v := rays.getD ((j + 1) % 4) (0, 0)
          rayGermColor polys' cr.pt (u.1 + v.1, u.2 + v.2))) =
      crs.flatMap (fun cr =>
        let r0 := (-cr.du.1, -cr.du.2)
        let r2 := cr.du
        let r1 := if cr.isPos then cr.doVec else (-cr.doVec.1, -cr.doVec.2)
        let r3 := if cr.isPos then (-cr.doVec.1, -cr.doVec.2) else cr.doVec
        let rays := [r0, r1, r2, r3]
        (List.range 4).map (fun j =>
          let u := rays.getD j (0, 0)
          let v := rays.getD ((j + 1) % 4) (0, 0)
          rayGermColor P_ext cr.pt (u.1 + v.1, u.2 + v.2))) := by
    apply List.flatMap_congr
    intro cr hcr
    have hcr_dist := (hCrProps cr hcr).2.2
    dsimp only
    apply List.map_congr_left
    intro j _
    exact hGermColorEq cr.pt _ hcr_dist

  have hFreeSurfEq :
      (freeComps ++ [M]).map (fun c => (scs_ext ++ [α]).getD c 0) =
        freeComps.map (fun c => scs_ext.getD c 0) ++ [α] := by
    rw [List.map_append, List.map_singleton, hScsGetD_M]
    congr 1
    apply List.map_congr_left
    intro c hc_mem
    have hc : c < M := List.mem_range.mp (List.mem_of_mem_filter hc_mem)
    exact hScsGetD_lt c hc

  have hFreeRightEq :
      (freeComps ++ [M]).map (fun c =>
        let P := polys'.getD c []
        let a := projXY (P.getD 0 0)
        let b := projXY (P.getD 1 0)
        rayGermColor polys' ((a.1 + b.1) / 2, (a.2 + b.2) / 2) (b.2 - a.2, -(b.1 - a.1))) =
      freeComps.map (fun c =>
        let P := P_ext.getD c []
        let a := projXY (P.getD 0 0)
        let b := projXY (P.getD 1 0)
        rayGermColor P_ext ((a.1 + b.1) / 2, (a.2 + b.2) / 2) (b.2 - a.2, -(b.1 - a.1))) ++ [cR] := by
    rw [List.map_append, List.map_singleton]
    congr 1
    · apply List.map_congr_left
      intro c hc_mem
      have hc : c < M := List.mem_range.mp (List.mem_of_mem_filter hc_mem)
      dsimp only
      rw [hPolysGetD_lt c hc]
      let P := P_ext.getD c []
      have hP_mem : P ∈ P_ext := by
        dsimp only [P]
        rw [List.getD_eq_getElem P_ext [] hc]
        exact List.getElem_mem hc
      have hP_len3 : 3 ≤ P.length := (hReg.1.2.1 P hP_mem).1
      have h0_lt : 0 < P.length := by omega
      have hmod1 : (0 + 1) % P.length = 1 := Nat.mod_eq_of_lt (by omega)
      obtain ⟨hproj_mid, hmem_mid⟩ :=
        hEdgeSegMem P 0 (1 / 2 : ℝ) h0_lt ⟨by norm_num, by norm_num⟩
      rw [hmod1] at hproj_mid
      have hmid_eq :
          (((projXY (P.getD 0 0)).1 + (projXY (P.getD 1 0)).1) / 2,
           ((projXY (P.getD 0 0)).2 + (projXY (P.getD 1 0)).2) / 2) =
          (1 - (1 / 2 : ℝ)) • projXY (P.getD 0 0) + (1 / 2 : ℝ) • projXY (P.getD 1 0) := by
        ext <;> { simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring }
      have hdist_mid : r₀ ≤ dist
          (((projXY (P.getD 0 0)).1 + (projXY (P.getD 1 0)).1) / 2,
           ((projXY (P.getD 0 0)).2 + (projXY (P.getD 1 0)).2) / 2) p_star := by
        rw [hmid_eq, hproj_mid]
        exact hExtOut P hP_mem _ hmem_mid
      exact hGermColorEq _ _ hdist_mid
    · dsimp only [cR, a_star, b_star]
      rw [hPolysGetD_M]

  have hLinkExt : ∀ (L₁ L₂ : CheckerboardLink),
      L₁.crossings = L₂.crossings →
      L₁.numFree = L₂.numFree →
      L₁.cornerColor = L₂.cornerColor →
      L₁.freeRightColor = L₂.freeRightColor →
      L₁.numSecondComps = L₂.numSecondComps →
      L₁.portSurfComp = L₂.portSurfComp →
      L₁.freeSurfComp = L₂.freeSurfComp →
      L₁ = L₂ := by
    rintro ⟨_, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _⟩ rfl rfl rfl rfl rfl rfl rfl
    rfl

  apply hLinkExt
  · change (mkCrossingsAndPortSurf (rawPolyCrossings polys')
        (mkDirArcs polys'.length (rawPolyCrossings polys') (scs_ext ++ [α]))).1 =
      (mkCrossingsAndPortSurf crs (mkDirArcs P_ext.length crs scs_ext)).1
    rw [hRawCrsEq, hAllDirArcsEq]
  · change ((List.range polys'.length).filter (fun c =>
        (compCrossingEvents (rawPolyCrossings polys') c).isEmpty)).length =
      freeComps.length + 1
    rw [hRawCrsEq, hFreeCompsAug, List.length_append]
    rfl
  · change (rawPolyCrossings polys').flatMap (fun cr =>
        let r0 := (-cr.du.1, -cr.du.2)
        let r2 := cr.du
        let r1 := if cr.isPos then cr.doVec else (-cr.doVec.1, -cr.doVec.2)
        let r3 := if cr.isPos then (-cr.doVec.1, -cr.doVec.2) else cr.doVec
        let rays := [r0, r1, r2, r3]
        (List.range 4).map (fun j =>
          let u := rays.getD j (0, 0)
          let v := rays.getD ((j + 1) % 4) (0, 0)
          rayGermColor polys' cr.pt (u.1 + v.1, u.2 + v.2))) =
      crs.flatMap (fun cr =>
        let r0 := (-cr.du.1, -cr.du.2)
        let r2 := cr.du
        let r1 := if cr.isPos then cr.doVec else (-cr.doVec.1, -cr.doVec.2)
        let r3 := if cr.isPos then (-cr.doVec.1, -cr.doVec.2) else cr.doVec
        let rays := [r0, r1, r2, r3]
        (List.range 4).map (fun j =>
          let u := rays.getD j (0, 0)
          let v := rays.getD ((j + 1) % 4) (0, 0)
          rayGermColor P_ext cr.pt (u.1 + v.1, u.2 + v.2)))
    rw [hRawCrsEq]
    exact hCornerEq
  · change ((List.range polys'.length).filter (fun c =>
        (compCrossingEvents (rawPolyCrossings polys') c).isEmpty)).map (fun c =>
        let P := polys'.getD c []
        let a := projXY (P.getD 0 0)
        let b := projXY (P.getD 1 0)
        rayGermColor polys' ((a.1 + b.1) / 2, (a.2 + b.2) / 2) (b.2 - a.2, -(b.1 - a.1))) =
      freeComps.map (fun c =>
        let P := P_ext.getD c []
        let a := projXY (P.getD 0 0)
        let b := projXY (P.getD 1 0)
        rayGermColor P_ext ((a.1 + b.1) / 2, (a.2 + b.2) / 2) (b.2 - a.2, -(b.1 - a.1))) ++ [cR]
    rw [hRawCrsEq, hFreeCompsAug]
    exact hFreeRightEq
  · rfl
  · change (mkCrossingsAndPortSurf (rawPolyCrossings polys')
        (mkDirArcs polys'.length (rawPolyCrossings polys') (scs_ext ++ [α]))).2 =
      (mkCrossingsAndPortSurf crs (mkDirArcs P_ext.length crs scs_ext)).2
    rw [hRawCrsEq, hAllDirArcsEq]
  · change ((List.range polys'.length).filter (fun c =>
        (compCrossingEvents (rawPolyCrossings polys') c).isEmpty)).map
          (fun c => (scs_ext ++ [α]).getD c 0) =
      freeComps.map (fun c => scs_ext.getD c 0) ++ [α]
    rw [hRawCrsEq, hFreeCompsAug]
    exact hFreeSurfEq


theorem extrema_star_dichotomy_and_edge_cycles (R : ℕ) (X : ℕ → R3 × ℝ)
    (hR : 2 ≤ R)
    (hBdy : ∀ w, hexPolarNumIntVerts R ≤ w → w < hexPolarNumVerts R → (X w).2 = 0)
    (hDirNd : (hexPolarDirEdges R).Nodup)
    (hDirRev : ∀ e ∈ hexPolarDirEdges R,
      (hexPolarNumIntVerts R ≤ e.1 ∧ hexPolarNumIntVerts R ≤ e.2) ∨
      (e.2, e.1) ∈ hexPolarDirEdges R)
    (v₀ : ℕ) (hv₀ : v₀ < hexPolarNumIntVerts R)
    (hLink : (hexPolarLink R v₀).length = 6 ∧ (hexPolarLink R v₀).Nodup)
    (hc : plSignChanges R X v₀ = 0)
    (δ_win : ℝ) (hδ_pos : 0 < δ_win) (hδ_lt : δ_win < (X v₀).2)
    (h_sep : ∀ u < hexPolarNumIntVerts R, u ≠ v₀ → δ_win < |(X u).2 - (X v₀).2|) :
    (∀ T ∈ hexPolarTriangles R, v₀ ∈ [T.1, T.2.1, T.2.2] →
      T.1 ∈ v₀ :: hexPolarLink R v₀ ∧
      T.2.1 ∈ v₀ :: hexPolarLink R v₀ ∧
      T.2.2 ∈ v₀ :: hexPolarLink R v₀) ∧
    (∀ p ∈ activeTransitionPairs R X ((X v₀).2),
      ∃ T ∈ hexPolarTriangles R,
        v₀ ∉ [T.1, T.2.1, T.2.2] ∧
        p.1 ∈ [(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)] ∧
        (p.2.2, p.2.1) ∈ [(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)] ∧
        (X p.1.1).2 > (X v₀).2 ∧ (X v₀).2 > (X p.1.2).2 ∧
        (X p.2.1).2 > (X v₀).2 ∧ (X v₀).2 > (X p.2.2).2) ∧
    (∀ cyc ∈ rawSliceEdgeCycles R X ((X v₀).2), ∀ k < cyc.length,
      (cyc.getD k (0, 0), cyc.getD ((k + 1) % cyc.length) (0, 0)) ∈
        activeTransitionPairs R X ((X v₀).2)) ∧
    (((∀ u ∈ hexPolarLink R v₀, (X v₀).2 < (X u).2) ∧
      ∀ η ∈ Set.Ioo (0 : ℝ) δ_win,
        rawSliceEdgeCycles R X ((X v₀).2 - η) = rawSliceEdgeCycles R X ((X v₀).2) ∧
        ∃ (idx_star : ℕ) (cyc_star : List (ℕ × ℕ)) (k₀ : ℕ),
          idx_star ≤ (rawSliceEdgeCycles R X ((X v₀).2)).length ∧
          k₀ < 6 ∧
          cyc_star = (List.range 6).map (fun m =>
            ((hexPolarLink R v₀).getD ((k₀ + 6 - m) % 6) 0, v₀)) ∧
          rawSliceEdgeCycles R X ((X v₀).2 + η) =
            (rawSliceEdgeCycles R X ((X v₀).2)).take idx_star ++ [cyc_star] ++
              (rawSliceEdgeCycles R X ((X v₀).2)).drop idx_star) ∨
     ((∀ u ∈ hexPolarLink R v₀, (X u).2 < (X v₀).2) ∧
      ∀ η ∈ Set.Ioo (0 : ℝ) δ_win,
        rawSliceEdgeCycles R X ((X v₀).2 + η) = rawSliceEdgeCycles R X ((X v₀).2) ∧
        ∃ (idx_star : ℕ) (cyc_star : List (ℕ × ℕ)) (k₀ : ℕ),
          idx_star ≤ (rawSliceEdgeCycles R X ((X v₀).2)).length ∧
          k₀ < 6 ∧
          cyc_star = (List.range 6).map (fun m =>
            (v₀, (hexPolarLink R v₀).getD ((k₀ + m) % 6) 0)) ∧
          rawSliceEdgeCycles R X ((X v₀).2 - η) =
            (rawSliceEdgeCycles R X ((X v₀).2)).take idx_star ++ [cyc_star] ++
              (rawSliceEdgeCycles R X ((X v₀).2)).drop idx_star)) :=
by
  
  
  
  have mod_succ_ne : ∀ (m M : ℕ), 2 ≤ M → m % M ≠ (m + 1) % M := by
    intro m M hM
    have hdiv := (Nat.div_add_mod m M).symm
    have hr_lt : m % M < M := Nat.mod_lt m (by omega)
    by_cases hr1 : m % M + 1 < M
    · have hm1 : m + 1 = (m % M + 1) + M * (m / M) := by omega
      rw [hm1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr1]
      omega
    · have hr_eq : m % M + 1 = M := by omega
      have hm1 : m + 1 = 0 + M * (m / M + 1) := by
        calc m + 1 = M * (m / M) + (m % M + 1) := by omega
          _ = M * (m / M) + M := by rw [hr_eq]
          _ = 0 + M * (m / M + 1) := by ring
      rw [hm1, Nat.add_mul_mod_self_left, Nat.zero_mod]
      omega

  have hTriV : ∀ T ∈ hexPolarTriangles R,
      T.1 < hexPolarNumVerts R ∧ T.2.1 < hexPolarNumVerts R ∧
      T.2.2 < hexPolarNumVerts R ∧ List.Nodup [T.1, T.2.1, T.2.2] := by
    intro T hT
    have hV19 : 19 ≤ hexPolarNumVerts R := by unfold hexPolarNumVerts; nlinarith
    have nodup3 : ∀ {a b c : ℕ}, a ≠ b → a ≠ c → b ≠ c → List.Nodup [a, b, c] := by
      intro a b c hab hac hbc
      simp [hab, hac, hbc]
    unfold hexPolarTriangles at hT
    simp only [show R ≠ 0 by omega, ↓reduceIte] at hT
    rw [List.mem_append] at hT
    rcases hT with hFan | hStrips
    · rw [List.mem_map] at hFan
      rcases hFan with ⟨s, hs, rfl⟩
      rw [List.mem_range] at hs
      dsimp only
      exact ⟨by omega, by omega, by omega, nodup3 (by omega) (by omega) (by omega)⟩
    · rw [List.mem_flatMap] at hStrips
      rcases hStrips with ⟨j, hj, hT_j⟩
      rw [List.mem_map] at hj
      rcases hj with ⟨d, hd, rfl⟩
      rw [List.mem_range] at hd
      have hdR : d + 2 ≤ R := by omega
      rw [List.mem_flatMap] at hT_j
      rcases hT_j with ⟨s, _, hT_s⟩
      have hsub1 : (d + 2) - 1 = d + 1 := by omega
      have hsub2 : (d + 1) - 1 = d := by omega
      let inV : ℕ → ℕ := fun k =>
        hexPolarRingStart ((d + 2) - 1) + (((d + 2) - 1) * s + k) % (6 * ((d + 2) - 1))
      let outV : ℕ → ℕ := fun k =>
        hexPolarRingStart (d + 2) + ((d + 2) * s + k) % (6 * (d + 2))
      have hin_lt_ring : ∀ k : ℕ, inV k < hexPolarRingStart (d + 2) := by
        intro k
        dsimp only [inV]
        rw [hsub1]
        have hmod : ((d + 1) * s + k) % (6 * (d + 1)) < 6 * (d + 1) := Nat.mod_lt _ (by omega)
        unfold hexPolarRingStart
        simp only [show d + 1 ≠ 0 by omega, show d + 2 ≠ 0 by omega, ↓reduceIte, hsub2, hsub1]
        nlinarith
      have hout_ge_ring : ∀ k : ℕ, hexPolarRingStart (d + 2) ≤ outV k := by
        intro k
        dsimp only [outV]
        omega
      have hout_lt_V : ∀ k : ℕ, outV k < hexPolarNumVerts R := by
        intro k
        dsimp only [outV]
        have hmod : ((d + 2) * s + k) % (6 * (d + 2)) < 6 * (d + 2) := Nat.mod_lt _ (by omega)
        unfold hexPolarRingStart hexPolarNumVerts
        simp only [show d + 2 ≠ 0 by omega, ↓reduceIte, hsub1]
        nlinarith
      have hin_lt_V : ∀ k : ℕ, inV k < hexPolarNumVerts R :=
        fun k => lt_of_lt_of_le (hin_lt_ring k) (le_trans (hout_ge_ring 0) (le_of_lt (hout_lt_V 0)))
      have hin_ne_succ : ∀ k : ℕ, inV k ≠ inV (k + 1) := by
        intro k heq
        dsimp only [inV] at heq
        rw [hsub1] at heq
        have hmod_eq : ((d + 1) * s + k) % (6 * (d + 1)) = ((d + 1) * s + k + 1) % (6 * (d + 1)) := by
          have hadd : (d + 1) * s + (k + 1) = (d + 1) * s + k + 1 := by omega
          rw [hadd] at heq
          exact Nat.add_left_cancel heq
        exact mod_succ_ne ((d + 1) * s + k) (6 * (d + 1)) (by omega) hmod_eq
      have hout_ne_succ : ∀ k : ℕ, outV k ≠ outV (k + 1) := by
        intro k heq
        dsimp only [outV] at heq
        have hmod_eq : ((d + 2) * s + k) % (6 * (d + 2)) = ((d + 2) * s + k + 1) % (6 * (d + 2)) := by
          have hadd : (d + 2) * s + (k + 1) = (d + 2) * s + k + 1 := by omega
          rw [hadd] at heq
          exact Nat.add_left_cancel heq
        exact mod_succ_ne ((d + 2) * s + k) (6 * (d + 2)) (by omega) hmod_eq
      rw [List.mem_append] at hT_s
      rcases hT_s with hUp | hDn
      · rw [List.mem_map] at hUp
        rcases hUp with ⟨k, _, rfl⟩
        change inV k < _ ∧ outV k < _ ∧ outV (k + 1) < _ ∧ List.Nodup [inV k, outV k, outV (k + 1)]
        refine ⟨hin_lt_V k, hout_lt_V k, hout_lt_V (k + 1), nodup3 ?_ ?_ (hout_ne_succ k)⟩
        · have := hin_lt_ring k; have := hout_ge_ring k; omega
        · have := hin_lt_ring k; have := hout_ge_ring (k + 1); omega
      · rw [List.mem_map] at hDn
        rcases hDn with ⟨k, _, rfl⟩
        change inV k < _ ∧ outV (k + 1) < _ ∧ inV (k + 1) < _ ∧ List.Nodup [inV k, outV (k + 1), inV (k + 1)]
        refine ⟨hin_lt_V k, hout_lt_V (k + 1), hin_lt_V (k + 1), nodup3 ?_ (hin_ne_succ k) ?_⟩
        · have := hin_lt_ring k; have := hout_ge_ring (k + 1); omega
        · have := hin_lt_ring (k + 1); have := hout_ge_ring (k + 1); omega

  
  
  
  have h_sep_all : ∀ u < hexPolarNumVerts R, u ≠ v₀ → δ_win < |(X u).2 - (X v₀).2| := by
    intro u hu hne
    by_cases hu_int : u < hexPolarNumIntVerts R
    · exact h_sep u hu_int hne
    · have hz := hBdy u (Nat.le_of_not_lt hu_int) hu
      rw [hz, abs_of_neg (by linarith)]
      linarith

  have cdec_true : ∀ {P : Prop}, P → @decide P (Classical.propDecidable _) = true :=
    fun h => @decide_eq_true _ (Classical.propDecidable _) h
  have cdec_false : ∀ {P : Prop}, ¬ P → @decide P (Classical.propDecidable _) = false :=
    fun h => @decide_eq_false _ (Classical.propDecidable _) h
  have of_cdec_true : ∀ {P : Prop}, @decide P (Classical.propDecidable _) = true → P :=
    fun h => @of_decide_eq_true _ (Classical.propDecidable _) h
  have of_cdec_false : ∀ {P : Prop}, @decide P (Classical.propDecidable _) = false → ¬ P :=
    fun h => @of_decide_eq_false _ (Classical.propDecidable _) h

  have find_eq_some_prop : ∀ {α : Type} (p : α → Bool) (L : List α) (x : α),
      L.find? p = some x → x ∈ L ∧ p x = true := by
    intro α p L x h
    induction L with
    | nil => simp at h
    | cons hd tl ih =>
        dsimp only [List.find?] at h
        cases hp : p hd
        · rw [hp] at h
          obtain ⟨hm, hpx⟩ := ih h
          exact ⟨by simp [hm], hpx⟩
        · rw [hp] at h
          injection h with hxeq
          subst hxeq
          exact ⟨by simp, hp⟩

  let lk := hexPolarLink R v₀
  have hlk6 : lk.length = 6 := hLink.1
  let triEdges : ℕ × ℕ × ℕ → List (ℕ × ℕ) :=
    fun T => [(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)]
  let pairFn : ℕ × ℕ × ℕ → Option (ℕ × ℕ) := fun t =>
    if t.1 == v₀ then some (t.2.1, t.2.2)
    else if t.2.1 == v₀ then some (t.2.2, t.1)
    else if t.2.2 == v₀ then some (t.1, t.2.1)
    else none
  let pairs : List (ℕ × ℕ) := (hexPolarTriangles R).filterMap pairFn

  have pairFn_edges : ∀ (T : ℕ × ℕ × ℕ) (a b : ℕ),
      pairFn T = some (a, b) →
      (v₀, a) ∈ triEdges T ∧ (a, b) ∈ triEdges T ∧ (b, v₀) ∈ triEdges T ∧
      (T = (v₀, a, b) ∨ T = (b, v₀, a) ∨ T = (a, b, v₀)) := by
    rintro ⟨x, y, z⟩ a b h
    dsimp only [pairFn, triEdges] at h ⊢
    by_cases hx : x = v₀
    · subst hx
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp
    · have hbx : (x == v₀) = false := beq_eq_false_iff_ne.mpr hx
      rw [hbx] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      by_cases hy : y = v₀
      · subst hy
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        simp
      · have hby : (y == v₀) = false := beq_eq_false_iff_ne.mpr hy
        rw [hby] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        by_cases hz : z = v₀
        · subst hz
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          simp
        · have hbz : (z == v₀) = false := beq_eq_false_iff_ne.mpr hz
          rw [hbz] at h
          simp at h

  have pairFn_none_iff : ∀ T : ℕ × ℕ × ℕ,
      pairFn T = none ↔ v₀ ∉ [T.1, T.2.1, T.2.2] := by
    rintro ⟨x, y, z⟩
    dsimp only [pairFn]
    by_cases hx : x = v₀
    · subst hx; simp
    · by_cases hy : y = v₀
      · subst hy; simp [hx]
      · by_cases hz : z = v₀
        · subst hz; simp [hx, hy]
        · simp [hx, hy, hz, Ne.symm hx, Ne.symm hy, Ne.symm hz]

  have pairFn_of_v0_edge : ∀ b : ℕ, (v₀, b) ∈ hexPolarDirEdges R → b ∈ pairs.map Prod.fst := by
    intro b hb
    unfold hexPolarDirEdges at hb
    rw [List.mem_flatMap] at hb
    rcases hb with ⟨⟨x, y, z⟩, hT, hedge⟩
    have hNd := (hTriV (x, y, z) hT).2.2.2
    have hxy : x ≠ y := by rintro rfl; simp at hNd
    have hxz : x ≠ z := by rintro rfl; simp at hNd
    have hyz : y ≠ z := by rintro rfl; simp at hNd
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hedge
    rcases hedge with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hp : pairFn (v₀, b, z) = some (b, z) := by simp [pairFn]
      exact List.mem_map.mpr ⟨(b, z), List.mem_filterMap.mpr ⟨(v₀, b, z), hT, hp⟩, rfl⟩
    · have hp : pairFn (x, v₀, b) = some (b, x) := by simp [pairFn, hxy]
      exact List.mem_map.mpr ⟨(b, x), List.mem_filterMap.mpr ⟨(x, v₀, b), hT, hp⟩, rfl⟩
    · have hp : pairFn (b, y, v₀) = some (b, y) := by simp [pairFn, hxz, hyz]
      exact List.mem_map.mpr ⟨(b, y), List.mem_filterMap.mpr ⟨(b, y, v₀), hT, hp⟩, rfl⟩

  have hPairsNd : (pairs.map Prod.fst).Nodup ∧ (pairs.map Prod.snd).Nodup := by
    suffices ∀ ts : List (ℕ × ℕ × ℕ), (ts.flatMap triEdges).Nodup →
        (((ts.filterMap pairFn).map Prod.fst).Nodup ∧
         ((ts.filterMap pairFn).map Prod.snd).Nodup) from
      this (hexPolarTriangles R) hDirNd
    intro ts
    induction ts with
    | nil =>
        intro _
        simp
    | cons T rest ih =>
        intro hNd
        rw [List.flatMap_cons] at hNd
        dsimp only [triEdges] at hNd
        simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons] at hNd
        rcases hNd with ⟨hn1, hn2, hn3, hRestNd⟩
        have hNoShare : ∀ e ∈ triEdges T, e ∉ rest.flatMap triEdges := by
          intro e he hmem
          simp only [triEdges, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl
          · exact hn1 (Or.inr (Or.inr hmem))
          · exact hn2 (Or.inr hmem)
          · exact hn3 hmem
        obtain ⟨ih1, ih2⟩ := ih hRestNd
        cases hopt : pairFn T with
        | none =>
            simp [hopt, ih1, ih2]
        | some ab =>
            rcases ab with ⟨a, b⟩
            obtain ⟨hva, _, hbv, _⟩ := pairFn_edges T a b hopt
            simp only [List.filterMap_cons_some hopt, List.map_cons, List.nodup_cons]
            refine ⟨⟨?_, ih1⟩, ⟨?_, ih2⟩⟩
            · intro ha_mem
              rcases List.mem_map.mp ha_mem with ⟨⟨a', b'⟩, hmem', rfl⟩
              rcases List.mem_filterMap.mp hmem' with ⟨T', hT'_in, hopt'⟩
              have hva' := (pairFn_edges T' a' b' hopt').1
              exact hNoShare (v₀, a') hva (List.mem_flatMap.mpr ⟨T', hT'_in, hva'⟩)
            · intro hb_mem
              rcases List.mem_map.mp hb_mem with ⟨⟨a', b'⟩, hmem', rfl⟩
              rcases List.mem_filterMap.mp hmem' with ⟨T', hT'_in, hopt'⟩
              have hbv' := (pairFn_edges T' a' b' hopt').2.2.1
              exact hNoShare (b', v₀) hbv (List.mem_flatMap.mpr ⟨T', hT'_in, hbv'⟩)

  have hWalkEq : ∀ (ps : List (ℕ × ℕ)) (m cur : ℕ),
      let step := fun u : ℕ => ((ps.find? (fun p => p.1 == u)).map Prod.snd).getD u
      hexPolarLinkWalk ps m cur = (List.range m).map (fun k => (step^[k]) cur) := by
    intro ps m
    induction m with
    | zero =>
        intro cur
        rfl
    | succ m ih =>
        intro cur
        dsimp only [hexPolarLinkWalk]
        rw [ih, List.range_succ_eq_map, List.map_cons, List.map_map]
        simp only [Function.iterate_zero_apply]
        rfl

  have hPairsClosed : ∀ p ∈ pairs, p.2 ∈ pairs.map Prod.fst := by
    rintro ⟨a, b⟩ hp
    rcases List.mem_filterMap.mp hp with ⟨T, hT, hopt⟩
    have hbv_in : (b, v₀) ∈ hexPolarDirEdges R :=
      List.mem_flatMap.mpr ⟨T, hT, (pairFn_edges T a b hopt).2.2.1⟩
    rcases hDirRev (b, v₀) hbv_in with ⟨_, hv₀_ge⟩ | hvb_in
    · omega
    · exact pairFn_of_v0_edge b hvb_in

  let stepLk : ℕ → ℕ := fun u => ((pairs.find? (fun p => p.1 == u)).map Prod.snd).getD u
  have hStepPair : ∀ u ∈ pairs.map Prod.fst,
      (u, stepLk u) ∈ pairs ∧ stepLk u ∈ pairs.map Prod.fst := by
    intro u hu
    rcases List.mem_map.mp hu with ⟨⟨u', w⟩, hmem, rfl⟩
    have hisSome : (pairs.find? (fun p => p.1 == u')).isSome = true :=
      List.find?_isSome.mpr ⟨(u', w), hmem, beq_self_eq_true u'⟩
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hisSome
    obtain ⟨hq_mem, hq_pred⟩ := find_eq_some_prop _ pairs q hq
    have hq_fst : q.1 = u' := beq_iff_eq.mp hq_pred
    have hstep_eq : stepLk u' = q.2 := by simp [stepLk, hq]
    have hpair_mem : (u', stepLk u') ∈ pairs := by
      rw [hstep_eq, ← hq_fst, Prod.mk.eta]
      exact hq_mem
    exact ⟨hpair_mem, hPairsClosed _ hpair_mem⟩

  obtain ⟨p₀, pairs_tl, hpairs_eq, hLkEqWalk⟩ :
      ∃ p₀ tl, pairs = p₀ :: tl ∧ lk = hexPolarLinkWalk pairs pairs.length p₀.1 := by
    have hlk_def : lk = hexPolarLink R v₀ := rfl
    unfold hexPolarLink at hlk_def
    change lk = match (hexPolarTriangles R).filterMap pairFn with
      | [] => []
      | p0 :: _ =>
          hexPolarLinkWalk ((hexPolarTriangles R).filterMap pairFn)
            ((hexPolarTriangles R).filterMap pairFn).length p0.1 at hlk_def
    cases hp : (hexPolarTriangles R).filterMap pairFn with
    | nil =>
        rw [hp] at hlk_def
        have hlen : lk.length = 6 := hLink.1
        rw [hlk_def] at hlen
        simp at hlen
    | cons p₀ tl =>
        refine ⟨p₀, tl, hp, ?_⟩
        rw [hp] at hlk_def
        dsimp only at hlk_def
        dsimp only [pairs]
        rw [hp]
        exact hlk_def
  have hLkWalk : lk = (List.range pairs.length).map (fun k => (stepLk^[k]) p₀.1) :=
    hLkEqWalk.trans (hWalkEq pairs pairs.length p₀.1)
  have hPairsLen : pairs.length = 6 := by
    have hlen : lk.length = 6 := hLink.1
    rw [hLkWalk, List.length_map, List.length_range] at hlen
    exact hlen
  have hLkMap : lk = (List.range 6).map (fun k => (stepLk^[k]) p₀.1) := by
    rwa [hPairsLen] at hLkWalk

  have hp₀_fst : p₀.1 ∈ pairs.map Prod.fst :=
    List.mem_map.mpr ⟨p₀, by rw [hpairs_eq]; simp, rfl⟩
  have hIterLk : ∀ k : ℕ,
      (stepLk^[k]) p₀.1 ∈ pairs.map Prod.fst ∧
      ((stepLk^[k]) p₀.1, (stepLk^[k + 1]) p₀.1) ∈ pairs := by
    intro k
    induction k with
    | zero =>
        simp only [Function.iterate_zero_apply, zero_add, Function.iterate_one]
        exact ⟨hp₀_fst, (hStepPair p₀.1 hp₀_fst).1⟩
    | succ k ih =>
        have h1 : (stepLk^[k + 1]) p₀.1 ∈ pairs.map Prod.fst := by
          rw [Function.iterate_succ_apply']
          exact (hStepPair _ ih.1).2
        have h2 : ((stepLk^[k + 1]) p₀.1, (stepLk^[k + 1 + 1]) p₀.1) ∈ pairs := by
          rw [Function.iterate_succ_apply' stepLk (k + 1) p₀.1]
          exact (hStepPair _ h1).1
        exact ⟨h1, h2⟩

  have hLkSubFst : ∀ u ∈ lk, u ∈ pairs.map Prod.fst := by
    intro u hu
    rw [hLkMap, List.mem_map] at hu
    rcases hu with ⟨k, _, rfl⟩
    exact (hIterLk k).1
  have hLkPermFst : lk.Perm (pairs.map Prod.fst) :=
    (hLink.2.subperm hLkSubFst).perm_of_length_le (by simp [hLink.1, hPairsLen])
  have hLkGetD : ∀ k < 6, lk.getD k 0 = (stepLk^[k]) p₀.1 := by
    intro k hk
    have hk_map : k < ((List.range 6).map (fun m => (stepLk^[m]) p₀.1)).length := by simp [hk]
    rw [hLkMap, List.getD_eq_getElem _ 0 hk_map, List.getElem_map, List.getElem_range]
  have hLkGetD_inj : ∀ i < 6, ∀ j < 6, lk.getD i 0 = lk.getD j 0 → i = j := by
    intro i hi j hj heq
    have hi_len : i < lk.length := by rw [hLink.1]; exact hi
    have hj_len : j < lk.length := by rw [hLink.1]; exact hj
    rw [List.getD_eq_getElem lk 0 hi_len, List.getD_eq_getElem lk 0 hj_len] at heq
    exact (List.Nodup.getElem_inj_iff hLink.2).mp heq

  have hStep6 : (stepLk^[6]) p₀.1 = p₀.1 := by
    have hmem6 : (stepLk^[6]) p₀.1 ∈ lk := hLkPermFst.symm.subset (hIterLk 6).1
    rw [hLkMap, List.mem_map] at hmem6
    rcases hmem6 with ⟨j, hj, hj_eq⟩
    rw [List.mem_range] at hj
    by_cases hj0 : j = 0
    · subst hj0
      simpa using hj_eq.symm
    · have hp5 : ((stepLk^[5]) p₀.1, (stepLk^[6]) p₀.1) ∈ pairs := (hIterLk 5).2
      have hpj : ((stepLk^[j - 1]) p₀.1, (stepLk^[j]) p₀.1) ∈ pairs := by
        have h := (hIterLk (j - 1)).2
        rwa [show j - 1 + 1 = j by omega] at h
      have hsnd_eq :
          Prod.snd ((stepLk^[5]) p₀.1, (stepLk^[6]) p₀.1) =
          Prod.snd ((stepLk^[j - 1]) p₀.1, (stepLk^[j]) p₀.1) := hj_eq.symm
      have hp_eq := List.inj_on_of_nodup_map hPairsNd.2 hp5 hpj hsnd_eq
      have hfst_eq : (stepLk^[5]) p₀.1 = (stepLk^[j - 1]) p₀.1 := (Prod.mk.inj hp_eq).1
      rw [← hLkGetD 5 (by decide), ← hLkGetD (j - 1) (by omega)] at hfst_eq
      have h5_eq := hLkGetD_inj 5 (by decide) (j - 1) (by omega) hfst_eq
      omega

  let cycPairs : List (ℕ × ℕ) :=
    (List.range 6).map (fun k => (lk.getD k 0, lk.getD ((k + 1) % 6) 0))
  have hCycPairsSub : ∀ q ∈ cycPairs, q ∈ pairs := by
    intro q hq
    rcases List.mem_map.mp hq with ⟨k, hk, rfl⟩
    rw [List.mem_range] at hk
    rw [hLkGetD k hk, hLkGetD ((k + 1) % 6) (Nat.mod_lt _ (by decide))]
    by_cases hk5 : k < 5
    · rw [Nat.mod_eq_of_lt (by omega : k + 1 < 6)]
      exact (hIterLk k).2
    · have hk_eq : k = 5 := by omega
      subst hk_eq
      have hmod0 : (5 + 1) % 6 = 0 := by decide
      have hp5 : ((stepLk^[5]) p₀.1, (stepLk^[6]) p₀.1) ∈ pairs := (hIterLk 5).2
      rw [hStep6] at hp5
      rw [hmod0, Function.iterate_zero_apply]
      exact hp5
  have hCycPairsMapFst : cycPairs.map Prod.fst = lk := by
    apply List.ext_getElem (by simp [cycPairs, hlk6])
    intro k hk₁ hk₂
    simp only [cycPairs, List.getElem_map, List.getElem_range]
    exact List.getD_eq_getElem lk 0 hk₂
  have hCycPairsNd : cycPairs.Nodup := by
    apply List.Nodup.of_map Prod.fst
    rw [hCycPairsMapFst]
    exact hLink.2
  have hLinkPairsPerm : pairs.Perm cycPairs :=
    ((hCycPairsNd.subperm hCycPairsSub).perm_of_length_le
      (by simp [cycPairs, hPairsLen])).symm

  have hPairsMemLk : ∀ a b : ℕ, (a, b) ∈ pairs → a ∈ lk ∧ b ∈ lk := by
    intro a b hab
    have hmem : (a, b) ∈ cycPairs := hLinkPairsPerm.subset hab
    rcases List.mem_map.mp hmem with ⟨k, hk, heq⟩
    rw [List.mem_range] at hk
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    have hk1 : k < lk.length := by rw [hLink.1]; exact hk
    have hk2 : (k + 1) % 6 < lk.length := by rw [hLink.1]; exact Nat.mod_lt _ (by decide)
    rw [List.getD_eq_getElem lk 0 hk1, List.getD_eq_getElem lk 0 hk2]
    exact ⟨List.getElem_mem hk1, List.getElem_mem hk2⟩

  have hStarVerts : ∀ T ∈ hexPolarTriangles R, v₀ ∈ [T.1, T.2.1, T.2.2] →
      T.1 ∈ v₀ :: lk ∧ T.2.1 ∈ v₀ :: lk ∧ T.2.2 ∈ v₀ :: lk := by
    intro T hT hv₀_in
    cases hopt : pairFn T with
    | none =>
        exact False.elim ((pairFn_none_iff T).mp hopt hv₀_in)
    | some ab =>
        rcases ab with ⟨a, b⟩
        have hab_in : (a, b) ∈ pairs := List.mem_filterMap.mpr ⟨T, hT, hopt⟩
        obtain ⟨ha_lk, hb_lk⟩ := hPairsMemLk a b hab_in
        rcases (pairFn_edges T a b hopt).2.2.2 with rfl | rfl | rfl <;> simp [ha_lk, hb_lk]

  have hLkVertProps : ∀ u ∈ lk, u < hexPolarNumVerts R ∧ u ≠ v₀ := by
    intro u hu
    have hu_fst : u ∈ pairs.map Prod.fst := hLkSubFst u hu
    rcases List.mem_map.mp hu_fst with ⟨⟨u', b⟩, hp_mem, rfl⟩
    rcases List.mem_filterMap.mp hp_mem with ⟨T, hT, hopt⟩
    obtain ⟨hTri1, hTri2, hTri3, hTriNd⟩ := hTriV T hT
    rcases (pairFn_edges T u' b hopt).2.2.2 with rfl | rfl | rfl
    · refine ⟨hTri2, ?_⟩; rintro rfl; simp at hTriNd
    · refine ⟨hTri3, ?_⟩; rintro rfl; simp at hTriNd
    · refine ⟨hTri1, ?_⟩; rintro rfl; simp at hTriNd

  have hUniform :
      (∀ u ∈ lk, (X v₀).2 + δ_win < (X u).2) ∨
      (∀ u ∈ lk, (X u).2 < (X v₀).2 - δ_win) := by
    let bFn : ℕ → Bool := fun k =>
      @decide ((X v₀).2 < (X (lk.getD k 0)).2) (Classical.propDecidable _)
    have hc0 : ((List.range 6).filter (fun k => bFn k != bFn ((k + 1) % 6))).length = 0 := by
      have hc' := hc
      unfold plSignChanges at hc'
      change (let d := lk.length;
        ((List.range d).filter (fun k =>
          (@decide ((X v₀).2 < (X (lk.getD k 0)).2) (Classical.propDecidable _)) !=
          (@decide ((X v₀).2 < (X (lk.getD ((k + 1) % d) 0)).2) (Classical.propDecidable _)))).length) = 0 at hc'
      dsimp only at hc'
      rw [hlk6] at hc'
      exact hc'
    have hnil : (List.range 6).filter (fun k => bFn k != bFn ((k + 1) % 6)) = [] :=
      List.length_eq_zero_iff.mp hc0
    have hstep_b : ∀ k < 6, bFn k = bFn ((k + 1) % 6) := by
      intro k hk
      have hnot : ¬ ((bFn k != bFn ((k + 1) % 6)) = true) :=
        List.filter_eq_nil_iff.mp hnil k (List.mem_range.mpr hk)
      cases h1 : bFn k <;> cases h2 : bFn ((k + 1) % 6) <;> simp [h1, h2] at hnot ⊢
    have hb01 : bFn 0 = bFn 1 := hstep_b 0 (by decide)
    have hb12 : bFn 1 = bFn 2 := hstep_b 1 (by decide)
    have hb23 : bFn 2 = bFn 3 := hstep_b 2 (by decide)
    have hb34 : bFn 3 = bFn 4 := hstep_b 3 (by decide)
    have hb45 : bFn 4 = bFn 5 := hstep_b 4 (by decide)
    have hb_all : ∀ k < 6, bFn k = bFn 0 := by
      intro k hk
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl
      · rfl
      · exact hb01.symm
      · exact (hb01.trans hb12).symm
      · exact ((hb01.trans hb12).trans hb23).symm
      · exact (((hb01.trans hb12).trans hb23).trans hb34).symm
      · exact ((((hb01.trans hb12).trans hb23).trans hb34).trans hb45).symm
    cases hb0 : bFn 0
    · right
      intro u hu
      obtain ⟨hu_V, hu_ne⟩ := hLkVertProps u hu
      have hsep_u := h_sep_all u hu_V hu_ne
      rw [List.mem_iff_getElem] at hu
      rcases hu with ⟨k, hk_len, rfl⟩
      have hk6 : k < 6 := by rwa [hLink.1] at hk_len
      have hbk : bFn k = false := (hb_all k hk6).trans hb0
      dsimp only [bFn] at hbk
      rw [List.getD_eq_getElem lk 0 hk_len] at hbk
      have hnot_lt : ¬ ((X v₀).2 < (X (lk[k]'hk_len)).2) := of_cdec_false hbk
      have hneg : (X (lk[k]'hk_len)).2 - (X v₀).2 < 0 := by
        rcases lt_or_eq_of_le (le_of_not_gt hnot_lt) with hlt | heq
        · linarith
        · rw [heq, sub_self, abs_zero] at hsep_u; linarith
      rw [abs_of_neg hneg] at hsep_u
      linarith
    · left
      intro u hu
      obtain ⟨hu_V, hu_ne⟩ := hLkVertProps u hu
      have hsep_u := h_sep_all u hu_V hu_ne
      rw [List.mem_iff_getElem] at hu
      rcases hu with ⟨k, hk_len, rfl⟩
      have hk6 : k < 6 := by rwa [hLink.1] at hk_len
      have hbk : bFn k = true := (hb_all k hk6).trans hb0
      dsimp only [bFn] at hbk
      rw [List.getD_eq_getElem lk 0 hk_len] at hbk
      have hlt : (X v₀).2 < (X (lk[k]'hk_len)).2 := of_cdec_true hbk
      rw [abs_of_pos (by linarith)] at hsep_u
      linarith

  
  
  
  let t_star : ℝ := (X v₀).2
  let pIn : ℝ → (ℕ × ℕ) → Bool := fun t e =>
    @decide ((X e.1).2 > t ∧ t > (X e.2).2) (Classical.propDecidable _)
  let pOut : ℝ → (ℕ × ℕ) → Bool := fun t e =>
    @decide ((X e.1).2 < t ∧ t < (X e.2).2) (Classical.propDecidable _)
  let triOpt : ℝ → (ℕ × ℕ × ℕ) → Option ((ℕ × ℕ) × (ℕ × ℕ)) := fun t T =>
    match (triEdges T).find? (pIn t), (triEdges T).find? (pOut t) with
    | some (x, y), some (z, w) => some ((x, y), (w, z))
    | _, _ => none
  have hActiveEq : ∀ t : ℝ, activeTransitionPairs R X t = (hexPolarTriangles R).filterMap (triOpt t) :=
    fun _ => rfl

  have in_true : ∀ (t : ℝ) (a b : ℕ), t < (X a).2 → (X b).2 < t → pIn t (a, b) = true :=
    fun _ _ _ h1 h2 => cdec_true ⟨h1, h2⟩
  have in_false_fst : ∀ (t : ℝ) (a b : ℕ), (X a).2 ≤ t → pIn t (a, b) = false :=
    fun _ _ _ h => cdec_false (fun hc => by linarith [hc.1])
  have in_false_snd : ∀ (t : ℝ) (a b : ℕ), t ≤ (X b).2 → pIn t (a, b) = false :=
    fun _ _ _ h => cdec_false (fun hc => by linarith [hc.2])
  have out_true : ∀ (t : ℝ) (a b : ℕ), (X a).2 < t → t < (X b).2 → pOut t (a, b) = true :=
    fun _ _ _ h1 h2 => cdec_true ⟨h1, h2⟩
  have out_false_fst : ∀ (t : ℝ) (a b : ℕ), t ≤ (X a).2 → pOut t (a, b) = false :=
    fun _ _ _ h => cdec_false (fun hc => by linarith [hc.1])
  have out_false_snd : ∀ (t : ℝ) (a b : ℕ), (X b).2 ≤ t → pOut t (a, b) = false :=
    fun _ _ _ h => cdec_false (fun hc => by linarith [hc.2])

  have hStarInact : ∀ T ∈ hexPolarTriangles R, v₀ ∈ [T.1, T.2.1, T.2.2] →
      triOpt t_star T = none ∧
      (triEdges T).filter (pIn t_star) = [] ∧
      (triEdges T).filter (pOut t_star) = [] := by
    intro T hT hv₀_in
    obtain ⟨hm1, hm2, hm3⟩ := hStarVerts T hT hv₀_in
    have he_mem : ∀ e ∈ triEdges T, e.1 ∈ v₀ :: lk ∧ e.2 ∈ v₀ :: lk := by
      intro e he
      simp only [triEdges, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact ⟨hm1, hm2⟩
      · exact ⟨hm2, hm3⟩
      · exact ⟨hm3, hm1⟩
    have hpIn_false : ∀ e ∈ triEdges T, pIn t_star e = false := by
      intro e he
      obtain ⟨h1, h2⟩ := he_mem e he
      apply cdec_false
      rintro ⟨hgt, hlt⟩
      simp only [List.mem_cons] at h1 h2
      rcases h1 with rfl | h1_lk
      · dsimp [t_star] at hgt; linarith
      · rcases h2 with rfl | h2_lk
        · dsimp [t_star] at hlt; linarith
        · rcases hUniform with hMin | hMax
          · have := hMin e.2 h2_lk; dsimp [t_star] at hlt; linarith
          · have := hMax e.1 h1_lk; dsimp [t_star] at hgt; linarith
    have hpOut_false : ∀ e ∈ triEdges T, pOut t_star e = false := by
      intro e he
      obtain ⟨h1, h2⟩ := he_mem e he
      apply cdec_false
      rintro ⟨hlt, hgt⟩
      simp only [List.mem_cons] at h1 h2
      rcases h1 with rfl | h1_lk
      · dsimp [t_star] at hlt; linarith
      · rcases h2 with rfl | h2_lk
        · dsimp [t_star] at hgt; linarith
        · rcases hUniform with hMin | hMax
          · have := hMin e.1 h1_lk; dsimp [t_star] at hlt; linarith
          · have := hMax e.2 h2_lk; dsimp [t_star] at hgt; linarith
    have hInNone : (triEdges T).find? (pIn t_star) = none :=
      List.find?_eq_none.mpr (fun e he => by simp [hpIn_false e he])
    have hOutNone : (triEdges T).find? (pOut t_star) = none :=
      List.find?_eq_none.mpr (fun e he => by simp [hpOut_false e he])
    refine ⟨by simp [triOpt, hInNone, hOutNone], ?_, ?_⟩
    · exact List.filter_eq_nil_iff.mpr (fun e he => by simp [hpIn_false e he])
    · exact List.filter_eq_nil_iff.mpr (fun e he => by simp [hpOut_false e he])

  have hPairsStar : ∀ p ∈ activeTransitionPairs R X t_star,
      ∃ T ∈ hexPolarTriangles R,
        v₀ ∉ [T.1, T.2.1, T.2.2] ∧
        p.1 ∈ [(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)] ∧
        (p.2.2, p.2.1) ∈ [(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)] ∧
        (X p.1.1).2 > t_star ∧ t_star > (X p.1.2).2 ∧
        (X p.2.1).2 > t_star ∧ t_star > (X p.2.2).2 := by
    intro p hp
    rw [hActiveEq, List.mem_filterMap] at hp
    rcases hp with ⟨T, hT, hopt⟩
    have hv₀_not : v₀ ∉ [T.1, T.2.1, T.2.2] := by
      intro hv
      rw [(hStarInact T hT hv).1] at hopt
      cases hopt
    dsimp only [triOpt] at hopt
    cases hIn : (triEdges T).find? (pIn t_star) with
    | none => rw [hIn] at hopt; cases hopt
    | some e₁ =>
        cases hOut : (triEdges T).find? (pOut t_star) with
        | none => rw [hIn, hOut] at hopt; cases hopt
        | some e₂ =>
            rcases e₁ with ⟨x, y⟩
            rcases e₂ with ⟨z, w⟩
            rw [hIn, hOut] at hopt
            injection hopt with hp_eq
            subst hp_eq
            obtain ⟨he₁_mem, hIn_pred⟩ := find_eq_some_prop _ (triEdges T) (x, y) hIn
            obtain ⟨he₂_mem, hOut_pred⟩ := find_eq_some_prop _ (triEdges T) (z, w) hOut
            obtain ⟨hx_gt, hy_lt⟩ := of_cdec_true hIn_pred
            obtain ⟨hz_lt, hw_gt⟩ := of_cdec_true hOut_pred
            exact ⟨T, hT, hv₀_not, he₁_mem, he₂_mem, hx_gt, hy_lt, hw_gt, hz_lt⟩

  have hTriFilterEq : ∀ T ∈ hexPolarTriangles R,
      ((triOpt t_star T).toList).map Prod.fst = (triEdges T).filter (pIn t_star) ∧
      ((triOpt t_star T).toList).map Prod.snd =
        ((triEdges T).filter (pOut t_star)).map Prod.swap := by
    intro ⟨a, b, c⟩ hT
    by_cases hv : v₀ ∈ [a, b, c]
    · obtain ⟨h0, h1, h2⟩ := hStarInact (a, b, c) hT hv
      simp [h0, h1, h2]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hv
      rcases hv with ⟨hva, hvb, hvc⟩
      obtain ⟨haV, hbV, hcV, _⟩ := hTriV (a, b, c) hT
      have split_v : ∀ u < hexPolarNumVerts R, u ≠ v₀ → (X u).2 < t_star ∨ t_star < (X u).2 := by
        intro u hu hne
        have hsep_u := h_sep_all u hu hne
        rcases lt_trichotomy (X u).2 t_star with hlt | heq | hgt
        · exact Or.inl hlt
        · dsimp [t_star] at heq; rw [heq, sub_self, abs_zero] at hsep_u; linarith
        · exact Or.inr hgt
      rcases split_v a haV (Ne.symm hva) with ha | ha <;>
        rcases split_v b hbV (Ne.symm hvb) with hb | hb <;>
        rcases split_v c hcV (Ne.symm hvc) with hc | hc
      · simp [triOpt, triEdges, in_false_fst _ _ _ (le_of_lt ha), in_false_fst _ _ _ (le_of_lt hb),
              in_false_fst _ _ _ (le_of_lt hc), out_false_snd _ _ _ (le_of_lt hb),
              out_false_snd _ _ _ (le_of_lt hc), out_false_snd _ _ _ (le_of_lt ha)]
      · simp [triOpt, triEdges, in_false_fst _ _ _ (le_of_lt ha), in_false_fst _ _ _ (le_of_lt hb),
              in_true _ _ _ hc ha, out_false_snd _ _ _ (le_of_lt hb), out_true _ _ _ hb hc,
              out_false_fst _ _ _ (le_of_lt hc)]
      · simp [triOpt, triEdges, in_false_fst _ _ _ (le_of_lt ha), in_true _ _ _ hb hc,
              in_false_fst _ _ _ (le_of_lt hc), out_true _ _ _ ha hb, out_false_fst _ _ _ (le_of_lt hb),
              out_false_snd _ _ _ (le_of_lt ha)]
      · simp [triOpt, triEdges, in_false_fst _ _ _ (le_of_lt ha), in_false_snd _ _ _ (le_of_lt hc),
              in_true _ _ _ hc ha, out_true _ _ _ ha hb, out_false_fst _ _ _ (le_of_lt hb),
              out_false_fst _ _ _ (le_of_lt hc)]
      · simp [triOpt, triEdges, in_true _ _ _ ha hb, in_false_fst _ _ _ (le_of_lt hb),
              in_false_fst _ _ _ (le_of_lt hc), out_false_fst _ _ _ (le_of_lt ha),
              out_false_snd _ _ _ (le_of_lt hc), out_true _ _ _ hc ha]
      · simp [triOpt, triEdges, in_true _ _ _ ha hb, in_false_fst _ _ _ (le_of_lt hb),
              in_false_snd _ _ _ (le_of_lt ha), out_false_fst _ _ _ (le_of_lt ha),
              out_true _ _ _ hb hc, out_false_fst _ _ _ (le_of_lt hc)]
      · simp [triOpt, triEdges, in_false_snd _ _ _ (le_of_lt hb), in_true _ _ _ hb hc,
              in_false_fst _ _ _ (le_of_lt hc), out_false_fst _ _ _ (le_of_lt ha),
              out_false_fst _ _ _ (le_of_lt hb), out_true _ _ _ hc ha]
      · simp [triOpt, triEdges, in_false_snd _ _ _ (le_of_lt hb), in_false_snd _ _ _ (le_of_lt hc),
              in_false_snd _ _ _ (le_of_lt ha), out_false_fst _ _ _ (le_of_lt ha),
              out_false_fst _ _ _ (le_of_lt hb), out_false_fst _ _ _ (le_of_lt hc)]

  have hGlobalFilterEq :
      (activeTransitionPairs R X t_star).map Prod.fst =
        (hexPolarDirEdges R).filter (pIn t_star) ∧
      (activeTransitionPairs R X t_star).map Prod.snd =
        ((hexPolarDirEdges R).filter (pOut t_star)).map Prod.swap := by
    rw [hActiveEq]
    unfold hexPolarDirEdges
    change ((hexPolarTriangles R).filterMap (triOpt t_star)).map Prod.fst =
             ((hexPolarTriangles R).flatMap triEdges).filter (pIn t_star) ∧
           ((hexPolarTriangles R).filterMap (triOpt t_star)).map Prod.snd =
             (((hexPolarTriangles R).flatMap triEdges).filter (pOut t_star)).map Prod.swap
    suffices ∀ ts : List (ℕ × ℕ × ℕ),
        (∀ T ∈ ts,
          ((triOpt t_star T).toList).map Prod.fst = (triEdges T).filter (pIn t_star) ∧
          ((triOpt t_star T).toList).map Prod.snd =
            ((triEdges T).filter (pOut t_star)).map Prod.swap) →
        ((ts.filterMap (triOpt t_star)).map Prod.fst = (ts.flatMap triEdges).filter (pIn t_star) ∧
         (ts.filterMap (triOpt t_star)).map Prod.snd =
           ((ts.flatMap triEdges).filter (pOut t_star)).map Prod.swap) from
      this (hexPolarTriangles R) hTriFilterEq
    intro ts
    induction ts with
    | nil =>
        intro _
        simp
    | cons T rest ih =>
        intro hAll
        obtain ⟨hTfst, hTsnd⟩ := hAll T (by simp)
        obtain ⟨ihFst, ihSnd⟩ := ih (fun T' hT' => hAll T' (by simp [hT']))
        cases hopt : triOpt t_star T with
        | none =>
            rw [hopt] at hTfst hTsnd
            simp only [Option.toList_none, List.map_nil] at hTfst hTsnd
            rw [List.filterMap_cons_none hopt, List.flatMap_cons, List.filter_append,
                List.filter_append, List.map_append, ← hTfst, ← hTsnd]
            simp [ihFst, ihSnd]
        | some p =>
            rw [hopt] at hTfst hTsnd
            simp only [Option.toList_some, List.map_cons, List.map_nil] at hTfst hTsnd
            rw [List.filterMap_cons_some hopt, List.map_cons, List.map_cons,
                List.flatMap_cons, List.filter_append, List.filter_append, List.map_append,
                ← hTfst, ← hTsnd]
            simp [ihFst, ihSnd]

  have hFstNd₀ : ((activeTransitionPairs R X t_star).map Prod.fst).Nodup := by
    rw [hGlobalFilterEq.1]
    exact hDirNd.filter _
  have hSndNd₀ : ((activeTransitionPairs R X t_star).map Prod.snd).Nodup := by
    rw [hGlobalFilterEq.2]
    exact (hDirNd.filter _).map (fun a b h => by cases a; cases b; cases h; rfl)
  have hClosed₀ : ∀ e : ℕ × ℕ,
      e ∈ (activeTransitionPairs R X t_star).map Prod.snd ↔
      e ∈ (activeTransitionPairs R X t_star).map Prod.fst := by
    rintro ⟨a, b⟩
    have hDirVerts : ∀ x y : ℕ, (x, y) ∈ hexPolarDirEdges R →
        x < hexPolarNumVerts R ∧ y < hexPolarNumVerts R := by
      intro x y hxy
      unfold hexPolarDirEdges at hxy
      rcases List.mem_flatMap.mp hxy with ⟨T, hT, he⟩
      obtain ⟨h1, h2, h3, _⟩ := hTriV T hT
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨by assumption, by assumption⟩
    rw [hGlobalFilterEq.1, hGlobalFilterEq.2]
    constructor
    · intro hmem
      rcases List.mem_map.mp hmem with ⟨⟨x, y⟩, hfilt, hswap⟩
      rcases Prod.mk.inj hswap with ⟨rfl, rfl⟩
      rcases List.mem_filter.mp hfilt with ⟨hxy_dir, hout⟩
      obtain ⟨hx_lt, hy_gt⟩ := of_cdec_true hout
      have hy_V : y < hexPolarNumVerts R := (hDirVerts x y hxy_dir).2
      have hy_int : y < hexPolarNumIntVerts R := by
        by_contra hnot
        have hz := hBdy y (Nat.le_of_not_lt hnot) hy_V
        dsimp [t_star] at hy_gt
        linarith
      rcases hDirRev (x, y) hxy_dir with ⟨_, hge⟩ | hyx_dir
      · omega
      · exact List.mem_filter.mpr ⟨hyx_dir, in_true t_star y x hy_gt hx_lt⟩
    · intro hfilt
      rcases List.mem_filter.mp hfilt with ⟨hab_dir, hin⟩
      obtain ⟨ha_gt, hb_lt⟩ := of_cdec_true hin
      have ha_V : a < hexPolarNumVerts R := (hDirVerts a b hab_dir).1
      have ha_int : a < hexPolarNumIntVerts R := by
        by_contra hnot
        have hz := hBdy a (Nat.le_of_not_lt hnot) ha_V
        dsimp [t_star] at ha_gt
        linarith
      rcases hDirRev (a, b) hab_dir with ⟨hge, _⟩ | hba_dir
      · omega
      · exact List.mem_map.mpr ⟨(b, a),
          List.mem_filter.mpr ⟨hba_dir, out_true t_star b a hb_lt ha_gt⟩, rfl⟩

  have filterMap_split_perm : ∀ {α β γ : Type} (ts : List α)
      (f₀ f₁ : α → Option β) (g : α → Option γ) (mk : γ → β),
      (∀ x ∈ ts, g x = none → f₁ x = f₀ x) →
      (∀ x ∈ ts, ∀ c : γ, g x = some c → f₀ x = none ∧ f₁ x = some (mk c)) →
      List.Perm (ts.filterMap f₁) (ts.filterMap f₀ ++ (ts.filterMap g).map mk) := by
    intro α β γ ts f₀ f₁ g mk hNone hSome
    induction ts with
    | nil => simp
    | cons hd tl ih =>
        have ih' := ih (fun x hx => hNone x (by simp [hx]))
                       (fun x hx => hSome x (by simp [hx]))
        cases hg : g hd with
        | none =>
            have hf_eq : f₁ hd = f₀ hd := hNone hd (by simp) hg
            cases hf₀ : f₀ hd with
            | none =>
                have hf₁ : f₁ hd = none := hf_eq.trans hf₀
                simp [hg, hf₀, hf₁, ih']
            | some b =>
                have hf₁ : f₁ hd = some b := hf_eq.trans hf₀
                simpa [hg, hf₀, hf₁] using ih'.cons b
        | some c =>
            obtain ⟨hf₀, hf₁⟩ := hSome hd (by simp) c hg
            simp only [List.filterMap_cons_some hg, List.filterMap_cons_none hf₀,
              List.filterMap_cons_some hf₁, List.map_cons]
            exact (ih'.cons (mk c)).trans List.perm_middle.symm

  have hNonStarConst : ∀ (t' : ℝ), |t' - t_star| < δ_win →
      ∀ T ∈ hexPolarTriangles R, pairFn T = none → triOpt t' T = triOpt t_star T := by
    intro t' h_abs T hT hnone
    rw [abs_lt] at h_abs
    have hv₀_not : v₀ ∉ [T.1, T.2.1, T.2.2] := (pairFn_none_iff T).mp hnone
    obtain ⟨h1, h2, h3, _⟩ := hTriV T hT
    have hVertSignEq : ∀ u < hexPolarNumVerts R, u ≠ v₀ →
        (((X u).2 < t') ↔ ((X u).2 < t_star)) ∧ ((t' < (X u).2) ↔ (t_star < (X u).2)) := by
      intro u hu hne
      have hsep_u := h_sep_all u hu hne
      dsimp [t_star] at h_abs ⊢
      rcases lt_or_ge (X u).2 (X v₀).2 with hlt | hge
      · rw [abs_of_neg (by linarith)] at hsep_u
        exact ⟨⟨fun _ => hlt, fun _ => by linarith⟩,
               ⟨fun h => by linarith, fun h => by linarith⟩⟩
      · rw [abs_of_nonneg (by linarith)] at hsep_u
        exact ⟨⟨fun h => by linarith, fun h => by linarith⟩,
               ⟨fun _ => by linarith, fun _ => by linarith⟩⟩
    have heProps : ∀ e ∈ triEdges T,
        e.1 < hexPolarNumVerts R ∧ e.1 ≠ v₀ ∧ e.2 < hexPolarNumVerts R ∧ e.2 ≠ v₀ := by
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hv₀_not
      rcases hv₀_not with ⟨hn1, hn2, hn3⟩
      simp only [triEdges, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact ⟨h1, Ne.symm hn1, h2, Ne.symm hn2⟩
      · exact ⟨h2, Ne.symm hn2, h3, Ne.symm hn3⟩
      · exact ⟨h3, Ne.symm hn3, h1, Ne.symm hn1⟩
    have hInEq : (triEdges T).find? (pIn t') = (triEdges T).find? (pIn t_star) := by
      apply List.find?_congr
      intro e he
      obtain ⟨he1V, he1ne, he2V, he2ne⟩ := heProps e he
      have hprop : ((X e.1).2 > t' ∧ t' > (X e.2).2) = ((X e.1).2 > t_star ∧ t_star > (X e.2).2) :=
        propext ⟨fun ⟨ha, hb⟩ => ⟨(hVertSignEq e.1 he1V he1ne).2.mp ha, (hVertSignEq e.2 he2V he2ne).1.mp hb⟩,
                 fun ⟨ha, hb⟩ => ⟨(hVertSignEq e.1 he1V he1ne).2.mpr ha, (hVertSignEq e.2 he2V he2ne).1.mpr hb⟩⟩
      exact congrArg (fun Q => @decide Q (Classical.propDecidable Q)) hprop
    have hOutEq : (triEdges T).find? (pOut t') = (triEdges T).find? (pOut t_star) := by
      apply List.find?_congr
      intro e he
      obtain ⟨he1V, he1ne, he2V, he2ne⟩ := heProps e he
      have hprop : ((X e.1).2 < t' ∧ t' < (X e.2).2) = ((X e.1).2 < t_star ∧ t_star < (X e.2).2) :=
        propext ⟨fun ⟨ha, hb⟩ => ⟨(hVertSignEq e.1 he1V he1ne).1.mp ha, (hVertSignEq e.2 he2V he2ne).2.mp hb⟩,
                 fun ⟨ha, hb⟩ => ⟨(hVertSignEq e.1 he1V he1ne).1.mpr ha, (hVertSignEq e.2 he2V he2ne).2.mpr hb⟩⟩
      exact congrArg (fun Q => @decide Q (Classical.propDecidable Q)) hprop
    dsimp only [triOpt]
    rw [hInEq, hOutEq]

  have hMinSplit : (∀ u ∈ lk, t_star + δ_win < (X u).2) →
      ∀ η ∈ Set.Ioo (0 : ℝ) δ_win,
        activeTransitionPairs R X (t_star - η) = activeTransitionPairs R X t_star ∧
        List.Perm (activeTransitionPairs R X (t_star + η))
          (activeTransitionPairs R X t_star ++
            (List.range 6).map (fun r =>
              ((lk.getD ((6 - r) % 6) 0, v₀), (lk.getD ((6 - ((r + 1) % 6)) % 6) 0, v₀)))) := by
    intro hMin η ⟨hη0, hη1⟩
    have habs_m : |(t_star - η) - t_star| < δ_win := by rw [abs_lt]; constructor <;> linarith
    have habs_p : |(t_star + η) - t_star| < δ_win := by rw [abs_lt]; constructor <;> linarith
    refine ⟨?_, ?_⟩
    · rw [hActiveEq, hActiveEq]
      apply List.filterMap_congr
      intro T hT
      cases hopt : pairFn T with
      | none => exact hNonStarConst (t_star - η) habs_m T hT hopt
      | some c =>
          rcases c with ⟨u₁, u₂⟩
          obtain ⟨hu₁_lk, hu₂_lk⟩ := hPairsMemLk u₁ u₂ (List.mem_filterMap.mpr ⟨T, hT, hopt⟩)
          have hu₁_gt : t_star - η < (X u₁).2 := by have := hMin u₁ hu₁_lk; linarith
          have hu₂_gt : t_star - η < (X u₂).2 := by have := hMin u₂ hu₂_lk; linarith
          have hv₀_gt : t_star - η < (X v₀).2 := by dsimp [t_star]; linarith
          have hv₀_in : v₀ ∈ [T.1, T.2.1, T.2.2] := by
            by_contra hnot
            rw [(pairFn_none_iff T).mpr hnot] at hopt; cases hopt
          rw [(hStarInact T hT hv₀_in).1]
          rcases (pairFn_edges T u₁ u₂ hopt).2.2.2 with rfl | rfl | rfl <;>
            simp [triOpt, triEdges,
              in_false_snd _ _ _ (le_of_lt hu₁_gt), in_false_snd _ _ _ (le_of_lt hu₂_gt),
              in_false_snd _ _ _ (le_of_lt hv₀_gt), out_false_fst _ _ _ (le_of_lt hv₀_gt),
              out_false_fst _ _ _ (le_of_lt hu₁_gt), out_false_fst _ _ _ (le_of_lt hu₂_gt)]
    · rw [hActiveEq, hActiveEq]
      let mkMin : ℕ × ℕ → (ℕ × ℕ) × (ℕ × ℕ) := fun c => ((c.2, v₀), (c.1, v₀))
      have hPerm1 := filterMap_split_perm (hexPolarTriangles R)
        (triOpt t_star) (triOpt (t_star + η)) pairFn mkMin
        (fun T hT hnone => hNonStarConst (t_star + η) habs_p T hT hnone)
        (by
          intro T hT ⟨u₁, u₂⟩ hopt
          obtain ⟨hu₁_lk, hu₂_lk⟩ := hPairsMemLk u₁ u₂ (List.mem_filterMap.mpr ⟨T, hT, hopt⟩)
          have hu₁_gt : t_star + η < (X u₁).2 := by have := hMin u₁ hu₁_lk; linarith
          have hu₂_gt : t_star + η < (X u₂).2 := by have := hMin u₂ hu₂_lk; linarith
          have hv₀_lt : (X v₀).2 < t_star + η := by dsimp [t_star]; linarith
          have hv₀_in : v₀ ∈ [T.1, T.2.1, T.2.2] := by
            by_contra hnot
            rw [(pairFn_none_iff T).mpr hnot] at hopt; cases hopt
          refine ⟨(hStarInact T hT hv₀_in).1, ?_⟩
          rcases (pairFn_edges T u₁ u₂ hopt).2.2.2 with rfl | rfl | rfl <;>
            simp [triOpt, triEdges, mkMin,
              in_false_fst _ _ _ (le_of_lt hv₀_lt), in_false_snd _ _ _ (le_of_lt hu₂_gt),
              in_true _ _ _ hu₂_gt hv₀_lt, out_true _ _ _ hv₀_lt hu₁_gt,
              out_false_fst _ _ _ (le_of_lt hu₁_gt), out_false_fst _ _ _ (le_of_lt hu₂_gt)])
      have hPerm2 : List.Perm (pairs.map mkMin) ((cycPairs.map mkMin).reverse) :=
        (hLinkPairsPerm.map mkMin).trans (List.reverse_perm _).symm
      have hRevEq : (cycPairs.map mkMin).reverse =
          (List.range 6).map (fun r =>
            ((lk.getD ((6 - r) % 6) 0, v₀), (lk.getD ((6 - ((r + 1) % 6)) % 6) 0, v₀))) := by
        rfl
      rw [hRevEq] at hPerm2
      exact hPerm1.trans (List.Perm.append_left _ hPerm2)

  have hMaxSplit : (∀ u ∈ lk, (X u).2 < t_star - δ_win) →
      ∀ η ∈ Set.Ioo (0 : ℝ) δ_win,
        activeTransitionPairs R X (t_star + η) = activeTransitionPairs R X t_star ∧
        List.Perm (activeTransitionPairs R X (t_star - η))
          (activeTransitionPairs R X t_star ++
            (List.range 6).map (fun r =>
              ((v₀, lk.getD r 0), (v₀, lk.getD ((r + 1) % 6) 0)))) := by
    intro hMax η ⟨hη0, hη1⟩
    have habs_m : |(t_star - η) - t_star| < δ_win := by rw [abs_lt]; constructor <;> linarith
    have habs_p : |(t_star + η) - t_star| < δ_win := by rw [abs_lt]; constructor <;> linarith
    refine ⟨?_, ?_⟩
    · rw [hActiveEq, hActiveEq]
      apply List.filterMap_congr
      intro T hT
      cases hopt : pairFn T with
      | none => exact hNonStarConst (t_star + η) habs_p T hT hopt
      | some c =>
          rcases c with ⟨u₁, u₂⟩
          obtain ⟨hu₁_lk, hu₂_lk⟩ := hPairsMemLk u₁ u₂ (List.mem_filterMap.mpr ⟨T, hT, hopt⟩)
          have hu₁_lt : (X u₁).2 < t_star + η := by have := hMax u₁ hu₁_lk; linarith
          have hu₂_lt : (X u₂).2 < t_star + η := by have := hMax u₂ hu₂_lk; linarith
          have hv₀_lt : (X v₀).2 < t_star + η := by dsimp [t_star]; linarith
          have hv₀_in : v₀ ∈ [T.1, T.2.1, T.2.2] := by
            by_contra hnot
            rw [(pairFn_none_iff T).mpr hnot] at hopt; cases hopt
          rw [(hStarInact T hT hv₀_in).1]
          rcases (pairFn_edges T u₁ u₂ hopt).2.2.2 with rfl | rfl | rfl <;>
            simp [triOpt, triEdges,
              in_false_fst _ _ _ (le_of_lt hv₀_lt), in_false_fst _ _ _ (le_of_lt hu₁_lt),
              in_false_fst _ _ _ (le_of_lt hu₂_lt), out_false_snd _ _ _ (le_of_lt hu₁_lt),
              out_false_snd _ _ _ (le_of_lt hu₂_lt), out_false_snd _ _ _ (le_of_lt hv₀_lt)]
    · rw [hActiveEq, hActiveEq]
      let mkMax : ℕ × ℕ → (ℕ × ℕ) × (ℕ × ℕ) := fun c => ((v₀, c.1), (v₀, c.2))
      have hPerm1 := filterMap_split_perm (hexPolarTriangles R)
        (triOpt t_star) (triOpt (t_star - η)) pairFn mkMax
        (fun T hT hnone => hNonStarConst (t_star - η) habs_m T hT hnone)
        (by
          intro T hT ⟨u₁, u₂⟩ hopt
          obtain ⟨hu₁_lk, hu₂_lk⟩ := hPairsMemLk u₁ u₂ (List.mem_filterMap.mpr ⟨T, hT, hopt⟩)
          have hu₁_lt : (X u₁).2 < t_star - η := by have := hMax u₁ hu₁_lk; linarith
          have hu₂_lt : (X u₂).2 < t_star - η := by have := hMax u₂ hu₂_lk; linarith
          have hv₀_gt : t_star - η < (X v₀).2 := by dsimp [t_star]; linarith
          have hv₀_in : v₀ ∈ [T.1, T.2.1, T.2.2] := by
            by_contra hnot
            rw [(pairFn_none_iff T).mpr hnot] at hopt; cases hopt
          refine ⟨(hStarInact T hT hv₀_in).1, ?_⟩
          rcases (pairFn_edges T u₁ u₂ hopt).2.2.2 with rfl | rfl | rfl <;>
            simp [triOpt, triEdges, mkMax,
              in_true _ _ _ hv₀_gt hu₁_lt, in_false_fst _ _ _ (le_of_lt hu₁_lt),
              in_false_fst _ _ _ (le_of_lt hu₂_lt), out_false_fst _ _ _ (le_of_lt hv₀_gt),
              out_false_snd _ _ _ (le_of_lt hu₂_lt), out_true _ _ _ hu₂_lt hv₀_gt])
      have hMapMaxEq : cycPairs.map mkMax =
          (List.range 6).map (fun r => ((v₀, lk.getD r 0), (v₀, lk.getD ((r + 1) % 6) 0))) := by
        dsimp only [cycPairs, mkMax]
        rw [List.map_map]
        rfl
      have hPerm2 := hLinkPairsPerm.map mkMax
      rw [hMapMaxEq] at hPerm2
      exact hPerm1.trans (List.Perm.append_left _ hPerm2)

  
  
  
  have hInsertSixCycle : ∀ (t₀ t₁ : ℝ) (f : ℕ → ℕ × ℕ),
      ((activeTransitionPairs R X t₀).map Prod.fst).Nodup →
      ((activeTransitionPairs R X t₀).map Prod.snd).Nodup →
      (∀ e : ℕ × ℕ,
        e ∈ (activeTransitionPairs R X t₀).map Prod.snd ↔
        e ∈ (activeTransitionPairs R X t₀).map Prod.fst) →
      ((List.range 6).map f).Nodup →
      (∀ r < 6, f r ∉ (activeTransitionPairs R X t₀).map Prod.fst) →
      List.Perm (activeTransitionPairs R X t₁)
        (activeTransitionPairs R X t₀ ++
          (List.range 6).map (fun r => (f r, f ((r + 1) % 6)))) →
      (∀ cyc ∈ rawSliceEdgeCycles R X t₀, ∀ k < cyc.length,
        (cyc.getD k (0, 0), cyc.getD ((k + 1) % cyc.length) (0, 0)) ∈
          activeTransitionPairs R X t₀) ∧
      (∃ (idx_star : ℕ) (r₀ : ℕ),
        idx_star ≤ (rawSliceEdgeCycles R X t₀).length ∧
        r₀ < 6 ∧
        let cyc_star := (List.range 6).map (fun m => f ((r₀ + m) % 6))
        rawSliceEdgeCycles R X t₁ =
          (rawSliceEdgeCycles R X t₀).take idx_star ++ [cyc_star] ++
            (rawSliceEdgeCycles R X t₀).drop idx_star) := by
    intro t₀ t₁ f hFstNd_t₀ hSndNd_t₀ hClosed_t₀ hfNd hDisj hPerm₁
    let pairs₀ := activeTransitionPairs R X t₀
    let pairs₁ := activeTransitionPairs R X t₁
    let starPairs := (List.range 6).map (fun r => (f r, f ((r + 1) % 6)))
    let S_raw := (List.range 6).map f
    let eds₀ := activeMeshEdges R X t₀
    let nxt₀ := nextActiveEdge R X t₀
    let eds₁ := activeMeshEdges R X t₁
    let nxt₁ := nextActiveEdge R X t₁
    let M₀ := eds₀.length
    let M₁ := eds₁.length

    have dedup_of_nodup : ∀ L : List (ℕ × ℕ), L.Nodup → dedupNatPairs L = L := by
      intro L hNd
      induction L with
      | nil => rfl
      | cons x xs ih =>
          rw [List.nodup_cons] at hNd
          have hrest : dedupNatPairs xs = xs := ih hNd.2
          have hcont : xs.contains x = false :=
            Bool.eq_false_iff.mpr (fun hc => hNd.1 (List.contains_iff_mem.mp hc))
          dsimp only [dedupNatPairs]
          rw [hrest, hcont]
          rfl

    have nodup_append_disj : ∀ {l₁ l₂ : List (ℕ × ℕ)},
        l₁.Nodup → l₂.Nodup → (∀ x ∈ l₁, x ∉ l₂) → (l₁ ++ l₂).Nodup := by
      intro l₁ l₂ h1 h2 hdisj
      induction l₁ with
      | nil => exact h2
      | cons a as ih =>
          rw [List.nodup_cons] at h1
          simp only [List.cons_append, List.nodup_cons, List.mem_append, not_or]
          exact ⟨⟨h1.1, hdisj a (by simp)⟩, ih h1.2 (fun x hx => hdisj x (by simp [hx]))⟩

    have hStarPairsFst : starPairs.map Prod.fst = S_raw := by
      simp [starPairs, S_raw, List.map_map]

    have hCombFstNd : (pairs₀.map Prod.fst ++ S_raw).Nodup := by
      refine nodup_append_disj hFstNd_t₀ hfNd ?_
      intro x hx hx_S
      rcases List.mem_map.mp hx_S with ⟨r, hr, rfl⟩
      exact hDisj r (List.mem_range.mp hr) hx

    have hPermFst₁ : (pairs₁.map Prod.fst).Perm (pairs₀.map Prod.fst ++ S_raw) := by
      have hp := hPerm₁.map Prod.fst
      rwa [List.map_append, hStarPairsFst] at hp

    have hFstNd₁ : (pairs₁.map Prod.fst).Nodup :=
      hPermFst₁.nodup_iff.mpr hCombFstNd

    have hEds₀_eq : eds₀ = (pairs₀.map Prod.fst).mergeSort lexNatPairLe := by
      dsimp only [eds₀, activeMeshEdges]
      rw [dedup_of_nodup _ hFstNd_t₀]
    have hEds₁_eq : eds₁ = (pairs₁.map Prod.fst).mergeSort lexNatPairLe := by
      dsimp only [eds₁, activeMeshEdges]
      rw [dedup_of_nodup _ hFstNd₁]

    have hEds₀_perm : eds₀.Perm (pairs₀.map Prod.fst) := by
      rw [hEds₀_eq]
      exact List.mergeSort_perm _ _
    have hEds₀_nd : eds₀.Nodup := hEds₀_perm.nodup_iff.mpr hFstNd_t₀
    have hEds₁_perm_raw : eds₁.Perm (pairs₁.map Prod.fst) := by
      rw [hEds₁_eq]
      exact List.mergeSort_perm _ _
    have hEds₁_perm : eds₁.Perm (eds₀ ++ S_raw) :=
      (hEds₁_perm_raw.trans hPermFst₁).trans (List.Perm.append_right S_raw hEds₀_perm.symm)
    have hM₁_eq : M₁ = M₀ + 6 := by
      have hlen := hEds₁_perm.length_eq
      simp only [List.length_append, S_raw, List.length_map, List.length_range] at hlen
      exact hlen

    have hLexChar : ∀ p q : ℕ × ℕ,
        lexNatPairLe p q = true ↔ (p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2)) := by
      rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
      unfold lexNatPairLe
      dsimp only
      by_cases h1 : a₁ = b₁
      · subst h1; simp
      · have hb1 : (a₁ == b₁) = false := beq_eq_false_iff_ne.mpr h1
        rw [hb1]
        simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
        omega
    have hLexTrans : ∀ a b c : ℕ × ℕ,
        lexNatPairLe a b = true → lexNatPairLe b c = true → lexNatPairLe a c = true := by
      intro a b c hab hbc
      rw [hLexChar] at hab hbc ⊢
      omega
    have hLexTot : ∀ a b : ℕ × ℕ, (lexNatPairLe a b || lexNatPairLe b a) = true := by
      intro a b
      rw [Bool.or_eq_true, hLexChar, hLexChar]
      omega
    have hLexAnti : ∀ a b : ℕ × ℕ,
        lexNatPairLe a b = true → lexNatPairLe b a = true → a = b := by
      rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ hab hba
      rw [hLexChar] at hab hba
      dsimp only at hab hba
      exact Prod.ext (by omega) (by omega)

    have perm_eq_of_pairwise : ∀ {l₁ l₂ : List (ℕ × ℕ)},
        l₁.Pairwise (fun x y => lexNatPairLe x y = true) →
        l₂.Pairwise (fun x y => lexNatPairLe x y = true) →
        l₁.Perm l₂ → l₁ = l₂ := by
      intro l₁
      induction l₁ with
      | nil =>
          intro l₂ _ _ hp
          exact (List.eq_nil_of_length_eq_zero hp.length_eq.symm).symm
      | cons a as ih =>
          intro l₂ hp₁ hp₂ hp
          cases l₂ with
          | nil =>
              have hlen := hp.length_eq
              simp at hlen
          | cons b bs =>
              rw [List.pairwise_cons] at hp₁ hp₂
              by_cases hab : a = b
              · subst hab
                exact congrArg (a :: ·) (ih hp₁.2 hp₂.2 ((List.perm_cons a).mp hp))
              · have ha_mem : a ∈ b :: bs := hp.subset (by simp)
                have hb_mem : b ∈ a :: as := hp.symm.subset (by simp)
                have ha_bs : a ∈ bs := (List.mem_cons.mp ha_mem).resolve_left hab
                have hb_as : b ∈ as := (List.mem_cons.mp hb_mem).resolve_left (Ne.symm hab)
                exact False.elim (hab (hLexAnti a b (hp₁.1 b hb_as) (hp₂.1 a ha_bs)))

    have hEds₀_not_S : ∀ x ∈ eds₀, S_raw.contains x = false := by
      intro x hx
      apply Bool.eq_false_iff.mpr
      intro hc_true
      have hx_S : x ∈ S_raw := List.contains_iff_mem.mp hc_true
      rcases List.mem_map.mp hx_S with ⟨r, hr, rfl⟩
      exact hDisj r (List.mem_range.mp hr) (hEds₀_perm.subset hx)

    have hEds₀_pw : eds₀.Pairwise (fun a b => lexNatPairLe a b = true) := by
      rw [hEds₀_eq]
      exact List.pairwise_mergeSort hLexTrans hLexTot _
    have hEds₁_pw : eds₁.Pairwise (fun a b => lexNatPairLe a b = true) := by
      rw [hEds₁_eq]
      exact List.pairwise_mergeSort hLexTrans hLexTot _

    have hFiltExtEq : eds₁.filter (fun x => !S_raw.contains x) = eds₀ := by
      have hp_filt := hEds₁_perm.filter (fun x => !S_raw.contains x)
      have hrhs : (eds₀ ++ S_raw).filter (fun x => !S_raw.contains x) = eds₀ := by
        rw [List.filter_append]
        have h1 : eds₀.filter (fun x => !S_raw.contains x) = eds₀ :=
          List.filter_eq_self.mpr (fun x hx => by rw [hEds₀_not_S x hx]; rfl)
        have h2 : S_raw.filter (fun x => !S_raw.contains x) = [] :=
          List.filter_eq_nil_iff.mpr (fun x hx => by rw [List.contains_iff_mem.mpr hx]; decide)
        rw [h1, h2, List.append_nil]
      rw [hrhs] at hp_filt
      exact perm_eq_of_pairwise (hEds₁_pw.filter _) hEds₀_pw hp_filt

    have hFiltStarPerm : (eds₁.filter (fun x => S_raw.contains x)).Perm S_raw := by
      have hp_filt := hEds₁_perm.filter (fun x => S_raw.contains x)
      have hrhs : (eds₀ ++ S_raw).filter (fun x => S_raw.contains x) = S_raw := by
        rw [List.filter_append]
        have h1 : eds₀.filter (fun x => S_raw.contains x) = [] :=
          List.filter_eq_nil_iff.mpr (fun x hx => by rw [hEds₀_not_S x hx]; decide)
        have h2 : S_raw.filter (fun x => S_raw.contains x) = S_raw :=
          List.filter_eq_self.mpr (fun x hx => List.contains_iff_mem.mpr hx)
        rw [h1, h2, List.nil_append]
      rwa [hrhs] at hp_filt

    obtain ⟨e_star, E_rest, hE_star_eq, r₀, hr₀, he_star_eq⟩ :
        ∃ (e_star : ℕ × ℕ) (E_rest : List (ℕ × ℕ)) ( _ : eds₁.filter (fun x => S_raw.contains x) = e_star :: E_rest)
          (r₀ : ℕ), r₀ < 6 ∧ e_star = f r₀ := by
      cases hE : eds₁.filter (fun x => S_raw.contains x) with
      | nil =>
          have hlen := hFiltStarPerm.length_eq
          rw [hE] at hlen
          simp [S_raw] at hlen
      | cons e_s tl_s =>
          have he_in : e_s ∈ S_raw := hFiltStarPerm.subset (by rw [hE]; simp)
          rcases List.mem_map.mp he_in with ⟨r₀, hr₀_mem, rfl⟩
          exact ⟨f r₀, tl_s, rfl, r₀, List.mem_range.mp hr₀_mem, rfl⟩

    have find_of_nodup_fst : ∀ {ps : List ((ℕ × ℕ) × (ℕ × ℕ))} {a b : ℕ × ℕ},
        (ps.map Prod.fst).Nodup → (a, b) ∈ ps →
        (((ps.find? (fun p => p.1 == a)).map Prod.snd).getD a) = b := by
      intro ps a b hNd hmem
      have hisSome : (ps.find? (fun p => p.1 == a)).isSome = true :=
        List.find?_isSome.mpr ⟨(a, b), hmem, beq_self_eq_true a⟩
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hisSome
      obtain ⟨hq_mem, hq_pred⟩ := find_eq_some_prop _ ps q hq
      have hq_fst : q.1 = a := beq_iff_eq.mp hq_pred
      have hq_eq : q = (a, b) := List.inj_on_of_nodup_map hNd hq_mem hmem hq_fst
      subst hq_eq
      simp [hq]

    have hEds₀_step : ∀ e ∈ eds₀,
        (e, nxt₀ e) ∈ pairs₀ ∧ nxt₀ e ∈ eds₀ ∧ nxt₁ e = nxt₀ e := by
      intro e he
      have he_fst : e ∈ pairs₀.map Prod.fst := hEds₀_perm.subset he
      rcases List.mem_map.mp he_fst with ⟨⟨e', w⟩, hmem, rfl⟩
      have hw_eq : nxt₀ e' = w := find_of_nodup_fst hFstNd_t₀ hmem
      have hp_mem : (e', nxt₀ e') ∈ pairs₀ := by rwa [hw_eq]
      have hnxt_snd : nxt₀ e' ∈ pairs₀.map Prod.snd := List.mem_map.mpr ⟨(e', nxt₀ e'), hp_mem, rfl⟩
      have hnxt_eds₀ : nxt₀ e' ∈ eds₀ := hEds₀_perm.symm.subset ((hClosed_t₀ _).mp hnxt_snd)
      have hp_mem₁ : (e', nxt₀ e') ∈ pairs₁ := hPerm₁.symm.subset (List.mem_append_left _ hp_mem)
      have hnxt₁_eq : nxt₁ e' = nxt₀ e' := find_of_nodup_fst hFstNd₁ hp_mem₁
      exact ⟨hp_mem, hnxt_eds₀, hnxt₁_eq⟩

    have hNxt₀_inj : ∀ x ∈ eds₀, ∀ y ∈ eds₀, nxt₀ x = nxt₀ y → x = y := by
      intro x hx y hy heq
      have hpx := (hEds₀_step x hx).1
      have hpy := (hEds₀_step y hy).1
      have hp_eq := List.inj_on_of_nodup_map hSndNd_t₀ hpx hpy heq
      exact (Prod.mk.inj hp_eq).1

    have hNxt₁_star : ∀ r < 6, nxt₁ (f r) = f ((r + 1) % 6) := by
      intro r hr
      have hmem_s : (f r, f ((r + 1) % 6)) ∈ starPairs :=
        List.mem_map.mpr ⟨r, List.mem_range.mpr hr, rfl⟩
      have hmem₁ : (f r, f ((r + 1) % 6)) ∈ pairs₁ :=
        hPerm₁.symm.subset (List.mem_append_right _ hmem_s)
      exact find_of_nodup_fst hFstNd₁ hmem₁

    have hIterMem₀ : ∀ (m : ℕ) {e : ℕ × ℕ}, e ∈ eds₀ → (nxt₀^[m]) e ∈ eds₀ := by
      intro m
      induction m with
      | zero => intro e he; exact he
      | succ m ih => intro e he; rw [Function.iterate_succ_apply']; exact (hEds₀_step _ (ih he)).2.1

    have hIterInj₀ : ∀ (m : ℕ) {x y : ℕ × ℕ},
        x ∈ eds₀ → y ∈ eds₀ → (nxt₀^[m]) x = (nxt₀^[m]) y → x = y := by
      intro m
      induction m with
      | zero => intro x y _ _ h; exact h
      | succ m ih =>
          intro x y hx hy h
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
          exact ih hx hy (hNxt₀_inj _ (hIterMem₀ m hx) _ (hIterMem₀ m hy) h)

    have hTrace₀_spec : ∀ e ∈ eds₀,
        let cyc := traceEdgeCycle nxt₀ e M₀ e
        traceEdgeCycle nxt₁ e M₁ e = cyc ∧
        e ∈ cyc ∧
        (∀ x ∈ cyc, x ∈ eds₀) ∧
        (∀ z ∈ eds₀, z ∈ cyc ↔ nxt₀ z ∈ cyc) ∧
        (∀ k < cyc.length,
          (cyc.getD k (0, 0), cyc.getD ((k + 1) % cyc.length) (0, 0)) ∈ pairs₀) := by
      intro e he
      have hCardLt : eds₀.toFinset.card < (Finset.range (M₀ + 1)).card := by
        rw [List.toFinset_card_of_nodup hEds₀_nd, Finset.card_range]
        exact Nat.lt_succ_self M₀
      obtain ⟨a, ha_mem, b, hb_mem, hab_ne, hab_eq⟩ :=
        Finset.exists_ne_map_eq_of_card_lt_of_maps_to hCardLt
          (fun k _ => List.mem_toFinset.mpr (hIterMem₀ k he))
      rw [Finset.mem_range] at ha_mem hb_mem
      have hExBdd : ∃ d : ℕ, 1 ≤ d ∧ d ≤ M₀ ∧ (nxt₀^[d]) e = e := by
        rcases lt_or_gt_of_ne hab_ne with hlt | hgt
        · refine ⟨b - a, by omega, by omega, ?_⟩
          have hb_eq : b = a + (b - a) := by omega
          rw [hb_eq, Function.iterate_add_apply] at hab_eq
          exact (hIterInj₀ a he (hIterMem₀ (b - a) he) hab_eq).symm
        · refine ⟨a - b, by omega, by omega, ?_⟩
          have ha_eq : a = b + (a - b) := by omega
          rw [ha_eq, Function.iterate_add_apply] at hab_eq
          exact hIterInj₀ b (hIterMem₀ (a - b) he) he hab_eq
      rcases hExBdd with ⟨d₀, hd₀_ge1, hd₀_leM, hd₀_per⟩
      have hExPer : ∃ m : ℕ, 1 ≤ m ∧ (nxt₀^[m]) e = e := ⟨d₀, hd₀_ge1, hd₀_per⟩
      let instDec : DecidablePred (fun m : ℕ => 1 ≤ m ∧ (nxt₀^[m]) e = e) := Classical.decPred _
      let p : ℕ := @Nat.find _ instDec hExPer
      have hp_ge1 : 1 ≤ p := (@Nat.find_spec _ instDec hExPer).1
      have hp_per : (nxt₀^[p]) e = e := (@Nat.find_spec _ instDec hExPer).2
      have hp_leM : p ≤ M₀ :=
        le_trans (@Nat.find_min' _ instDec hExPer _ ⟨hd₀_ge1, hd₀_per⟩) hd₀_leM
      have hp_min : ∀ m : ℕ, 1 ≤ m → m < p → (nxt₀^[m]) e ≠ e :=
        fun m hm1 hmlt hper => @Nat.find_min _ instDec hExPer _ hmlt ⟨hm1, hper⟩

      have hTraceGen : ∀ (g : (ℕ × ℕ) → (ℕ × ℕ)), (∀ z ∈ eds₀, g z = nxt₀ z) →
          ∀ d : ℕ, d < p → ∀ fuel : ℕ, d + 1 ≤ fuel →
          traceEdgeCycle g e fuel ((nxt₀^[p - 1 - d]) e) =
            (List.range (d + 1)).map (fun m => (nxt₀^[p - 1 - d + m]) e) := by
        intro g hg d
        induction d with
        | zero =>
            intro _ fuel hfuel
            cases fuel with
            | zero => omega
            | succ f' =>
                have hnext : g ((nxt₀^[p - 1]) e) = e := by
                  rw [hg _ (hIterMem₀ (p - 1) he)]
                  calc nxt₀ ((nxt₀^[p - 1]) e)
                      = (nxt₀^[p - 1 + 1]) e := (Function.iterate_succ_apply' nxt₀ (p - 1) e).symm
                    _ = (nxt₀^[p]) e := by rw [show p - 1 + 1 = p by omega]
                    _ = e := hp_per
                simp [traceEdgeCycle, hnext, List.range_one]
        | succ d ih =>
            intro hd_lt fuel hfuel
            cases fuel with
            | zero => omega
            | succ f' =>
                have hk_succ : p - 1 - (d + 1) + 1 = p - 1 - d := by omega
                have hcur' : g ((nxt₀^[p - 1 - (d + 1)]) e) = (nxt₀^[p - 1 - d]) e := by
                  rw [hg _ (hIterMem₀ (p - 1 - (d + 1)) he)]
                  calc nxt₀ ((nxt₀^[p - 1 - (d + 1)]) e)
                      = (nxt₀^[p - 1 - (d + 1) + 1]) e :=
                        (Function.iterate_succ_apply' nxt₀ (p - 1 - (d + 1)) e).symm
                    _ = (nxt₀^[p - 1 - d]) e := by rw [hk_succ]
                have hne : (nxt₀^[p - 1 - d]) e ≠ e := hp_min (p - 1 - d) (by omega) (by omega)
                have hbeq : ((nxt₀^[p - 1 - d]) e == e) = false := beq_eq_false_iff_ne.mpr hne
                have hrec := ih (by omega) f' (by omega)
                have hlhs : traceEdgeCycle g e (f' + 1) ((nxt₀^[p - 1 - (d + 1)]) e) =
                    (nxt₀^[p - 1 - (d + 1)]) e ::
                      (List.range (d + 1)).map (fun m => (nxt₀^[p - 1 - d + m]) e) := by
                  dsimp only [traceEdgeCycle]
                  rw [hcur', hbeq]
                  simp only [Bool.false_eq_true, ↓reduceIte, hrec]
                have hrhs : (List.range (d + 1 + 1)).map (fun m => (nxt₀^[p - 1 - (d + 1) + m]) e) =
                    (nxt₀^[p - 1 - (d + 1)]) e ::
                      (List.range (d + 1)).map (fun m => (nxt₀^[p - 1 - d + m]) e) := by
                  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
                  simp only [Nat.add_zero]
                  congr 1
                  apply List.map_congr_left
                  intro m _
                  dsimp only [Function.comp]
                  have hidx : p - 1 - (d + 1) + (m + 1) = p - 1 - d + m := by omega
                  rw [hidx]
                exact hlhs.trans hrhs.symm

      have hCyc₀ : traceEdgeCycle nxt₀ e M₀ e = (List.range p).map (fun m => (nxt₀^[m]) e) := by
        have h := hTraceGen nxt₀ (fun _ _ => rfl) (p - 1) (by omega) M₀ (by omega)
        rw [show p - 1 - (p - 1) = 0 by omega, show p - 1 + 1 = p by omega] at h
        simpa only [Function.iterate_zero_apply, zero_add] using h
      have hCyc₁ : traceEdgeCycle nxt₁ e M₁ e = (List.range p).map (fun m => (nxt₀^[m]) e) := by
        have h := hTraceGen nxt₁ (fun z hz => (hEds₀_step z hz).2.2) (p - 1) (by omega) M₁
          (by omega)
        rw [show p - 1 - (p - 1) = 0 by omega, show p - 1 + 1 = p by omega] at h
        simpa only [Function.iterate_zero_apply, zero_add] using h

      dsimp only
      rw [hCyc₀, hCyc₁]
      refine ⟨rfl, ?_, ?_, ?_, ?_⟩
      · exact List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩
      · intro x hx
        rcases List.mem_map.mp hx with ⟨m, _, rfl⟩
        exact hIterMem₀ m he
      · intro z hz
        constructor
        · intro hz_in
          rcases List.mem_map.mp hz_in with ⟨m, hm, rfl⟩
          rw [List.mem_range] at hm
          by_cases hm1 : m + 1 < p
          · exact List.mem_map.mpr ⟨m + 1, List.mem_range.mpr hm1,
              Function.iterate_succ_apply' nxt₀ m e⟩
          · have hm_eq : m + 1 = p := by omega
            refine List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), ?_⟩
            calc (nxt₀^[0]) e = e := rfl
              _ = (nxt₀^[p]) e := hp_per.symm
              _ = (nxt₀^[m + 1]) e := by rw [hm_eq]
              _ = nxt₀ ((nxt₀^[m]) e) := Function.iterate_succ_apply' nxt₀ m e
        · intro hnz_in
          rcases List.mem_map.mp hnz_in with ⟨m, hm, hnz_eq⟩
          rw [List.mem_range] at hm
          by_cases hm0 : m = 0
          · refine List.mem_map.mpr ⟨p - 1, List.mem_range.mpr (by omega), ?_⟩
            apply hNxt₀_inj _ (hIterMem₀ (p - 1) he) _ hz
            calc nxt₀ ((nxt₀^[p - 1]) e)
                = (nxt₀^[p - 1 + 1]) e := (Function.iterate_succ_apply' nxt₀ (p - 1) e).symm
              _ = (nxt₀^[p]) e := by rw [show p - 1 + 1 = p by omega]
              _ = e := hp_per
              _ = (nxt₀^[m]) e := by simp [hm0]
              _ = nxt₀ z := hnz_eq
          · refine List.mem_map.mpr ⟨m - 1, List.mem_range.mpr (by omega), ?_⟩
            apply hNxt₀_inj _ (hIterMem₀ (m - 1) he) _ hz
            calc nxt₀ ((nxt₀^[m - 1]) e)
                = (nxt₀^[m - 1 + 1]) e := (Function.iterate_succ_apply' nxt₀ (m - 1) e).symm
              _ = (nxt₀^[m]) e := by rw [show m - 1 + 1 = m by omega]
              _ = nxt₀ z := hnz_eq
      · intro k hk
        simp only [List.length_map, List.length_range] at hk ⊢
        have hk_map : k < ((List.range p).map (fun m => (nxt₀^[m]) e)).length := by simp [hk]
        have hk1_lt : (k + 1) % p < p := Nat.mod_lt _ (by omega)
        have hk1_map : (k + 1) % p < ((List.range p).map (fun m => (nxt₀^[m]) e)).length := by
          simp [hk1_lt]
        rw [List.getD_eq_getElem _ (0, 0) hk_map, List.getD_eq_getElem _ (0, 0) hk1_map]
        simp only [List.getElem_map, List.getElem_range]
        have hnxt_eq : (nxt₀^[(k + 1) % p]) e = nxt₀ ((nxt₀^[k]) e) := by
          by_cases hk1 : k + 1 < p
          · rw [Nat.mod_eq_of_lt hk1]
            exact Function.iterate_succ_apply' nxt₀ k e
          · have hk_eq : k + 1 = p := by omega
            rw [hk_eq, Nat.mod_self, Function.iterate_zero_apply]
            calc e = (nxt₀^[p]) e := hp_per.symm
              _ = (nxt₀^[k + 1]) e := by rw [hk_eq]
              _ = nxt₀ ((nxt₀^[k]) e) := Function.iterate_succ_apply' nxt₀ k e
        rw [hnxt_eq]
        exact (hEds₀_step _ (hIterMem₀ k he)).1

    
    have hConj1 : ∀ cyc ∈ rawSliceEdgeCycles R X t₀, ∀ k < cyc.length,
        (cyc.getD k (0, 0), cyc.getD ((k + 1) % cyc.length) (0, 0)) ∈ pairs₀ := by
      unfold rawSliceEdgeCycles
      change ∀ cyc ∈ collectEdgeCyclesAux nxt₀ M₀ M₀ eds₀, _
      suffices ∀ (fuel : ℕ) (rem : List (ℕ × ℕ)), (∀ z ∈ rem, z ∈ eds₀) →
          ∀ cyc ∈ collectEdgeCyclesAux nxt₀ M₀ fuel rem, ∀ k < cyc.length,
            (cyc.getD k (0, 0), cyc.getD ((k + 1) % cyc.length) (0, 0)) ∈ pairs₀ from
        this M₀ eds₀ (fun _ h => h)
      intro fuel
      induction fuel with
      | zero => intro rem _ cyc hcyc; simp [collectEdgeCyclesAux] at hcyc
      | succ fuel ih =>
          intro rem hrem cyc hcyc
          cases rem with
          | nil => simp [collectEdgeCyclesAux] at hcyc
          | cons e rest =>
              dsimp only [collectEdgeCyclesAux] at hcyc
              rw [List.mem_cons] at hcyc
              rcases hcyc with rfl | htl
              · exact (hTrace₀_spec e (hrem e (by simp))).2.2.2.2
              · exact ih _ (fun z hz => hrem z (List.mem_filter.mp hz).1) cyc htl

    
    have hfInj : ∀ i < 6, ∀ j < 6, f i = f j → i = j := by
      intro i hi j hj heq
      have hinj := (List.nodup_map_iff_inj_on List.nodup_range).mp hfNd
      exact hinj i (List.mem_range.mpr hi) j (List.mem_range.mpr hj) heq
    let cyc_star : List (ℕ × ℕ) := (List.range 6).map (fun m => f ((r₀ + m) % 6))
    have hStarStep : ∀ (m fuel : ℕ), m < 5 →
        traceEdgeCycle nxt₁ (f r₀) (fuel + 1) (f ((r₀ + m) % 6)) =
          f ((r₀ + m) % 6) :: traceEdgeCycle nxt₁ (f r₀) fuel (f ((r₀ + m + 1) % 6)) := by
      intro m fuel hm
      have hnxt : nxt₁ (f ((r₀ + m) % 6)) = f ((r₀ + m + 1) % 6) := by
        rw [hNxt₁_star ((r₀ + m) % 6) (Nat.mod_lt _ (by decide))]
        congr 1
        omega
      have hne_idx : (r₀ + m + 1) % 6 ≠ r₀ := by omega
      have hne : f ((r₀ + m + 1) % 6) ≠ f r₀ :=
        fun heq => hne_idx (hfInj _ (Nat.mod_lt _ (by decide)) _ hr₀ heq)
      have hbeq : (f ((r₀ + m + 1) % 6) == f r₀) = false := beq_eq_false_iff_ne.mpr hne
      dsimp only [traceEdgeCycle]
      rw [hnxt, hbeq]
      rfl
    have hStarEnd : ∀ fuel : ℕ,
        traceEdgeCycle nxt₁ (f r₀) (fuel + 1) (f ((r₀ + 5) % 6)) = [f ((r₀ + 5) % 6)] := by
      intro fuel
      have hnxt : nxt₁ (f ((r₀ + 5) % 6)) = f r₀ := by
        rw [hNxt₁_star ((r₀ + 5) % 6) (Nat.mod_lt _ (by decide))]
        congr 1
        omega
      dsimp only [traceEdgeCycle]
      rw [hnxt, beq_self_eq_true]
      rfl
    have hTraceStar : traceEdgeCycle nxt₁ e_star M₁ e_star = cyc_star := by
      rw [he_star_eq, hM₁_eq]
      have hr0_mod : f r₀ = f ((r₀ + 0) % 6) := by
        congr 1
        omega
      conv_lhs =>
        arg 4
        rw [hr0_mod]
      rw [show M₀ + 6 = (M₀ + 5) + 1 by omega, hStarStep 0 (M₀ + 5) (by decide),
          show M₀ + 5 = (M₀ + 4) + 1 by omega, hStarStep 1 (M₀ + 4) (by decide),
          show M₀ + 4 = (M₀ + 3) + 1 by omega, hStarStep 2 (M₀ + 3) (by decide),
          show M₀ + 3 = (M₀ + 2) + 1 by omega, hStarStep 3 (M₀ + 2) (by decide),
          show M₀ + 2 = (M₀ + 1) + 1 by omega, hStarStep 4 (M₀ + 1) (by decide),
          hStarEnd M₀]
      rfl

    have hCycStarContains : ∀ x : ℕ × ℕ, cyc_star.contains x = S_raw.contains x := by
      intro x
      apply Bool.eq_iff_iff.mpr
      simp only [List.contains_iff_mem, cyc_star, S_raw, List.mem_map, List.mem_range]
      constructor
      · rintro ⟨m, _, rfl⟩
        exact ⟨(r₀ + m) % 6, Nat.mod_lt _ (by decide), rfl⟩
      · rintro ⟨j, hj, rfl⟩
        refine ⟨(j + 6 - r₀) % 6, Nat.mod_lt _ (by decide), ?_⟩
        congr 1
        omega

    
    have collect_nil : ∀ (g : (ℕ × ℕ) → (ℕ × ℕ)) (mf f : ℕ),
        collectEdgeCyclesAux g mf f [] = [] := by
      intro _ _ f; cases f <;> rfl

    have filter_comm : ∀ (L : List (ℕ × ℕ)) (p q : (ℕ × ℕ) → Bool),
        (L.filter p).filter q = (L.filter q).filter p := by
      intro L p q
      induction L with
      | nil => rfl
      | cons hd tl ih =>
          cases hp : p hd <;> cases hq : q hd <;> simp [hp, hq, ih]

    have h_ext_only : ∀ (n : ℕ) (rem : List (ℕ × ℕ)), rem.length = n →
        (∀ z ∈ rem, z ∈ eds₀) →
        ∀ f₁ f₂ : ℕ, rem.length ≤ f₁ → rem.length ≤ f₂ →
        collectEdgeCyclesAux nxt₁ M₁ f₁ rem = collectEdgeCyclesAux nxt₀ M₀ f₂ rem := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
          intro rem hlen hsub f₁ f₂ hf₁ hf₂
          cases rem with
          | nil => rw [collect_nil, collect_nil]
          | cons e rest =>
              cases f₁ with
              | zero => simp at hf₁
              | succ f₁' =>
                  cases f₂ with
                  | zero => simp at hf₂
                  | succ f₂' =>
                      have he_eds₀ : e ∈ eds₀ := hsub e (by simp)
                      obtain ⟨hTrEq, he_in_cyc, _, _, _⟩ := hTrace₀_spec e he_eds₀
                      let cyc := traceEdgeCycle nxt₀ e M₀ e
                      have he_cont : cyc.contains e = true := List.contains_iff_mem.mpr he_in_cyc
                      have hrem_eq : (e :: rest).filter (fun x => !cyc.contains x) =
                          rest.filter (fun x => !cyc.contains x) := by
                        dsimp only [List.filter]
                        rw [he_cont]
                        rfl
                      have hrem'_len : (rest.filter (fun x => !cyc.contains x)).length ≤ rest.length :=
                        List.length_filter_le _ _
                      simp only [List.length_cons] at hlen hf₁ hf₂
                      dsimp only [collectEdgeCyclesAux]
                      rw [hTrEq]
                      change cyc :: collectEdgeCyclesAux nxt₁ M₁ f₁' ((e :: rest).filter (fun x => !cyc.contains x)) =
                             cyc :: collectEdgeCyclesAux nxt₀ M₀ f₂' ((e :: rest).filter (fun x => !cyc.contains x))
                      rw [hrem_eq]
                      congr 1
                      exact ih _ (by omega) _ rfl
                        (fun z hz => hsub z (by simp [(List.mem_filter.mp hz).1]))
                        f₁' f₂' (by omega) (by omega)

    have h_interleave : ∀ (n : ℕ) (rem : List (ℕ × ℕ)), rem.length = n →
        (∀ z ∈ rem, z ∈ eds₀ ∨ cyc_star.contains z = true) →
        (∀ z ∈ rem.filter (fun x => !cyc_star.contains x),
          nxt₀ z ∈ rem.filter (fun x => !cyc_star.contains x)) →
        (∃ tl, rem.filter (fun x => cyc_star.contains x) = e_star :: tl) →
        ∀ f₁ f₀ : ℕ, rem.length ≤ f₁ →
          (rem.filter (fun x => !cyc_star.contains x)).length ≤ f₀ →
          ∃ idx_star ≤ (collectEdgeCyclesAux nxt₀ M₀ f₀ (rem.filter (fun x => !cyc_star.contains x))).length,
            collectEdgeCyclesAux nxt₁ M₁ f₁ rem =
              (collectEdgeCyclesAux nxt₀ M₀ f₀ (rem.filter (fun x => !cyc_star.contains x))).take idx_star ++
              [cyc_star] ++
              (collectEdgeCyclesAux nxt₀ M₀ f₀ (rem.filter (fun x => !cyc_star.contains x))).drop idx_star := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
          intro rem hlen hUnion hClosedExt hStarHead f₁ f₀ hf₁ hf₀
          cases rem with
          | nil =>
              rcases hStarHead with ⟨tl, hbad⟩
              simp at hbad
          | cons e rest =>
              cases f₁ with
              | zero => simp at hf₁
              | succ f₁' =>
                  cases h_es : cyc_star.contains e
                  · 
                    have he_eds₀ : e ∈ eds₀ := by
                      rcases hUnion e (by simp) with h | h
                      · exact h
                      · rw [h_es] at h; cases h
                    have hfilt_ext_cons :
                        (e :: rest).filter (fun x => !cyc_star.contains x) =
                          e :: rest.filter (fun x => !cyc_star.contains x) := by
                      dsimp only [List.filter]
                      rw [h_es]
                      rfl
                    rw [hfilt_ext_cons] at hf₀
                    cases f₀ with
                    | zero => simp at hf₀
                    | succ f₀' =>
                        obtain ⟨hTrEq, he_in_cyc, hCycSub₀, hCycBi₀, _⟩ := hTrace₀_spec e he_eds₀
                        let cyc_e := traceEdgeCycle nxt₀ e M₀ e
                        have he_cont : cyc_e.contains e = true := List.contains_iff_mem.mpr he_in_cyc
                        have hStarNotCycE : ∀ z : ℕ × ℕ,
                            cyc_star.contains z = true → cyc_e.contains z = false := by
                          intro z hz_star
                          apply Bool.eq_false_iff.mpr
                          intro hz_ce
                          have hz_eds₀ : z ∈ eds₀ := hCycSub₀ z (List.contains_iff_mem.mp hz_ce)
                          have hz_not : S_raw.contains z = false := hEds₀_not_S z hz_eds₀
                          rw [← hCycStarContains z, hz_star] at hz_not
                          cases hz_not
                        let rem' := (e :: rest).filter (fun x => !cyc_e.contains x)
                        have hrem'_eq : rem' = rest.filter (fun x => !cyc_e.contains x) := by
                          dsimp only [rem', List.filter]
                          rw [he_cont]
                          rfl
                        have hrem'_len_le : rem'.length ≤ rest.length := by
                          rw [hrem'_eq]
                          exact List.length_filter_le _ _
                        simp only [List.length_cons] at hlen hf₁ hf₀
                        have hrem'_union : ∀ z ∈ rem', z ∈ eds₀ ∨ cyc_star.contains z = true :=
                          fun z hz => hUnion z (List.mem_filter.mp hz).1
                        have hrem'_filt_ext :
                            rem'.filter (fun x => !cyc_star.contains x) =
                              ((e :: rest).filter (fun x => !cyc_star.contains x)).filter
                                (fun x => !cyc_e.contains x) :=
                          filter_comm (e :: rest) (fun x => !cyc_e.contains x)
                            (fun x => !cyc_star.contains x)
                        have hrem'_closed : ∀ z ∈ rem'.filter (fun x => !cyc_star.contains x),
                            nxt₀ z ∈ rem'.filter (fun x => !cyc_star.contains x) := by
                          rw [hrem'_filt_ext]
                          intro z hz
                          rcases List.mem_filter.mp hz with ⟨hz_ext, hz_nce⟩
                          have hz_eds₀ : z ∈ eds₀ := by
                            rcases List.mem_filter.mp hz_ext with ⟨hz_in, hz_ns⟩
                            rcases hUnion z hz_in with h | h
                            · exact h
                            · rw [h] at hz_ns; simp at hz_ns
                          refine List.mem_filter.mpr ⟨hClosedExt z hz_ext, ?_⟩
                          rw [Bool.not_eq_true'] at hz_nce ⊢
                          apply Bool.eq_false_iff.mpr
                          intro hcont_nxt
                          have hz_ce : z ∈ cyc_e :=
                            (hCycBi₀ z hz_eds₀).mpr (List.contains_iff_mem.mp hcont_nxt)
                          rw [List.contains_iff_mem.mpr hz_ce] at hz_nce
                          cases hz_nce
                        have hrem'_star_head :
                            ∃ tl, rem'.filter (fun x => cyc_star.contains x) = e_star :: tl := by
                          rw [filter_comm (e :: rest) (fun x => !cyc_e.contains x)
                                (fun x => cyc_star.contains x)]
                          have hid : ((e :: rest).filter (fun x => cyc_star.contains x)).filter
                              (fun x => !cyc_e.contains x) =
                              (e :: rest).filter (fun x => cyc_star.contains x) := by
                            apply List.filter_eq_self.mpr
                            intro z hz
                            have hzs : cyc_star.contains z = true := (List.mem_filter.mp hz).2
                            rw [hStarNotCycE z hzs]
                            rfl
                          rw [hid]
                          exact hStarHead
                        have hrem'_ext_len :
                            (rem'.filter (fun x => !cyc_star.contains x)).length ≤ f₀' := by
                          rw [hrem'_filt_ext, hfilt_ext_cons]
                          have hdrop_e : (e :: rest.filter (fun x => !cyc_star.contains x)).filter
                              (fun x => !cyc_e.contains x) =
                              (rest.filter (fun x => !cyc_star.contains x)).filter
                                (fun x => !cyc_e.contains x) := by
                            dsimp only [List.filter]
                            rw [he_cont]
                            rfl
                          rw [hdrop_e]
                          have hle := List.length_filter_le (fun x => !cyc_e.contains x)
                            (rest.filter (fun x => !cyc_star.contains x))
                          omega
                        obtain ⟨idx', hidx'_le, hidx'_eq⟩ :=
                          ih rem'.length (by omega) rem' rfl hrem'_union hrem'_closed
                            hrem'_star_head f₁' f₀' (by omega) hrem'_ext_len
                        refine ⟨idx' + 1, ?_, ?_⟩
                        · rw [hfilt_ext_cons]
                          dsimp only [collectEdgeCyclesAux]
                          rw [← hfilt_ext_cons, ← hrem'_filt_ext]
                          simp only [List.length_cons]
                          omega
                        · rw [hfilt_ext_cons]
                          dsimp only [collectEdgeCyclesAux]
                          rw [hTrEq]
                          change cyc_e :: collectEdgeCyclesAux nxt₁ M₁ f₁' rem' =
                            (cyc_e :: collectEdgeCyclesAux nxt₀ M₀ f₀'
                              ((e :: rest.filter (fun x => !cyc_star.contains x)).filter
                                (fun x => !cyc_e.contains x))).take (idx' + 1) ++ [cyc_star] ++
                            (cyc_e :: collectEdgeCyclesAux nxt₀ M₀ f₀'
                              ((e :: rest.filter (fun x => !cyc_star.contains x)).filter
                                (fun x => !cyc_e.contains x))).drop (idx' + 1)
                          rw [← hfilt_ext_cons, ← hrem'_filt_ext]
                          simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append,
                            hidx'_eq]
                  · 
                    rcases hStarHead with ⟨tl, hhead_eq⟩
                    simp only [List.filter_cons_of_pos h_es, List.cons.injEq] at hhead_eq
                    have he_eq : e = e_star := hhead_eq.1
                    rw [he_eq] at hf₀ h_es hUnion ⊢
                    let rem_ext := (e_star :: rest).filter (fun x => !cyc_star.contains x)
                    have hrem_ext_eq : rem_ext = rest.filter (fun x => !cyc_star.contains x) := by
                      dsimp only [rem_ext, List.filter]
                      rw [h_es]
                      rfl
                    have hrem_ext_len : rem_ext.length ≤ rest.length := by
                      rw [hrem_ext_eq]
                      exact List.length_filter_le _ _
                    simp only [List.length_cons] at hf₁
                    have hrem_ext_sub : ∀ z ∈ rem_ext, z ∈ eds₀ := by
                      intro z hz
                      rcases List.mem_filter.mp hz with ⟨hz_in, hz_ns⟩
                      rcases hUnion z hz_in with h | h
                      · exact h
                      · rw [h] at hz_ns; simp at hz_ns
                    have hExtTail := h_ext_only rem_ext.length rem_ext rfl hrem_ext_sub
                      f₁' f₀ (by omega) hf₀
                    refine ⟨0, Nat.zero_le _, ?_⟩
                    dsimp only [collectEdgeCyclesAux]
                    rw [hTraceStar]
                    change cyc_star :: collectEdgeCyclesAux nxt₁ M₁ f₁' rem_ext =
                      (collectEdgeCyclesAux nxt₀ M₀ f₀ rem_ext).take 0 ++ [cyc_star] ++
                        (collectEdgeCyclesAux nxt₀ M₀ f₀ rem_ext).drop 0
                    simp [hExtTail]

    
    have hFiltExtCyc : eds₁.filter (fun x => !cyc_star.contains x) = eds₀ := by
      have hcongr : eds₁.filter (fun x => !cyc_star.contains x) =
          eds₁.filter (fun x => !S_raw.contains x) :=
        List.filter_congr (fun x _ => by rw [hCycStarContains x])
      exact hcongr.trans hFiltExtEq

    have hFiltStarCyc : eds₁.filter (fun x => cyc_star.contains x) = e_star :: E_rest := by
      have hcongr : eds₁.filter (fun x => cyc_star.contains x) =
          eds₁.filter (fun x => S_raw.contains x) :=
        List.filter_congr (fun x _ => hCycStarContains x)
      exact hcongr.trans hE_star_eq

    have hEds₁_union : ∀ z ∈ eds₁, z ∈ eds₀ ∨ cyc_star.contains z = true := by
      intro z hz
      have hz_app : z ∈ eds₀ ++ S_raw := hEds₁_perm.subset hz
      rcases List.mem_append.mp hz_app with hz₀ | hzS
      · exact Or.inl hz₀
      · rw [hCycStarContains z]
        exact Or.inr (List.contains_iff_mem.mpr hzS)

    have hEds₁_closed_ext : ∀ z ∈ eds₁.filter (fun x => !cyc_star.contains x),
        nxt₀ z ∈ eds₁.filter (fun x => !cyc_star.contains x) := by
      rw [hFiltExtCyc]
      exact fun z hz => (hEds₀_step z hz).2.1

    obtain ⟨idx_star, hidx_le, hidx_eq⟩ :=
      h_interleave M₁ eds₁ rfl hEds₁_union hEds₁_closed_ext ⟨E_rest, hFiltStarCyc⟩
        M₁ M₀ le_rfl (by rw [hFiltExtCyc])
    rw [hFiltExtCyc] at hidx_le hidx_eq
    exact ⟨hConj1, idx_star, r₀, hidx_le, hr₀, hidx_eq⟩

  
  
  
  have hCycsOfPairsEq : ∀ s₁ s₂ : ℝ,
      activeTransitionPairs R X s₁ = activeTransitionPairs R X s₂ →
      rawSliceEdgeCycles R X s₁ = rawSliceEdgeCycles R X s₂ := by
    intro s₁ s₂ heq
    unfold rawSliceEdgeCycles activeMeshEdges nextActiveEdge
    rw [heq]

  have hPairs₀AvoidV₀ : ∀ e ∈ (activeTransitionPairs R X t_star).map Prod.fst,
      e.1 ≠ v₀ ∧ e.2 ≠ v₀ := by
    intro e he
    rcases List.mem_map.mp he with ⟨p, hp, rfl⟩
    obtain ⟨T, _, hv₀_not, hp1_in, _, _, _, _, _⟩ := hPairsStar p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hv₀_not
    rcases hv₀_not with ⟨hn1, hn2, hn3⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp1_in
    rcases hp1_in with heq | heq | heq
    · rw [heq]; exact ⟨Ne.symm hn1, Ne.symm hn2⟩
    · rw [heq]; exact ⟨Ne.symm hn2, Ne.symm hn3⟩
    · rw [heq]; exact ⟨Ne.symm hn3, Ne.symm hn1⟩

  let η₀ : ℝ := δ_win / 2
  have hη₀_mem : η₀ ∈ Set.Ioo (0 : ℝ) δ_win := ⟨by dsimp [η₀]; linarith, by dsimp [η₀]; linarith⟩

  rcases hUniform with hMin | hMax
  · 
    let f_min : ℕ → ℕ × ℕ := fun r => (lk.getD ((6 - r) % 6) 0, v₀)
    have hfMinNd : ((List.range 6).map f_min).Nodup := by
      rw [List.nodup_map_iff_inj_on List.nodup_range]
      intro r₁ hr₁ r₂ hr₂ heq
      rw [List.mem_range] at hr₁ hr₂
      have hget_eq : lk.getD ((6 - r₁) % 6) 0 = lk.getD ((6 - r₂) % 6) 0 := (Prod.mk.inj heq).1
      have hmod_eq := hLkGetD_inj ((6 - r₁) % 6) (Nat.mod_lt _ (by decide))
        ((6 - r₂) % 6) (Nat.mod_lt _ (by decide)) hget_eq
      omega
    have hDisjMin : ∀ r < 6, f_min r ∉ (activeTransitionPairs R X t_star).map Prod.fst := by
      intro r _ hmem
      exact (hPairs₀AvoidV₀ (f_min r) hmem).2 rfl
    have hConj3 := (hInsertSixCycle t_star (t_star + η₀) f_min
      hFstNd₀ hSndNd₀ hClosed₀ hfMinNd hDisjMin (hMinSplit hMin η₀ hη₀_mem).2).1
    refine ⟨hStarVerts, hPairsStar, hConj3, Or.inl ⟨?_, ?_⟩⟩
    · intro u hu
      have := hMin u hu
      linarith
    · intro η hη
      obtain ⟨hPairs_m, hPerm_p⟩ := hMinSplit hMin η hη
      obtain ⟨_, idx_star, r₀, hidx_le, hr₀, hIns_p⟩ :=
        hInsertSixCycle t_star (t_star + η) f_min hFstNd₀ hSndNd₀ hClosed₀ hfMinNd hDisjMin hPerm_p
      let k₀ : ℕ := (6 - r₀) % 6
      let cyc_star : List (ℕ × ℕ) :=
        (List.range 6).map (fun m => (lk.getD ((k₀ + 6 - m) % 6) 0, v₀))
      have hCycEq : (List.range 6).map (fun m => f_min ((r₀ + m) % 6)) = cyc_star := by
        dsimp only [f_min, cyc_star, k₀]
        apply List.map_congr_left
        intro m hm
        rw [List.mem_range] at hm
        have hmod : (6 - ((r₀ + m) % 6)) % 6 = (((6 - r₀) % 6) + 6 - m) % 6 := by omega
        rw [hmod]
      rw [hCycEq] at hIns_p
      exact ⟨hCycsOfPairsEq (t_star - η) t_star hPairs_m,
        idx_star, cyc_star, k₀, hidx_le, Nat.mod_lt _ (by decide), rfl, hIns_p⟩

  · 
    let f_max : ℕ → ℕ × ℕ := fun r => (v₀, lk.getD r 0)
    have hfMaxNd : ((List.range 6).map f_max).Nodup := by
      rw [List.nodup_map_iff_inj_on List.nodup_range]
      intro r₁ hr₁ r₂ hr₂ heq
      rw [List.mem_range] at hr₁ hr₂
      exact hLkGetD_inj r₁ hr₁ r₂ hr₂ (Prod.mk.inj heq).2
    have hDisjMax : ∀ r < 6, f_max r ∉ (activeTransitionPairs R X t_star).map Prod.fst := by
      intro r _ hmem
      exact (hPairs₀AvoidV₀ (f_max r) hmem).1 rfl
    have hConj3 := (hInsertSixCycle t_star (t_star - η₀) f_max
      hFstNd₀ hSndNd₀ hClosed₀ hfMaxNd hDisjMax (hMaxSplit hMax η₀ hη₀_mem).2).1
    refine ⟨hStarVerts, hPairsStar, hConj3, Or.inr ⟨?_, ?_⟩⟩
    · intro u hu
      have := hMax u hu
      linarith
    · intro η hη
      obtain ⟨hPairs_p, hPerm_m⟩ := hMaxSplit hMax η hη
      obtain ⟨_, idx_star, r₀, hidx_le, hr₀, hIns_m⟩ :=
        hInsertSixCycle t_star (t_star - η) f_max hFstNd₀ hSndNd₀ hClosed₀ hfMaxNd hDisjMax hPerm_m
      let cyc_star : List (ℕ × ℕ) :=
        (List.range 6).map (fun m => (v₀, lk.getD ((r₀ + m) % 6) 0))
      exact ⟨hCycsOfPairsEq (t_star + η) t_star hPairs_p,
        idx_star, cyc_star, r₀, hidx_le, hr₀, rfl, hIns_m⟩

