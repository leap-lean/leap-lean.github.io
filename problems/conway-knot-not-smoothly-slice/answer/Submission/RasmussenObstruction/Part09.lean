import ChallengeDeps
import Mathlib
import Submission.RasmussenObstruction.Part08

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem rotated_sliver_step_preserving_tri : ∀ (polys : List (List R3)) (i : Fin polys.length)
      (L₁ : List R3) (U W V : R3) (L₂ : List R3) (K : ℕ)
      (τ_base M_slope : ℝ) (S_cross : Set ℝ) (η : ℝ) (pts : ℕ → R3)
      (m : ℕ) (Pre₀ : List R3) (W_prev : R3),
      1 ≤ L₁.length →
      3 ≤ K →
      m + 1 < K →
      polys[i.val]'i.isLt = L₁ ++ [U, V] ++ L₂ →
      det2XY U W V ≠ 0 →
      (∀ j : Fin polys.length, j ≠ i →
        Disjoint (plPolyImage (polys[j.val]'j.isLt)) (convexHull ℝ ({U, W, V} : Set R3))) →
      (∀ c : Fin polys.length, c ≠ i →
        let Pc := polys[c.val]'c.isLt
        let a := projXY (Pc.getD 0 0)
        let b := projXY (Pc.getD 1 0)
        ((a.1 + b.1) / 2, (a.2 + b.2) / 2) ∉
          sliverStrip2D (projXY U) (projXY W) (projXY V) (2 * η)) →
      SliverStripClearSpec polys i L₁ U W V K τ_base M_slope S_cross →
      pts 0 = U →
      (∀ k : ℕ, 1 ≤ k → k < K →
        pts k ∈ convexHull ℝ ({U, W, V} : Set R3) ∧
        39 / (80 * (K : ℝ)) ≤ baryCoordC (projXY U) (projXY W) (projXY V) (projXY (pts k)) ∧
        39 / (80 * (K : ℝ)) ≤ baryCoordA (projXY U) (projXY W) (projXY V) (projXY (pts k)) ∧
        0 < baryCoordB (projXY U) (projXY W) (projXY V) (projXY (pts k))) →
      L₁ ++ (List.range m).map pts = Pre₀ ++ [W_prev] →
      let X_rot := polys.set i.val ([W_prev, pts m, V] ++ (L₂ ++ Pre₀))
      let Y_rot := polys.set i.val ([W_prev, pts m, pts (m + 1), V] ++ (L₂ ++ Pre₀))
      let Δ := triHull2D (projXY (pts m), projXY (pts (m + 1)), projXY V)
      IsRegularPolygonalLink X_rot →
      IsRegularPolygonalLink Y_rot →
      (∀ x ∈ plPolyImage (X_rot[i.val]'(Nat.lt_of_lt_of_eq i.isLt List.length_set.symm)),
        x ∈ convexHull ℝ ({U, W, V} : Set R3) →
        ∃ r ≤ m, x ∈ segment ℝ (pts r) (if r < m then pts (r + 1) else V)) →
      det2XY (pts m) (pts (m + 1)) V ≠ 0 →
      Δ ⊆ sliverStrip2D (projXY U) (projXY W) (projXY V) (2 * η) →
      sliverStrip2D (projXY U) (projXY W) (projXY V) (2 * η) ⊆
        sliverStrip2D (projXY U) (projXY W) (projXY V) τ_base →
      (∀ r < m, projXY (pts r) ∉ Δ) →
      (∀ r < m, ∀ x ∈ segment ℝ (projXY (pts r)) (projXY (pts (r + 1))),
        x ∈ Δ → r + 1 = m ∧ x = projXY (pts m)) →
      (∀ (E : Set (ℝ × ℝ)) (s_E κ_E : ℝ),
        s_E ∈ S_cross →
        |κ_E| ≤ M_slope →
        (∀ x ∈ E ∩ sliverStrip2D (projXY U) (projXY W) (projXY V) τ_base,
          baryCoordC (projXY U) (projXY W) (projXY V) x =
            s_E + κ_E * baryCoordB (projXY U) (projXY W) (projXY V) x) →
        (∀ y ∈ Set.Icc (0 : ℝ) τ_base,
          projXY U + y • (projXY W - projXY U) + (s_E + κ_E * y) • (projXY V - projXY U) ∈ E) →
        (E ∩ Δ).Nonempty →
        (E ∩ openSegment ℝ (projXY (pts m)) (projXY V)).Nonempty ∧
        (E ∩ (openSegment ℝ (projXY (pts m)) (projXY (pts (m + 1))) ∪
              openSegment ℝ (projXY (pts (m + 1))) (projXY V))).Nonempty) →
      AtomicRegularStep X_rot Y_rot :=
by
  intro polys i L₁ U W V L₂ K τ_base M_slope S_cross η pts m Pre₀ W_prev
    hL₁ hK hm hPi hDet hDisj3D hMid hStrip hpts0 hIntPts hSplit
    X_rot Y_rot Δ hReg_Xrot hReg_Yrot hChain3D hDet_m hΔ_sub2η h2η_subBase
    hPrevPts_out hPrevSegs_hit hCross_m
  let u := projXY U
  let w := projXY W
  let v := projXY V
  let m_idx := L₁.length
  let Pi := polys[i.val]'i.isLt
  let u_prev := projXY (Pi.getD (m_idx - 1) 0)
  let v_next := projXY (Pi.getD ((m_idx + 2) % Pi.length) 0)
  let R_rot : List R3 := L₂ ++ Pre₀
  let P_rot : List R3 := [W_prev, pts m, V] ++ R_rot
  let i_rot : Fin X_rot.length := ⟨i.val, Nat.lt_of_lt_of_eq i.isLt List.length_set.symm⟩
  rcases hStrip with ⟨_, _, _, _, hStrip_vert, ⟨_, hIncU1⟩, hIncU2, ⟨_, hIncV⟩, hStrip_edges, hStrip_disj⟩

  have getD_nil_eq : ∀ (L : List (List R3)) (c : ℕ) (hc : c < L.length),
      L.getD c [] = L[c]'hc := by
    intro L c hc
    simp [List.getD_eq_getElem?_getD, hc]

  have getD_zero_eq : ∀ (P : List R3) (k : ℕ) (hk : k < P.length),
      P.getD k 0 = P[k]'hk := by
    intro P k hk
    simp [List.getD_eq_getElem?_getD, hk]

  have getD_append_left : ∀ (A B : List R3) (n : ℕ), n < A.length →
      (A ++ B).getD n 0 = A.getD n 0 := by
    intro A B n hn
    rw [getD_zero_eq (A ++ B) n (by simp; omega), getD_zero_eq A n hn,
      List.getElem_append_left hn]

  have getD_append_right : ∀ (A B : List R3) (n : ℕ), A.length ≤ n →
      (A ++ B).getD n 0 = B.getD (n - A.length) 0 := by
    intro A B n hn
    by_cases hlt : n - A.length < B.length
    · rw [getD_zero_eq (A ++ B) n (by simp; omega), getD_zero_eq B (n - A.length) hlt,
        List.getElem_append_right hn]
    · have hge1 : (A ++ B).length ≤ n := by simp; omega
      have hge2 : B.length ≤ n - A.length := by omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge1, List.getElem?_eq_none hge2]

  have getD_map_range : ∀ (n r : ℕ), r < n → ((List.range n).map pts).getD r 0 = pts r := by
    intro n r hr
    rw [getD_zero_eq _ r (by simp [hr])]
    simp

  have hXrot_len : X_rot.length = polys.length := List.length_set
  have hXrot_i : X_rot[i.val]'i_rot.isLt = P_rot := by simp [X_rot, P_rot, R_rot]
  have hXrot_getD_i : X_rot.getD i.val [] = P_rot := by
    rw [getD_nil_eq X_rot i.val i_rot.isLt, hXrot_i]
  have hXrot_getD_ne : ∀ c : ℕ, c < polys.length → c ≠ i.val →
      X_rot.getD c [] = polys.getD c [] := by
    intro c hc hne
    have hc' : c < X_rot.length := by simpa [hXrot_len] using hc
    rw [getD_nil_eq X_rot c hc', getD_nil_eq polys c hc]
    simp [X_rot, List.getElem_set_ne (Ne.symm hne)]
  have hPolys_getD_i : polys.getD i.val [] = Pi := getD_nil_eq polys i.val i.isLt
  have hProt_len : P_rot.length = 3 + R_rot.length := by
    simp [P_rot]
    omega
  have hPi_len : Pi.length = m_idx + 2 + L₂.length := by
    have : Pi = L₁ ++ [U, V] ++ L₂ := hPi
    rw [this]
    simp [m_idx]
    omega
  have hSplit_len : m_idx + m = Pre₀.length + 1 := by
    have := congrArg List.length hSplit
    simpa [m_idx] using this
  have hRrot_len : R_rot.length = L₂.length + Pre₀.length := by simp [R_rot]

  have hDet2D : det2D (w - u) (v - u) ≠ 0 := by
    simpa [det2XY, det2D, u, w, v] using hDet

  have projXY_add : ∀ x y : R3, projXY (x + y) = projXY x + projXY y := by
    intro x y; ext <;> simp [projXY]

  have projXY_smul : ∀ (a : ℝ) (x : R3), projXY (a • x) = a • projXY x := by
    intro a x; ext <;> simp [projXY]

  have projXY_mem_seg : ∀ (a b x : R3), x ∈ segment ℝ a b →
      projXY x ∈ segment ℝ (projXY a) (projXY b) := by
    rintro a b _ ⟨t₁, t₂, ht₁, ht₂, ht, rfl⟩
    refine ⟨t₁, t₂, ht₁, ht₂, ht, ?_⟩
    rw [projXY_add, projXY_smul, projXY_smul]

  have bary_affine_2D : ∀ (a b c p q : ℝ × ℝ) (t₁ t₂ : ℝ),
      t₁ + t₂ = 1 →
      baryCoordB a b c (t₁ • p + t₂ • q) = t₁ * baryCoordB a b c p + t₂ * baryCoordB a b c q ∧
      baryCoordC a b c (t₁ • p + t₂ • q) = t₁ * baryCoordC a b c p + t₂ * baryCoordC a b c q ∧
      baryCoordA a b c (t₁ • p + t₂ • q) = t₁ * baryCoordA a b c p + t₂ * baryCoordA a b c q := by
    intro a b c p q t₁ t₂ ht
    have ht₂ : t₂ = 1 - t₁ := by linarith
    subst ht₂
    have hB : baryCoordB a b c (t₁ • p + (1 - t₁) • q) =
        t₁ * baryCoordB a b c p + (1 - t₁) * baryCoordB a b c q := by
      dsimp only [baryCoordB, det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have hC : baryCoordC a b c (t₁ • p + (1 - t₁) • q) =
        t₁ * baryCoordC a b c p + (1 - t₁) * baryCoordC a b c q := by
      dsimp only [baryCoordC, det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    refine ⟨hB, hC, ?_⟩
    dsimp only [baryCoordA]
    rw [hB, hC]
    ring

  have hbary_u : baryCoordB u w v u = 0 ∧ baryCoordC u w v u = 0 ∧ baryCoordA u w v u = 1 := by
    have hB : baryCoordB u w v u = 0 := by
      have : det2D (u - u) (v - u) = 0 := by dsimp [det2D]; ring
      unfold baryCoordB; rw [this, zero_div]
    have hC : baryCoordC u w v u = 0 := by
      have : det2D (w - u) (u - u) = 0 := by dsimp [det2D]; ring
      unfold baryCoordC; rw [this, zero_div]
    refine ⟨hB, hC, ?_⟩
    dsimp [baryCoordA]; rw [hB, hC]; ring

  have hbary_w : baryCoordB u w v w = 1 ∧ baryCoordC u w v w = 0 ∧ baryCoordA u w v w = 0 := by
    have hB : baryCoordB u w v w = 1 := by
      unfold baryCoordB; exact div_self hDet2D
    have hC : baryCoordC u w v w = 0 := by
      have : det2D (w - u) (w - u) = 0 := by dsimp [det2D]; ring
      unfold baryCoordC; rw [this, zero_div]
    refine ⟨hB, hC, ?_⟩
    dsimp [baryCoordA]; rw [hB, hC]; ring

  have hbary_v : baryCoordB u w v v = 0 ∧ baryCoordC u w v v = 1 ∧ baryCoordA u w v v = 0 := by
    have hB : baryCoordB u w v v = 0 := by
      have : det2D (v - u) (v - u) = 0 := by dsimp [det2D]; ring
      unfold baryCoordB; rw [this, zero_div]
    have hC : baryCoordC u w v v = 1 := by
      unfold baryCoordC; exact div_self hDet2D
    refine ⟨hB, hC, ?_⟩
    dsimp [baryCoordA]; rw [hB, hC]; ring

  let L_lift : (ℝ × ℝ) → R3 := fun p =>
    baryCoordA u w v p • U + baryCoordB u w v p • W + baryCoordC u w v p • V

  have hLift_id : ∀ z ∈ convexHull ℝ ({U, W, V} : Set R3), L_lift (projXY z) = z := by
    have hConv : Convex ℝ {z : R3 | L_lift (projXY z) = z} := by
      intro x hx y hy t₁ t₂ _ _ ht
      simp only [Set.mem_setOf_eq] at hx hy ⊢
      obtain ⟨hB, hC, hA⟩ := bary_affine_2D u w v (projXY x) (projXY y) t₁ t₂ ht
      have hlin : L_lift (projXY (t₁ • x + t₂ • y)) =
          t₁ • L_lift (projXY x) + t₂ • L_lift (projXY y) := by
        dsimp only [L_lift]
        rw [projXY_add, projXY_smul, projXY_smul, hA, hB, hC]
        module
      rw [hlin, hx, hy]
    have hSub : ({U, W, V} : Set R3) ⊆ {z : R3 | L_lift (projXY z) = z} := by
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · simp [L_lift, u, hbary_u.1, hbary_u.2.1, hbary_u.2.2]
      · simp [L_lift, w, hbary_w.1, hbary_w.2.1, hbary_w.2.2]
      · simp [L_lift, v, hbary_v.1, hbary_v.2.1, hbary_v.2.2]
    exact fun z hz => convexHull_min hSub hConv hz

  have projXY_inj_on_tri : ∀ x ∈ convexHull ℝ ({U, W, V} : Set R3),
      ∀ y ∈ convexHull ℝ ({U, W, V} : Set R3), projXY x = projXY y → x = y := by
    intro x hx y hy hxy
    rw [← hLift_id x hx, ← hLift_id y hy, hxy]

  have hΔ_base : Δ ⊆ sliverStrip2D u w v τ_base := Set.Subset.trans hΔ_sub2η h2η_subBase

  have hpm_Δ : projXY (pts m) ∈ Δ :=
    subset_convexHull ℝ ({projXY (pts m), projXY (pts (m + 1)), projXY V} : Set (ℝ × ℝ)) (by simp)
  have hpm1_Δ : projXY (pts (m + 1)) ∈ Δ :=
    subset_convexHull ℝ ({projXY (pts m), projXY (pts (m + 1)), projXY V} : Set (ℝ × ℝ)) (by simp)
  have hv_Δ : projXY V ∈ Δ :=
    subset_convexHull ℝ ({projXY (pts m), projXY (pts (m + 1)), projXY V} : Set (ℝ × ℝ)) (by simp)

  have hpm_strip : projXY (pts m) ∈ sliverStrip2D u w v τ_base := hΔ_base hpm_Δ
  have hpm1_strip : projXY (pts (m + 1)) ∈ sliverStrip2D u w v τ_base := hΔ_base hpm1_Δ

  have hpm_conv : pts m ∈ convexHull ℝ ({U, W, V} : Set R3) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · rw [hpts0]
      exact subset_convexHull ℝ ({U, W, V} : Set R3) (by simp)
    · exact (hIntPts m hm_pos (by omega)).1

  have hpm1_conv : pts (m + 1) ∈ convexHull ℝ ({U, W, V} : Set R3) :=
    (hIntPts (m + 1) (by omega) hm).1

  have hV_conv : V ∈ convexHull ℝ ({U, W, V} : Set R3) :=
    subset_convexHull ℝ ({U, W, V} : Set R3) (by simp)

  have hConv_sub : convexHull ℝ ({pts m, pts (m + 1), V} : Set R3) ⊆
      convexHull ℝ ({U, W, V} : Set R3) := by
    refine convexHull_min ?_ (convex_convexHull ℝ ({U, W, V} : Set R3))
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact hpm_conv
    · exact hpm1_conv
    · exact hV_conv

  have projXY_mem_Δ : ∀ z ∈ convexHull ℝ ({pts m, pts (m + 1), V} : Set R3),
      projXY z ∈ Δ := by
    have hConv : Convex ℝ {z : R3 | projXY z ∈ Δ} := by
      intro x hx y hy t₁ t₂ ht₁ ht₂ ht
      simp only [Set.mem_setOf_eq] at hx hy ⊢
      rw [projXY_add, projXY_smul, projXY_smul]
      exact (convex_convexHull ℝ _) hx hy ht₁ ht₂ ht
    have hSub : ({pts m, pts (m + 1), V} : Set R3) ⊆ {z : R3 | projXY z ∈ Δ} := by
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact hpm_Δ
      · exact hpm1_Δ
      · exact hv_Δ
    exact fun z hz => convexHull_min hSub hConv hz

  have hEdge0_Xrot : polyEdgeSeg2D X_rot i.val 0 =
      segment ℝ (projXY W_prev) (projXY (pts m)) := by
    dsimp only [polyEdgeSeg2D]
    rw [hXrot_getD_i]
    have hmod : (0 + 1) % P_rot.length = 1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    simp [P_rot]

  have hPrev : polyEdgeSeg2D X_rot i.val ([W_prev].length - 1) ∩ Δ = {projXY (pts m)} := by
    change polyEdgeSeg2D X_rot i.val 0 ∩ Δ = {projXY (pts m)}
    rw [hEdge0_Xrot]
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have hL1_eq : L₁ = Pre₀ ++ [W_prev] := by simpa using hSplit
      have hm_sub : m_idx - 1 = Pre₀.length := by
        have : m_idx = Pre₀.length + 1 := by simp [m_idx, hL1_eq]
        omega
      have hu_prev_eq : u_prev = projXY W_prev := by
        dsimp only [u_prev]
        rw [hm_sub, show Pi = (L₁ ++ [U, V]) ++ L₂ from hPi,
          getD_append_left _ L₂ Pre₀.length (by simp [hL1_eq]),
          getD_append_left L₁ [U, V] Pre₀.length (by simp [hL1_eq]),
          hL1_eq, getD_append_right Pre₀ [W_prev] Pre₀.length (le_refl _), Nat.sub_self]
        rfl
      obtain ⟨_, hC1, _, hB1⟩ := hIntPts 1 (le_refl 1) hm
      have hU1 := hIncU1 (projXY (pts 1)) hpm1_strip hB1 hC1
      rw [← hu_prev_eq]
      dsimp only [Δ]
      rw [hpts0]
      exact hU1
    · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm_pos)
      have hW_eq : W_prev = pts m' := by
        have hSplit' : (L₁ ++ (List.range m').map pts) ++ [pts m'] = Pre₀ ++ [W_prev] := by
          simpa [List.range_succ, List.map_append, List.append_assoc] using hSplit
        have htail := List.append_inj_right' hSplit' rfl
        exact (List.cons.inj htail).1.symm
      rw [hW_eq]
      apply Set.Subset.antisymm
      · intro x hx
        have hhit := hPrevSegs_hit m' (Nat.lt_succ_self m') x hx.1 hx.2
        rw [Set.mem_singleton_iff]
        exact hhit.2
      · intro x hx
        rw [Set.mem_singleton_iff] at hx
        subst hx
        exact ⟨right_mem_segment ℝ _ _, hpm_Δ⟩

  have hEdge2_Xrot : polyEdgeSeg2D X_rot i.val 2 = segment ℝ v v_next := by
    dsimp only [polyEdgeSeg2D]
    rw [hXrot_getD_i]
    have hP2 : P_rot.getD 2 0 = V := by simp [P_rot]
    have hNextVert : P_rot.getD ((2 + 1) % P_rot.length) 0 =
        Pi.getD ((m_idx + 2) % Pi.length) 0 := by
      cases hL₂ : L₂ with
      | cons x xs =>
        have hlenP : 4 ≤ P_rot.length := by simp [P_rot, R_rot, hL₂]
        have hmodP : (2 + 1) % P_rot.length = 3 := Nat.mod_eq_of_lt (by omega)
        have hPi_len' : m_idx + 2 < Pi.length := by
          rw [hPi_len]; simp [hL₂]
        have hmodPi : (m_idx + 2) % Pi.length = m_idx + 2 := Nat.mod_eq_of_lt hPi_len'
        rw [hmodP, hmodPi]
        have h1 : P_rot.getD 3 0 = x := by simp [P_rot, R_rot, hL₂]
        have h2 : Pi.getD (m_idx + 2) 0 = x := by
          rw [show Pi = (L₁ ++ [U, V]) ++ L₂ from hPi,
            getD_append_right (L₁ ++ [U, V]) L₂ (m_idx + 2) (by simp [m_idx])]
          have hsub : m_idx + 2 - (L₁ ++ [U, V]).length = 0 := by simp [m_idx]
          rw [hsub, hL₂]
          rfl
        rw [h1, h2]
      | nil =>
        cases hPre₀ : Pre₀ with
        | nil =>
          have hProt_eq : P_rot = [W_prev, pts m, V] := by simp [P_rot, R_rot, hL₂, hPre₀]
          have hm0 : m = 0 ∧ m_idx = 1 := by
            have : m_idx + m = 1 := by simpa [hPre₀] using hSplit_len
            omega
          have hL1_eq : L₁ = [W_prev] := by simpa [hm0.1, hPre₀] using hSplit
          have hPi_eq : Pi = [W_prev, U, V] := by
            rw [show Pi = L₁ ++ [U, V] ++ L₂ from hPi, hL1_eq, hL₂]
            rfl
          simp [hProt_eq, hPi_eq, hm0.2]
        | cons y ys =>
          have hlenP : 4 ≤ P_rot.length := by simp [P_rot, R_rot, hL₂, hPre₀]
          have hmodP : (2 + 1) % P_rot.length = 3 := Nat.mod_eq_of_lt (by omega)
          have hP3 : P_rot.getD 3 0 = y := by simp [P_rot, R_rot, hL₂, hPre₀]
          have hPi_len' : Pi.length = m_idx + 2 := by simp [hPi_len, hL₂]
          have hmodPi : (m_idx + 2) % Pi.length = 0 := by rw [hPi_len', Nat.mod_self]
          cases hL1_cases : L₁ with
          | nil =>
            exfalso
            simp [hL1_cases] at hL₁
          | cons z zs =>
            have hzy : z = y := by
              have hSplit' : z :: (zs ++ (List.range m).map pts) = y :: (ys ++ [W_prev]) := by
                simpa [hL1_cases, hPre₀, List.cons_append] using hSplit
              exact (List.cons.inj hSplit').1
            have hPi0 : Pi.getD 0 0 = z := by
              have hPi' : Pi = z :: (zs ++ [U, V]) := by
                rw [show Pi = L₁ ++ [U, V] ++ L₂ from hPi, hL1_cases, hL₂]
                simp [List.cons_append]
              simp [hPi']
            rw [hmodP, hmodPi, hP3, hPi0, hzy]
    rw [hP2, hNextVert]

  have hNext : polyEdgeSeg2D X_rot i.val ([W_prev].length + 1) ∩ Δ = {projXY V} := by
    change polyEdgeSeg2D X_rot i.val 2 ∩ Δ = {projXY V}
    rw [hEdge2_Xrot]
    obtain ⟨_, _, hA_m1, hB_m1⟩ := hIntPts (m + 1) (by omega) hm
    have hA_m : 39 / (80 * (K : ℝ)) ≤ baryCoordA u w v (projXY (pts m)) := by
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · rw [hpts0]
        change 39 / (80 * (K : ℝ)) ≤ baryCoordA u w v u
        rw [hbary_u.2.2]
        have hK_real : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
        exact div_le_one_of_le₀ (by linarith) (by positivity)
      · exact (hIntPts m hm_pos (by omega)).2.2.1
    exact hIncV (projXY (pts m)) hpm_strip (projXY (pts (m + 1))) hpm1_strip hB_m1 hA_m hA_m1

  have plCurve_Ico_eq : ∀ ( P : List R3 ) (h : P.length ≠ 0) (t : ℝ),
      t ∈ Set.Ico (0 : ℝ) (P.length : ℝ) →
      plCurve P t =
        (1 - (t - ((Int.floor t).toNat : ℝ))) •
          P.getD ((Int.floor t).toNat % P.length) 0 +
        (t - ((Int.floor t).toNat : ℝ)) •
          P.getD (((Int.floor t).toNat + 1) % P.length) 0 := by
    intro P h t ht
    have hn_pos : (0 : ℝ) < (P.length : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
    have hfl : Int.floor (t / (P.length : ℝ)) = 0 := by
      rw [Int.floor_eq_zero_iff]
      exact ⟨div_nonneg ht.1 hn_pos.le, (div_lt_one hn_pos).mpr ht.2⟩
    unfold plCurve
    rw [dif_neg h]
    dsimp only
    have hs : t - (P.length : ℝ) * (Int.floor (t / (P.length : ℝ)) : ℝ) = t := by
      rw [hfl]
      simp
    have getElem_eq_getD_zero' : ∀ (Q : List R3) (k : ℕ) (hk : k < Q.length),
        Q[k]'hk = Q.getD k 0 := fun Q k hk => (getD_zero_eq Q k hk).symm
    simp only [hs, getElem_eq_getD_zero']

  have hCom : CommonTriRegular X_rot Y_rot i_rot [W_prev] (pts m) (pts (m + 1)) V R_rot := by
    refine ⟨hReg_Xrot, hReg_Yrot, by simp, hDet_m, ?_, ?_, ?_, ?_⟩
    · refine ⟨by simp [X_rot, Y_rot], ?_, ?_, ?_⟩
      · intro j hj
        have hj_val : j.val ≠ i.val := fun h => hj (Fin.ext h)
        simp [X_rot, Y_rot, List.getElem_set_ne (Ne.symm hj_val)]
      · simp [X_rot, i_rot, R_rot]
      · simp [Y_rot, i_rot, R_rot]
    · apply Set.Subset.antisymm
      · intro x hx
        have hx_UWV : x ∈ convexHull ℝ ({U, W, V} : Set R3) := hConv_sub hx.2
        have hx_Δ : projXY x ∈ Δ := projXY_mem_Δ x hx.2
        obtain ⟨r, hr_le, hx_seg⟩ := hChain3D x hx.1 hx_UWV
        rcases lt_or_eq_of_le hr_le with hr_lt | rfl
        · simp only [if_pos hr_lt] at hx_seg
          have hproj_seg := projXY_mem_seg (pts r) (pts (r + 1)) x hx_seg
          have hhit := hPrevSegs_hit r hr_lt (projXY x) hproj_seg hx_Δ
          have hxeq : x = pts m := projXY_inj_on_tri x hx_UWV (pts m) hpm_conv hhit.2
          rw [hxeq]
          exact left_mem_segment ℝ _ _
        · simp only [lt_irrefl, if_false] at hx_seg
          exact hx_seg
      · intro x hx
        refine ⟨?_, (convex_convexHull ℝ ({pts m, pts (m + 1), V} : Set R3)).segment_subset
          (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) hx⟩
        rw [hXrot_i]
        rw [segment_eq_image] at hx
        rcases hx with ⟨α, ⟨hα0, hα1⟩, hα_eq⟩
        dsimp only at hα_eq
        subst hα_eq
        have hProt_ne : P_rot.length ≠ 0 := by omega
        have hProt_ge3 : (3 : ℝ) ≤ (P_rot.length : ℝ) := by exact_mod_cast (show 3 ≤ P_rot.length by omega)
        rcases lt_or_eq_of_le hα1 with hα_lt | rfl
        · refine ⟨1 + α, ⟨by linarith, by linarith⟩, ?_⟩
          rw [plCurve_Ico_eq P_rot hProt_ne (1 + α) ⟨by linarith, by linarith⟩]
          have hfl : Int.floor (1 + α) = 1 := by
            rw [Int.floor_eq_iff]
            exact ⟨by norm_num; linarith, by norm_num; linarith⟩
          have hnat : (Int.floor (1 + α)).toNat = 1 := by rw [hfl]; rfl
          have hmod1 : 1 % P_rot.length = 1 := Nat.mod_eq_of_lt (by omega)
          have hmod2 : (1 + 1) % P_rot.length = 2 := Nat.mod_eq_of_lt (by omega)
          rw [hnat, hmod1, hmod2]
          have hsub : 1 + α - ((1 : ℕ) : ℝ) = α := by norm_num
          rw [hsub]
          simp [P_rot]
        · refine ⟨2, ⟨by norm_num, by linarith⟩, ?_⟩
          rw [plCurve_Ico_eq P_rot hProt_ne 2 ⟨by norm_num, by linarith⟩]
          have hfl : Int.floor (2 : ℝ) = 2 := by norm_num
          have hnat : (Int.floor (2 : ℝ)).toNat = 2 := by rw [hfl]; rfl
          have hmod2 : 2 % P_rot.length = 2 := Nat.mod_eq_of_lt (by omega)
          rw [hnat, hmod2]
          norm_num
          simp [P_rot]
    · intro j hj
      have hj_val : j.val ≠ i.val := fun h => hj (Fin.ext h)
      let j' : Fin polys.length := ⟨j.val, by simpa [hXrot_len] using j.isLt⟩
      have hj' : j' ≠ i := fun h => hj_val (congrArg Fin.val h)
      have hget : X_rot[j.val]'j.isLt = polys[j'.val]'j'.isLt := by
        simp [X_rot, j', List.getElem_set_ne (Ne.symm hj_val)]
      rw [hget]
      exact (hDisj3D j' hj').mono_right hConv_sub
    · intro c
      dsimp only
      intro hmid_Δ
      by_cases hc_eq : c.val = i.val
      · have hPc : X_rot[c.val]'c.isLt = P_rot := by
          have : c = i_rot := Fin.ext hc_eq
          rw [this]
          exact hXrot_i
        rw [hPc] at hmid_Δ
        let a := projXY W_prev
        let b := projXY (pts m)
        have hmid_Δ' : ((a.1 + b.1) / 2, (a.2 + b.2) / 2) ∈ Δ := by
          simpa [P_rot, a, b] using hmid_Δ
        have hmid_seg : ((a.1 + b.1) / 2, (a.2 + b.2) / 2) ∈ polyEdgeSeg2D X_rot i.val 0 := by
          rw [hEdge0_Xrot]
          refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
          ext <;> simp [a, b] <;> ring
        have hPrev0 : polyEdgeSeg2D X_rot i.val 0 ∩ Δ = {projXY (pts m)} := hPrev
        have hmid_eq : ((a.1 + b.1) / 2, (a.2 + b.2) / 2) = b := by
          have : ((a.1 + b.1) / 2, (a.2 + b.2) / 2) ∈ ({projXY (pts m)} : Set (ℝ × ℝ)) := by
            rw [← hPrev0]
            exact ⟨hmid_seg, hmid_Δ'⟩
          simpa [b] using this
        have hab : a = b := by
          rw [Prod.ext_iff] at hmid_eq ⊢
          constructor <;> linarith
        have hP_mem : P_rot ∈ X_rot := by
          rw [← hXrot_i]
          exact List.getElem_mem i_rot.isLt
        have hNonVert := hReg_Xrot.2.1 P_rot hP_mem ⟨0, by omega⟩
        have hmod0 : (0 + 1) % P_rot.length = 1 := Nat.mod_eq_of_lt (by omega)
        simp only [hmod0, P_rot] at hNonVert
        exact hNonVert (by simpa [a, b] using hab.symm)
      · let c' : Fin polys.length := ⟨c.val, by simpa [hXrot_len] using c.isLt⟩
        have hc' : c' ≠ i := fun h => hc_eq (congrArg Fin.val h)
        have hPc : X_rot[c.val]'c.isLt = polys[c'.val]'c'.isLt := by
          simp [X_rot, c', List.getElem_set_ne (Ne.symm hc_eq)]
        rw [hPc] at hmid_Δ
        exact hMid c' hc' (hΔ_sub2η hmid_Δ)

  have hL1_out : ∀ x ∈ L₁, projXY x ∉ Δ := by
    intro x hx hx_Δ
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hx
    have hr_Pi : r < Pi.length := by omega
    have hget : (polys.getD i.val []).getD r 0 = L₁[r]'hr := by
      rw [hPolys_getD_i, show Pi = (L₁ ++ [U, V]) ++ L₂ from hPi,
        getD_append_left _ L₂ r (by simp [m_idx]; omega),
        getD_append_left L₁ [U, V] r hr, getD_zero_eq L₁ r hr]
    refine hStrip_vert i.val i.isLt r (by rw [hPolys_getD_i]; exact hr_Pi)
      (fun h => by have := Prod.mk.inj h; omega)
      (fun h => by have := Prod.mk.inj h; omega) ?_
    rw [hget]
    exact hΔ_base hx_Δ

  have hL2_out : ∀ x ∈ L₂, projXY x ∉ Δ := by
    intro x hx hx_Δ
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hx
    let r' := m_idx + 2 + r
    have hr'_Pi : r' < Pi.length := by omega
    have hget : (polys.getD i.val []).getD r' 0 = L₂[r]'hr := by
      rw [hPolys_getD_i, show Pi = (L₁ ++ [U, V]) ++ L₂ from hPi,
        getD_append_right (L₁ ++ [U, V]) L₂ r' (by simp [m_idx, r']),
        show r' - (L₁ ++ [U, V]).length = r by simp [m_idx, r'],
        getD_zero_eq L₂ r hr]
    refine hStrip_vert i.val i.isLt r' (by rw [hPolys_getD_i]; exact hr'_Pi)
      (fun h => by have := Prod.mk.inj h; omega)
      (fun h => by have := Prod.mk.inj h; omega) ?_
    rw [hget]
    exact hΔ_base hx_Δ

  have hPre_out : ∀ x ∈ Pre₀ ++ [W_prev], projXY x ∉ Δ := by
    intro x hx
    rw [← hSplit, List.mem_append] at hx
    rcases hx with hx1 | hx2
    · exact hL1_out x hx1
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx2
      exact hPrevPts_out r (List.mem_range.mp hr)

  have hNoVert : ∀ c < X_rot.length, ∀ k < (X_rot.getD c []).length,
      (c, k) ≠ (i_rot.val, [W_prev].length) →
      (c, k) ≠ (i_rot.val, [W_prev].length + 1) →
      projXY ((X_rot.getD c []).getD k 0) ∉ Δ := by
    intro c hc k hk hne1 hne2
    by_cases hc_eq : c = i.val
    · subst hc_eq
      rw [hXrot_getD_i] at hk ⊢
      have hk_cases : k = 0 ∨ 3 ≤ k := by
        by_contra h
        have : k = 1 ∨ k = 2 := by omega
        rcases this with rfl | rfl
        · exact hne1 rfl
        · exact hne2 rfl
      rcases hk_cases with rfl | hk3
      · simpa [P_rot] using hPre_out W_prev (by simp)
      · have hk_sub : k - 3 < R_rot.length := by omega
        have hget : P_rot.getD k 0 = R_rot[k - 3]'hk_sub := by
          rw [show P_rot = [W_prev, pts m, V] ++ R_rot from rfl,
            getD_append_right [W_prev, pts m, V] R_rot k (by simp [hk3]),
            show k - [W_prev, pts m, V].length = k - 3 from rfl,
            getD_zero_eq R_rot (k - 3) hk_sub]
        rw [hget]
        have hmem : R_rot[k - 3]'hk_sub ∈ L₂ ++ Pre₀ := List.getElem_mem hk_sub
        rw [List.mem_append] at hmem
        rcases hmem with hmL2 | hmPre
        · exact hL2_out _ hmL2
        · exact hPre_out _ (List.mem_append_left [W_prev] hmPre)
    · have hc_polys : c < polys.length := by simpa [hXrot_len] using hc
      rw [hXrot_getD_ne c hc_polys hc_eq] at hk ⊢
      intro hx_Δ
      exact hStrip_vert c hc_polys k hk
        (fun h => hc_eq (Prod.mk.inj h).1)
        (fun h => hc_eq (Prod.mk.inj h).1)
        (hΔ_base hx_Δ)

  let S : List R3 := L₂ ++ (L₁ ++ (List.range m).map pts)
  have hS_rot : S = R_rot ++ [W_prev] := by
    dsimp only [S, R_rot]
    rw [hSplit, List.append_assoc]

  have rot_edge_S : ∀ (j : ℕ), j < R_rot.length →
      polyEdgeSeg2D X_rot i.val (3 + j) =
        segment ℝ (projXY (S.getD j 0)) (projXY (S.getD (j + 1) 0)) := by
    intro j hj
    dsimp only [polyEdgeSeg2D]
    rw [hXrot_getD_i]
    have hStart : P_rot.getD (3 + j) 0 = S.getD j 0 := by
      rw [show P_rot = [W_prev, pts m, V] ++ R_rot from rfl,
        getD_append_right [W_prev, pts m, V] R_rot (3 + j) (by simp),
        show 3 + j - [W_prev, pts m, V].length = j by simp,
        hS_rot, getD_append_left R_rot [W_prev] j hj]
    have hEnd : P_rot.getD ((3 + j + 1) % P_rot.length) 0 = S.getD (j + 1) 0 := by
      by_cases hj1 : j + 1 < R_rot.length
      · have hmod : (3 + j + 1) % P_rot.length = 3 + (j + 1) := Nat.mod_eq_of_lt (by omega)
        rw [hmod, show P_rot = [W_prev, pts m, V] ++ R_rot from rfl,
          getD_append_right [W_prev, pts m, V] R_rot (3 + (j + 1)) (by simp),
          show 3 + (j + 1) - [W_prev, pts m, V].length = j + 1 by simp,
          hS_rot, getD_append_left R_rot [W_prev] (j + 1) hj1]
      · have hj_eq : j + 1 = R_rot.length := by omega
        have hmod : (3 + j + 1) % P_rot.length = 0 := by
          have : 3 + j + 1 = P_rot.length := by omega
          rw [this, Nat.mod_self]
        rw [hmod, hj_eq, hS_rot,
          getD_append_right R_rot [W_prev] R_rot.length (le_refl _), Nat.sub_self]
        simp [P_rot]
    rw [hStart, hEnd]

  let isCaseA : ℕ → ℕ → Prop := fun c k =>
    c ≠ i.val ∨ (c = i.val ∧ k - 3 < L₂.length + m_idx - 1)
  let Phi_edge : ℕ → ℕ → ℕ × ℕ := fun c k =>
    if c = i.val then
      (i.val, if k - 3 < L₂.length then m_idx + 2 + (k - 3) else (k - 3) - L₂.length)
    else
      (c, k)

  have rot_bg_idx_ge3 : ∀ k, IsNonIncBgEdgeIdx X_rot i_rot 1 i.val k →
      3 ≤ k ∧ k - 3 < R_rot.length := by
    intro k hBg
    rcases hBg with ⟨_, hk_lt, h0, h1, h2⟩
    rw [hXrot_getD_i] at hk_lt
    have hk3 : 3 ≤ k := by
      by_contra h
      have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases this with rfl | rfl | rfl
      · exact h0 rfl
      · exact h1 rfl
      · exact h2 rfl
    exact ⟨hk3, by omega⟩

  have case_not_A : ∀ c k, IsNonIncBgEdgeIdx X_rot i_rot 1 c k →
      ¬ isCaseA c k → Disjoint (polyEdgeSeg2D X_rot c k) Δ := by
    intro c k hBg hNotA
    have hc : c = i.val := by
      by_contra hne
      exact hNotA (Or.inl hne)
    subst hc
    obtain ⟨hk3, hj_lt⟩ := rot_bg_idx_ge3 k hBg
    let j := k - 3
    have hk_eq : k = 3 + j := by omega
    have hj_ge : L₂.length + m_idx - 1 ≤ j := by
      by_contra hlt
      exact hNotA (Or.inr ⟨rfl, by omega⟩)
    have hm_pos : 1 ≤ m := by omega
    rw [hk_eq, rot_edge_S j hj_lt]
    by_cases hj_eq : j = L₂.length + m_idx - 1
    · have hS_j : projXY (S.getD j 0) = u_prev := by
        have h1 : S.getD j 0 = L₁.getD (m_idx - 1) 0 := by
          dsimp only [S]
          rw [getD_append_right L₂ _ j (by omega),
            show j - L₂.length = m_idx - 1 by omega,
            getD_append_left L₁ _ (m_idx - 1) (by omega)]
        have h2 : Pi.getD (m_idx - 1) 0 = L₁.getD (m_idx - 1) 0 := by
          rw [show Pi = (L₁ ++ [U, V]) ++ L₂ from hPi,
            getD_append_left _ L₂ (m_idx - 1) (by simp [m_idx]; omega),
            getD_append_left L₁ [U, V] (m_idx - 1) (by omega)]
        dsimp only [u_prev]
        rw [h1, h2]
      have hS_j1 : projXY (S.getD (j + 1) 0) = u := by
        have h1 : S.getD (j + 1) 0 = U := by
          dsimp only [S]
          rw [show j + 1 = L₂.length + m_idx by omega,
            getD_append_right L₂ _ (L₂.length + m_idx) (by omega),
            show L₂.length + m_idx - L₂.length = m_idx by omega,
            getD_append_right L₁ _ m_idx (le_refl _), Nat.sub_self,
            getD_map_range m 0 (by omega), hpts0]
        rw [h1]
      rw [hS_j, hS_j1]
      have hC_m := (hIntPts m hm_pos (by omega)).2.1
      have hC_m1 := (hIntPts (m + 1) (by omega) hm).2.1
      exact hIncU2 (projXY (pts m)) hpm_strip (projXY (pts (m + 1))) hpm1_strip hC_m hC_m1
    · let r := j - (L₂.length + m_idx)
      have hr1_lt : r + 1 < m := by omega
      have hS_j : S.getD j 0 = pts r := by
        dsimp only [S]
        rw [getD_append_right L₂ _ j (by omega),
          getD_append_right L₁ _ (j - L₂.length) (by omega),
          show j - L₂.length - m_idx = r by omega,
          getD_map_range m r (by omega)]
      have hS_j1 : S.getD (j + 1) 0 = pts (r + 1) := by
        dsimp only [S]
        rw [getD_append_right L₂ _ (j + 1) (by omega),
          getD_append_right L₁ _ (j + 1 - L₂.length) (by omega),
          show j + 1 - L₂.length - m_idx = r + 1 by omega,
          getD_map_range m (r + 1) (by omega)]
      rw [hS_j, hS_j1, Set.disjoint_left]
      intro x hx_seg hx_Δ
      have hhit := hPrevSegs_hit r (by omega) x hx_seg hx_Δ
      omega

  have case_A_spec : ∀ c k, IsNonIncBgEdgeIdx X_rot i_rot 1 c k →
      isCaseA c k →
      IsNonIncBgEdgeIdx polys i m_idx (Phi_edge c k).1 (Phi_edge c k).2 ∧
      polyEdgeSeg2D X_rot c k = polyEdgeSeg2D polys (Phi_edge c k).1 (Phi_edge c k).2 := by
    intro c k hBg hA
    by_cases hc : c = i.val
    · subst hc
      obtain ⟨hk3, hj_lt⟩ := rot_bg_idx_ge3 k hBg
      let j := k - 3
      have hk_eq : k = 3 + j := by omega
      have hj_A : j < L₂.length + m_idx - 1 := by
        rcases hA with hne | ⟨_, h⟩
        · exact absurd rfl hne
        · exact h
      by_cases hjL2 : j < L₂.length
      · have hPhi : Phi_edge i.val k = (i.val, m_idx + 2 + j) := by
          simp [Phi_edge, j, hjL2]
        rw [hPhi]
        let r' := m_idx + 2 + j
        refine ⟨⟨i.isLt, by rw [hPolys_getD_i]; omega,
          fun h => by have := Prod.mk.inj h; omega,
          fun h => by have := Prod.mk.inj h; omega,
          fun h => by have := Prod.mk.inj h; omega⟩, ?_⟩
        rw [hk_eq, rot_edge_S j hj_lt]
        dsimp only [polyEdgeSeg2D]
        rw [hPolys_getD_i]
        have hStart : S.getD j 0 = Pi.getD r' 0 := by
          have h1 : S.getD j 0 = L₂.getD j 0 := getD_append_left L₂ _ j hjL2
          have h2 : Pi.getD r' 0 = L₂.getD j 0 := by
            rw [show Pi = (L₁ ++ [U, V]) ++ L₂ from hPi,
              getD_append_right (L₁ ++ [U, V]) L₂ r' (by simp [m_idx, r']),
              show r' - (L₁ ++ [U, V]).length = j by simp [m_idx, r']]
          rw [h1, h2]
        have hEnd : S.getD (j + 1) 0 = Pi.getD ((r' + 1) % Pi.length) 0 := by
          by_cases hj1 : j + 1 < L₂.length
          · have hmod : (r' + 1) % Pi.length = m_idx + 2 + (j + 1) :=
              Nat.mod_eq_of_lt (by omega)
            have h1 : S.getD (j + 1) 0 = L₂.getD (j + 1) 0 := getD_append_left L₂ _ (j + 1) hj1
            have h2 : Pi.getD (m_idx + 2 + (j + 1)) 0 = L₂.getD (j + 1) 0 := by
              rw [show Pi = (L₁ ++ [U, V]) ++ L₂ from hPi,
                getD_append_right (L₁ ++ [U, V]) L₂ (m_idx + 2 + (j + 1)) (by simp [m_idx]),
                show m_idx + 2 + (j + 1) - (L₁ ++ [U, V]).length = j + 1 by simp [m_idx]]
            rw [hmod, h1, h2]
          · have hj_eq : j + 1 = L₂.length := by omega
            have hmod : (r' + 1) % Pi.length = 0 := by
              have : r' + 1 = Pi.length := by omega
              rw [this, Nat.mod_self]
            have h1 : S.getD (j + 1) 0 = L₁.getD 0 0 := by
              dsimp only [S]
              rw [hj_eq, getD_append_right L₂ _ L₂.length (le_refl _), Nat.sub_self,
                getD_append_left L₁ _ 0 (by omega)]
            have h2 : Pi.getD 0 0 = L₁.getD 0 0 := by
              rw [show Pi = (L₁ ++ [U, V]) ++ L₂ from hPi,
                getD_append_left _ L₂ 0 (by simp),
                getD_append_left L₁ [U, V] 0 (by omega)]
            rw [hmod, h1, h2]
        rw [hStart, hEnd]
      · have hPhi : Phi_edge i.val k = (i.val, j - L₂.length) := by
          simp [Phi_edge, j, hjL2]
        rw [hPhi]
        let r' := j - L₂.length
        have hr'_lt : r' + 1 < m_idx := by omega
        refine ⟨⟨i.isLt, by rw [hPolys_getD_i]; omega,
          fun h => by have := Prod.mk.inj h; omega,
          fun h => by have := Prod.mk.inj h; omega,
          fun h => by have := Prod.mk.inj h; omega⟩, ?_⟩
        rw [hk_eq, rot_edge_S j hj_lt]
        dsimp only [polyEdgeSeg2D]
        rw [hPolys_getD_i]
        have hStart : S.getD j 0 = Pi.getD r' 0 := by
          have h1 : S.getD j 0 = L₁.getD r' 0 := by
            dsimp only [S]
            rw [getD_append_right L₂ _ j (by omega), getD_append_left L₁ _ r' (by omega)]
          have h2 : Pi.getD r' 0 = L₁.getD r' 0 := by
            rw [show Pi = (L₁ ++ [U, V]) ++ L₂ from hPi,
              getD_append_left _ L₂ r' (by simp [m_idx]; omega),
              getD_append_left L₁ [U, V] r' (by omega)]
          rw [h1, h2]
        have hEnd : S.getD (j + 1) 0 = Pi.getD ((r' + 1) % Pi.length) 0 := by
          have hmod : (r' + 1) % Pi.length = r' + 1 := Nat.mod_eq_of_lt (by omega)
          have h1 : S.getD (j + 1) 0 = L₁.getD (r' + 1) 0 := by
            dsimp only [S]
            rw [getD_append_right L₂ _ (j + 1) (by omega),
              show j + 1 - L₂.length = r' + 1 by omega,
              getD_append_left L₁ _ (r' + 1) hr'_lt]
          have h2 : Pi.getD (r' + 1) 0 = L₁.getD (r' + 1) 0 := by
            rw [show Pi = (L₁ ++ [U, V]) ++ L₂ from hPi,
              getD_append_left _ L₂ (r' + 1) (by simp [m_idx]; omega),
              getD_append_left L₁ [U, V] (r' + 1) hr'_lt]
          rw [hmod, h1, h2]
        rw [hStart, hEnd]
    · have hPhi : Phi_edge c k = (c, k) := by simp [Phi_edge, hc]
      rw [hPhi]
      have hc_polys : c < polys.length := by simpa [hXrot_len] using hBg.1
      have hk_polys : k < (polys.getD c []).length := by
        rw [← hXrot_getD_ne c hc_polys hc]
        exact hBg.2.1
      refine ⟨⟨hc_polys, hk_polys,
        fun h => hc (Prod.mk.inj h).1,
        fun h => hc (Prod.mk.inj h).1,
        fun h => hc (Prod.mk.inj h).1⟩, ?_⟩
      dsimp only [polyEdgeSeg2D]
      rw [hXrot_getD_ne c hc_polys hc]

  have case_A_inj : ∀ c₁ k₁ c₂ k₂,
      IsNonIncBgEdgeIdx X_rot i_rot 1 c₁ k₁ →
      IsNonIncBgEdgeIdx X_rot i_rot 1 c₂ k₂ →
      isCaseA c₁ k₁ → isCaseA c₂ k₂ →
      Phi_edge c₁ k₁ = Phi_edge c₂ k₂ → (c₁, k₁) = (c₂, k₂) := by
    intro c₁ k₁ c₂ k₂ hBg₁ hBg₂ hA₁ hA₂ heq
    by_cases hc₁ : c₁ = i.val <;> by_cases hc₂ : c₂ = i.val
    · subst hc₁
      rw [hc₂] at hBg₂ hA₂ heq ⊢
      obtain ⟨hk₁, _⟩ := rot_bg_idx_ge3 k₁ hBg₁
      obtain ⟨hk₂, _⟩ := rot_bg_idx_ge3 k₂ hBg₂
      have hj₁ : k₁ - 3 < L₂.length + m_idx - 1 := by
        rcases hA₁ with hne | ⟨_, h⟩
        · exact absurd rfl hne
        · exact h
      have hj₂ : k₂ - 3 < L₂.length + m_idx - 1 := by
        rcases hA₂ with hne | ⟨_, h⟩
        · exact absurd rfl hne
        · exact h
      dsimp only [Phi_edge] at heq
      simp only [↓reduceIte, Prod.mk.injEq, true_and] at heq
      by_cases hL₁' : k₁ - 3 < L₂.length <;> by_cases hL₂' : k₂ - 3 < L₂.length <;>
        simp only [hL₁', hL₂', ↓reduceIte] at heq <;>
        exact Prod.ext rfl (by omega)
    · exfalso
      dsimp only [Phi_edge] at heq
      simp only [hc₁, hc₂, ↓reduceIte, Prod.mk.injEq] at heq
      exact hc₂ heq.1.symm
    · exfalso
      dsimp only [Phi_edge] at heq
      simp only [hc₁, hc₂, ↓reduceIte, Prod.mk.injEq] at heq
      exact heq.1
    · dsimp only [Phi_edge] at heq
      simp only [hc₁, hc₂, ↓reduceIte] at heq
      exact heq

  have hChords : ∀ c k, IsNonIncBgEdgeIdx X_rot i_rot [W_prev].length c k →
      (polyEdgeSeg2D X_rot c k ∩ Δ).Nonempty →
      (polyEdgeSeg2D X_rot c k ∩ openSegment ℝ (projXY (pts m)) (projXY V)).Nonempty ∧
      (polyEdgeSeg2D X_rot c k ∩
        (openSegment ℝ (projXY (pts m)) (projXY (pts (m + 1))) ∪
         openSegment ℝ (projXY (pts (m + 1))) (projXY V))).Nonempty := by
    intro c k hBg hne
    by_cases hA : isCaseA c k
    · obtain ⟨hBg', hSeg_eq⟩ := case_A_spec c k hBg hA
      rcases hStrip_edges (Phi_edge c k).1 (Phi_edge c k).2 hBg' with hDisj | hCross
      · exfalso
        have hDisj' : Disjoint (polyEdgeSeg2D X_rot c k) Δ := by
          rw [hSeg_eq]
          exact hDisj.mono_right hΔ_base
        obtain ⟨x, hx1, hx2⟩ := hne
        exact Set.disjoint_left.mp hDisj' hx1 hx2
      · rcases hCross with ⟨s_E, hs_E, κ_E, hκ_E, hAff, hSpan⟩
        rw [← hSeg_eq] at hAff hSpan
        exact hCross_m (polyEdgeSeg2D X_rot c k) s_E κ_E hs_E hκ_E hAff hSpan hne
    · exfalso
      have hDisj := case_not_A c k hBg hA
      obtain ⟨x, hx1, hx2⟩ := hne
      exact Set.disjoint_left.mp hDisj hx1 hx2

  have hPairDisj : ∀ c₁ k₁ c₂ k₂,
      IsNonIncBgEdgeIdx X_rot i_rot [W_prev].length c₁ k₁ →
      IsNonIncBgEdgeIdx X_rot i_rot [W_prev].length c₂ k₂ →
      (c₁, k₁) ≠ (c₂, k₂) →
      Disjoint (polyEdgeSeg2D X_rot c₁ k₁ ∩ Δ) (polyEdgeSeg2D X_rot c₂ k₂ ∩ Δ) := by
    intro c₁ k₁ c₂ k₂ hBg₁ hBg₂ hne
    by_cases hA₁ : isCaseA c₁ k₁
    · by_cases hA₂ : isCaseA c₂ k₂
      · obtain ⟨hBg₁', hSeg₁⟩ := case_A_spec c₁ k₁ hBg₁ hA₁
        obtain ⟨hBg₂', hSeg₂⟩ := case_A_spec c₂ k₂ hBg₂ hA₂
        have hne' : Phi_edge c₁ k₁ ≠ Phi_edge c₂ k₂ :=
          fun h => hne (case_A_inj c₁ k₁ c₂ k₂ hBg₁ hBg₂ hA₁ hA₂ h)
        have hDisj_base := hStrip_disj
          (Phi_edge c₁ k₁).1 (Phi_edge c₁ k₁).2
          (Phi_edge c₂ k₂).1 (Phi_edge c₂ k₂).2 hBg₁' hBg₂' hne'
        rw [hSeg₁, hSeg₂]
        exact hDisj_base.mono
          (Set.inter_subset_inter_right _ hΔ_base)
          (Set.inter_subset_inter_right _ hΔ_base)
      · have hDisj₂ := case_not_A c₂ k₂ hBg₂ hA₂
        rw [Set.disjoint_left]
        intro x _ hx₂
        exact Set.disjoint_left.mp hDisj₂ hx₂.1 hx₂.2
    · have hDisj₁ := case_not_A c₁ k₁ hBg₁ hA₁
      rw [Set.disjoint_left]
      intro x hx₁ _
      exact Set.disjoint_left.mp hDisj₁ hx₁.1 hx₁.2

  exact AtomicRegularStep.preservingTri i_rot [W_prev] (pts m) (pts (m + 1)) V R_rot
    hCom hPrev hNext (Or.inl ⟨hNoVert, hChords, hPairDisj⟩)


theorem monotone_sliver_chain_regular_and_step : ∀ (polys : List (List R3)) (i : Fin polys.length)
      (L₁ : List R3) (U W V : R3) (L₂ : List R3) (K : ℕ)
      (τ_base M_slope : ℝ) (S_cross : Set ℝ)
      (t : ℕ → ℝ) (μ η : ℝ) (pts : ℕ → R3),
      IsRegularPolygonalLink polys →
      1 ≤ L₁.length →
      3 ≤ K →
      polys[i.val]'i.isLt = L₁ ++ [U, V] ++ L₂ →
      det2XY U W V ≠ 0 →
      plPolyImage (polys[i.val]'i.isLt) ∩ convexHull ℝ ({U, W, V} : Set R3) = segment ℝ U V →
      (∀ j : Fin polys.length, j ≠ i →
        Disjoint (plPolyImage (polys[j.val]'j.isLt)) (convexHull ℝ ({U, W, V} : Set R3))) →
      (∀ c : Fin polys.length, c ≠ i →
        let Pc := polys[c.val]'c.isLt
        let a := projXY (Pc.getD 0 0)
        let b := projXY (Pc.getD 1 0)
        ((a.1 + b.1) / 2, (a.2 + b.2) / 2) ∉
          sliverStrip2D (projXY U) (projXY W) (projXY V) (2 * η)) →
      SliverStripClearSpec polys i L₁ U W V K τ_base M_slope S_cross →
      ValidSliverPts polys i L₁ U W V K τ_base M_slope S_cross t μ η pts →
      (∀ m : ℕ, m < K → IsRegularPolygonalLink (sliverChainLink polys i L₁ L₂ V pts m)) ∧
      (∀ m : ℕ, m + 1 < K →
        ∀ (Pre₀ : List R3) (W_prev : R3),
          L₁ ++ (List.range m).map pts = Pre₀ ++ [W_prev] →
          let X_rot := polys.set i.val ([W_prev, pts m, V] ++ (L₂ ++ Pre₀))
          let Y_rot := polys.set i.val ([W_prev, pts m, pts (m + 1), V] ++ (L₂ ++ Pre₀))
          IsRegularPolygonalLink X_rot →
          IsRegularPolygonalLink Y_rot →
          (∀ j : Fin polys.length,
            plPolyImage (X_rot[j.val]'(Nat.lt_of_lt_of_eq j.isLt List.length_set.symm)) =
              plPolyImage
                ((sliverChainLink polys i L₁ L₂ V pts m)[j.val]'(Nat.lt_of_lt_of_eq j.isLt List.length_set.symm))) →
          AtomicRegularStep X_rot Y_rot) :=
by
  intro polys i L₁ U W V L₂ K τ_base M_slope S_cross t μ η pts
    hReg hL₁ hK hPi hDet hInt hDisj hMid hStrip hValid

  set u := projXY U
  set w := projXY W
  set v := projXY V

  have hDet2D : det2D (w - u) (v - u) ≠ 0 := hDet

  have hS_sub : S_cross ⊆ Set.Ioo (0 : ℝ) 1 := hStrip.2.2.2.1
  have hStrip_vert : ∀ c < polys.length, ∀ k < (polys.getD c []).length,
      (c, k) ≠ (i.val, L₁.length) → (c, k) ≠ (i.val, L₁.length + 1) →
      projXY ((polys.getD c []).getD k 0) ∉ sliverStrip2D u w v τ_base :=
    hStrip.2.2.2.2.1

  rcases hValid with
    ⟨hpts0, hptsK, ht0, htK, hμ_pos, hη_pos, h2η_base, h2η_slope,
      hGap, _, hIntPts, hSlopeMono, hChordsPts⟩

  have projXY_add : ∀ x y : R3, projXY (x + y) = projXY x + projXY y := by
    intro x y
    ext <;> simp [projXY]

  have projXY_smul : ∀ (a : ℝ) (x : R3), projXY (a • x) = a • projXY x := by
    intro a x
    ext <;> simp [projXY]

  have projXY_mem_triHull : ∀ x ∈ convexHull ℝ ({U, W, V} : Set R3),
      projXY x ∈ triHull2D (u, w, v) := by
    have hConv : Convex ℝ {x : R3 | projXY x ∈ triHull2D (u, w, v)} := by
      intro x hx y hy a b ha hb hab
      simp only [Set.mem_setOf_eq] at hx hy ⊢
      rw [projXY_add, projXY_smul, projXY_smul]
      exact (convex_convexHull ℝ ({u, w, v} : Set (ℝ × ℝ))) hx hy ha hb hab
    have hSub : ({U, W, V} : Set R3) ⊆ {x : R3 | projXY x ∈ triHull2D (u, w, v)} := by
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact subset_convexHull ℝ ({u, w, v} : Set (ℝ × ℝ)) (by simp [u])
      · exact subset_convexHull ℝ ({u, w, v} : Set (ℝ × ℝ)) (by simp [w])
      · exact subset_convexHull ℝ ({u, w, v} : Set (ℝ × ℝ)) (by simp [v])
    exact fun x hx => convexHull_min hSub hConv hx

  have hbB_u : baryCoordB u w v u = 0 := by
    have hnum : det2D (u - u) (v - u) = 0 := by
      dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]
      ring
    unfold baryCoordB
    rw [hnum, zero_div]

  have hbC_u : baryCoordC u w v u = 0 := by
    have hnum : det2D (w - u) (u - u) = 0 := by
      dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]
      ring
    unfold baryCoordC
    rw [hnum, zero_div]

  have hbB_v : baryCoordB u w v v = 0 := by
    have hnum : det2D (v - u) (v - u) = 0 := by
      dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]
      ring
    unfold baryCoordB
    rw [hnum, zero_div]

  have hbC_v : baryCoordC u w v v = 1 := by
    unfold baryCoordC
    exact div_self hDet2D

  have set_self_eq : ∀ (A : List (List R3)) (k : ℕ) (hk : k < A.length) (x : List R3),
      A[k]'hk = x → A.set k x = A := by
    intro A k hk x hx
    apply List.ext_getElem (by simp)
    intro n hn₁ hn₂
    by_cases hkn : k = n
    · subst hkn; simpa using hx.symm
    · simp [hkn]

  have hChain0_eq : sliverChainLink polys i L₁ L₂ V pts 0 = polys := by
    dsimp only [sliverChainLink]
    have hmap1 : (List.range 1).map pts ++ [V] = [U, V] := by simp [hpts0]
    have hcomp0 : L₁ ++ (List.range 1).map pts ++ [V] ++ L₂ = L₁ ++ [U, V] ++ L₂ := by
      rw [List.append_assoc L₁ ((List.range 1).map pts) [V], hmap1]
    rw [hcomp0]
    exact set_self_eq polys i.val i.isLt _ hPi

  have hChainPos : ∀ m : ℕ, 1 ≤ m → m < K →
      IsRegularPolygonalLink (sliverChainLink polys i L₁ L₂ V pts m) ∧
      (∀ x ∈ plPolyImage (L₁ ++ (List.range (m + 1)).map pts ++ [V] ++ L₂),
        x ∈ convexHull ℝ ({U, W, V} : Set R3) →
        ∃ r ≤ m, x ∈ segment ℝ (pts r) (if r < m then pts (r + 1) else V)) := by
    intro m hm1 hmK
    set C_m : List R3 := (List.range (m + 1)).map pts ++ [V]
    have hCm_len : C_m.length = m + 2 := by simp [C_m]
    have hCm_ge3 : 3 ≤ C_m.length := by omega
    have hComp_eq : L₁ ++ (List.range (m + 1)).map pts ++ [V] ++ L₂ = L₁ ++ C_m ++ L₂ := by
      simp [C_m, List.append_assoc]
    have hLink_eq : sliverChainLink polys i L₁ L₂ V pts m = polys.set i.val (L₁ ++ C_m ++ L₂) := by
      dsimp only [sliverChainLink]
      rw [hComp_eq]
    have hCm_get : ∀ (r : ℕ) (hr : r < C_m.length),
        C_m[r]'hr = pts (if r ≤ m then r else K) := by
      intro r hr
      by_cases hrm : r ≤ m
      · have hlt : r < ((List.range (m + 1)).map pts).length := by simp; omega
        rw [if_pos hrm]
        dsimp only [C_m]
        rw [List.getElem_append_left hlt]
        simp
      · have hge : ((List.range (m + 1)).map pts).length ≤ r := by simp; omega
        have hsub : r - ((List.range (m + 1)).map pts).length = 0 := by
          have h1 : ((List.range (m + 1)).map pts).length = m + 1 := by simp
          omega
        rw [if_neg hrm, hptsK]
        dsimp only [C_m]
        rw [List.getElem_append_right hge]
        simp [hsub]
    have hCm_0 : ∀ h0 : 0 < C_m.length, C_m[0]'h0 = U := by
      intro h0
      rw [hCm_get 0 h0, if_pos (Nat.zero_le m), hpts0]
    have hCm_last : ∀ hlast : C_m.length - 1 < C_m.length, C_m[C_m.length - 1]'hlast = V := by
      intro hlast
      rw [hCm_get _ hlast, if_neg (by omega : ¬ (C_m.length - 1 ≤ m)), hptsK]
    have hCm_conv : ∀ r : Fin C_m.length, C_m[r.val]'r.isLt ∈ convexHull ℝ ({U, W, V} : Set R3) := by
      intro r
      rw [hCm_get r.val r.isLt]
      by_cases hrm : r.val ≤ m
      · rw [if_pos hrm]
        rcases Nat.eq_zero_or_pos r.val with hr0 | hr_pos
        · rw [hr0, hpts0]
          exact subset_convexHull ℝ _ (by simp)
        · exact (hIntPts r.val hr_pos (by omega)).2.1
      · rw [if_neg hrm, hptsK]
        exact subset_convexHull ℝ _ (by simp)
    have hCm_strip : ∀ r : Fin C_m.length,
        projXY (C_m[r.val]'r.isLt) ∈ sliverStrip2D u w v τ_base := by
      intro r
      refine ⟨projXY_mem_triHull _ (hCm_conv r), ?_⟩
      rw [hCm_get r.val r.isLt]
      by_cases hrm : r.val ≤ m
      · rw [if_pos hrm]
        rcases Nat.eq_zero_or_pos r.val with hr0 | hr_pos
        · rw [hr0, hpts0]
          change baryCoordB u w v u ≤ τ_base
          rw [hbB_u]
          linarith
        · obtain ⟨_, _, _, _, _, _, hpk_b_ioo, _⟩ := hIntPts r.val hr_pos (by omega)
          have hb_hi := hpk_b_ioo.2
          linarith
      · rw [if_neg hrm, hptsK]
        change baryCoordB u w v v ≤ τ_base
        rw [hbB_v]
        linarith
    have hCm_bB_pos : ∀ (r : ℕ) (hr : r + 1 < C_m.length), 1 ≤ r →
        0 < baryCoordB u w v (projXY (C_m[r]'(Nat.lt_of_succ_lt hr))) := by
      intro r hr hr1
      have hrm : r ≤ m := by omega
      rw [hCm_get r (Nat.lt_of_succ_lt hr), if_pos hrm]
      obtain ⟨_, _, _, _, _, _, hpk_b_ioo, _⟩ := hIntPts r hr1 (by omega)
      exact hpk_b_ioo.1
    have hCm_clrPt : ∀ (r : ℕ) (hr : r + 1 < C_m.length), 1 ≤ r →
        IsBgClearPt2D polys i L₁.length u (projXY (C_m[r]'(Nat.lt_of_succ_lt hr))) := by
      intro r hr hr1
      have hrm : r ≤ m := by omega
      rw [hCm_get r (Nat.lt_of_succ_lt hr), if_pos hrm]
      obtain ⟨_, _, _, _, _, _, _, hpk_clr⟩ := hIntPts r hr1 (by omega)
      exact hpk_clr
    have hCm_c_mono : ∀ (r : ℕ) (hr : r + 1 < C_m.length),
        baryCoordC u w v (projXY (C_m[r]'(Nat.lt_of_succ_lt hr))) <
          baryCoordC u w v (projXY (C_m[r + 1]'hr)) := by
      intro r hr
      have hrm : r ≤ m := by omega
      have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
      have h80K_pos : (0 : ℝ) < 1 / (80 * (K : ℝ)) := by positivity
      have h39_pos : (0 : ℝ) < 39 / (80 * (K : ℝ)) := by positivity
      rcases Nat.eq_zero_or_pos r with rfl | hr_pos
      · rw [hCm_get 0 (Nat.lt_of_succ_lt hr), if_pos (Nat.zero_le m), hpts0,
            hCm_get 1 hr, if_pos hm1]
        change baryCoordC u w v u < baryCoordC u w v (projXY (pts 1))
        rw [hbC_u]
        have hp1_c_lo : 39 / (80 * (K : ℝ)) ≤ baryCoordC u w v (projXY (pts 1)) :=
          (hIntPts 1 le_rfl (by omega)).2.2.2.2.1
        linarith
      · rcases lt_or_eq_of_le hrm with hlt_m | rfl
        · rw [hCm_get r (Nat.lt_of_succ_lt hr), if_pos hrm,
              hCm_get (r + 1) hr, if_pos (by omega : r + 1 ≤ m)]
          have h1_ct : |baryCoordC u w v (projXY (pts r)) - t r| < 1 / (80 * (K : ℝ)) :=
            lt_of_lt_of_le (hIntPts r hr_pos (by omega)).2.2.1 (min_le_left _ _)
          have h1_tk : |t r - (r : ℝ) / (K : ℝ)| < 1 / (80 * (K : ℝ)) :=
            (hIntPts r hr_pos (by omega)).2.2.2.1
          have h2_ct : |baryCoordC u w v (projXY (pts (r + 1))) - t (r + 1)| < 1 / (80 * (K : ℝ)) :=
            lt_of_lt_of_le (hIntPts (r + 1) (by omega) (by omega)).2.2.1 (min_le_left _ _)
          have h2_tk : |t (r + 1) - ((r + 1 : ℕ) : ℝ) / (K : ℝ)| < 1 / (80 * (K : ℝ)) :=
            (hIntPts (r + 1) (by omega) (by omega)).2.2.2.1
          have h1_hi := (abs_lt.mp h1_ct).2
          have h1_thi := (abs_lt.mp h1_tk).2
          have h2_lo := (abs_lt.mp h2_ct).1
          have h2_tlo := (abs_lt.mp h2_tk).1
          have h_step : ((r + 1 : ℕ) : ℝ) / (K : ℝ) - (r : ℝ) / (K : ℝ) =
              80 * (1 / (80 * (K : ℝ))) := by
            have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'
            push_cast
            field_simp [hK_ne]
            ring
          linarith
        · rw [hCm_get r (Nat.lt_of_succ_lt hr), if_pos le_rfl,
              hCm_get (r + 1) hr, if_neg (by omega : ¬ (r + 1 ≤ r)), hptsK]
          change baryCoordC u w v (projXY (pts r)) < baryCoordC u w v v
          rw [hbC_v]
          have hpr_a_lo : 39 / (80 * (K : ℝ)) ≤ baryCoordA u w v (projXY (pts r)) :=
            (hIntPts r hr_pos hmK).2.2.2.2.2.1
          have hb_pos : 0 < baryCoordB u w v (projXY (pts r)) :=
            (hIntPts r hr_pos hmK).2.2.2.2.2.2.1.1
          dsimp only [baryCoordA] at hpr_a_lo
          linarith
    have hCm_chords : ∀ (r : ℕ) (hr : r + 1 < C_m.length),
        IsBgClearChord2D polys i L₁.length u
          (projXY (C_m[r]'(Nat.lt_of_succ_lt hr))) (projXY (C_m[r + 1]'hr)) := by
      intro r hr
      have h_lt_c := hCm_c_mono r hr
      have hne_xy : projXY (C_m[r]'(Nat.lt_of_succ_lt hr)) ≠ projXY (C_m[r + 1]'hr) := by
        intro heq
        rw [heq] at h_lt_c
        exact lt_irrefl _ h_lt_c
      let j₁ := if r ≤ m then r else K
      let j₂ := if r + 1 ≤ m then r + 1 else K
      have hj₁_eq : C_m[r]'(Nat.lt_of_succ_lt hr) = pts j₁ := hCm_get r (Nat.lt_of_succ_lt hr)
      have hj₂_eq : C_m[r + 1]'hr = pts j₂ := hCm_get (r + 1) hr
      rw [hj₁_eq, hj₂_eq] at hne_xy ⊢
      have hj₁_le : j₁ ≤ K := by dsimp [j₁]; split_ifs <;> omega
      have hj₂_le : j₂ ≤ K := by dsimp [j₂]; split_ifs <;> omega
      have hint_or : (1 ≤ j₁ ∧ j₁ < K) ∨ (1 ≤ j₂ ∧ j₂ < K) := by
        rcases Nat.eq_zero_or_pos r with rfl | hr_pos
        · right
          dsimp [j₂]
          rw [if_pos (by omega : 0 + 1 ≤ m)]
          exact ⟨le_rfl, by omega⟩
        · left
          dsimp [j₁]
          rw [if_pos (by omega : r ≤ m)]
          exact ⟨hr_pos, by omega⟩
      exact hChordsPts j₁ hj₁_le j₂ hj₂_le hint_or hne_xy
    obtain ⟨hEmb_m, hSeg_m⟩ :=
      monotone_bary_chain_embedded polys i L₁ U W V L₂ C_m
        hReg.1 hL₁ hCm_ge3 hPi hDet hInt hDisj
        hCm_0 hCm_last hCm_conv hCm_bB_pos hCm_c_mono
    have hReg_m : IsRegularPolygonalLink (polys.set i.val (L₁ ++ C_m ++ L₂)) :=
      monotone_bary_chain_regular polys i L₁ U W V L₂ C_m τ_base
        hReg hL₁ hCm_ge3 hPi hDet hStrip_vert hEmb_m
        hCm_0 hCm_last hCm_strip hCm_c_mono hCm_clrPt hCm_chords
    refine ⟨hLink_eq ▸ hReg_m, ?_⟩
    intro x hx_img hx_conv
    rw [hComp_eq] at hx_img
    obtain ⟨r, hr, hxr⟩ := hSeg_m x hx_img hx_conv
    have hrm : r ≤ m := by omega
    refine ⟨r, hrm, ?_⟩
    rw [hCm_get r (Nat.lt_of_succ_lt hr), if_pos hrm, hCm_get (r + 1) hr] at hxr
    by_cases hlt : r < m
    · rw [if_pos (by omega : r + 1 ≤ m)] at hxr
      rwa [if_pos hlt]
    · rw [if_neg (by omega : ¬ (r + 1 ≤ m)), hptsK] at hxr
      rwa [if_neg hlt]

  constructor
  · intro m hmK
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · rw [hChain0_eq]
      exact hReg
    · exact (hChainPos m hm_pos hmK).1
  · intro m hm1 Pre₀ W_prev hPre_eq X_rot Y_rot hReg_Xrot hReg_Yrot hImg_Xrot
    have hp_props : ∀ k : ℕ, 1 ≤ k → k < K →
        projXY (pts k) ∈ triHull2D (u, w, v) ∧
        |baryCoordC u w v (projXY (pts k)) - t k| < min (1 / (80 * (K : ℝ))) (μ / 4) ∧
        |t k - (k : ℝ) / (K : ℝ)| < 1 / (80 * (K : ℝ)) ∧
        39 / (80 * (K : ℝ)) ≤ baryCoordC u w v (projXY (pts k)) ∧
        39 / (80 * (K : ℝ)) ≤ baryCoordA u w v (projXY (pts k)) ∧
        baryCoordB u w v (projXY (pts k)) ∈ Set.Ioo (0 : ℝ) η := by
      intro k hk1 hkK
      obtain ⟨_, hpk_conv, hpk_ct, htk_kK, hpk_c_lo, hpk_a_lo, hpk_b_ioo, _⟩ :=
        hIntPts k hk1 hkK
      exact ⟨projXY_mem_triHull _ hpk_conv, hpk_ct, htk_kK, hpk_c_lo, hpk_a_lo, hpk_b_ioo⟩
    obtain ⟨hDet_m, hΔ_sub2η, h2η_subBase, hPrevPts_out, hPrevSegs_hit, hCross_m⟩ :=
      sliver_subtriangle_2d_geometry u w v K τ_base M_slope S_cross t μ η
        (fun k => projXY (pts k))
        hK hDet2D hS_sub
        (congrArg projXY hpts0) (congrArg projXY hptsK)
        ht0 htK hμ_pos hη_pos h2η_base h2η_slope hGap hp_props hSlopeMono m hm1
    have hpts_bary : ∀ k : ℕ, 1 ≤ k → k < K →
        pts k ∈ convexHull ℝ ({U, W, V} : Set R3) ∧
        39 / (80 * (K : ℝ)) ≤ baryCoordC u w v (projXY (pts k)) ∧
        39 / (80 * (K : ℝ)) ≤ baryCoordA u w v (projXY (pts k)) ∧
        0 < baryCoordB u w v (projXY (pts k)) := by
      intro k hk1 hkK
      obtain ⟨_, hpk_conv, _, _, hpk_c_lo, hpk_a_lo, hpk_b_ioo, _⟩ := hIntPts k hk1 hkK
      exact ⟨hpk_conv, hpk_c_lo, hpk_a_lo, hpk_b_ioo.1⟩
    have hChain3D : ∀ x ∈ plPolyImage (X_rot[i.val]'(Nat.lt_of_lt_of_eq i.isLt List.length_set.symm)),
        x ∈ convexHull ℝ ({U, W, V} : Set R3) →
        ∃ r ≤ m, x ∈ segment ℝ (pts r) (if r < m then pts (r + 1) else V) := by
      intro x hx_img hx_conv
      rw [hImg_Xrot i] at hx_img
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · have hget0 :
            (sliverChainLink polys i L₁ L₂ V pts 0)[i.val]'(Nat.lt_of_lt_of_eq i.isLt List.length_set.symm) =
              polys[i.val]'i.isLt := by
          simp [hChain0_eq]
        rw [hget0] at hx_img
        have hx_seg : x ∈ segment ℝ U V := by
          rw [← hInt]
          exact ⟨hx_img, hx_conv⟩
        refine ⟨0, le_rfl, ?_⟩
        simpa [hpts0] using hx_seg
      · have hgetm :
            (sliverChainLink polys i L₁ L₂ V pts m)[i.val]'(Nat.lt_of_lt_of_eq i.isLt List.length_set.symm) =
              L₁ ++ (List.range (m + 1)).map pts ++ [V] ++ L₂ := by
          simp [sliverChainLink]
        rw [hgetm] at hx_img
        exact (hChainPos m hm_pos (Nat.lt_of_succ_lt hm1)).2 x hx_img hx_conv
    exact rotated_sliver_step_preserving_tri polys i L₁ U W V L₂ K
      τ_base M_slope S_cross η pts m Pre₀ W_prev
      hL₁ hK hm1 hPi hDet hDisj hMid hStrip hpts0 hpts_bary hPre_eq
      hReg_Xrot hReg_Yrot hChain3D
      hDet_m hΔ_sub2η h2η_subBase hPrevPts_out hPrevSegs_hit hCross_m


theorem parabolic_edge_subdivision : ∀ (polys polys₀ : List (List R3))
      (i : Fin polys.length) (i₀ : Fin polys₀.length)
      (m₀ K : ℕ) (L₁ : List R3) (U W V : R3) (L₂ : List R3)
      (bPt : ℝ × ℝ) (anchorPts : Set (ℝ × ℝ)) (η_max : ℝ),
      IsRegularPolygonalLink polys →
      IsRegularPolygonalLink polys₀ →
      1 ≤ L₁.length →
      1 ≤ m₀ →
      3 ≤ K →
      0 < η_max →
      anchorPts.Finite →
      (∀ c : Fin polys.length, c ≠ i → ¬ AllMidpointsCollinear (polys[c.val]'c.isLt)) →
      polys[i.val]'i.isLt = L₁ ++ [U, V] ++ L₂ →
      det2XY U W V ≠ 0 →
      plPolyImage (polys[i.val]'i.isLt) ∩ convexHull ℝ ({U, W, V} : Set R3) = segment ℝ U V →
      (∀ j : Fin polys.length, j ≠ i →
        Disjoint (plPolyImage (polys[j.val]'j.isLt)) (convexHull ℝ ({U, W, V} : Set R3))) →
      ∃ pts : ℕ → R3,
        pts 0 = U ∧ pts K = V ∧
        (∀ k : ℕ, 1 ≤ k → k < K →
          pts k ∈ convexHull ℝ ({U, W, V} : Set R3) ∧
          |baryCoordC (projXY U) (projXY W) (projXY V) (projXY (pts k)) - (k : ℝ) / (K : ℝ)| <
            1 / (40 * (K : ℝ)) ∧
          baryCoordB (projXY U) (projXY W) (projXY V) (projXY (pts k)) ∈ Set.Ioo (0 : ℝ) η_max ∧
          projXY (pts k) ∉ anchorPts ∧
          IsBgClearPt2D polys₀ i₀ m₀ bPt (projXY (pts k)) ∧
          (∀ q : ℝ × ℝ, (q ∈ anchorPts ∨ ∃ j ≤ K, q = projXY (pts j)) →
            q ≠ projXY (pts k) →
            IsBgClearChord2D polys₀ i₀ m₀ bPt q (projXY (pts k)) ∧
            IsBgClearChord2D polys₀ i₀ m₀ bPt (projXY (pts k)) q)) ∧
        IsRegularPolygonalLink (polys.set i.val (L₁ ++ (List.range (K + 1)).map pts ++ L₂)) ∧
        Relation.ReflTransGen SymAtomicRegularStep polys
          (polys.set i.val (L₁ ++ (List.range (K + 1)).map pts ++ L₂)) :=
by
  intro polys polys₀ i i₀ m₀ K L₁ U W V L₂ bPt anchorPts η_max
    hReg hReg₀ hL₁ _hm₀ hK hη_max hAnchor_fin hNoCol hPi hDet hInt hDisj

  have set_set_same : ∀ (A : List (List R3)) (k : ℕ) (x y : List R3),
      (A.set k x).set k y = A.set k y := by
    intro A k x y
    apply List.ext_getElem (by simp)
    intro n hn₁ hn₂
    by_cases hkn : k = n
    · subst hkn; simp
    · simp [hkn]

  have set_self_eq : ∀ (A : List (List R3)) (k : ℕ) (hk : k < A.length) (x : List R3),
      A[k]'hk = x → A.set k x = A := by
    intro A k hk x hx
    apply List.ext_getElem (by simp)
    intro n hn₁ hn₂
    by_cases hkn : k = n
    · subst hkn; simpa using hx.symm
    · simp [hkn]

  obtain ⟨hShiftTrans, hMidAlign⟩ := cyclic_shift_and_bg_midpoint_align
  obtain ⟨polys_al, hlen_al, τ_mid, hτ_mid_pos, hReg_al, hPi_al_eq, hImg_al,
    hMid_al, hCh_to_al, hRestore⟩ :=
    hMidAlign polys i U W V hReg hDet hNoCol

  let i_al : Fin polys_al.length := ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hlen_al.symm⟩

  have hPi_al : polys_al[i_al.val]'i_al.isLt = L₁ ++ [U, V] ++ L₂ :=
    hPi_al_eq.trans hPi

  have hInt_al :
      plPolyImage (polys_al[i_al.val]'i_al.isLt) ∩ convexHull ℝ ({U, W, V} : Set R3) =
        segment ℝ U V := by
    change plPolyImage (polys_al[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen_al.symm)) ∩
      convexHull ℝ ({U, W, V} : Set R3) = segment ℝ U V
    rw [hImg_al i]
    exact hInt

  have hDisj_al : ∀ j : Fin polys_al.length, j ≠ i_al →
      Disjoint (plPolyImage (polys_al[j.val]'j.isLt)) (convexHull ℝ ({U, W, V} : Set R3)) := by
    intro j hj
    let j₀ : Fin polys.length := ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hlen_al⟩
    have hj₀ : j₀ ≠ i := by
      intro heq
      apply hj
      have hv : j₀.val = i.val := congrArg Fin.val heq
      exact Fin.ext hv
    change Disjoint
      (plPolyImage (polys_al[j₀.val]'(Nat.lt_of_lt_of_eq j₀.isLt hlen_al.symm)))
      (convexHull ℝ ({U, W, V} : Set R3))
    rw [hImg_al j₀]
    exact hDisj j₀ hj₀

  obtain ⟨τ_base, M_slope, S_cross, hStrip⟩ :=
    sliver_strip_clearance_and_crossings polys_al i_al L₁ U W V L₂ K
      hReg_al hL₁ hK hPi_al hDet

  have hτ_base_pos : 0 < τ_base := hStrip.1
  have hM_slope_pos : 0 < M_slope := hStrip.2.1
  have hS_fin : S_cross.Finite := hStrip.2.2.1
  have hS_sub : S_cross ⊆ Set.Ioo (0 : ℝ) 1 := hStrip.2.2.2.1

  obtain ⟨t, μ, η, pts, h2η_mid, hValidPts, hTargetPts⟩ :=
    sequential_bary_gp_subdivision_pts polys_al polys₀ i_al i₀ m₀ K L₁ U W V
      bPt anchorPts η_max τ_base τ_mid M_slope S_cross
      hReg_al hReg₀ hK hη_max hτ_base_pos hτ_mid_pos hM_slope_pos
      hAnchor_fin hS_fin hS_sub hDet

  set u := projXY U
  set w := projXY W
  set v := projXY V

  have hDet2D : det2D (w - u) (v - u) ≠ 0 := hDet

  have hbB_u : baryCoordB u w v u = 0 := by
    have hnum : det2D (u - u) (v - u) = 0 := by
      dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]
      ring
    unfold baryCoordB
    rw [hnum, zero_div]

  have hbB_w : baryCoordB u w v w = 1 := by
    unfold baryCoordB
    exact div_self hDet2D

  have hbB_v : baryCoordB u w v v = 0 := by
    have hnum : det2D (v - u) (v - u) = 0 := by
      dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]
      ring
    unfold baryCoordB
    rw [hnum, zero_div]

  have hConvB : Convex ℝ {p : ℝ × ℝ | 0 ≤ baryCoordB u w v p} := by
    intro p hp q hq t₁ t₂ ht₁ ht₂ ht
    simp only [Set.mem_setOf_eq] at hp hq ⊢
    have ht₂_eq : t₂ = 1 - t₁ := by linarith
    have hAff : baryCoordB u w v (t₁ • p + t₂ • q) =
        t₁ * baryCoordB u w v p + t₂ * baryCoordB u w v q := by
      subst ht₂_eq
      dsimp only [baryCoordB, det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [hAff]
    exact add_nonneg (mul_nonneg ht₁ hp) (mul_nonneg ht₂ hq)

  have hTri_nonnegB : ∀ p ∈ triHull2D (u, w, v), 0 ≤ baryCoordB u w v p := by
    have hSub : triHull2D (u, w, v) ⊆ {p : ℝ × ℝ | 0 ≤ baryCoordB u w v p} := by
      unfold triHull2D
      apply convexHull_min _ hConvB
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · simp only [Set.mem_setOf_eq, hbB_u]; exact le_rfl
      · simp only [Set.mem_setOf_eq, hbB_w]; norm_num
      · simp only [Set.mem_setOf_eq, hbB_v]; exact le_rfl
    exact fun p hp => hSub hp

  have hMid_strip : ∀ c : Fin polys_al.length, c ≠ i_al →
      let Pc := polys_al[c.val]'c.isLt
      let a := projXY (Pc.getD 0 0)
      let b := projXY (Pc.getD 1 0)
      ((a.1 + b.1) / 2, (a.2 + b.2) / 2) ∉ sliverStrip2D u w v (2 * η) := by
    intro c hc
    dsimp only
    intro hmem
    have hne_val : c.val ≠ i.val := fun hv => hc (Fin.ext hv)
    have h0 : 0 ≤ baryCoordB u w v _ := hTri_nonnegB _ hmem.1
    have hle : baryCoordB u w v _ ≤ τ_mid := le_trans hmem.2 h2η_mid
    exact hMid_al c hne_val ⟨h0, hle⟩

  obtain ⟨hChainReg, hStepRot⟩ :=
    monotone_sliver_chain_regular_and_step polys_al i_al L₁ U W V L₂ K
      τ_base M_slope S_cross t μ η pts
      hReg_al hL₁ hK hPi_al hDet hInt_al hDisj_al hMid_strip hStrip hValidPts

  have hStepOne : ∀ m : ℕ, m + 1 < K →
      Relation.ReflTransGen SymAtomicRegularStep
        (sliverChainLink polys_al i_al L₁ L₂ V pts m)
        (sliverChainLink polys_al i_al L₁ L₂ V pts (m + 1)) := by
    intro m hm1
    have hm_lt : m < K := Nat.lt_of_succ_lt hm1
    set Pre_m : List R3 := L₁ ++ (List.range m).map pts
    have hPre_len : 1 ≤ Pre_m.length := by
      simp only [Pre_m, List.length_append]
      omega
    have hPre_ne : Pre_m ≠ [] := List.ne_nil_of_length_pos (by omega)
    set Pre₀ : List R3 := Pre_m.dropLast
    set W_prev : R3 := Pre_m.getLast hPre_ne
    have hPre_eq : L₁ ++ (List.range m).map pts = Pre₀ ++ [W_prev] :=
      (List.dropLast_append_getLast hPre_ne).symm

    let M_m := sliverChainLink polys_al i_al L₁ L₂ V pts m
    let M_m1 := sliverChainLink polys_al i_al L₁ L₂ V pts (m + 1)
    let i_m : Fin M_m.length := ⟨i_al.val, Nat.lt_of_lt_of_eq i_al.isLt List.length_set.symm⟩
    let i_m1 : Fin M_m1.length := ⟨i_al.val, Nat.lt_of_lt_of_eq i_al.isLt List.length_set.symm⟩

    have hComp_m : L₁ ++ (List.range (m + 1)).map pts ++ [V] ++ L₂ =
        Pre₀ ++ ([W_prev, pts m, V] ++ L₂) := by
      rw [List.range_succ, List.map_append, List.map_singleton,
          ← List.append_assoc L₁ ((List.range m).map pts) [pts m], hPre_eq]
      simp only [List.append_assoc, List.cons_append, List.nil_append]

    have hComp_m1 : L₁ ++ (List.range (m + 1 + 1)).map pts ++ [V] ++ L₂ =
        Pre₀ ++ ([W_prev, pts m, pts (m + 1), V] ++ L₂) := by
      rw [List.range_succ, List.range_succ,
          List.map_append, List.map_append, List.map_singleton, List.map_singleton,
          List.append_assoc ((List.range m).map pts) [pts m] [pts (m + 1)],
          ← List.append_assoc L₁ ((List.range m).map pts) ([pts m] ++ [pts (m + 1)]),
          hPre_eq]
      simp only [List.append_assoc, List.cons_append, List.nil_append]

    have hMm_get : M_m[i_m.val]'i_m.isLt =
        L₁ ++ (List.range (m + 1)).map pts ++ [V] ++ L₂ := by
      simp [M_m, i_m, sliverChainLink]

    have hMm1_get : M_m1[i_m1.val]'i_m1.isLt =
        L₁ ++ (List.range (m + 1 + 1)).map pts ++ [V] ++ L₂ := by
      simp [M_m1, i_m1, sliverChainLink]

    have hMm_comp : M_m[i_m.val]'i_m.isLt = Pre₀ ++ ([W_prev, pts m, V] ++ L₂) :=
      hMm_get.trans hComp_m

    have hMm1_comp : M_m1[i_m1.val]'i_m1.isLt =
        Pre₀ ++ ([W_prev, pts m, pts (m + 1), V] ++ L₂) :=
      hMm1_get.trans hComp_m1

    obtain ⟨hReg_X, hImg_X, hCh_to_X, _⟩ :=
      hShiftTrans M_m i_m Pre₀ ([W_prev, pts m, V] ++ L₂) (hChainReg m hm_lt) hMm_comp
    obtain ⟨hReg_Y, _, _, hCh_from_Y⟩ :=
      hShiftTrans M_m1 i_m1 Pre₀ ([W_prev, pts m, pts (m + 1), V] ++ L₂)
        (hChainReg (m + 1) hm1) hMm1_comp

    let X_rot := polys_al.set i_al.val ([W_prev, pts m, V] ++ (L₂ ++ Pre₀))
    let Y_rot := polys_al.set i_al.val ([W_prev, pts m, pts (m + 1), V] ++ (L₂ ++ Pre₀))

    have hX_eq : M_m.set i_m.val (([W_prev, pts m, V] ++ L₂) ++ Pre₀) = X_rot := by
      dsimp only [M_m, i_m, sliverChainLink, X_rot]
      rw [set_set_same]
      simp only [List.append_assoc, List.cons_append, List.nil_append]

    have hY_eq : M_m1.set i_m1.val (([W_prev, pts m, pts (m + 1), V] ++ L₂) ++ Pre₀) = Y_rot := by
      dsimp only [M_m1, i_m1, sliverChainLink, Y_rot]
      rw [set_set_same]
      simp only [List.append_assoc, List.cons_append, List.nil_append]

    have hReg_Xrot : IsRegularPolygonalLink X_rot := hX_eq ▸ hReg_X
    have hReg_Yrot : IsRegularPolygonalLink Y_rot := hY_eq ▸ hReg_Y
    have hCh_to_Xrot : Relation.ReflTransGen SymAtomicRegularStep M_m X_rot := hX_eq ▸ hCh_to_X
    have hCh_from_Yrot : Relation.ReflTransGen SymAtomicRegularStep Y_rot M_m1 :=
      hY_eq ▸ hCh_from_Y

    have hImg_Xrot : ∀ j : Fin polys_al.length,
        plPolyImage (X_rot[j.val]'(Nat.lt_of_lt_of_eq j.isLt List.length_set.symm)) =
          plPolyImage (M_m[j.val]'(Nat.lt_of_lt_of_eq j.isLt List.length_set.symm)) := by
      intro j
      let j_m : Fin M_m.length := ⟨j.val, Nat.lt_of_lt_of_eq j.isLt List.length_set.symm⟩
      have h1 := hImg_X j_m
      have hget :
          (M_m.set i_m.val (([W_prev, pts m, V] ++ L₂) ++ Pre₀))[j_m.val]'(Nat.lt_of_lt_of_eq j_m.isLt List.length_set.symm) =
            X_rot[j.val]'(Nat.lt_of_lt_of_eq j.isLt List.length_set.symm) := by
        congr 1
      rw [← hget]
      exact h1

    have hAtom : AtomicRegularStep X_rot Y_rot :=
      hStepRot m hm1 Pre₀ W_prev hPre_eq hReg_Xrot hReg_Yrot hImg_Xrot

    exact Relation.ReflTransGen.trans hCh_to_Xrot
      (Relation.ReflTransGen.trans
        (Relation.ReflTransGen.single (Or.inl hAtom))
        hCh_from_Yrot)

  have hChainAll : ∀ m : ℕ, m < K →
      Relation.ReflTransGen SymAtomicRegularStep
        (sliverChainLink polys_al i_al L₁ L₂ V pts 0)
        (sliverChainLink polys_al i_al L₁ L₂ V pts m) := by
    intro m
    induction m with
    | zero =>
        intro _
        exact Relation.ReflTransGen.refl
    | succ m ih =>
        intro hm1
        exact Relation.ReflTransGen.trans (ih (Nat.lt_of_succ_lt hm1)) (hStepOne m hm1)

  have hpts0 : pts 0 = U := hValidPts.1
  have hptsK : pts K = V := hValidPts.2.1
  have hValidInt := hValidPts.2.2.2.2.2.2.2.2.2.2.1

  have hChain0_eq : sliverChainLink polys_al i_al L₁ L₂ V pts 0 = polys_al := by
    dsimp only [sliverChainLink]
    have hmap1 : (List.range 1).map pts ++ [V] = [U, V] := by
      simp [hpts0]
    have hcomp0 : L₁ ++ (List.range 1).map pts ++ [V] ++ L₂ = L₁ ++ [U, V] ++ L₂ := by
      rw [List.append_assoc L₁ ((List.range 1).map pts) [V], hmap1]
    rw [hcomp0]
    exact set_self_eq polys_al i_al.val i_al.isLt _ hPi_al

  set P_sub : List R3 := L₁ ++ (List.range (K + 1)).map pts ++ L₂

  have hChainLast_eq :
      sliverChainLink polys_al i_al L₁ L₂ V pts (K - 1) =
        polys_al.set i.val P_sub := by
    dsimp only [sliverChainLink, i_al, P_sub]
    have hK_sub : K - 1 + 1 = K := by omega
    rw [hK_sub]
    have hmapK : (List.range (K + 1)).map pts = (List.range K).map pts ++ [V] := by
      rw [List.range_succ, List.map_append, List.map_singleton, hptsK]
    rw [hmapK, List.append_assoc L₁ ((List.range K).map pts) [V]]

  have hReg_al_sub : IsRegularPolygonalLink (polys_al.set i.val P_sub) := by
    rw [← hChainLast_eq]
    exact hChainReg (K - 1) (by omega)

  obtain ⟨hReg_final, hCh_restore⟩ := hRestore P_sub hReg_al_sub

  have hCh_mid :
      Relation.ReflTransGen SymAtomicRegularStep polys_al (polys_al.set i.val P_sub) := by
    have h := hChainAll (K - 1) (by omega)
    rwa [hChain0_eq, hChainLast_eq] at h

  have hCh_total :
      Relation.ReflTransGen SymAtomicRegularStep polys (polys.set i.val P_sub) :=
    Relation.ReflTransGen.trans hCh_to_al
      (Relation.ReflTransGen.trans hCh_mid hCh_restore)

  refine ⟨pts, hpts0, hptsK, ?_, hReg_final, hCh_total⟩
  intro k hk1 hkK
  have hConv_k : pts k ∈ convexHull ℝ ({U, W, V} : Set R3) :=
    (hValidInt k hk1 hkK).2.1
  exact ⟨hConv_k, hTargetPts k hk1 hkK⟩


theorem local_radius_and_interior_grid_construction : ∀ (polys₀ polys₂' : List (List R3)) (hlen : polys₀.length = polys₂'.length)
      (i : Fin polys₀.length) (M : List R3) (A B C : R3),
      IsRegularPolygonalLink polys₀ →
      IsRegularPolygonalLink polys₂' →
      1 ≤ M.length →
      polys₀[i.val]'i.isLt = M ++ [A, C] →
      polys₂'[i.val]'(hlen ▸ i.isLt) = M ++ [A, B, C] →
      (∀ j : Fin polys₀.length, j ≠ i →
        polys₀[j.val]'j.isLt = polys₂'[j.val]'(hlen ▸ j.isLt)) →
      det2XY A B C ≠ 0 →
      (∃ δ₀ : ℝ, LocalRadiusSpec polys₀ i M.length (projXY B) δ₀) ∧
      (∀ (δ₀ : ℝ) (K : ℕ) (gAC gAB gBC : ℕ → R3),
        LocalRadiusSpec polys₀ i M.length (projXY B) δ₀ →
        3 ≤ K →
        2 * (‖projXY B - projXY A‖ + ‖projXY C - projXY A‖) ≤ (K : ℝ) * δ₀ →
        gAC 0 = A → gAC K = C →
        gAB 0 = A → gAB K = B →
        gBC 0 = B → gBC K = C →
        (∀ k : ℕ, 1 ≤ k → k < K →
          gAC k ∈ convexHull ℝ ({A, B, C} : Set R3) ∧
          gAB k ∈ convexHull ℝ ({A, B, C} : Set R3) ∧
          gBC k ∈ convexHull ℝ ({A, B, C} : Set R3) ∧
          |baryCoordC (projXY A) (projXY B) (projXY C) (projXY (gAC k)) - (k : ℝ) / (K : ℝ)| <
            1 / (20 * (K : ℝ)) ∧
          baryCoordB (projXY A) (projXY B) (projXY C) (projXY (gAC k)) ∈
            Set.Ioo (0 : ℝ) (1 / (40 * (K : ℝ))) ∧
          |baryCoordB (projXY A) (projXY B) (projXY C) (projXY (gAB k)) - (k : ℝ) / (K : ℝ)| <
            1 / (20 * (K : ℝ)) ∧
          baryCoordC (projXY A) (projXY B) (projXY C) (projXY (gAB k)) ∈
            Set.Ioo (0 : ℝ) (1 / (40 * (K : ℝ))) ∧
          |baryCoordB (projXY A) (projXY B) (projXY C) (projXY (gBC k)) -
            ((K - k : ℕ) : ℝ) / (K : ℝ)| < 1 / (20 * (K : ℝ)) ∧
          |baryCoordC (projXY A) (projXY B) (projXY C) (projXY (gBC k)) - (k : ℝ) / (K : ℝ)| <
            1 / (20 * (K : ℝ)) ∧
          IsBgClearPt2D polys₀ i M.length (projXY B) (projXY (gAC k)) ∧
          IsBgClearPt2D polys₀ i M.length (projXY B) (projXY (gAB k)) ∧
          IsBgClearPt2D polys₀ i M.length (projXY B) (projXY (gBC k))) →
        (∀ p q : ℝ × ℝ,
          (∃ k : ℕ, 1 ≤ k ∧ k < K ∧
            (p = projXY (gAC k) ∨ p = projXY (gAB k) ∨ p = projXY (gBC k))) →
          q ∈ ({projXY A, projXY B, projXY C} : Set (ℝ × ℝ)) ∪
              Set.range (fun k : Fin (K + 1) => projXY (gAC k.val)) ∪
              Set.range (fun k : Fin (K + 1) => projXY (gAB k.val)) ∪
              Set.range (fun k : Fin (K + 1) => projXY (gBC k.val)) →
          p ≠ q →
          IsBgClearChord2D polys₀ i M.length (projXY B) p q ∧
          IsBgClearChord2D polys₀ i M.length (projXY B) q p) →
        ∃ G : ℕ → ℕ → R3,
          (∀ k ≤ K, G 0 k = gAC k ∧ G k 0 = gAB k ∧ G (K - k) k = gBC k) ∧
          ValidTriGrid3D polys₀ i M A B C K δ₀ G) :=
by
  intro polys₀ polys₂' hlen i M A B C hReg₀ hReg₂' hM_len hP₀_i hP₂_i hOther_eq hDet

  
  
  
  have getD_nil_eq : ∀ (L : List (List R3)) (c : ℕ) (hc : c < L.length),
      L.getD c [] = L[c]'hc := by
    intro L c hc
    simp [List.getD, List.getElem?_eq_getElem hc]

  have getD_zero_eq : ∀ (P : List R3) (k : ℕ) (hk : k < P.length),
      P.getD k 0 = P[k]'hk := by
    intro P k hk
    simp [List.getD, List.getElem?_eq_getElem hk]

  have projXY_add : ∀ x y : R3, projXY (x + y) = projXY x + projXY y := by
    intro x y
    ext <;> simp [projXY]

  have projXY_smul : ∀ (r : ℝ) (x : R3), projXY (r • x) = r • projXY x := by
    intro r x
    ext <;> simp [projXY]

  have lin_div_eq : ∀ (x y₁ a₁ y₂ a₂ d target : ℝ),
      d ≠ 0 → x * d + y₁ * a₁ + y₂ * a₂ = target * d →
      target = x + (y₁ / d) * a₁ + (y₂ / d) * a₂ := by
    intro x y₁ a₁ y₂ a₂ d target hd h
    apply mul_right_cancel₀ hd
    calc target * d
        = x * d + y₁ * a₁ + y₂ * a₂ := h.symm
      _ = x * d + (y₁ / d * d) * a₁ + (y₂ / d * d) * a₂ := by
          rw [div_mul_cancel₀ _ hd, div_mul_cancel₀ _ hd]
      _ = (x + (y₁ / d) * a₁ + (y₂ / d) * a₂) * d := by ring

  have bary_decomp_2D : ∀ (u w v p : ℝ × ℝ),
      det2D (w - u) (v - u) ≠ 0 →
      p = u + baryCoordB u w v p • (w - u) + baryCoordC u w v p • (v - u) := by
    intro u w v p hdet
    have hdet' : (w.1 - u.1) * (v.2 - u.2) - (w.2 - u.2) * (v.1 - u.1) ≠ 0 := hdet
    ext <;>
    · dsimp only [baryCoordB, baryCoordC, det2D, Prod.fst_add, Prod.snd_add,
        Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      exact lin_div_eq _ _ _ _ _ _ _ hdet' (by ring)

  have bary_unique_2D : ∀ (a b c p : ℝ × ℝ) (β γ : ℝ),
      det2D (b - a) (c - a) ≠ 0 →
      p = a + β • (b - a) + γ • (c - a) →
      baryCoordB a b c p = β ∧ baryCoordC a b c p = γ := by
    intro a b c p β γ hdet hp
    have hdet' : (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) ≠ 0 := hdet
    subst hp
    constructor <;>
    · dsimp only [baryCoordB, baryCoordC, det2D, Prod.fst_add, Prod.snd_add,
        Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      exact (div_eq_iff hdet').mpr (by ring)

  have plCurve_Ico_eq : ∀ (V : List R3) (h : V.length ≠ 0) (t : ℝ),
      t ∈ Set.Ico (0 : ℝ) (V.length : ℝ) →
      plCurve V t =
        (1 - (t - ((Int.floor t).toNat : ℝ))) •
          V.getD ((Int.floor t).toNat % V.length) 0 +
        (t - ((Int.floor t).toNat : ℝ)) •
          V.getD (((Int.floor t).toNat + 1) % V.length) 0 := by
    intro V h t ht
    have hn_pos : (0 : ℝ) < (V.length : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
    have hfl : Int.floor (t / (V.length : ℝ)) = 0 := by
      rw [Int.floor_eq_zero_iff]
      exact ⟨div_nonneg ht.1 hn_pos.le, (div_lt_one hn_pos).mpr ht.2⟩
    unfold plCurve
    rw [dif_neg h]
    dsimp only
    have hs : t - (V.length : ℝ) * (Int.floor (t / (V.length : ℝ)) : ℝ) = t := by
      rw [hfl]
      simp
    simp only [hs, ← getD_zero_eq]

  have plCurve_vert : ∀ (V : List R3) (m : ℕ) (hm : m < V.length),
      plCurve V (m : ℝ) = V[m]'hm := by
    intro V m hm
    have ht_mem : (m : ℝ) ∈ Set.Ico (0 : ℝ) (V.length : ℝ) :=
      ⟨Nat.cast_nonneg m, Nat.cast_lt.mpr hm⟩
    have hV_ne : V.length ≠ 0 := by omega
    rw [plCurve_Ico_eq V hV_ne (m : ℝ) ht_mem]
    have hnat : (Int.floor (m : ℝ)).toNat = m := by simp
    have hmod0 : m % V.length = m := Nat.mod_eq_of_lt hm
    rw [hnat, hmod0, getD_zero_eq V m hm]
    simp

  have plCurve_edge_mod : ∀ (V : List R3) (k : ℕ) (hk : k < V.length)
      (α : ℝ), α ∈ Set.Ioo (0 : ℝ) 1 →
      plCurve V ((k : ℝ) + α) =
        (1 - α) • V.getD k 0 + α • V.getD ((k + 1) % V.length) 0 := by
    intro V k hk α ⟨hα0, hα1⟩
    have hk_r : (k : ℝ) + 1 ≤ (V.length : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hk)
    have ht_mem : (k : ℝ) + α ∈ Set.Ico (0 : ℝ) (V.length : ℝ) :=
      ⟨by positivity, by linarith⟩
    have hV_ne : V.length ≠ 0 := by omega
    rw [plCurve_Ico_eq V hV_ne ((k : ℝ) + α) ht_mem]
    have hfl : Int.floor ((k : ℝ) + α) = (k : ℤ) := by
      rw [Int.floor_eq_iff]
      exact ⟨by push_cast; linarith, by push_cast; linarith⟩
    have hnat : (Int.floor ((k : ℝ) + α)).toNat = k := by
      rw [hfl]
      exact Int.toNat_natCast k
    have hmod0 : k % V.length = k := Nat.mod_eq_of_lt hk
    have hsub : (k : ℝ) + α - (k : ℝ) = α := by ring
    rw [hnat, hmod0, hsub]

  have mem_polyEdgeSeg2D_cases : ∀ (L : List (List R3)) (c k : ℕ)
      (hc : c < L.length) (hk : k < (L.getD c []).length) {q : ℝ × ℝ},
      q ∈ polyEdgeSeg2D L c k →
      q = projXY ((L.getD c []).getD k 0) ∨
      q = projXY ((L.getD c []).getD ((k + 1) % (L.getD c []).length) 0) ∨
      ∃ s ∈ Set.Ioo (k : ℝ) ((k : ℝ) + 1), q = projXY (plCurve (L[c]'hc) s) := by
    intro L c k hc hk q hq
    unfold polyEdgeSeg2D at hq
    rw [segment_eq_image] at hq
    rcases hq with ⟨α, ⟨hα0, hα1⟩, hq_eq⟩
    dsimp only at hq_eq
    rcases eq_or_lt_of_le hα0 with rfl | hα_pos
    · left; rw [← hq_eq]; simp
    · rcases eq_or_lt_of_le hα1 with rfl | hα_lt
      · right; left; rw [← hq_eq]; simp
      · right; right
        refine ⟨(k : ℝ) + α, ⟨by linarith, by linarith⟩, ?_⟩
        have hk' : k < (L[c]'hc).length := by rwa [← getD_nil_eq L c hc]
        rw [plCurve_edge_mod (L[c]'hc) k hk' α ⟨hα_pos, hα_lt⟩,
            ← getD_nil_eq L c hc, projXY_add, projXY_smul, projXY_smul, hq_eq]

  have reg_vert_proj_inj : ∀ {L : List (List R3)}, IsRegularPolygonalLink L →
      ∀ {c₁ k₁ c₂ k₂ : ℕ},
        c₁ < L.length → k₁ < (L.getD c₁ []).length →
        c₂ < L.length → k₂ < (L.getD c₂ []).length →
        projXY ((L.getD c₁ []).getD k₁ 0) = projXY ((L.getD c₂ []).getD k₂ 0) →
        c₁ = c₂ ∧ k₁ = k₂ := by
    intro L hReg c₁ k₁ c₂ k₂ hc₁ hk₁ hc₂ hk₂ hxy
    have hk₁' : k₁ < (L[c₁]'hc₁).length := by rwa [← getD_nil_eq L c₁ hc₁]
    have hk₂' : k₂ < (L[c₂]'hc₂).length := by rwa [← getD_nil_eq L c₂ hc₂]
    rw [getD_nil_eq L c₁ hc₁, getD_zero_eq _ k₁ hk₁',
        getD_nil_eq L c₂ hc₂, getD_zero_eq _ k₂ hk₂',
        ← plCurve_vert (L[c₂]'hc₂) k₂ hk₂'] at hxy
    have hs₂ : (k₂ : ℝ) ∈ Set.Ico (0 : ℝ) ((L[c₂]'hc₂).length : ℝ) :=
      ⟨Nat.cast_nonneg k₂, Nat.cast_lt.mpr hk₂'⟩
    obtain ⟨hc_eq, hs_eq⟩ := hReg.2.2.1 ⟨c₁, hc₁⟩ ⟨k₁, hk₁'⟩ ⟨c₂, hc₂⟩ (k₂ : ℝ) hs₂ hxy
    exact ⟨congrArg Fin.val hc_eq, Nat.cast_injective hs_eq.symm⟩

  have validIdxSet_finite : ∀ (L : List (List R3)),
      {p : ℕ × ℕ | p.1 < L.length ∧ p.2 < (L.getD p.1 []).length}.Finite := by
    intro L
    refine ((Set.finite_lt_nat L.length).biUnion (fun c _ =>
      (Set.finite_lt_nat (L.getD c []).length).image (fun k => (c, k)))).subset ?_
    rintro ⟨c, k⟩ ⟨hc, hk⟩
    exact Set.mem_biUnion hc ⟨k, hk, rfl⟩

  have bgVertOrB_finite : ∀ (L : List (List R3)) (bPt : ℝ × ℝ),
      {v : ℝ × ℝ | IsBgVertOrB2D L bPt v}.Finite := by
    intro L bPt
    refine (((validIdxSet_finite L).image
      (fun p : ℕ × ℕ => projXY ((L.getD p.1 []).getD p.2 0))).insert bPt).subset ?_
    intro v hv
    rcases hv with rfl | ⟨c, hc, k, hk, rfl⟩
    · exact Set.mem_insert v _
    · exact Set.mem_insert_of_mem bPt ⟨(c, k), ⟨hc, hk⟩, rfl⟩

  
  
  
  have hPart1 : ∃ δ₀ : ℝ, LocalRadiusSpec polys₀ i M.length (projXY B) δ₀ := by
    have finite_uniform_pos_bound : ∀ {ι : Type} (S : Set ι) (hS : S.Finite)
        (P : ι → ℝ → Prop),
        (∀ x ∈ S, ∀ d₁ d₂ : ℝ, d₁ ≤ d₂ → P x d₂ → P x d₁) →
        (∀ x ∈ S, ∃ d : ℝ, 0 < d ∧ P x d) →
        ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ S, P x δ := by
      intro ι S hS P hMono hEx
      refine Set.Finite.induction_on_subset S hS ?_ ?_
      · exact ⟨1, one_pos, fun _ hx => False.elim hx⟩
      · intro a t haS htS _ ⟨δ_t, hδ_t_pos, hδ_t⟩
        obtain ⟨δ_a, hδ_a_pos, hδ_a⟩ := hEx a haS
        refine ⟨min δ_t δ_a, lt_min hδ_t_pos hδ_a_pos, ?_⟩
        intro x hx
        rcases Set.mem_insert_iff.mp hx with rfl | hxt
        · exact hMono x haS _ _ (min_le_right _ _) hδ_a
        · exact hMono x (htS hxt) _ _ (min_le_left _ _) (hδ_t x hxt)

    have polyEdgeSeg2D_compact : ∀ (L : List (List R3)) (c k : ℕ),
        IsCompact (polyEdgeSeg2D L c k) ∧ (polyEdgeSeg2D L c k).Nonempty := by
      intro L c k
      unfold polyEdgeSeg2D
      dsimp only
      set u := projXY ((L.getD c []).getD k 0)
      set w := projXY ((L.getD c []).getD ((k + 1) % (L.getD c []).length) 0)
      refine ⟨?_, ⟨u, left_mem_segment ℝ u w⟩⟩
      rw [segment_eq_image]
      exact isCompact_Icc.image
        (((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const))

    have vert_not_mem_noninc_edge : ∀ {L : List (List R3)}, IsRegularPolygonalLink L →
        ∀ {c_v k_v c_e k_e : ℕ},
          c_v < L.length → k_v < (L.getD c_v []).length →
          c_e < L.length → k_e < (L.getD c_e []).length →
          ¬ (c_v = c_e ∧ (k_v = k_e ∨ k_v = (k_e + 1) % (L.getD c_e []).length)) →
          projXY ((L.getD c_v []).getD k_v 0) ∉ polyEdgeSeg2D L c_e k_e := by
      intro L hReg c_v k_v c_e k_e hcv hkv hce hke hnon hmem
      rcases mem_polyEdgeSeg2D_cases L c_e k_e hce hke hmem with h0 | h1 | ⟨s, hs, hs_eq⟩
      · obtain ⟨rfl, rfl⟩ := reg_vert_proj_inj hReg hcv hkv hce hke h0
        exact hnon ⟨rfl, Or.inl rfl⟩
      · have hmod_lt : (k_e + 1) % (L.getD c_e []).length < (L.getD c_e []).length :=
          Nat.mod_lt _ (Nat.zero_lt_of_lt hke)
        obtain ⟨rfl, hkv_eq⟩ := reg_vert_proj_inj hReg hcv hkv hce hmod_lt h1
        exact hnon ⟨rfl, Or.inr hkv_eq⟩
      · have hk_v' : k_v < (L[c_v]'hcv).length := by rwa [← getD_nil_eq L c_v hcv]
        have hk_e' : k_e < (L[c_e]'hce).length := by rwa [← getD_nil_eq L c_e hce]
        rw [getD_nil_eq L c_v hcv, getD_zero_eq _ k_v hk_v'] at hs_eq
        have hs_Ico : s ∈ Set.Ico (0 : ℝ) ((L[c_e]'hce).length : ℝ) := by
          have hk1 : (k_e : ℝ) + 1 ≤ ((L[c_e]'hce).length : ℝ) :=
            by exact_mod_cast (Nat.succ_le_of_lt hk_e')
          exact ⟨le_trans (Nat.cast_nonneg _) hs.1.le, lt_of_lt_of_le hs.2 hk1⟩
        obtain ⟨_, hs_nat⟩ := hReg.2.2.1 ⟨c_v, hcv⟩ ⟨k_v, hk_v'⟩ ⟨c_e, hce⟩ s hs_Ico hs_eq
        rw [hs_nat] at hs
        have hlo : k_e < k_v := by exact_mod_cast hs.1
        have hhi : k_v < k_e + 1 := by exact_mod_cast hs.2
        omega

    have reg_vert_edge_pos_dist : ∀ {L : List (List R3)}, IsRegularPolygonalLink L →
        ∀ {c_v k_v c_e k_e : ℕ},
          c_v < L.length → k_v < (L.getD c_v []).length →
          c_e < L.length → k_e < (L.getD c_e []).length →
          ¬ (c_v = c_e ∧ (k_v = k_e ∨ k_v = (k_e + 1) % (L.getD c_e []).length)) →
          ∃ d : ℝ, 0 < d ∧ ∀ q ∈ polyEdgeSeg2D L c_e k_e,
            d < ‖q - projXY ((L.getD c_v []).getD k_v 0)‖ := by
      intro L hReg c_v k_v c_e k_e hcv hkv hce hke hnon
      set v₀ := projXY ((L.getD c_v []).getD k_v 0)
      have hv₀_not : v₀ ∉ polyEdgeSeg2D L c_e k_e :=
        vert_not_mem_noninc_edge hReg hcv hkv hce hke hnon
      obtain ⟨hComp, hNe⟩ := polyEdgeSeg2D_compact L c_e k_e
      have hCont : ContinuousOn (fun q : ℝ × ℝ => ‖q - v₀‖) (polyEdgeSeg2D L c_e k_e) :=
        (continuous_norm.comp (continuous_id.sub continuous_const)).continuousOn
      obtain ⟨q_min, hq_mem, hq_min⟩ := hComp.exists_isMinOn hNe hCont
      have hpos : 0 < ‖q_min - v₀‖ :=
        norm_sub_pos_iff.mpr (fun heq => hv₀_not (heq ▸ hq_mem))
      refine ⟨‖q_min - v₀‖ / 2, half_pos hpos, ?_⟩
      intro q hq
      have hle : ‖q_min - v₀‖ ≤ ‖q - v₀‖ := hq_min hq
      linarith

    have no_vert_triple_hit : ∀ {c_s k_s c₁ k₁ c₂ k₂ c₃ k₃ : ℕ},
        c_s < polys₀.length → k_s < (polys₀.getD c_s []).length →
        c₁ < polys₀.length → k₁ < (polys₀.getD c₁ []).length →
        c₂ < polys₀.length → k₂ < (polys₀.getD c₂ []).length →
        c₃ < polys₀.length → k₃ < (polys₀.getD c₃ []).length →
        (c₁, k₁) ≠ (c₂, k₂) → (c₁, k₁) ≠ (c₃, k₃) → (c₂, k₂) ≠ (c₃, k₃) →
        projXY ((polys₀.getD c_s []).getD k_s 0) ∈ polyEdgeSeg2D polys₀ c₁ k₁ →
        projXY ((polys₀.getD c_s []).getD k_s 0) ∈ polyEdgeSeg2D polys₀ c₂ k₂ →
        projXY ((polys₀.getD c_s []).getD k_s 0) ∈ polyEdgeSeg2D polys₀ c₃ k₃ →
        False := by
      intro c_s k_s c₁ k₁ c₂ k₂ c₃ k₃ hcs hks hc₁ hk₁ hc₂ hk₂ hc₃ hk₃ h12 h13 h23 hm1 hm2 hm3
      have pred_idx : ∀ {k n : ℕ}, 3 ≤ n → k < n → k_s = (k + 1) % n →
          k = (k_s + n - 1) % n := by
        intro k n hn hk hmod
        by_cases hk1 : k + 1 < n
        · rw [Nat.mod_eq_of_lt hk1] at hmod
          have hsum : k_s + n - 1 = k + n := by omega
          rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
        · have hkeq : k + 1 = n := by omega
          rw [hkeq, Nat.mod_self] at hmod
          have hsum : k_s + n - 1 = n - 1 := by omega
          rw [hsum, Nat.mod_eq_of_lt (by omega)]
          omega
      have hn_s : 3 ≤ (polys₀.getD c_s []).length := by
        rw [getD_nil_eq polys₀ c_s hcs]
        exact (hReg₀.1.2.1 _ (List.getElem_mem hcs)).1
      have h_inc : ∀ {c k : ℕ} (hc : c < polys₀.length) (hk : k < (polys₀.getD c []).length),
          projXY ((polys₀.getD c_s []).getD k_s 0) ∈ polyEdgeSeg2D polys₀ c k →
          c = c_s ∧ (k = k_s ∨ k = (k_s + (polys₀.getD c_s []).length - 1) %
            (polys₀.getD c_s []).length) := by
        intro c k hc hk hm
        have h_yes : c_s = c ∧ (k_s = k ∨ k_s = (k + 1) % (polys₀.getD c []).length) := by
          by_contra hnon
          exact vert_not_mem_noninc_edge hReg₀ hcs hks hc hk hnon hm
        rcases h_yes with ⟨rfl, rfl | hmod⟩
        · exact ⟨rfl, Or.inl rfl⟩
        · exact ⟨rfl, Or.inr (pred_idx hn_s hk hmod)⟩
      obtain ⟨rfl, hk₁_c⟩ := h_inc hc₁ hk₁ hm1
      obtain ⟨rfl, hk₂_c⟩ := h_inc hc₂ hk₂ hm2
      obtain ⟨rfl, hk₃_c⟩ := h_inc hc₃ hk₃ hm3
      rcases hk₁_c with h1a | h1b <;> rcases hk₂_c with h2a | h2b <;> rcases hk₃_c with h3a | h3b
      · exact h12 (Prod.ext rfl (h1a.trans h2a.symm))
      · exact h12 (Prod.ext rfl (h1a.trans h2a.symm))
      · exact h13 (Prod.ext rfl (h1a.trans h3a.symm))
      · exact h23 (Prod.ext rfl (h2b.trans h3b.symm))
      · exact h23 (Prod.ext rfl (h2a.trans h3a.symm))
      · exact h13 (Prod.ext rfl (h1b.trans h3b.symm))
      · exact h12 (Prod.ext rfl (h1b.trans h2b.symm))
      · exact h12 (Prod.ext rfl (h1b.trans h2b.symm))

    have reg_triple_edges_pos_dist : ∀ {c₁ k₁ c₂ k₂ c₃ k₃ : ℕ},
        c₁ < polys₀.length → k₁ < (polys₀.getD c₁ []).length →
        c₂ < polys₀.length → k₂ < (polys₀.getD c₂ []).length →
        c₃ < polys₀.length → k₃ < (polys₀.getD c₃ []).length →
        (c₁, k₁) ≠ (c₂, k₂) → (c₁, k₁) ≠ (c₃, k₃) → (c₂, k₂) ≠ (c₃, k₃) →
        ∃ d : ℝ, 0 < d ∧
          ∀ p₁ ∈ polyEdgeSeg2D polys₀ c₁ k₁,
          ∀ p₂ ∈ polyEdgeSeg2D polys₀ c₂ k₂,
          ∀ p₃ ∈ polyEdgeSeg2D polys₀ c₃ k₃,
            2 * d < ‖p₁ - p₂‖ + ‖p₂ - p₃‖ := by
      intro c₁ k₁ c₂ k₂ c₃ k₃ hc₁ hk₁ hc₂ hk₂ hc₃ hk₃ h12 h13 h23
      obtain ⟨hComp₁, hNe₁⟩ := polyEdgeSeg2D_compact polys₀ c₁ k₁
      obtain ⟨hComp₂, hNe₂⟩ := polyEdgeSeg2D_compact polys₀ c₂ k₂
      obtain ⟨hComp₃, hNe₃⟩ := polyEdgeSeg2D_compact polys₀ c₃ k₃
      set S := polyEdgeSeg2D polys₀ c₁ k₁ ×ˢ
        (polyEdgeSeg2D polys₀ c₂ k₂ ×ˢ polyEdgeSeg2D polys₀ c₃ k₃)
      have hCompS : IsCompact S := hComp₁.prod (hComp₂.prod hComp₃)
      have hNeS : S.Nonempty := hNe₁.prod (hNe₂.prod hNe₃)
      let f : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ :=
        fun q => ‖q.1 - q.2.1‖ + ‖q.2.1 - q.2.2‖
      have hContF : ContinuousOn f S := by
        have hc : Continuous f :=
          (continuous_norm.comp (continuous_fst.sub (continuous_fst.comp continuous_snd))).add
            (continuous_norm.comp
              ((continuous_fst.comp continuous_snd).sub (continuous_snd.comp continuous_snd)))
        exact hc.continuousOn
      obtain ⟨⟨p₁, p₂, p₃⟩, ⟨hp₁, hp₂, hp₃⟩, hMin⟩ := hCompS.exists_isMinOn hNeS hContF
      have hf_pos : 0 < f (p₁, p₂, p₃) := by
        by_contra hle
        push_neg at hle
        have hn1 : 0 ≤ ‖p₁ - p₂‖ := norm_nonneg _
        have hn2 : 0 ≤ ‖p₂ - p₃‖ := norm_nonneg _
        have hd : f (p₁, p₂, p₃) = ‖p₁ - p₂‖ + ‖p₂ - p₃‖ := rfl
        have hz1 : ‖p₁ - p₂‖ = 0 := by linarith
        have hz2 : ‖p₂ - p₃‖ = 0 := by linarith
        have heq12 : p₁ = p₂ := sub_eq_zero.mp (norm_eq_zero.mp hz1)
        have heq23 : p₂ = p₃ := sub_eq_zero.mp (norm_eq_zero.mp hz2)
        subst heq12; subst heq23
        rcases mem_polyEdgeSeg2D_cases polys₀ c₁ k₁ hc₁ hk₁ hp₁ with h0_1 | h1_1 | ⟨s₁, hs₁, hs₁_eq⟩
        · exact no_vert_triple_hit hc₁ hk₁ hc₁ hk₁ hc₂ hk₂ hc₃ hk₃ h12 h13 h23
            (h0_1 ▸ hp₁) (h0_1 ▸ hp₂) (h0_1 ▸ hp₃)
        · have hm_lt : (k₁ + 1) % (polys₀.getD c₁ []).length < (polys₀.getD c₁ []).length :=
            Nat.mod_lt _ (Nat.zero_lt_of_lt hk₁)
          exact no_vert_triple_hit hc₁ hm_lt hc₁ hk₁ hc₂ hk₂ hc₃ hk₃ h12 h13 h23
            (h1_1 ▸ hp₁) (h1_1 ▸ hp₂) (h1_1 ▸ hp₃)
        · rcases mem_polyEdgeSeg2D_cases polys₀ c₂ k₂ hc₂ hk₂ hp₂ with h0_2 | h1_2 | ⟨s₂, hs₂, hs₂_eq⟩
          · exact no_vert_triple_hit hc₂ hk₂ hc₁ hk₁ hc₂ hk₂ hc₃ hk₃ h12 h13 h23
              (h0_2 ▸ hp₁) (h0_2 ▸ hp₂) (h0_2 ▸ hp₃)
          · have hm_lt : (k₂ + 1) % (polys₀.getD c₂ []).length < (polys₀.getD c₂ []).length :=
              Nat.mod_lt _ (Nat.zero_lt_of_lt hk₂)
            exact no_vert_triple_hit hc₂ hm_lt hc₁ hk₁ hc₂ hk₂ hc₃ hk₃ h12 h13 h23
              (h1_2 ▸ hp₁) (h1_2 ▸ hp₂) (h1_2 ▸ hp₃)
          · rcases mem_polyEdgeSeg2D_cases polys₀ c₃ k₃ hc₃ hk₃ hp₃ with h0_3 | h1_3 | ⟨s₃, hs₃, hs₃_eq⟩
            · exact no_vert_triple_hit hc₃ hk₃ hc₁ hk₁ hc₂ hk₂ hc₃ hk₃ h12 h13 h23
                (h0_3 ▸ hp₁) (h0_3 ▸ hp₂) (h0_3 ▸ hp₃)
            · have hm_lt : (k₃ + 1) % (polys₀.getD c₃ []).length < (polys₀.getD c₃ []).length :=
                Nat.mod_lt _ (Nat.zero_lt_of_lt hk₃)
              exact no_vert_triple_hit hc₃ hm_lt hc₁ hk₁ hc₂ hk₂ hc₃ hk₃ h12 h13 h23
                (h1_3 ▸ hp₁) (h1_3 ▸ hp₂) (h1_3 ▸ hp₃)
            · have hk₁' : k₁ < (polys₀[c₁]'hc₁).length := by rwa [← getD_nil_eq polys₀ c₁ hc₁]
              have hk₂' : k₂ < (polys₀[c₂]'hc₂).length := by rwa [← getD_nil_eq polys₀ c₂ hc₂]
              have hk₃' : k₃ < (polys₀[c₃]'hc₃).length := by rwa [← getD_nil_eq polys₀ c₃ hc₃]
              have param_ne : ∀ {ca ka cb kb : ℕ} {sa sb : ℝ},
                  (ca, ka) ≠ (cb, kb) →
                  sa ∈ Set.Ioo (ka : ℝ) ((ka : ℝ) + 1) →
                  sb ∈ Set.Ioo (kb : ℝ) ((kb : ℝ) + 1) →
                  (ca, sa) ≠ (cb, sb) := by
                intro ca ka cb kb sa sb hne hsa hsb heq
                rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
                have h1 : (ka : ℝ) < (kb : ℝ) + 1 := lt_trans hsa.1 hsb.2
                have h2 : (kb : ℝ) < (ka : ℝ) + 1 := lt_trans hsb.1 hsa.2
                have h1n : ka < kb + 1 := by exact_mod_cast h1
                have h2n : kb < ka + 1 := by exact_mod_cast h2
                exact hne (Prod.ext rfl (by omega))
              have hne12 : (c₁, s₁) ≠ (c₂, s₂) := param_ne h12 hs₁ hs₂
              have hne13 : (c₁, s₁) ≠ (c₃, s₃) := param_ne h13 hs₁ hs₃
              have hne23 : (c₂, s₂) ≠ (c₃, s₃) := param_ne h23 hs₂ hs₃
              have hs₃_Ico : s₃ ∈ Set.Ico (0 : ℝ) ((polys₀[c₃]'hc₃).length : ℝ) := by
                have hk3r : (k₃ : ℝ) + 1 ≤ ((polys₀[c₃]'hc₃).length : ℝ) :=
                  by exact_mod_cast (Nat.succ_le_of_lt hk₃')
                exact ⟨le_trans (Nat.cast_nonneg _) hs₃.1.le, lt_of_lt_of_le hs₃.2 hk3r⟩
              obtain ⟨_, h3⟩ := hReg₀.2.2.2 ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ ⟨k₁, hk₁'⟩ ⟨k₂, hk₂'⟩
                s₁ hs₁ s₂ hs₂ hne12 (hs₁_eq.symm.trans hs₂_eq)
              rcases h3 ⟨c₃, hc₃⟩ s₃ hs₃_Ico (hs₃_eq.symm.trans hs₁_eq) with
                ⟨hfin, rfl⟩ | ⟨hfin, rfl⟩
              · exact hne13 (Prod.ext (congrArg Fin.val hfin).symm rfl)
              · exact hne23 (Prod.ext (congrArg Fin.val hfin).symm rfl)
      refine ⟨f (p₁, p₂, p₃) / 4, by linarith, ?_⟩
      intro q₁ hq₁ q₂ hq₂ q₃ hq₃
      have hle : f (p₁, p₂, p₃) ≤ f (q₁, q₂, q₃) := hMin ⟨hq₁, hq₂, hq₃⟩
      dsimp only [f] at hle
      linarith

    
    set m := M.length
    have hi₂ : i.val < polys₂'.length := hlen ▸ i.isLt
    have hP₂_len : (polys₂'.getD i.val []).length = m + 3 := by
      rw [getD_nil_eq polys₂' i.val hi₂, hP₂_i]
      simp [m]
    have hm1_lt₂ : m + 1 < (polys₂'.getD i.val []).length := by omega
    have hP₂_B : (polys₂'.getD i.val []).getD (m + 1) 0 = B := by
      rw [getD_nil_eq polys₂' i.val hi₂,
          getD_zero_eq _ (m + 1) (by rw [hP₂_i]; simp; omega)]
      have h_eq : (polys₂'[i.val]'hi₂)[m + 1]'(by rw [hP₂_i]; simp; omega) =
          (M ++ [A, B, C])[m + 1]'(by simp [m]) := by
        congr 1
      rw [h_eq, List.getElem_append_right (Nat.le_add_right m 1)]
      simp [m]

    have hVert_ne_B : ∀ c_v < polys₀.length, ∀ k_v < (polys₀.getD c_v []).length,
        projXY ((polys₀.getD c_v []).getD k_v 0) ≠ projXY B := by
      intro c_v hcv k_v hkv heq
      have hcv₂ : c_v < polys₂'.length := hlen ▸ hcv
      let k_v' : ℕ := if c_v = i.val ∧ k_v = m + 1 then m + 2 else k_v
      have hk_map : k_v' < (polys₀.getD c_v []).length + 1 ∧
          k_v' < (polys₂'.getD c_v []).length ∧
          (c_v, k_v') ≠ (i.val, m + 1) ∧
          (polys₀.getD c_v []).getD k_v 0 = (polys₂'.getD c_v []).getD k_v' 0 := by
        by_cases hci : c_v = i.val
        · subst hci
          have hP₀_len : (polys₀.getD i.val []).length = m + 2 := by
            rw [getD_nil_eq polys₀ i.val i.isLt, hP₀_i]; simp [m]
          by_cases hkm : k_v = m + 1
          · subst hkm
            have hk_eq : k_v' = m + 2 := by simp [k_v']
            refine ⟨by omega, by omega, ?_, ?_⟩
            · intro h; injection h with _ hk; omega
            · rw [hk_eq, getD_nil_eq polys₀ i.val i.isLt, getD_nil_eq polys₂' i.val hi₂,
                  hP₀_i, hP₂_i,
                  getD_zero_eq _ (m + 1) (by simp [m]),
                  getD_zero_eq _ (m + 2) (by simp [m]),
                  List.getElem_append_right (Nat.le_add_right m 1),
                  List.getElem_append_right (Nat.le_add_right m 2)]
              simp [m]
          · have hk_eq : k_v' = k_v := if_neg (fun h => hkm h.2)
            have hkv_le : k_v ≤ m := by omega
            refine ⟨by omega, by omega, ?_, ?_⟩
            · intro h; injection h with _ hk; omega
            · rw [hk_eq, getD_nil_eq polys₀ i.val i.isLt, getD_nil_eq polys₂' i.val hi₂,
                  hP₀_i, hP₂_i,
                  getD_zero_eq _ k_v (by simp; omega),
                  getD_zero_eq _ k_v (by simp; omega)]
              rcases lt_or_eq_of_le hkv_le with hlt | rfl
              · simp [List.getElem_append_left hlt]
              · simp [m]
        · have hk_eq : k_v' = k_v := if_neg (fun h => hci h.1)
          have hcomp_eq : polys₀.getD c_v [] = polys₂'.getD c_v [] := by
            rw [getD_nil_eq polys₀ c_v hcv, getD_nil_eq polys₂' c_v hcv₂]
            exact hOther_eq ⟨c_v, hcv⟩ (fun h => hci (congrArg Fin.val h))
          refine ⟨by omega, ?_, ?_, ?_⟩
          · rw [hk_eq, ← hcomp_eq]; exact hkv
          · intro h; injection h with hc _; exact hci hc
          · rw [hk_eq, hcomp_eq]
      rw [hk_map.2.2.2, ← hP₂_B] at heq
      obtain ⟨hc_eq, hk_eq⟩ := reg_vert_proj_inj hReg₂' hcv₂ hk_map.2.1 hi₂ hm1_lt₂ heq
      exact hk_map.2.2.1 (Prod.ext hc_eq hk_eq)

    have hBgEdge_pos_B : ∀ {c_e k_e : ℕ}, IsBgEdgeIdx polys₀ i m c_e k_e →
        ∃ d : ℝ, 0 < d ∧ ∀ q ∈ polyEdgeSeg2D polys₀ c_e k_e, d < ‖q - projXY B‖ := by
      intro c_e k_e ⟨hce, hke, hne_im⟩
      have hce₂ : c_e < polys₂'.length := hlen ▸ hce
      let k_e' : ℕ := if c_e = i.val ∧ k_e = m + 1 then m + 2 else k_e
      have h_corr : k_e' < (polys₂'.getD c_e []).length ∧
          polyEdgeSeg2D polys₀ c_e k_e = polyEdgeSeg2D polys₂' c_e k_e' ∧
          ¬ (i.val = c_e ∧ (m + 1 = k_e' ∨ m + 1 = (k_e' + 1) % (polys₂'.getD c_e []).length)) := by
        by_cases hci : c_e = i.val
        · subst hci
          have hP₀_len : (polys₀.getD i.val []).length = m + 2 := by
            rw [getD_nil_eq polys₀ i.val i.isLt, hP₀_i]; simp [m]
          have hke_ne_m : k_e ≠ m := fun h => hne_im (Prod.ext rfl h)
          by_cases hkm1 : k_e = m + 1
          · subst hkm1
            have hk_eq : k_e' = m + 2 := by simp [k_e']
            refine ⟨by omega, ?_, ?_⟩
            · unfold polyEdgeSeg2D
              dsimp only
              rw [hk_eq, hP₀_len, hP₂_len,
                  show (m + 1 + 1) % (m + 2) = 0 from Nat.mod_self (m + 2),
                  show (m + 2 + 1) % (m + 3) = 0 from Nat.mod_self (m + 3),
                  getD_nil_eq polys₀ i.val i.isLt, getD_nil_eq polys₂' i.val hi₂,
                  hP₀_i, hP₂_i,
                  getD_zero_eq (M ++ [A, C]) (m + 1) (by simp [m]),
                  getD_zero_eq (M ++ [A, B, C]) (m + 2) (by simp [m]),
                  getD_zero_eq (M ++ [A, C]) 0 (by simp),
                  getD_zero_eq (M ++ [A, B, C]) 0 (by simp),
                  List.getElem_append_right (Nat.le_add_right m 1),
                  List.getElem_append_right (Nat.le_add_right m 2),
                  List.getElem_append_left (show 0 < M.length by omega),
                  List.getElem_append_left (show 0 < M.length by omega)]
              simp [m]
            · rw [hk_eq, hP₂_len, show (m + 2 + 1) % (m + 3) = 0 from Nat.mod_self (m + 3)]
              omega
          · have hk_eq : k_e' = k_e := if_neg (fun h => hkm1 h.2)
            have hke_lt : k_e < m := by omega
            refine ⟨by omega, ?_, ?_⟩
            · unfold polyEdgeSeg2D
              dsimp only
              rw [hk_eq, hP₀_len, hP₂_len,
                  Nat.mod_eq_of_lt (by omega : k_e + 1 < m + 2),
                  Nat.mod_eq_of_lt (by omega : k_e + 1 < m + 3),
                  getD_nil_eq polys₀ i.val i.isLt, getD_nil_eq polys₂' i.val hi₂,
                  hP₀_i, hP₂_i,
                  getD_zero_eq (M ++ [A, C]) k_e (by simp; omega),
                  getD_zero_eq (M ++ [A, B, C]) k_e (by simp; omega),
                  getD_zero_eq (M ++ [A, C]) (k_e + 1) (by simp; omega),
                  getD_zero_eq (M ++ [A, B, C]) (k_e + 1) (by simp; omega),
                  List.getElem_append_left hke_lt,
                  List.getElem_append_left hke_lt]
              congr 2
              by_cases hk1_lt : k_e + 1 < m
              · simp [List.getElem_append_left hk1_lt]
              · have hk1_eq : k_e + 1 = m := by omega
                simp [hk1_eq, m]
            · rw [hk_eq, hP₂_len, Nat.mod_eq_of_lt (by omega : k_e + 1 < m + 3)]
              omega
        · have hk_eq : k_e' = k_e := if_neg (fun h => hci h.1)
          have hcomp_eq : polys₀.getD c_e [] = polys₂'.getD c_e [] := by
            rw [getD_nil_eq polys₀ c_e hce, getD_nil_eq polys₂' c_e hce₂]
            exact hOther_eq ⟨c_e, hce⟩ (fun h => hci (congrArg Fin.val h))
          refine ⟨by rw [hk_eq, ← hcomp_eq]; exact hke, ?_, ?_⟩
          · unfold polyEdgeSeg2D
            simp only [hk_eq, hcomp_eq]
          · rintro ⟨rfl, _⟩
            exact hci rfl
      rw [h_corr.2.1, ← hP₂_B]
      exact reg_vert_edge_pos_dist hReg₂' hi₂ hm1_lt₂ hce₂ h_corr.1 h_corr.2.2

    
    set I_V₀ : Set (ℕ × ℕ) := {p | p.1 < polys₀.length ∧ p.2 < (polys₀.getD p.1 []).length}
    have hIV₀_fin : I_V₀.Finite := validIdxSet_finite polys₀
    set I_bg : Set (ℕ × ℕ) := {p | IsBgEdgeIdx polys₀ i m p.1 p.2}
    have hIbg_fin : I_bg.Finite := hIV₀_fin.subset (fun p hp => ⟨hp.1, hp.2.1⟩)
    set V_bg : Set (ℝ × ℝ) := {v | IsBgVertOrB2D polys₀ (projXY B) v}
    have hVbg_fin : V_bg.Finite := bgVertOrB_finite polys₀ (projXY B)

    
    set S₂ : Set ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) :=
      {t ∈ I_bg ×ˢ (I_bg ×ˢ I_bg) | t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2}
    have hS₂_fin : S₂.Finite := (hIbg_fin.prod (hIbg_fin.prod hIbg_fin)).subset (fun _ h => h.1)
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := finite_uniform_pos_bound S₂ hS₂_fin
      (fun t d => ∀ p₁ ∈ polyEdgeSeg2D polys₀ t.1.1 t.1.2,
                  ∀ p₂ ∈ polyEdgeSeg2D polys₀ t.2.1.1 t.2.1.2,
                  ∀ p₃ ∈ polyEdgeSeg2D polys₀ t.2.2.1 t.2.2.2,
                    2 * d < ‖p₁ - p₂‖ + ‖p₂ - p₃‖)
      (fun _ _ d₁ d₂ hd h p₁ hp₁ p₂ hp₂ p₃ hp₃ => by linarith [h p₁ hp₁ p₂ hp₂ p₃ hp₃])
      (fun ⟨e₁, e₂, e₃⟩ ⟨⟨he₁, he₂, he₃⟩, h12, h13, h23⟩ =>
        reg_triple_edges_pos_dist he₁.1 he₁.2.1 he₂.1 he₂.2.1 he₃.1 he₃.2.1 h12 h13 h23)

    
    set S₃ : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {p ∈ V_bg ×ˢ V_bg | p.1 ≠ p.2}
    have hS₃_fin : S₃.Finite := (hVbg_fin.prod hVbg_fin).subset (fun _ h => h.1)
    obtain ⟨δ₃, hδ₃_pos, hδ₃⟩ := finite_uniform_pos_bound S₃ hS₃_fin
      (fun p d => 2 * d < ‖p.1 - p.2‖)
      (fun _ _ d₁ d₂ hd h => by linarith)
      (fun ⟨v₁, v₂⟩ ⟨_, hne⟩ => by
        have hpos : 0 < ‖v₁ - v₂‖ := norm_sub_pos_iff.mpr hne
        exact ⟨‖v₁ - v₂‖ / 4, by linarith, by linarith⟩)

    
    obtain ⟨δ₅, hδ₅_pos, hδ₅⟩ := finite_uniform_pos_bound I_bg hIbg_fin
      (fun e d => ∀ q ∈ polyEdgeSeg2D polys₀ e.1 e.2, d < ‖q - projXY B‖)
      (fun _ _ d₁ d₂ hd h q hq => lt_of_le_of_lt hd (h q hq))
      (fun e he => hBgEdge_pos_B he)

    
    set S₆ : Set ((ℕ × ℕ) × (ℕ × ℕ)) :=
      {p ∈ I_V₀ ×ˢ I_bg |
        ¬ (p.1.1 = p.2.1 ∧
            (p.1.2 = p.2.2 ∨ p.1.2 = (p.2.2 + 1) % (polys₀.getD p.2.1 []).length))}
    have hS₆_fin : S₆.Finite := (hIV₀_fin.prod hIbg_fin).subset (fun _ h => h.1)
    obtain ⟨δ₆, hδ₆_pos, hδ₆⟩ := finite_uniform_pos_bound S₆ hS₆_fin
      (fun p d => ∀ q ∈ polyEdgeSeg2D polys₀ p.2.1 p.2.2,
        d < ‖q - projXY ((polys₀.getD p.1.1 []).getD p.1.2 0)‖)
      (fun _ _ d₁ d₂ hd h q hq => lt_of_le_of_lt hd (h q hq))
      (fun ⟨v, e⟩ ⟨⟨hv, he⟩, hnon⟩ =>
        reg_vert_edge_pos_dist hReg₀ hv.1 hv.2 he.1 he.2.1 hnon)

    
    set S₇ : Set ℕ := {c | c < polys₀.length ∧ c ≠ i.val}
    have hS₇_fin : S₇.Finite := (Set.finite_lt_nat polys₀.length).subset (fun _ h => h.1)
    obtain ⟨δ₇, hδ₇_pos, hδ₇⟩ := finite_uniform_pos_bound S₇ hS₇_fin
      (fun c d =>
        let Pc := polys₀.getD c []
        let q₀ := projXY (Pc.getD 0 0)
        let q₁ := projXY (Pc.getD 1 0)
        let q₂ := projXY (Pc.getD 2 0)
        2 * d < ‖((q₀.1 + q₁.1) / 2, (q₀.2 + q₁.2) / 2) -
                  ((q₁.1 + q₂.1) / 2, (q₁.2 + q₂.2) / 2)‖)
      (fun _ _ d₁ d₂ hd h => by dsimp only at h ⊢; linarith)
      (fun c ⟨hc, _⟩ => by
        dsimp only
        set Pc := polys₀.getD c []
        have hlen3 : 3 ≤ Pc.length := by
          dsimp [Pc]; rw [getD_nil_eq polys₀ c hc]
          exact (hReg₀.1.2.1 _ (List.getElem_mem hc)).1
        set q₀ := projXY (Pc.getD 0 0)
        set q₁ := projXY (Pc.getD 1 0)
        set q₂ := projXY (Pc.getD 2 0)
        have hq₀₂ : q₀ ≠ q₂ := by
          intro heq
          obtain ⟨_, hk⟩ := reg_vert_proj_inj hReg₀ hc (by omega : 0 < Pc.length)
            hc (by omega : 2 < Pc.length) heq
          omega
        have hmid_ne : ((q₀.1 + q₁.1) / 2, (q₀.2 + q₁.2) / 2) ≠
            ((q₁.1 + q₂.1) / 2, (q₁.2 + q₂.2) / 2) := by
          intro heq
          rcases Prod.mk.inj heq with ⟨h1, h2⟩
          exact hq₀₂ (Prod.ext (by linarith) (by linarith))
        have hpos : 0 < ‖((q₀.1 + q₁.1) / 2, (q₀.2 + q₁.2) / 2) -
            ((q₁.1 + q₂.1) / 2, (q₁.2 + q₂.2) / 2)‖ := norm_sub_pos_iff.mpr hmid_ne
        exact ⟨‖((q₀.1 + q₁.1) / 2, (q₀.2 + q₁.2) / 2) -
          ((q₁.1 + q₂.1) / 2, (q₁.2 + q₂.2) / 2)‖ / 4, by linarith, by linarith⟩)

    set δ₀ := min δ₂ (min δ₃ (min δ₅ (min δ₆ δ₇)))
    have hδ₀_pos : 0 < δ₀ :=
      lt_min hδ₂_pos (lt_min hδ₃_pos (lt_min hδ₅_pos (lt_min hδ₆_pos hδ₇_pos)))
    have hle₂ : δ₀ ≤ δ₂ := min_le_left _ _
    have hle₃ : δ₀ ≤ δ₃ := le_trans (min_le_right _ _) (min_le_left _ _)
    have hle₅ : δ₀ ≤ δ₅ :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have hle₆ : δ₀ ≤ δ₆ :=
      le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
    have hle₇ : δ₀ ≤ δ₇ :=
      le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))

    refine ⟨δ₀, hδ₀_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro c₁ k₁ c₂ k₂ c₃ k₃ he₁ he₂ he₃ h12 h13 h23 p₁ hp₁ p₂ hp₂ p₃ hp₃
      have h := hδ₂ ((c₁, k₁), (c₂, k₂), (c₃, k₃)) ⟨⟨he₁, he₂, he₃⟩, h12, h13, h23⟩
        p₁ hp₁ p₂ hp₂ p₃ hp₃
      linarith
    · intro v₁ v₂ hv₁ hv₂ hne
      have h := hδ₃ (v₁, v₂) ⟨⟨hv₁, hv₂⟩, hne⟩
      linarith
    · intro c_v hcv k_v hkv
      have hv : IsBgVertOrB2D polys₀ (projXY B) (projXY ((polys₀.getD c_v []).getD k_v 0)) :=
        Or.inr ⟨c_v, hcv, k_v, hkv, rfl⟩
      have hb : IsBgVertOrB2D polys₀ (projXY B) (projXY B) := Or.inl rfl
      have h := hδ₃ (projXY ((polys₀.getD c_v []).getD k_v 0), projXY B)
        ⟨⟨hv, hb⟩, hVert_ne_B c_v hcv k_v hkv⟩
      linarith
    · intro c_e k_e he q hq
      exact lt_of_le_of_lt hle₅ (hδ₅ (c_e, k_e) he q hq)
    · intro c_v hcv k_v hkv c_e k_e he hnon q hq
      exact lt_of_le_of_lt hle₆ (hδ₆ ((c_v, k_v), (c_e, k_e)) ⟨⟨⟨hcv, hkv⟩, he⟩, hnon⟩ q hq)
    · intro c hc hcne
      have h := hδ₇ c ⟨hc, hcne⟩
      dsimp only at h ⊢
      linarith

  
  
  
  refine ⟨hPart1, ?_⟩
  intro δ₀ K gAC gAB gBC hRad hK_ge3 hK_diam
    hgAC_0 hgAC_K hgAB_0 hgAB_K hgBC_0 hgBC_K hBdy_props hBdy_chords

  set a := projXY A
  set b := projXY B
  set c := projXY C
  set m := M.length
  have hDet2D : det2D (b - a) (c - a) ≠ 0 := hDet
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have h20K_pos : (0 : ℝ) < 20 * (K : ℝ) := by positivity

  
  have isBgClearChord2D_symm : ∀ {q₁ q₂ : ℝ × ℝ},
      IsBgClearChord2D polys₀ i m b q₁ q₂ → IsBgClearChord2D polys₀ i m b q₂ q₁ := by
    rintro q₁ q₂ ⟨hne, hVert, hEdge, hCross⟩
    refine ⟨hne.symm, ?_, ?_, ?_⟩
    · intro v hv hv₂ hv₁
      have heq : det2D (q₁ - q₂) (v - q₂) = -det2D (q₂ - q₁) (v - q₁) := by
        dsimp [det2D]; ring
      rw [heq]
      exact neg_ne_zero.mpr (hVert v hv hv₁ hv₂)
    · intro ce ke he
      dsimp only
      have heq : det2D (q₁ - q₂)
          (projXY ((polys₀.getD ce []).getD ((ke + 1) % (polys₀.getD ce []).length) 0) -
            projXY ((polys₀.getD ce []).getD ke 0)) =
        -det2D (q₂ - q₁)
          (projXY ((polys₀.getD ce []).getD ((ke + 1) % (polys₀.getD ce []).length) 0) -
            projXY ((polys₀.getD ce []).getD ke 0)) := by
        dsimp [det2D]; ring
      rw [heq]
      exact neg_ne_zero.mpr (hEdge ce ke he)
    · intro c₁ k₁ c₂ k₂ he₁ he₂ h12 x hx₁ hx₂ hx₂' hx₁'
      have heq : det2D (q₁ - q₂) (x - q₂) = -det2D (q₂ - q₁) (x - q₁) := by
        dsimp [det2D]; ring
      rw [heq]
      exact neg_ne_zero.mpr (hCross c₁ k₁ c₂ k₂ he₁ he₂ h12 x hx₁ hx₂ hx₁' hx₂')

  
  have edge_inter_subsingleton : ∀ {c₁ k₁ c₂ k₂ : ℕ},
      c₁ < polys₀.length → k₁ < (polys₀.getD c₁ []).length →
      c₂ < polys₀.length → k₂ < (polys₀.getD c₂ []).length →
      (c₁, k₁) ≠ (c₂, k₂) →
      (polyEdgeSeg2D polys₀ c₁ k₁ ∩ polyEdgeSeg2D polys₀ c₂ k₂).Subsingleton := by
    intro c₁ k₁ c₂ k₂ hc₁ hk₁ hc₂ hk₂ hne x ⟨hx₁, hx₂⟩ y ⟨hy₁, hy₂⟩
    by_contra hxy_ne
    unfold polyEdgeSeg2D at hx₁ hx₂ hy₁ hy₂
    dsimp only at hx₁ hx₂ hy₁ hy₂
    set P₁ := polys₀.getD c₁ []
    set P₂ := polys₀.getD c₂ []
    set u₁ := projXY (P₁.getD k₁ 0)
    set w₁ := projXY (P₁.getD ((k₁ + 1) % P₁.length) 0)
    set u₂ := projXY (P₂.getD k₂ 0)
    set w₂ := projXY (P₂.getD ((k₂ + 1) % P₂.length) 0)
    rw [segment_eq_image] at hx₁ hx₂ hy₁ hy₂
    rcases hx₁ with ⟨α₁, ⟨hα₁_0, hα₁_1⟩, hα₁_eq⟩
    rcases hy₁ with ⟨β₁, ⟨hβ₁_0, hβ₁_1⟩, hβ₁_eq⟩
    rcases hx₂ with ⟨α₂, ⟨hα₂_0, hα₂_1⟩, hα₂_eq⟩
    rcases hy₂ with ⟨β₂, ⟨hβ₂_0, hβ₂_1⟩, hβ₂_eq⟩
    dsimp only at hα₁_eq hβ₁_eq hα₂_eq hβ₂_eq
    have hαβ₁ : α₁ ≠ β₁ := fun heq => hxy_ne (by rw [← hα₁_eq, ← hβ₁_eq, heq])
    have hαβ₂ : α₂ ≠ β₂ := fun heq => hxy_ne (by rw [← hα₂_eq, ← hβ₂_eq, heq])
    set γ₁ := (α₁ + β₁) / 2
    set γ₂ := (α₂ + β₂) / 2
    have hγ₁ : γ₁ ∈ Set.Ioo (0 : ℝ) 1 := by
      refine ⟨?_, ?_⟩
      · by_contra hle; exact hαβ₁ (by dsimp [γ₁] at hle; linarith)
      · by_contra hge; exact hαβ₁ (by dsimp [γ₁] at hge; linarith)
    have hγ₂ : γ₂ ∈ Set.Ioo (0 : ℝ) 1 := by
      refine ⟨?_, ?_⟩
      · by_contra hle; exact hαβ₂ (by dsimp [γ₂] at hle; linarith)
      · by_contra hge; exact hαβ₂ (by dsimp [γ₂] at hge; linarith)
    set mid := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
    have hmid₁ : mid = (1 - γ₁) • u₁ + γ₁ • w₁ := by
      dsimp [mid, γ₁]; rw [← hα₁_eq, ← hβ₁_eq]
      ext <;>
      · dsimp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
    have hmid₂ : mid = (1 - γ₂) • u₂ + γ₂ • w₂ := by
      dsimp [mid, γ₂]; rw [← hα₂_eq, ← hβ₂_eq]
      ext <;>
      · dsimp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
    have hk₁' : k₁ < (polys₀[c₁]'hc₁).length := by rwa [← getD_nil_eq polys₀ c₁ hc₁]
    have hk₂' : k₂ < (polys₀[c₂]'hc₂).length := by rwa [← getD_nil_eq polys₀ c₂ hc₂]
    have hpl₁ : projXY (plCurve (polys₀[c₁]'hc₁) ((k₁ : ℝ) + γ₁)) = mid := by
      rw [plCurve_edge_mod (polys₀[c₁]'hc₁) k₁ hk₁' γ₁ hγ₁,
          ← getD_nil_eq polys₀ c₁ hc₁, projXY_add, projXY_smul, projXY_smul, hmid₁]
    have hpl₂ : projXY (plCurve (polys₀[c₂]'hc₂) ((k₂ : ℝ) + γ₂)) = mid := by
      rw [plCurve_edge_mod (polys₀[c₂]'hc₂) k₂ hk₂' γ₂ hγ₂,
          ← getD_nil_eq polys₀ c₂ hc₂, projXY_add, projXY_smul, projXY_smul, hmid₂]
    have hparam_ne : (c₁, (k₁ : ℝ) + γ₁) ≠ (c₂, (k₂ : ℝ) + γ₂) := by
      intro heq
      rcases Prod.mk.inj heq with ⟨rfl, hs⟩
      have h1 : (k₁ : ℝ) < (k₂ : ℝ) + 1 := by linarith [hγ₁.1, hγ₂.2]
      have h2 : (k₂ : ℝ) < (k₁ : ℝ) + 1 := by linarith [hγ₂.1, hγ₁.2]
      have h1n : k₁ < k₂ + 1 := by exact_mod_cast h1
      have h2n : k₂ < k₁ + 1 := by exact_mod_cast h2
      exact hne (Prod.ext rfl (by omega))
    obtain ⟨hdet_ne, _⟩ := hReg₀.2.2.2 ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ ⟨k₁, hk₁'⟩ ⟨k₂, hk₂'⟩
      ((k₁ : ℝ) + γ₁) ⟨by linarith [hγ₁.1], by linarith [hγ₁.2]⟩
      ((k₂ : ℝ) + γ₂) ⟨by linarith [hγ₂.1], by linarith [hγ₂.2]⟩
      hparam_ne (hpl₁.trans hpl₂.symm)
    have hdet_uw : det2D (w₁ - u₁) (w₂ - u₂) ≠ 0 := by
      have hu₁ : u₁ = projXY ((polys₀[c₁]'hc₁)[k₁]'hk₁') := by
        dsimp [u₁, P₁]; rw [getD_nil_eq polys₀ c₁ hc₁, getD_zero_eq _ k₁ hk₁']
      have hw₁ : w₁ = projXY ((polys₀[c₁]'hc₁)[(k₁ + 1) % (polys₀[c₁]'hc₁).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk₁'))) := by
        dsimp [w₁, P₁]; rw [getD_nil_eq polys₀ c₁ hc₁, getD_zero_eq _ _ (Nat.mod_lt _ (Nat.zero_lt_of_lt hk₁'))]
      have hu₂ : u₂ = projXY ((polys₀[c₂]'hc₂)[k₂]'hk₂') := by
        dsimp [u₂, P₂]; rw [getD_nil_eq polys₀ c₂ hc₂, getD_zero_eq _ k₂ hk₂']
      have hw₂ : w₂ = projXY ((polys₀[c₂]'hc₂)[(k₂ + 1) % (polys₀[c₂]'hc₂).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk₂'))) := by
        dsimp [w₂, P₂]; rw [getD_nil_eq polys₀ c₂ hc₂, getD_zero_eq _ _ (Nat.mod_lt _ (Nat.zero_lt_of_lt hk₂'))]
      rw [hu₁, hw₁, hu₂, hw₂]
      exact hdet_ne
    have hdiff₁ : y - x = (β₁ - α₁) • (w₁ - u₁) := by
      rw [← hα₁_eq, ← hβ₁_eq]
      ext <;>
      · dsimp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
    have hdiff₂ : y - x = (β₂ - α₂) • (w₂ - u₂) := by
      rw [← hα₂_eq, ← hβ₂_eq]
      ext <;>
      · dsimp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
    have hzero : (β₁ - α₁) * (β₂ - α₂) * det2D (w₁ - u₁) (w₂ - u₂) = 0 := by
      calc (β₁ - α₁) * (β₂ - α₂) * det2D (w₁ - u₁) (w₂ - u₂)
          = det2D ((β₁ - α₁) • (w₁ - u₁)) ((β₂ - α₂) • (w₂ - u₂)) := by
              dsimp [det2D]; ring
        _ = det2D (y - x) (y - x) := by rw [← hdiff₁, ← hdiff₂]
        _ = 0 := by dsimp [det2D]; ring
    exact mul_ne_zero
      (mul_ne_zero (sub_ne_zero.mpr hαβ₁.symm) (sub_ne_zero.mpr hαβ₂.symm))
      hdet_uw hzero

  set I_V₀ : Set (ℕ × ℕ) := {p | p.1 < polys₀.length ∧ p.2 < (polys₀.getD p.1 []).length}
  have hIV₀_fin : I_V₀.Finite := validIdxSet_finite polys₀
  set V_bg : Set (ℝ × ℝ) := {v | IsBgVertOrB2D polys₀ b v}
  have hVbg_fin : V_bg.Finite := bgVertOrB_finite polys₀ b

  set X_cross : Set (ℝ × ℝ) :=
    ⋃ e₁ ∈ I_V₀, ⋃ e₂ ∈ I_V₀,
      if e₁ = e₂ then (∅ : Set (ℝ × ℝ))
      else polyEdgeSeg2D polys₀ e₁.1 e₁.2 ∩ polyEdgeSeg2D polys₀ e₂.1 e₂.2
  have hXcross_fin : X_cross.Finite := by
    refine hIV₀_fin.biUnion (fun e₁ he₁ => hIV₀_fin.biUnion (fun e₂ he₂ => ?_))
    split_ifs with heq
    · exact Set.finite_empty
    · exact (edge_inter_subsingleton he₁.1 he₁.2 he₂.1 he₂.2 heq).finite

  let edgeBaseDir : ℕ × ℕ → (ℝ × ℝ) × (ℝ × ℝ) := fun p =>
    let P := polys₀.getD p.1 []
    (projXY (P.getD p.2 0),
     projXY (P.getD ((p.2 + 1) % P.length) 0) - projXY (P.getD p.2 0))
  set D_edges : Set ((ℝ × ℝ) × (ℝ × ℝ)) := edgeBaseDir '' I_V₀
  have hDedges_fin : D_edges.Finite := hIV₀_fin.image edgeBaseDir
  have hDedges_ne : ∀ ed ∈ D_edges, ed.2 ≠ (0, 0) := by
    rintro _ ⟨⟨ce, ke⟩, ⟨hce, hke⟩, rfl⟩
    dsimp only [edgeBaseDir]
    have hke' : ke < (polys₀[ce]'hce).length := by rwa [← getD_nil_eq polys₀ ce hce]
    rw [getD_nil_eq polys₀ ce hce,
        getD_zero_eq _ ke hke',
        getD_zero_eq _ _ (Nat.mod_lt _ (Nat.zero_lt_of_lt hke'))]
    exact sub_ne_zero.mpr (hReg₀.2.1 _ (List.getElem_mem hce) ⟨ke, hke'⟩)

  
  have exists_single_gp_pt_in_box : ∀ (F' : Set (ℝ × ℝ)), F'.Finite →
      ∀ (r c_idx : ℕ),
      ∃ p : ℝ × ℝ,
        |baryCoordB a b c p - (r : ℝ) / (K : ℝ)| < 1 / (20 * (K : ℝ)) ∧
        |baryCoordC a b c p - (c_idx : ℝ) / (K : ℝ)| < 1 / (20 * (K : ℝ)) ∧
        p ∉ F' ∧
        IsBgClearPt2D polys₀ i m b p ∧
        (∀ q ∈ F', IsBgClearChord2D polys₀ i m b p q ∧ IsBgClearChord2D polys₀ i m b q p) := by
    intro F' hF' r c_idx
    set L_bad : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
      D_edges ∪ ⋃ q ∈ F',
        (((fun v => (q, v - q)) '' (V_bg \ {q})) ∪
         ((fun ed => (q, ed.2)) '' D_edges) ∪
         ((fun x => (q, x - q)) '' (X_cross \ {q})))
    have hLbad_fin : L_bad.Finite :=
      hDedges_fin.union (hF'.biUnion (fun q _ =>
        (((hVbg_fin.sdiff).image _).union (hDedges_fin.image _)).union ((hXcross_fin.sdiff).image _)))
    have hLbad_dir : ∀ l ∈ L_bad, l.2 ≠ (0, 0) := by
      intro l hl
      rcases hl with hd | hqU
      · exact hDedges_ne l hd
      · rw [Set.mem_iUnion₂] at hqU
        rcases hqU with ⟨q, _, ((⟨v, hv, rfl⟩ | ⟨ed, hed, rfl⟩) | ⟨x, hx, rfl⟩)⟩
        · exact sub_ne_zero.mpr hv.2
        · exact hDedges_ne ed hed
        · exact sub_ne_zero.mpr hx.2

    have hSlope_nondeg : ∀ l ∈ L_bad,
        det2D l.2 (b - a) ≠ 0 ∨ det2D l.2 (c - a) ≠ 0 := by
      intro l hl
      by_contra hboth
      push_neg at hboth
      rcases hboth with ⟨hMB, hMC⟩
      have h1 : l.2.1 * det2D (b - a) (c - a) =
          (b.1 - a.1) * det2D l.2 (c - a) - (c.1 - a.1) * det2D l.2 (b - a) := by
        dsimp [det2D]; ring
      have h2 : l.2.2 * det2D (b - a) (c - a) =
          (b.2 - a.2) * det2D l.2 (c - a) - (c.2 - a.2) * det2D l.2 (b - a) := by
        dsimp [det2D]; ring
      rw [hMB, hMC, mul_zero, mul_zero, sub_self] at h1 h2
      have hl1 : l.2.1 = 0 := (mul_eq_zero.mp h1).resolve_right hDet2D
      have hl2 : l.2.2 = 0 := (mul_eq_zero.mp h2).resolve_right hDet2D
      exact hLbad_dir l hl (Prod.ext hl1 hl2)

    have hEps_pos : 0 < 1 / (20 * (K : ℝ)) := by positivity
    set I_B := Set.Ioo ((r : ℝ) / (K : ℝ) - 1 / (20 * (K : ℝ)))
                       ((r : ℝ) / (K : ℝ) + 1 / (20 * (K : ℝ)))
    set Bad_β : Set ℝ :=
      (baryCoordB a b c '' (F' ∪ V_bg)) ∪
      ((fun l : (ℝ × ℝ) × (ℝ × ℝ) => -det2D l.2 (a - l.1) / det2D l.2 (b - a)) '' L_bad)
    have hBadβ_fin : Bad_β.Finite :=
      ((hF'.union hVbg_fin).image _).union (hLbad_fin.image _)
    obtain ⟨β, hβ_mem, hβ_not⟩ :=
      ((Set.Ioo_infinite (by linarith :
        (r : ℝ) / (K : ℝ) - 1 / (20 * (K : ℝ)) <
          (r : ℝ) / (K : ℝ) + 1 / (20 * (K : ℝ)))).sdiff hBadβ_fin).nonempty

    set I_C := Set.Ioo ((c_idx : ℝ) / (K : ℝ) - 1 / (20 * (K : ℝ)))
                       ((c_idx : ℝ) / (K : ℝ) + 1 / (20 * (K : ℝ)))
    set Bad_γ : Set ℝ :=
      (fun l : (ℝ × ℝ) × (ℝ × ℝ) =>
        -(det2D l.2 (a - l.1) + β * det2D l.2 (b - a)) / det2D l.2 (c - a)) '' L_bad
    have hBadγ_fin : Bad_γ.Finite := hLbad_fin.image _
    obtain ⟨γ, hγ_mem, hγ_not⟩ :=
      ((Set.Ioo_infinite (by linarith :
        (c_idx : ℝ) / (K : ℝ) - 1 / (20 * (K : ℝ)) <
          (c_idx : ℝ) / (K : ℝ) + 1 / (20 * (K : ℝ)))).sdiff hBadγ_fin).nonempty

    set p : ℝ × ℝ := a + β • (b - a) + γ • (c - a)
    obtain ⟨hB_p, hC_p⟩ := bary_unique_2D a b c p β γ hDet2D rfl
    have hp_not_FV : p ∉ F' ∪ V_bg := by
      intro hp_in
      exact hβ_not (Or.inl ⟨p, hp_in, hB_p⟩)

    have hp_avoid_lines : ∀ l ∈ L_bad, det2D l.2 (p - l.1) ≠ 0 := by
      intro l hl hzero
      have hexp : det2D l.2 (p - l.1) =
          det2D l.2 (a - l.1) + β * det2D l.2 (b - a) + γ * det2D l.2 (c - a) := by
        dsimp [p, det2D]; ring
      rw [hexp] at hzero
      by_cases hMC : det2D l.2 (c - a) = 0
      · have hMB : det2D l.2 (b - a) ≠ 0 := (hSlope_nondeg l hl).resolve_right (fun h => h hMC)
        rw [hMC, mul_zero, add_zero] at hzero
        have hβ_eq : -det2D l.2 (a - l.1) / det2D l.2 (b - a) = β := by
          rw [div_eq_iff hMB]; linarith
        exact hβ_not (Or.inr ⟨l, hl, hβ_eq⟩)
      · have hγ_eq :
            -(det2D l.2 (a - l.1) + β * det2D l.2 (b - a)) / det2D l.2 (c - a) = γ := by
          rw [div_eq_iff hMC]; linarith
        exact hγ_not ⟨l, hl, hγ_eq⟩

    have det_swap_neg : ∀ u w : ℝ × ℝ, det2D u w = -det2D w u := by
      intro u w; dsimp [det2D]; ring

    refine ⟨p, ?_, ?_, fun hpF => hp_not_FV (Or.inl hpF), ?_, ?_⟩
    · rw [hB_p, abs_lt]
      exact ⟨by linarith [hβ_mem.1], by linarith [hβ_mem.2]⟩
    · rw [hC_p, abs_lt]
      exact ⟨by linarith [hγ_mem.1], by linarith [hγ_mem.2]⟩
    · refine ⟨fun hpV => hp_not_FV (Or.inr hpV), ?_⟩
      intro ce ke he
      have hmem : edgeBaseDir (ce, ke) ∈ L_bad := Or.inl ⟨(ce, ke), ⟨he.1, he.2.1⟩, rfl⟩
      exact hp_avoid_lines (edgeBaseDir (ce, ke)) hmem
    · intro q hqF
      have hqp : q ≠ p := fun heq => hp_not_FV (Or.inl (heq ▸ hqF))
      have hChord_qp : IsBgClearChord2D polys₀ i m b q p := by
        refine ⟨hqp, ?_, ?_, ?_⟩
        · intro v hv hvq _
          rw [det_swap_neg (p - q) (v - q)]
          refine neg_ne_zero.mpr (hp_avoid_lines (q, v - q) ?_)
          exact Or.inr (Set.mem_biUnion hqF (Or.inl (Or.inl ⟨v, ⟨hv, hvq⟩, rfl⟩)))
        · intro ce ke he
          dsimp only
          rw [det_swap_neg (p - q) _]
          refine neg_ne_zero.mpr (hp_avoid_lines (q, (edgeBaseDir (ce, ke)).2) ?_)
          exact Or.inr (Set.mem_biUnion hqF
            (Or.inl (Or.inr ⟨edgeBaseDir (ce, ke), ⟨(ce, ke), ⟨he.1, he.2.1⟩, rfl⟩, rfl⟩)))
        · intro c₁ k₁ c₂ k₂ he₁ he₂ h12 x hx₁ hx₂ hxq _
          have hx_mem : x ∈ X_cross := by
            rw [Set.mem_iUnion₂]
            refine ⟨(c₁, k₁), ⟨he₁.1, he₁.2.1⟩, ?_⟩
            rw [Set.mem_iUnion₂]
            refine ⟨(c₂, k₂), ⟨he₂.1, he₂.2.1⟩, ?_⟩
            simp only [if_neg h12]
            exact ⟨hx₁, hx₂⟩
          rw [det_swap_neg (p - q) (x - q)]
          refine neg_ne_zero.mpr (hp_avoid_lines (q, x - q) ?_)
          exact Or.inr (Set.mem_biUnion hqF (Or.inr ⟨x, ⟨hx_mem, hxq⟩, rfl⟩))
      exact ⟨isBgClearChord2D_symm hChord_qp, hChord_qp⟩

  
  have exists_gp_list : ∀ (todo : List (Fin K × Fin K)), todo.Nodup →
      ∀ (F' : Set (ℝ × ℝ)), F'.Finite →
      ∃ fn : Fin K × Fin K → ℝ × ℝ,
        (∀ u ∈ todo,
          |baryCoordB a b c (fn u) - (u.1.val : ℝ) / (K : ℝ)| < 1 / (20 * (K : ℝ)) ∧
          |baryCoordC a b c (fn u) - (u.2.val : ℝ) / (K : ℝ)| < 1 / (20 * (K : ℝ)) ∧
          fn u ∉ F' ∧
          IsBgClearPt2D polys₀ i m b (fn u) ∧
          (∀ q ∈ F', IsBgClearChord2D polys₀ i m b (fn u) q ∧
            IsBgClearChord2D polys₀ i m b q (fn u))) ∧
        (∀ u ∈ todo, ∀ v ∈ todo, u ≠ v →
          IsBgClearChord2D polys₀ i m b (fn u) (fn v) ∧
          IsBgClearChord2D polys₀ i m b (fn v) (fn u)) := by
    intro todo hNodup
    induction todo with
    | nil =>
        intro F' _
        exact ⟨fun _ => (0, 0), fun _ h => False.elim (List.not_mem_nil h),
          fun _ h => False.elim (List.not_mem_nil h)⟩
    | cons u rest ih =>
        intro F' hF'
        rw [List.nodup_cons] at hNodup
        rcases hNodup with ⟨hu_not_mem, hRest_nodup⟩
        obtain ⟨p_u, hpB, hpC, hp_notF, hp_clr, hp_chF⟩ :=
          exists_single_gp_pt_in_box F' hF' u.1.val u.2.val
        obtain ⟨fn_r, hfn_unary, hfn_pair⟩ := ih hRest_nodup (insert p_u F') (hF'.insert p_u)
        let fn : Fin K × Fin K → ℝ × ℝ := fun x => if x = u then p_u else fn_r x
        refine ⟨fn, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx_rest
          · dsimp only [fn]; rw [if_pos rfl]
            exact ⟨hpB, hpC, hp_notF, hp_clr, hp_chF⟩
          · have hxu : x ≠ u := fun heq => hu_not_mem (heq ▸ hx_rest)
            dsimp only [fn]; rw [if_neg hxu]
            obtain ⟨hB_x, hC_x, hnot_x, hclr_x, hch_x⟩ := hfn_unary x hx_rest
            refine ⟨hB_x, hC_x, fun h => hnot_x (Set.mem_insert_of_mem p_u h), hclr_x, ?_⟩
            intro q hq
            exact hch_x q (Set.mem_insert_of_mem p_u hq)
        · intro x hx y hy hxy
          rcases List.mem_cons.mp hx with hxu_eq | hx_rest
          · subst x
            rcases List.mem_cons.mp hy with hyu_eq | hy_rest
            · subst y; exact False.elim (hxy rfl)
            · have hyu : y ≠ u := fun heq => hu_not_mem (heq ▸ hy_rest)
              dsimp only [fn]; rw [if_pos rfl, if_neg hyu]
              have hch := (hfn_unary y hy_rest).2.2.2.2 p_u (Set.mem_insert p_u F')
              exact ⟨hch.2, hch.1⟩
          · have hxu : x ≠ u := fun heq => hu_not_mem (heq ▸ hx_rest)
            rcases List.mem_cons.mp hy with hyu_eq | hy_rest
            · subst y
              dsimp only [fn]; rw [if_neg hxu, if_pos rfl]
              exact (hfn_unary x hx_rest).2.2.2.2 p_u (Set.mem_insert p_u F')
            · have hyu : y ≠ u := fun heq => hu_not_mem (heq ▸ hy_rest)
              dsimp only [fn]; rw [if_neg hxu, if_neg hyu]
              exact hfn_pair x hx_rest y hy_rest hxy

  set F_bdy : Set (ℝ × ℝ) :=
    ({a, b, c} : Set (ℝ × ℝ)) ∪
    Set.range (fun k : Fin (K + 1) => projXY (gAC k.val)) ∪
    Set.range (fun k : Fin (K + 1) => projXY (gAB k.val)) ∪
    Set.range (fun k : Fin (K + 1) => projXY (gBC k.val))
  have hFbdy_fin : F_bdy.Finite :=
    (((((Set.finite_singleton c).insert b).insert a).union (Set.finite_range _)).union
      (Set.finite_range _)).union (Set.finite_range _)

  set allIdx : List (Fin K × Fin K) := (Finset.univ : Finset (Fin K × Fin K)).toList
  obtain ⟨fn_gp, hgp_unary, hgp_pair⟩ :=
    exists_gp_list allIdx (Finset.nodup_toList _) F_bdy hFbdy_fin

  let intPt : ℕ → ℕ → ℝ × ℝ := fun r c_idx =>
    if h : r < K ∧ c_idx < K then fn_gp (⟨r, h.1⟩, ⟨c_idx, h.2⟩) else (0, 0)

  have hInt_unary : ∀ r (hr : r < K) c_idx (hc : c_idx < K),
      |baryCoordB a b c (intPt r c_idx) - (r : ℝ) / (K : ℝ)| < 1 / (20 * (K : ℝ)) ∧
      |baryCoordC a b c (intPt r c_idx) - (c_idx : ℝ) / (K : ℝ)| < 1 / (20 * (K : ℝ)) ∧
      IsBgClearPt2D polys₀ i m b (intPt r c_idx) ∧
      (∀ q ∈ F_bdy, IsBgClearChord2D polys₀ i m b (intPt r c_idx) q ∧
        IsBgClearChord2D polys₀ i m b q (intPt r c_idx)) := by
    intro r hr c_idx hc
    dsimp only [intPt]
    rw [dif_pos ⟨hr, hc⟩]
    have hmem : ((⟨r, hr⟩, ⟨c_idx, hc⟩) : Fin K × Fin K) ∈ allIdx :=
      Finset.mem_toList.mpr (Finset.mem_univ _)
    obtain ⟨hB, hC, _, hclr, hch⟩ := hgp_unary (⟨r, hr⟩, ⟨c_idx, hc⟩) hmem
    exact ⟨hB, hC, hclr, hch⟩

  have hInt_pair : ∀ r (hr : r < K) c_idx (hc : c_idx < K)
      r' (hr' : r' < K) c' (hc' : c' < K),
      (r, c_idx) ≠ (r', c') →
      IsBgClearChord2D polys₀ i m b (intPt r c_idx) (intPt r' c') ∧
      IsBgClearChord2D polys₀ i m b (intPt r' c') (intPt r c_idx) := by
    intro r hr c_idx hc r' hr' c' hc' hne
    dsimp only [intPt]
    rw [dif_pos ⟨hr, hc⟩, dif_pos ⟨hr', hc'⟩]
    have hmem₁ : ((⟨r, hr⟩, ⟨c_idx, hc⟩) : Fin K × Fin K) ∈ allIdx :=
      Finset.mem_toList.mpr (Finset.mem_univ _)
    have hmem₂ : ((⟨r', hr'⟩, ⟨c', hc'⟩) : Fin K × Fin K) ∈ allIdx :=
      Finset.mem_toList.mpr (Finset.mem_univ _)
    have hfin_ne : ((⟨r, hr⟩, ⟨c_idx, hc⟩) : Fin K × Fin K) ≠ (⟨r', hr'⟩, ⟨c', hc'⟩) := by
      intro heq
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      exact hne (Prod.ext (congrArg Fin.val h1) (congrArg Fin.val h2))
    exact hgp_pair _ hmem₁ _ hmem₂ hfin_ne

  
  let G : ℕ → ℕ → R3 := fun r c_idx =>
    if r = 0 then gAC c_idx
    else if c_idx = 0 then gAB r
    else if r + c_idx = K then gBC c_idx
    else liftTriPlane A B C (intPt r c_idx)

  have hG_bdy : ∀ k ≤ K, G 0 k = gAC k ∧ G k 0 = gAB k ∧ G (K - k) k = gBC k := by
    intro k hk
    refine ⟨rfl, ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · dsimp only [G]; rw [if_pos rfl, hgAC_0, hgAB_0]
      · dsimp only [G]; rw [if_neg (by omega), if_pos rfl]
    · rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · dsimp only [G]
        rw [Nat.sub_zero, if_neg (by omega), if_pos rfl, hgAB_K, hgBC_0]
      · rcases eq_or_lt_of_le hk with rfl | hk_lt
        · dsimp only [G]; rw [Nat.sub_self, if_pos rfl, hgAC_K, hgBC_K]
        · dsimp only [G]
          rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]

  have projXY_liftTriPlane : ∀ p : ℝ × ℝ, projXY (liftTriPlane A B C p) = p := by
    intro p
    unfold liftTriPlane
    rw [projXY_add, projXY_add, projXY_smul, projXY_smul, projXY_smul]
    have halg :
        baryCoordA a b c p • a + baryCoordB a b c p • b + baryCoordC a b c p • c =
        a + baryCoordB a b c p • (b - a) + baryCoordC a b c p • (c - a) := by
      unfold baryCoordA
      ext <;>
      · dsimp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
    change baryCoordA a b c p • a + baryCoordB a b c p • b + baryCoordC a b c p • c = p
    rw [halg]
    exact (bary_decomp_2D a b c p hDet2D).symm

  have hbary_a : baryCoordB a b c a = 0 ∧ baryCoordC a b c a = 0 :=
    bary_unique_2D a b c a 0 0 hDet2D (by simp)
  have hbary_b : baryCoordB a b c b = 1 ∧ baryCoordC a b c b = 0 :=
    bary_unique_2D a b c b 1 0 hDet2D (by simp)
  have hbary_c : baryCoordB a b c c = 0 ∧ baryCoordC a b c c = 1 :=
    bary_unique_2D a b c c 0 1 hDet2D (by simp)

  
  have grid_bary_box : ∀ {r c_idx : ℕ}, r + c_idx ≤ K →
      |baryCoordB a b c (projXY (G r c_idx)) - (r : ℝ) / (K : ℝ)| < 1 / (20 * (K : ℝ)) ∧
      |baryCoordC a b c (projXY (G r c_idx)) - (c_idx : ℝ) / (K : ℝ)| < 1 / (20 * (K : ℝ)) := by
    intro r c_idx hrc
    have h40_lt_20 : 1 / (40 * (K : ℝ)) < 1 / (20 * (K : ℝ)) := by
      have hpos : 0 < 1 / (40 * (K : ℝ)) := by positivity
      have heq : 1 / (20 * (K : ℝ)) = 2 * (1 / (40 * (K : ℝ))) := by ring
      linarith
    dsimp only [G]
    split_ifs with hr0 hc0 hsumK
    · subst hr0
      rcases Nat.eq_zero_or_pos c_idx with rfl | hc_pos
      · rw [hgAC_0]; change |baryCoordB a b c a - _| < _ ∧ |baryCoordC a b c a - _| < _
        rw [hbary_a.1, hbary_a.2]; simp; positivity
      · rcases eq_or_lt_of_le (show c_idx ≤ K by omega) with rfl | hc_lt
        · rw [hgAC_K]; change |baryCoordB a b c c - _| < _ ∧ |baryCoordC a b c c - _| < _
          rw [hbary_c.1, hbary_c.2, div_self hK_pos.ne']; simp; positivity
        · obtain ⟨_, _, _, hAC_C, hAC_B, _⟩ := hBdy_props c_idx hc_pos hc_lt
          refine ⟨?_, hAC_C⟩
          rw [Nat.cast_zero, zero_div, sub_zero, abs_of_pos hAC_B.1]
          exact lt_trans hAC_B.2 h40_lt_20
    · subst hc0
      rcases eq_or_lt_of_le (show r ≤ K by omega) with rfl | hr_lt
      · rw [hgAB_K]; change |baryCoordB a b c b - _| < _ ∧ |baryCoordC a b c b - _| < _
        rw [hbary_b.1, hbary_b.2, div_self hK_pos.ne']; simp; positivity
      · obtain ⟨_, _, _, _, _, hAB_B, hAB_C, _⟩ := hBdy_props r (by omega) hr_lt
        refine ⟨hAB_B, ?_⟩
        rw [Nat.cast_zero, zero_div, sub_zero, abs_of_pos hAB_C.1]
        exact lt_trans hAB_C.2 h40_lt_20
    · have hc_pos : 1 ≤ c_idx := by omega
      have hc_lt : c_idx < K := by omega
      obtain ⟨_, _, _, _, _, _, _, hBC_B, hBC_C, _⟩ := hBdy_props c_idx hc_pos hc_lt
      have hsub_eq : K - c_idx = r := by omega
      rw [hsub_eq] at hBC_B
      exact ⟨hBC_B, hBC_C⟩
    · have hr_lt : r < K := by omega
      have hc_lt : c_idx < K := by omega
      rw [projXY_liftTriPlane (intPt r c_idx)]
      obtain ⟨hB_i, hC_i, _⟩ := hInt_unary r hr_lt c_idx hc_lt
      exact ⟨hB_i, hC_i⟩

  let bHat : ℕ → ℕ → ℝ := fun r c_idx =>
    20 * (K : ℝ) * baryCoordB a b c (projXY (G r c_idx))
  let cHat : ℕ → ℕ → ℝ := fun r c_idx =>
    20 * (K : ℝ) * baryCoordC a b c (projXY (G r c_idx))

  have grid_hat_bounds : ∀ {r c_idx : ℕ}, r + c_idx ≤ K →
      20 * (r : ℝ) - 1 < bHat r c_idx ∧ bHat r c_idx < 20 * (r : ℝ) + 1 ∧
      20 * (c_idx : ℝ) - 1 < cHat r c_idx ∧ cHat r c_idx < 20 * (c_idx : ℝ) + 1 := by
    intro r c_idx hrc
    obtain ⟨hB, hC⟩ := grid_bary_box hrc
    rw [abs_lt] at hB hC
    have hmulB1 := mul_lt_mul_of_pos_left hB.1 h20K_pos
    have hmulB2 := mul_lt_mul_of_pos_left hB.2 h20K_pos
    have hmulC1 := mul_lt_mul_of_pos_left hC.1 h20K_pos
    have hmulC2 := mul_lt_mul_of_pos_left hC.2 h20K_pos
    have h1 : 20 * (K : ℝ) * (-(1 / (20 * (K : ℝ)))) = -1 := by
      field_simp [hK_pos.ne']
    have h2 : 20 * (K : ℝ) * (1 / (20 * (K : ℝ))) = 1 := by
      field_simp [hK_pos.ne']
    have hr_cancel : 20 * (K : ℝ) * ((r : ℝ) / (K : ℝ)) = 20 * (r : ℝ) := by
      field_simp [hK_pos.ne']
    have hc_cancel : 20 * (K : ℝ) * ((c_idx : ℝ) / (K : ℝ)) = 20 * (c_idx : ℝ) := by
      field_simp [hK_pos.ne']
    rw [mul_sub, hr_cancel, h1] at hmulB1
    rw [mul_sub, hr_cancel, h2] at hmulB2
    rw [mul_sub, hc_cancel, h1] at hmulC1
    rw [mul_sub, hc_cancel, h2] at hmulC2
    dsimp only [bHat, cHat]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

  
  have det2XY_bary_eq : ∀ (P_L P_M P_R : R3),
      let q_L := projXY P_L
      let q_M := projXY P_M
      let q_R := projXY P_R
      let u_B := baryCoordB a b c q_M - baryCoordB a b c q_L
      let u_C := baryCoordC a b c q_M - baryCoordC a b c q_L
      let v_B := baryCoordB a b c q_R - baryCoordB a b c q_L
      let v_C := baryCoordC a b c q_R - baryCoordC a b c q_L
      det2XY P_L P_M P_R = (u_B * v_C - u_C * v_B) * det2XY A B C := by
    intro P_L P_M P_R
    dsimp only
    have hqL := bary_decomp_2D a b c (projXY P_L) hDet2D
    have hqM := bary_decomp_2D a b c (projXY P_M) hDet2D
    have hqR := bary_decomp_2D a b c (projXY P_R) hDet2D
    have hML : projXY P_M - projXY P_L =
        (baryCoordB a b c (projXY P_M) - baryCoordB a b c (projXY P_L)) • (b - a) +
        (baryCoordC a b c (projXY P_M) - baryCoordC a b c (projXY P_L)) • (c - a) := by
      conv_lhs => rw [hqM, hqL]
      ext <;>
      · dsimp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
    have hRL : projXY P_R - projXY P_L =
        (baryCoordB a b c (projXY P_R) - baryCoordB a b c (projXY P_L)) • (b - a) +
        (baryCoordC a b c (projXY P_R) - baryCoordC a b c (projXY P_L)) • (c - a) := by
      conv_lhs => rw [hqR, hqL]
      ext <;>
      · dsimp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
    change det2D (projXY P_M - projXY P_L) (projXY P_R - projXY P_L) =
      _ * det2D (b - a) (c - a)
    rw [hML, hRL]
    dsimp [det2D]
    ring

  have grid_adj_norm_le : ∀ {r₁ c₁ r₂ c₂ : ℕ},
      r₁ + c₁ ≤ K → r₂ + c₂ ≤ K →
      r₁ ≤ r₂ + 1 → r₂ ≤ r₁ + 1 → c₁ ≤ c₂ + 1 → c₂ ≤ c₁ + 1 →
      ‖projXY (G r₂ c₂) - projXY (G r₁ c₁)‖ ≤ δ₀ := by
    intro r₁ c₁ r₂ c₂ hrc₁ hrc₂ hr12 hr21 hc12 hc21
    obtain ⟨hb1_lo, hb1_hi, hc1_lo, hc1_hi⟩ := grid_hat_bounds hrc₁
    obtain ⟨hb2_lo, hb2_hi, hc2_lo, hc2_hi⟩ := grid_hat_bounds hrc₂
    have hr12_r : (r₁ : ℝ) ≤ (r₂ : ℝ) + 1 := by exact_mod_cast hr12
    have hr21_r : (r₂ : ℝ) ≤ (r₁ : ℝ) + 1 := by exact_mod_cast hr21
    have hc12_r : (c₁ : ℝ) ≤ (c₂ : ℝ) + 1 := by exact_mod_cast hc12
    have hc21_r : (c₂ : ℝ) ≤ (c₁ : ℝ) + 1 := by exact_mod_cast hc21
    set q₁ := projXY (G r₁ c₁)
    set q₂ := projXY (G r₂ c₂)
    set dB := baryCoordB a b c q₂ - baryCoordB a b c q₁
    set dC := baryCoordC a b c q₂ - baryCoordC a b c q₁
    have hdB_abs : 20 * (K : ℝ) * |dB| ≤ 40 := by
      have hdiff : 20 * (K : ℝ) * dB = bHat r₂ c₂ - bHat r₁ c₁ := by
        dsimp [dB, bHat]; ring
      have h_abs : |20 * (K : ℝ) * dB| = 20 * (K : ℝ) * |dB| := by
        rw [abs_mul, abs_of_pos h20K_pos]
      rw [← h_abs, hdiff]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hdC_abs : 20 * (K : ℝ) * |dC| ≤ 40 := by
      have hdiff : 20 * (K : ℝ) * dC = cHat r₂ c₂ - cHat r₁ c₁ := by
        dsimp [dC, cHat]; ring
      have h_abs : |20 * (K : ℝ) * dC| = 20 * (K : ℝ) * |dC| := by
        rw [abs_mul, abs_of_pos h20K_pos]
      rw [← h_abs, hdiff]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hdB_K : (K : ℝ) * |dB| ≤ 2 := by linarith
    have hdC_K : (K : ℝ) * |dC| ≤ 2 := by linarith
    have hq_diff : q₂ - q₁ = dB • (b - a) + dC • (c - a) := by
      have h1 := bary_decomp_2D a b c q₁ hDet2D
      have h2 := bary_decomp_2D a b c q₂ hDet2D
      conv_lhs => rw [h2, h1]
      ext <;>
      · dsimp only [dB, dC, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
    have hnorm_tri : ‖q₂ - q₁‖ ≤ |dB| * ‖b - a‖ + |dC| * ‖c - a‖ := by
      rw [hq_diff]
      refine le_trans (norm_add_le _ _) ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have hmul_K : (K : ℝ) * ‖q₂ - q₁‖ ≤ (K : ℝ) * δ₀ := by
      have h1 : (K : ℝ) * ‖q₂ - q₁‖ ≤
          ((K : ℝ) * |dB|) * ‖b - a‖ + ((K : ℝ) * |dC|) * ‖c - a‖ := by
        have hm := mul_le_mul_of_nonneg_left hnorm_tri hK_pos.le
        linarith
      have hba : 0 ≤ ‖b - a‖ := norm_nonneg _
      have hca : 0 ≤ ‖c - a‖ := norm_nonneg _
      have h2 : ((K : ℝ) * |dB|) * ‖b - a‖ ≤ 2 * ‖b - a‖ :=
        mul_le_mul_of_nonneg_right hdB_K hba
      have h3 : ((K : ℝ) * |dC|) * ‖c - a‖ ≤ 2 * ‖c - a‖ :=
        mul_le_mul_of_nonneg_right hdC_K hca
      linarith [hK_diam]
    exact le_of_mul_le_mul_left hmul_K hK_pos

  let IsIntIdx : ℕ → ℕ → Prop := fun r c_idx => r ≠ 0 ∧ c_idx ≠ 0 ∧ r + c_idx ≠ K

  have bdy_mem_Fbdy : ∀ {r c_idx : ℕ}, r + c_idx ≤ K → ¬ IsIntIdx r c_idx →
      projXY (G r c_idx) ∈ F_bdy := by
    intro r c_idx hrc hnot
    dsimp only [G]
    by_cases hr0 : r = 0
    · rw [if_pos hr0]
      exact Or.inl (Or.inl (Or.inr ⟨⟨c_idx, by omega⟩, rfl⟩))
    · rw [if_neg hr0]
      by_cases hc0 : c_idx = 0
      · rw [if_pos hc0]
        exact Or.inl (Or.inr ⟨⟨r, by omega⟩, rfl⟩)
      · rw [if_neg hc0]
        have hsum : r + c_idx = K := by
          by_contra hne; exact hnot ⟨hr0, hc0, hne⟩
        rw [if_pos hsum]
        exact Or.inr ⟨⟨c_idx, by omega⟩, rfl⟩

  have bdy_noncorner_witness : ∀ {r c_idx : ℕ},
      r + c_idx ≤ K → ¬ IsIntIdx r c_idx →
      (r, c_idx) ≠ (0, 0) → (r, c_idx) ≠ (K, 0) → (r, c_idx) ≠ (0, K) →
      ∃ k : ℕ, 1 ≤ k ∧ k < K ∧
        (projXY (G r c_idx) = projXY (gAC k) ∨
         projXY (G r c_idx) = projXY (gAB k) ∨
         projXY (G r c_idx) = projXY (gBC k)) := by
    intro r c_idx hrc hnot h00 hK0 h0K
    dsimp only [G]
    by_cases hr0 : r = 0
    · subst hr0
      rw [if_pos rfl]
      have hc_ne0 : c_idx ≠ 0 := fun h => h00 (Prod.ext rfl h)
      have hc_neK : c_idx ≠ K := fun h => h0K (Prod.ext rfl h)
      exact ⟨c_idx, by omega, by omega, Or.inl rfl⟩
    · rw [if_neg hr0]
      by_cases hc0 : c_idx = 0
      · subst hc0
        rw [if_pos rfl]
        have hr_neK : r ≠ K := fun h => hK0 (Prod.ext h rfl)
        exact ⟨r, by omega, by omega, Or.inr (Or.inl rfl)⟩
      · rw [if_neg hc0]
        have hsum : r + c_idx = K := by
          by_contra hne; exact hnot ⟨hr0, hc0, hne⟩
        rw [if_pos hsum]
        exact ⟨c_idx, by omega, by omega, Or.inr (Or.inr rfl)⟩

  have grid_adj_chord_clear : ∀ {r₁ c₁ r₂ c₂ : ℕ},
      r₁ + c₁ ≤ K → r₂ + c₂ ≤ K →
      r₁ ≤ r₂ + 1 → r₂ ≤ r₁ + 1 → c₁ ≤ c₂ + 1 → c₂ ≤ c₁ + 1 →
      (r₁, c₁) ≠ (r₂, c₂) →
      projXY (G r₁ c₁) ≠ projXY (G r₂ c₂) →
      IsBgClearChord2D polys₀ i m b (projXY (G r₁ c₁)) (projXY (G r₂ c₂)) := by
    intro r₁ c₁ r₂ c₂ hrc₁ hrc₂ hr12 hr21 hc12 hc21 hidx_ne hproj_ne
    have int_proj_eq : ∀ {r c_idx : ℕ}, r + c_idx ≤ K → IsIntIdx r c_idx →
        r < K ∧ c_idx < K ∧ projXY (G r c_idx) = intPt r c_idx := by
      intro r c_idx hrc ⟨hr0, hc0, hsum⟩
      refine ⟨by omega, by omega, ?_⟩
      dsimp only [G]
      rw [if_neg hr0, if_neg hc0, if_neg hsum, projXY_liftTriPlane]
    by_cases hI₁ : IsIntIdx r₁ c₁
    · obtain ⟨hr₁_lt, hc₁_lt, hq₁_eq⟩ := int_proj_eq hrc₁ hI₁
      by_cases hI₂ : IsIntIdx r₂ c₂
      · obtain ⟨hr₂_lt, hc₂_lt, hq₂_eq⟩ := int_proj_eq hrc₂ hI₂
        rw [hq₁_eq, hq₂_eq]
        exact (hInt_pair r₁ hr₁_lt c₁ hc₁_lt r₂ hr₂_lt c₂ hc₂_lt hidx_ne).1
      · have hq₂_mem := bdy_mem_Fbdy hrc₂ hI₂
        rw [hq₁_eq]
        exact ((hInt_unary r₁ hr₁_lt c₁ hc₁_lt).2.2.2 _ hq₂_mem).1
    · have hq₁_mem := bdy_mem_Fbdy hrc₁ hI₁
      by_cases hI₂ : IsIntIdx r₂ c₂
      · obtain ⟨hr₂_lt, hc₂_lt, hq₂_eq⟩ := int_proj_eq hrc₂ hI₂
        rw [hq₂_eq]
        exact ((hInt_unary r₂ hr₂_lt c₂ hc₂_lt).2.2.2 _ hq₁_mem).2
      · have hq₂_mem := bdy_mem_Fbdy hrc₂ hI₂
        by_cases hC₁ : (r₁, c₁) = (0, 0) ∨ (r₁, c₁) = (K, 0) ∨ (r₁, c₁) = (0, K)
        · have hnotC₂ : (r₂, c₂) ≠ (0, 0) ∧ (r₂, c₂) ≠ (K, 0) ∧ (r₂, c₂) ≠ (0, K) := by
            refine ⟨?_, ?_, ?_⟩ <;> intro hC₂
            · rcases hC₁ with h1 | h1 | h1 <;>
                rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩ <;>
                rcases Prod.mk.inj hC₂ with ⟨rfl, rfl⟩
              · exact hidx_ne rfl
              · omega
              · omega
            · rcases hC₁ with h1 | h1 | h1 <;>
                rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩ <;>
                rcases Prod.mk.inj hC₂ with ⟨rfl, rfl⟩
              · omega
              · exact hidx_ne rfl
              · omega
            · rcases hC₁ with h1 | h1 | h1 <;>
                rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩ <;>
                rcases Prod.mk.inj hC₂ with ⟨rfl, rfl⟩
              · omega
              · omega
              · exact hidx_ne rfl
          have hw₂ := bdy_noncorner_witness hrc₂ hI₂ hnotC₂.1 hnotC₂.2.1 hnotC₂.2.2
          exact (hBdy_chords _ _ hw₂ hq₁_mem hproj_ne.symm).2
        · push_neg at hC₁
          have hw₁ := bdy_noncorner_witness hrc₁ hI₁ hC₁.1 hC₁.2.1 hC₁.2.2
          exact (hBdy_chords _ _ hw₁ hq₂_mem hproj_ne).1

  have valid_subtri_of_det_ne : ∀ {r_L c_L r_M c_M r_R c_R : ℕ},
      r_L + c_L ≤ K → r_M + c_M ≤ K → r_R + c_R ≤ K →
      r_L ≤ r_M + 1 → r_M ≤ r_L + 1 → c_L ≤ c_M + 1 → c_M ≤ c_L + 1 →
      r_M ≤ r_R + 1 → r_R ≤ r_M + 1 → c_M ≤ c_R + 1 → c_R ≤ c_M + 1 →
      r_L ≤ r_R + 1 → r_R ≤ r_L + 1 → c_L ≤ c_R + 1 → c_R ≤ c_L + 1 →
      (r_L, c_L) ≠ (r_M, c_M) → (r_M, c_M) ≠ (r_R, c_R) → (r_L, c_L) ≠ (r_R, c_R) →
      det2XY (G r_L c_L) (G r_M c_M) (G r_R c_R) ≠ 0 →
      ValidSubTri3D polys₀ i m b δ₀ (G r_L c_L) (G r_M c_M) (G r_R c_R) := by
    intro r_L c_L r_M c_M r_R c_R hL hM hR
      hrLM1 hrLM2 hcLM1 hcLM2 hrMR1 hrMR2 hcMR1 hcMR2 hrLR1 hrLR2 hcLR1 hcLR2
      hneLM hneMR hneLR hdet_sub
    have hqLM : projXY (G r_L c_L) ≠ projXY (G r_M c_M) := by
      intro heq
      apply hdet_sub
      unfold det2XY
      rw [heq]; ring
    have hqMR : projXY (G r_M c_M) ≠ projXY (G r_R c_R) := by
      intro heq
      apply hdet_sub
      unfold det2XY
      rw [heq]; ring
    have hqLR : projXY (G r_L c_L) ≠ projXY (G r_R c_R) := by
      intro heq
      apply hdet_sub
      unfold det2XY
      rw [heq]; ring
    exact ⟨hdet_sub,
      grid_adj_norm_le hL hM hrLM1 hrLM2 hcLM1 hcLM2,
      grid_adj_norm_le hM hR hrMR1 hrMR2 hcMR1 hcMR2,
      grid_adj_norm_le hL hR hrLR1 hrLR2 hcLR1 hcLR2,
      grid_adj_chord_clear hL hM hrLM1 hrLM2 hcLM1 hcLM2 hneLM hqLM,
      grid_adj_chord_clear hM hR hrMR1 hrMR2 hcMR1 hcMR2 hneMR hqMR,
      grid_adj_chord_clear hL hR hrLR1 hrLR2 hcLR1 hcLR2 hneLR hqLR⟩

  
  refine ⟨G, hG_bdy, hK_ge3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hG_bdy 0 (Nat.zero_le K)).1.trans hgAC_0
  · exact (hG_bdy K le_rfl).2.1.trans hgAB_K
  · exact (hG_bdy K le_rfl).1.trans hgAC_K
  · 
    intro r c_idx hrc
    have hA_mem : A ∈ convexHull ℝ ({A, B, C} : Set R3) :=
      subset_convexHull ℝ ({A, B, C} : Set R3) (by simp)
    have hB_mem : B ∈ convexHull ℝ ({A, B, C} : Set R3) :=
      subset_convexHull ℝ ({A, B, C} : Set R3) (by simp)
    have hC_mem : C ∈ convexHull ℝ ({A, B, C} : Set R3) :=
      subset_convexHull ℝ ({A, B, C} : Set R3) (by simp)
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [G]
      split_ifs with hr0 hc0 hsumK
      · rcases Nat.eq_zero_or_pos c_idx with rfl | hc_pos
        · rw [hgAC_0]; exact hA_mem
        · rcases eq_or_lt_of_le (show c_idx ≤ K by omega) with rfl | hc_lt
          · rw [hgAC_K]; exact hC_mem
          · exact (hBdy_props c_idx hc_pos hc_lt).1
      · rcases eq_or_lt_of_le (show r ≤ K by omega) with rfl | hr_lt
        · rw [hgAB_K]; exact hB_mem
        · exact (hBdy_props r (by omega) hr_lt).2.1
      · exact (hBdy_props c_idx (by omega) (by omega)).2.2.1
      · obtain ⟨hb_lo, hb_hi, hc_lo, hc_hi⟩ := grid_hat_bounds hrc
        have h_int_eq : G r c_idx = liftTriPlane A B C (intPt r c_idx) := by
          dsimp only [G]; rw [if_neg hr0, if_neg hc0, if_neg hsumK]
        have hq_eq : projXY (G r c_idx) = intPt r c_idx := by
          rw [h_int_eq, projXY_liftTriPlane]
        set lA := baryCoordA a b c (intPt r c_idx)
        set lB := baryCoordB a b c (intPt r c_idx)
        set lC := baryCoordC a b c (intPt r c_idx)
        have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
        have hc1 : (1 : ℝ) ≤ (c_idx : ℝ) := by exact_mod_cast (show 1 ≤ c_idx by omega)
        have hrc_lt : (r : ℝ) + (c_idx : ℝ) ≤ (K : ℝ) - 1 := by
          have : r + c_idx + 1 ≤ K := by omega
          have hr : (r : ℝ) + (c_idx : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast this
          linarith
        have hb_pos_hat : 0 < 20 * (K : ℝ) * lB := by
          have : bHat r c_idx = 20 * (K : ℝ) * lB := by dsimp [bHat, lB]; rw [hq_eq]
          linarith
        have hc_pos_hat : 0 < 20 * (K : ℝ) * lC := by
          have : cHat r c_idx = 20 * (K : ℝ) * lC := by dsimp [cHat, lC]; rw [hq_eq]
          linarith
        have hlB_pos : 0 < lB := pos_of_mul_pos_right hb_pos_hat h20K_pos.le
        have hlC_pos : 0 < lC := pos_of_mul_pos_right hc_pos_hat h20K_pos.le
        have hsum_lt_hat : 20 * (K : ℝ) * (lB + lC) < 20 * (K : ℝ) * 1 := by
          have : bHat r c_idx + cHat r c_idx = 20 * (K : ℝ) * (lB + lC) := by
            dsimp [bHat, cHat, lB, lC]; rw [hq_eq]; ring
          linarith
        have hsum_lt1 : lB + lC < 1 := lt_of_mul_lt_mul_left hsum_lt_hat h20K_pos.le
        have hlA_pos : 0 < lA := by dsimp [lA, baryCoordA]; linarith
        set sBC := lB + lC
        have hsBC_pos : 0 < sBC := by dsimp [sBC]; linarith
        set Q : R3 := (lB / sBC) • B + (lC / sBC) • C
        have hQ_mem : Q ∈ convexHull ℝ ({A, B, C} : Set R3) :=
          (convex_convexHull ℝ ({A, B, C} : Set R3)) hB_mem hC_mem
            (div_nonneg hlB_pos.le hsBC_pos.le) (div_nonneg hlC_pos.le hsBC_pos.le)
            (by rw [← add_div, div_self hsBC_pos.ne'])
        have hAQ_mem : lA • A + sBC • Q ∈ convexHull ℝ ({A, B, C} : Set R3) :=
          (convex_convexHull ℝ ({A, B, C} : Set R3)) hA_mem hQ_mem
            hlA_pos.le hsBC_pos.le (by dsimp [lA, baryCoordA, sBC]; ring)
        have hAQ_eq : lA • A + sBC • Q = liftTriPlane A B C (intPt r c_idx) := by
          dsimp [Q, liftTriPlane, a, b, c, lA, lB, lC]
          rw [smul_add, smul_smul, smul_smul,
              mul_div_cancel₀ _ hsBC_pos.ne', mul_div_cancel₀ _ hsBC_pos.ne', ← add_assoc]
        rwa [← hAQ_eq]
    · intro h00 hK0 h0K
      dsimp only [G]
      split_ifs with hr0 hc0 hsumK
      · subst hr0
        have hc_pos : 1 ≤ c_idx := by
          rcases Nat.eq_zero_or_pos c_idx with rfl | h
          · exact False.elim (h00 rfl)
          · exact h
        have hc_lt : c_idx < K := by
          rcases lt_or_eq_of_le (show c_idx ≤ K by omega) with h | rfl
          · exact h
          · exact False.elim (h0K rfl)
        exact (hBdy_props c_idx hc_pos hc_lt).2.2.2.2.2.2.2.2.2.1
      · subst hc0
        have hr_lt : r < K := by
          rcases lt_or_eq_of_le (show r ≤ K by omega) with h | rfl
          · exact h
          · exact False.elim (hK0 rfl)
        exact (hBdy_props r (by omega) hr_lt).2.2.2.2.2.2.2.2.2.2.1
      · exact (hBdy_props c_idx (by omega) (by omega)).2.2.2.2.2.2.2.2.2.2.2
      · rw [projXY_liftTriPlane]
        exact (hInt_unary r (by omega) c_idx (by omega)).2.2.1
    · obtain ⟨hb_lo, hb_hi, hc_lo, hc_hi⟩ := grid_hat_bounds hrc
      have hphi_eq : 20 * gridPhi2D K a b c (projXY (G r c_idx)) =
          bHat r c_idx + 2 * cHat r c_idx := by
        dsimp [gridPhi2D, bHat, cHat]; ring
      have hcast : ((r + 2 * c_idx : ℕ) : ℝ) = (r : ℝ) + 2 * (c_idx : ℝ) := by
        push_cast; ring
      rw [hcast, abs_lt]
      refine ⟨by linarith, by linarith⟩
  · 
    intro r c_idx hrc_lt
    have hL : r + c_idx ≤ K := le_of_lt hrc_lt
    have hM : (r + 1) + c_idx ≤ K := by omega
    have hR : r + (c_idx + 1) ≤ K := by omega
    refine valid_subtri_of_det_ne hL hM hR
      (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
      (fun h => by injection h with h1 _; omega)
      (fun h => by injection h with h1 _; omega)
      (fun h => by injection h with _ h2; omega) ?_
    rw [det2XY_bary_eq (G r c_idx) (G (r + 1) c_idx) (G r (c_idx + 1))]
    refine mul_ne_zero ?_ hDet
    obtain ⟨hbL1, hbL2, hcL1, hcL2⟩ := grid_hat_bounds hL
    obtain ⟨hbM1, hbM2, hcM1, hcM2⟩ := grid_hat_bounds hM
    obtain ⟨hbR1, hbR2, hcR1, hcR2⟩ := grid_hat_bounds hR
    push_cast at hbM1 hbM2 hcR1 hcR2
    set UB := bHat (r + 1) c_idx - bHat r c_idx
    set UC := cHat (r + 1) c_idx - cHat r c_idx
    set VB := bHat r (c_idx + 1) - bHat r c_idx
    set VC := cHat r (c_idx + 1) - cHat r c_idx
    have hUB : 18 < UB := by dsimp [UB]; linarith
    have hUC1 : -2 < UC := by dsimp [UC]; linarith
    have hUC2 : UC < 2 := by dsimp [UC]; linarith
    have hVB1 : -2 < VB := by dsimp [VB]; linarith
    have hVB2 : VB < 2 := by dsimp [VB]; linarith
    have hVC : 18 < VC := by dsimp [VC]; linarith
    have hdet_hat_pos : 0 < UB * VC - UC * VB := by nlinarith
    have hscale_eq : UB * VC - UC * VB =
        (20 * (K : ℝ)) ^ 2 *
          ((baryCoordB a b c (projXY (G (r + 1) c_idx)) -
              baryCoordB a b c (projXY (G r c_idx))) *
            (baryCoordC a b c (projXY (G r (c_idx + 1))) -
              baryCoordC a b c (projXY (G r c_idx))) -
           (baryCoordC a b c (projXY (G (r + 1) c_idx)) -
              baryCoordC a b c (projXY (G r c_idx))) *
            (baryCoordB a b c (projXY (G r (c_idx + 1))) -
              baryCoordB a b c (projXY (G r c_idx)))) := by
      dsimp [UB, UC, VB, VC, bHat, cHat]; ring
    intro hzero
    rw [hzero, mul_zero] at hscale_eq
    linarith
  · 
    intro r c_idx hc1 hrc_lt
    have hL : (r + 1) + (c_idx - 1) ≤ K := by omega
    have hM : r + c_idx ≤ K := le_of_lt hrc_lt
    have hR : (r + 1) + c_idx ≤ K := by omega
    refine valid_subtri_of_det_ne hL hM hR
      (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
      (fun h => by injection h with h1 _; omega)
      (fun h => by injection h with h1 _; omega)
      (fun h => by injection h with _ h2; omega) ?_
    rw [det2XY_bary_eq (G (r + 1) (c_idx - 1)) (G r c_idx) (G (r + 1) c_idx)]
    refine mul_ne_zero ?_ hDet
    obtain ⟨hbL1, hbL2, hcL1, hcL2⟩ := grid_hat_bounds hL
    obtain ⟨hbM1, hbM2, hcM1, hcM2⟩ := grid_hat_bounds hM
    obtain ⟨hbR1, hbR2, hcR1, hcR2⟩ := grid_hat_bounds hR
    have hc_sub_cast : ((c_idx - 1 : ℕ) : ℝ) = (c_idx : ℝ) - 1 := by
      rw [Nat.cast_sub hc1, Nat.cast_one]
    rw [hc_sub_cast] at hcL1 hcL2
    push_cast at hbL1 hbL2 hbR1 hbR2
    set UB := bHat r c_idx - bHat (r + 1) (c_idx - 1)
    set UC := cHat r c_idx - cHat (r + 1) (c_idx - 1)
    set VB := bHat (r + 1) c_idx - bHat (r + 1) (c_idx - 1)
    set VC := cHat (r + 1) c_idx - cHat (r + 1) (c_idx - 1)
    have hUB : UB < -18 := by dsimp [UB]; linarith
    have hUC1 : 18 < UC := by dsimp [UC]; linarith
    have hUC2 : UC < 22 := by dsimp [UC]; linarith
    have hVB1 : -2 < VB := by dsimp [VB]; linarith
    have hVB2 : VB < 2 := by dsimp [VB]; linarith
    have hVC : 18 < VC := by dsimp [VC]; linarith
    have hdet_hat_neg : UB * VC - UC * VB < 0 := by nlinarith
    have hscale_eq : UB * VC - UC * VB =
        (20 * (K : ℝ)) ^ 2 *
          ((baryCoordB a b c (projXY (G r c_idx)) -
              baryCoordB a b c (projXY (G (r + 1) (c_idx - 1)))) *
            (baryCoordC a b c (projXY (G (r + 1) c_idx)) -
              baryCoordC a b c (projXY (G (r + 1) (c_idx - 1)))) -
           (baryCoordC a b c (projXY (G r c_idx)) -
              baryCoordC a b c (projXY (G (r + 1) (c_idx - 1)))) *
            (baryCoordB a b c (projXY (G (r + 1) c_idx)) -
              baryCoordB a b c (projXY (G (r + 1) (c_idx - 1))))) := by
      dsimp [UB, UC, VB, VC, bHat, cHat]; ring
    intro hzero
    rw [hzero, mul_zero] at hscale_eq
    linarith


theorem monotone_shell_path_regular : ∀ (polys₀ : List (List R3)) (i : Fin polys₀.length) (M : List R3)
      (A B C : R3) (K : ℕ) (δ₀ : ℝ) (G : ℕ → ℕ → R3),
      IsRegularPolygonalLink polys₀ →
      1 ≤ M.length →
      polys₀[i.val]'i.isLt = M ++ [A, C] →
      det2XY A B C ≠ 0 →
      plPolyImage (polys₀[i.val]'i.isLt) ∩ convexHull ℝ ({A, B, C} : Set R3) = segment ℝ A C →
      (∀ j : Fin polys₀.length, j ≠ i →
        Disjoint (plPolyImage (polys₀[j.val]'j.isLt)) (convexHull ℝ ({A, B, C} : Set R3))) →
      LocalRadiusSpec polys₀ i M.length (projXY B) δ₀ →
      ValidTriGrid3D polys₀ i M A B C K δ₀ G →
      (∀ path : List (ℕ × ℕ),
        ValidShellPath polys₀ i M.length K (projXY B) G path →
        IsRegularPolygonalLink (gridLinkAt polys₀ i M G path)) ∧
      (∀ (pre suf : List (ℕ × ℕ)) (p_L p_M p_R : ℕ × ℕ),
        ValidShellPath polys₀ i M.length K (projXY B) G (pre ++ [p_L, p_R] ++ suf) →
        p_M.1 + p_M.2 ≤ K →
        p_M.1 + 2 * p_M.2 = p_L.1 + 2 * p_L.2 + 1 →
        p_R.1 + 2 * p_R.2 = p_L.1 + 2 * p_L.2 + 2 →
        ValidSubTri3D polys₀ i M.length (projXY B) δ₀
          (G p_L.1 p_L.2) (G p_M.1 p_M.2) (G p_R.1 p_R.2) →
        let P_L := G p_L.1 p_L.2
        let P_M := G p_M.1 p_M.2
        let P_R := G p_R.1 p_R.2
        let PrefAll := M ++ pre.map (fun p => G p.1 p.2)
        let W_prev := PrefAll.getD (PrefAll.length - 1) 0
        let a₀ := projXY W_prev
        let b₀ := projXY P_L
        plPolyImage (M ++ (pre ++ [p_L, p_R] ++ suf).map (fun p => G p.1 p.2)) ∩
          convexHull ℝ ({P_L, P_M, P_R} : Set R3) = segment ℝ P_L P_R ∧
        ((a₀.1 + b₀.1) / 2, (a₀.2 + b₀.2) / 2) ∉
          triHull2D (projXY P_L, projXY P_M, projXY P_R)) :=
by
  intro polys₀ i M A B C K δ₀ G hReg₀ hM_len hP₀_i hDet hInt₀ hDisj₀ hRad hGrid
  let a : ℝ × ℝ := projXY A
  let b : ℝ × ℝ := projXY B
  let c : ℝ × ℝ := projXY C
  let m : ℕ := M.length
  let P₀ : List R3 := M ++ [A, C]
  let Φ : ℝ × ℝ → ℝ := gridPhi2D K a b c

  have projXY_add : ∀ x y : R3, projXY (x + y) = projXY x + projXY y := by
    intro x y
    ext <;> simp [projXY]

  have projXY_smul : ∀ (r : ℝ) (x : R3), projXY (r • x) = r • projXY x := by
    intro r x
    ext <;> simp [projXY]

  have phi_affine : ∀ (p q : ℝ × ℝ) (t₁ t₂ : ℝ),
      t₁ + t₂ = 1 → Φ (t₁ • p + t₂ • q) = t₁ * Φ p + t₂ * Φ q := by
    intro p q t₁ t₂ ht
    have ht₂ : t₂ = 1 - t₁ := by linarith
    subst ht₂
    dsimp only [Φ, gridPhi2D, baryCoordB, baryCoordC, det2D,
      Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring

  have phi_C : Φ c = 2 * (K : ℝ) := by
    have hDet' : (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) ≠ 0 := hDet
    have hB0 : baryCoordB a b c c = 0 := by
      dsimp only [baryCoordB, det2D, Prod.fst_sub, Prod.snd_sub]
      have hnum : (c.1 - a.1) * (c.2 - a.2) - (c.2 - a.2) * (c.1 - a.1) = 0 := by ring
      rw [hnum, zero_div]
    have hC1 : baryCoordC a b c c = 1 := by
      dsimp only [baryCoordC, det2D, Prod.fst_sub, Prod.snd_sub]
      exact div_self hDet'
    dsimp only [Φ, gridPhi2D]
    rw [hB0, hC1]
    ring

  have seg_inj_2D : ∀ {u w : ℝ × ℝ}, u ≠ w → ∀ {α₁ α₂ : ℝ},
      (1 - α₁) • u + α₁ • w = (1 - α₂) • u + α₂ • w → α₁ = α₂ := by
    intro u w huw α₁ α₂ h
    have hsub : (α₁ - α₂) • (w - u) = 0 := by
      ext
      · have h1 := congrArg Prod.fst h
        simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul, Prod.fst_zero] at h1 ⊢
        linarith
      · have h2 := congrArg Prod.snd h
        simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul, Prod.snd_zero] at h2 ⊢
        linarith
    rcases smul_eq_zero.mp hsub with hα | hwu
    · linarith
    · exact False.elim (huw (sub_eq_zero.mp hwu).symm)

  have seg_ne_left : ∀ {u w : ℝ × ℝ}, u ≠ w → ∀ {α : ℝ}, α ≠ 0 →
      (1 - α) • u + α • w ≠ u := by
    intro u w huw α hα heq
    apply hα
    refine seg_inj_2D huw (α₂ := 0) ?_
    simpa using heq

  have seg_ne_right : ∀ {u w : ℝ × ℝ}, u ≠ w → ∀ {α : ℝ}, α ≠ 1 →
      (1 - α) • u + α • w ≠ w := by
    intro u w huw α hα heq
    apply hα
    refine seg_inj_2D huw (α₂ := 1) ?_
    simpa using heq

  have det2D_comb_zero : ∀ (u w : ℝ × ℝ) (α : ℝ),
      det2D (w - u) (((1 - α) • u + α • w) - u) = 0 := by
    intro u w α
    dsimp only [det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring

  have det2D_seg_zero : ∀ {u w x : ℝ × ℝ}, x ∈ segment ℝ u w →
      det2D (w - u) (x - u) = 0 := by
    intro u w x hx
    rw [segment_eq_image] at hx
    rcases hx with ⟨α, _, rfl⟩
    exact det2D_comb_zero u w α

  have Ioo_sub_Ico : ∀ {k n : ℕ} {s : ℝ}, k < n →
      s ∈ Set.Ioo (k : ℝ) ((k : ℝ) + 1) → s ∈ Set.Ico (0 : ℝ) (n : ℝ) := by
    intro k n s hkn hs
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hkn1 : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hkn)
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

  have gridLinkAt_getElem_eq : ∀ {path : List (ℕ × ℕ)} {c_val : ℕ}
      (hc : c_val < (gridLinkAt polys₀ i M G path).length),
      c_val = i.val →
      (gridLinkAt polys₀ i M G path)[c_val]'hc = M ++ path.map (fun p => G p.1 p.2) := by
    intro path c_val hc hci
    dsimp only [gridLinkAt]
    rw [List.getElem_set hc, if_pos hci.symm]

  have getElem_eq_getD_zero : ∀ (P : List R3) (k : ℕ) (hk : k < P.length),
      P[k]'hk = P.getD k 0 := by
    intro P k hk
    exact (List.getD_eq_getElem P 0 hk).symm

  have plCurve_Ico_eq : ∀ (V : List R3) (h : V.length ≠ 0) (t : ℝ),
      t ∈ Set.Ico (0 : ℝ) (V.length : ℝ) →
      plCurve V t =
        (1 - (t - ((Int.floor t).toNat : ℝ))) •
          V.getD ((Int.floor t).toNat % V.length) 0 +
        (t - ((Int.floor t).toNat : ℝ)) •
          V.getD (((Int.floor t).toNat + 1) % V.length) 0 := by
    intro V h t ht
    have hn_pos : (0 : ℝ) < (V.length : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
    have hfl : Int.floor (t / (V.length : ℝ)) = 0 := by
      rw [Int.floor_eq_zero_iff]
      exact ⟨div_nonneg ht.1 hn_pos.le, (div_lt_one hn_pos).mpr ht.2⟩
    unfold plCurve
    rw [dif_neg h]
    dsimp only
    have hs : t - (V.length : ℝ) * (Int.floor (t / (V.length : ℝ)) : ℝ) = t := by
      rw [hfl]
      simp
    simp only [hs, getElem_eq_getD_zero]

  have plCurve_edge_alpha : ∀ (V : List R3) (k : ℕ) (hk1 : k + 1 < V.length)
      (α : ℝ), α ∈ Set.Ico (0 : ℝ) 1 →
      plCurve V ((k : ℝ) + α) =
        (1 - α) • (V[k]'(Nat.lt_of_succ_lt hk1)) + α • (V[k + 1]'hk1) := by
    intro V k hk1 α ⟨hα0, hα1⟩
    have hk1_r : (k : ℝ) + 1 < (V.length : ℝ) := by exact_mod_cast hk1
    have ht_mem : (k : ℝ) + α ∈ Set.Ico (0 : ℝ) (V.length : ℝ) :=
      ⟨by positivity, by linarith⟩
    have hV_ne : V.length ≠ 0 := by omega
    rw [plCurve_Ico_eq V hV_ne ((k : ℝ) + α) ht_mem]
    have hfl : Int.floor ((k : ℝ) + α) = (k : ℤ) := by
      rw [Int.floor_eq_iff]
      exact ⟨by push_cast; linarith, by push_cast; linarith⟩
    have hnat : (Int.floor ((k : ℝ) + α)).toNat = k := by
      rw [hfl]
      exact Int.toNat_natCast k
    have hmod0 : k % V.length = k := Nat.mod_eq_of_lt (Nat.lt_of_succ_lt hk1)
    have hmod1 : (k + 1) % V.length = k + 1 := Nat.mod_eq_of_lt hk1
    rw [hnat, hmod0, hmod1, ← getElem_eq_getD_zero V k (Nat.lt_of_succ_lt hk1),
        ← getElem_eq_getD_zero V (k + 1) hk1]
    have hsub : (k : ℝ) + α - (k : ℝ) = α := by ring
    rw [hsub]

  have plCurve_vert : ∀ (V : List R3) (k : ℕ) (hk : k < V.length),
      plCurve V (k : ℝ) = V[k]'hk := by
    intro V k hk
    have ht_mem : (k : ℝ) ∈ Set.Ico (0 : ℝ) (V.length : ℝ) :=
      ⟨Nat.cast_nonneg k, Nat.cast_lt.mpr hk⟩
    have hV_ne : V.length ≠ 0 := by omega
    rw [plCurve_Ico_eq V hV_ne (k : ℝ) ht_mem]
    have hnat : (Int.floor (k : ℝ)).toNat = k := by simp
    have hmod0 : k % V.length = k := Nat.mod_eq_of_lt hk
    rw [hnat, hmod0, ← getElem_eq_getD_zero V k hk]
    simp

  have seg_sub_plPolyImage : ∀ (L₁ : List R3) (U V : R3) (L₂ : List R3),
      segment ℝ U V ⊆ plPolyImage (L₁ ++ [U, V] ++ L₂) := by
    intro L₁ U V L₂ x hx
    set P := L₁ ++ [U, V] ++ L₂
    set k := L₁.length
    have hk1 : k + 1 < P.length := by simp [P, k]
    have hPk : P[k]'(Nat.lt_of_succ_lt hk1) = U := by simp [P, k]
    have hPk1 : P[k + 1]'hk1 = V := by
      have h1 : (L₁ ++ [U, V])[k + 1]'(by simp [k]) = V := by
        rw [List.getElem_append_right (by simp [k])]
        simp [k]
      rw [List.getElem_append_left (by simp [k])]
      exact h1
    rw [segment_eq_image] at hx
    rcases hx with ⟨α, ⟨hα0, hα1⟩, hα_eq⟩
    dsimp only at hα_eq
    subst hα_eq
    rcases lt_or_eq_of_le hα1 with hα_lt | rfl
    · refine ⟨(k : ℝ) + α, ?_, ?_⟩
      · have hk1_r : (k : ℝ) + 1 < (P.length : ℝ) := by exact_mod_cast hk1
        exact ⟨by positivity, by linarith⟩
      · rw [plCurve_edge_alpha P k hk1 α ⟨hα0, hα_lt⟩, hPk, hPk1]
    · refine ⟨((k + 1 : ℕ) : ℝ), ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr hk1⟩, ?_⟩
      rw [plCurve_vert P (k + 1) hk1, hPk1]
      simp

  have hP₀_len : P₀.length = m + 2 := by simp [P₀, m]
  have hSimple₀ : IsSimplePoly P₀ := by
    have hmem : polys₀[i.val]'i.isLt ∈ polys₀ := List.getElem_mem i.isLt
    rw [hP₀_i] at hmem
    exact hReg₀.1.2.1 P₀ hmem

  have ext_hit_C : ∀ u : ℝ,
      u ∈ Set.Ico (0 : ℝ) (P₀.length : ℝ) →
      (u < (m : ℝ) ∨ ((m + 1 : ℕ) : ℝ) ≤ u) →
      plCurve P₀ u ∈ convexHull ℝ ({A, B, C} : Set R3) →
      plCurve P₀ u = C := by
    intro u hu_mem hu_out hu_conv
    have hu_seg : plCurve P₀ u ∈ segment ℝ A C := by
      rw [← hInt₀, hP₀_i]
      exact ⟨⟨u, hu_mem, rfl⟩, hu_conv⟩
    rw [segment_eq_image] at hu_seg
    rcases hu_seg with ⟨β, ⟨hβ0, hβ1⟩, hβ_eq⟩
    dsimp only at hβ_eq
    rcases lt_or_eq_of_le hβ1 with hβ_lt | rfl
    · exfalso
      have hm1_P₀ : m + 1 < P₀.length := by omega
      have hP₀_m : P₀[m]'(Nat.lt_of_succ_lt hm1_P₀) = A := by simp [P₀, m]
      have hP₀_m1 : P₀[m + 1]'hm1_P₀ = C := by simp [P₀, m]
      let u' : ℝ := (m : ℝ) + β
      have hu'_mem : u' ∈ Set.Ico (0 : ℝ) (P₀.length : ℝ) := by
        have : (m : ℝ) + 1 < (P₀.length : ℝ) := by exact_mod_cast hm1_P₀
        exact ⟨by dsimp [u']; positivity, by dsimp [u']; linarith⟩
      have hu'_eq : plCurve P₀ u' = plCurve P₀ u := by
        rw [plCurve_edge_alpha P₀ m hm1_P₀ β ⟨hβ0, hβ_lt⟩, hP₀_m, hP₀_m1, hβ_eq]
      have h_eq_param := hSimple₀.2 u' hu'_mem u hu_mem hu'_eq
      rcases hu_out with hu_lo | hu_hi
      · dsimp [u'] at h_eq_param; linarith
      · have : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
        dsimp [u'] at h_eq_param; linarith
    · rw [← hβ_eq]
      simp

  
  have path_sum_le : ∀ {path : List (ℕ × ℕ)},
      ValidShellPath polys₀ i m K b G path →
      ∀ {r : ℕ}, r < path.length →
        (path.getD r (0, 0)).1 + (path.getD r (0, 0)).2 ≤ K := by
    intro path hPath r hr
    rw [List.getD_eq_getElem path (0, 0) hr]
    exact hPath.2.2.2.1 (path[r]'hr) (List.getElem_mem hr)

  have path_N_getD : ∀ (path : List (ℕ × ℕ)) {r : ℕ}, r < path.length →
      (path.map (fun p => G p.1 p.2)).getD r 0 =
        G (path.getD r (0, 0)).1 (path.getD r (0, 0)).2 := by
    intro path r hr
    have hr_map : r < (path.map (fun p => G p.1 p.2)).length := by simp [hr]
    rw [List.getD_eq_getElem _ 0 hr_map, List.getD_eq_getElem path (0, 0) hr, List.getElem_map]

  have path_mem_hull : ∀ {path : List (ℕ × ℕ)},
      ValidShellPath polys₀ i m K b G path →
      ∀ {r : ℕ}, r < path.length →
        (path.map (fun p => G p.1 p.2)).getD r 0 ∈ convexHull ℝ ({A, B, C} : Set R3) := by
    intro path hPath r hr
    rw [path_N_getD path hr]
    exact (hGrid.2.2.2.2.1 _ _ (path_sum_le hPath hr)).1

  have path_phi_err : ∀ {path : List (ℕ × ℕ)},
      ValidShellPath polys₀ i m K b G path →
      ∀ {r : ℕ}, r < path.length →
        |Φ (projXY ((path.map (fun p => G p.1 p.2)).getD r 0)) -
          (((path.getD r (0, 0)).1 + 2 * (path.getD r (0, 0)).2 : ℕ) : ℝ)| < 1 / 4 := by
    intro path hPath r hr
    rw [path_N_getD path hr]
    exact (hGrid.2.2.2.2.1 _ _ (path_sum_le hPath hr)).2.2

  have path_N_zero : ∀ {path : List (ℕ × ℕ)},
      ValidShellPath polys₀ i m K b G path →
      (path.map (fun p => G p.1 p.2)).getD 0 0 = A := by
    intro path hPath
    have h0 : 0 < path.length := by have := hPath.1; omega
    rw [path_N_getD path h0, hPath.2.1]
    exact hGrid.2.1

  have path_N_last : ∀ {path : List (ℕ × ℕ)},
      ValidShellPath polys₀ i m K b G path →
      (path.map (fun p => G p.1 p.2)).getD (path.length - 1) 0 = C := by
    intro path hPath
    have hL : path.length - 1 < path.length := by have := hPath.1; omega
    rw [path_N_getD path hL, hPath.2.2.1]
    exact hGrid.2.2.2.1

  have path_f_lt : ∀ {path : List (ℕ × ℕ)},
      ValidShellPath polys₀ i m K b G path →
      ∀ {r₁ r₂ : ℕ}, r₁ < r₂ → r₂ < path.length →
        (path.getD r₁ (0, 0)).1 + 2 * (path.getD r₁ (0, 0)).2 <
          (path.getD r₂ (0, 0)).1 + 2 * (path.getD r₂ (0, 0)).2 := by
    intro path hPath r₁ r₂
    induction r₂ with
    | zero => intro h12 _; omega
    | succ k ih =>
        intro h12 hk1
        have hstep := (hPath.2.2.2.2 k hk1).1
        by_cases hrk : r₁ = k
        · subst hrk; exact hstep
        · exact lt_trans (ih (by omega) (Nat.lt_of_succ_lt hk1)) hstep

  have path_phi_lt : ∀ {path : List (ℕ × ℕ)},
      ValidShellPath polys₀ i m K b G path →
      ∀ {r₁ r₂ : ℕ}, r₁ < r₂ → r₂ < path.length →
        Φ (projXY ((path.map (fun p => G p.1 p.2)).getD r₁ 0)) <
          Φ (projXY ((path.map (fun p => G p.1 p.2)).getD r₂ 0)) := by
    intro path hPath r₁ r₂ h12 h2
    have h1 : r₁ < path.length := lt_trans h12 h2
    have hf := path_f_lt hPath h12 h2
    have hf_r : (((path.getD r₁ (0, 0)).1 + 2 * (path.getD r₁ (0, 0)).2 : ℕ) : ℝ) + 1 ≤
        (((path.getD r₂ (0, 0)).1 + 2 * (path.getD r₂ (0, 0)).2 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt hf)
    have he1 := abs_lt.mp (path_phi_err hPath h1)
    have he2 := abs_lt.mp (path_phi_err hPath h2)
    linarith

  have path_phi_le : ∀ {path : List (ℕ × ℕ)},
      ValidShellPath polys₀ i m K b G path →
      ∀ {r₁ r₂ : ℕ}, r₁ ≤ r₂ → r₂ < path.length →
        Φ (projXY ((path.map (fun p => G p.1 p.2)).getD r₁ 0)) ≤
          Φ (projXY ((path.map (fun p => G p.1 p.2)).getD r₂ 0)) := by
    intro path hPath r₁ r₂ h12 h2
    rcases lt_or_eq_of_le h12 with hlt | rfl
    · exact (path_phi_lt hPath hlt h2).le
    · exact le_refl _

  have path_chain_inj : ∀ {path : List (ℕ × ℕ)},
      ValidShellPath polys₀ i m K b G path →
      ∀ {r₁ r₂ : ℕ}, r₁ + 1 < path.length → r₂ + 1 < path.length →
      ∀ {α₁ α₂ : ℝ}, α₁ ∈ Set.Ico (0 : ℝ) 1 → α₂ ∈ Set.Ico (0 : ℝ) 1 →
        (1 - α₁) • projXY ((path.map (fun p => G p.1 p.2)).getD r₁ 0) +
          α₁ • projXY ((path.map (fun p => G p.1 p.2)).getD (r₁ + 1) 0) =
        (1 - α₂) • projXY ((path.map (fun p => G p.1 p.2)).getD r₂ 0) +
          α₂ • projXY ((path.map (fun p => G p.1 p.2)).getD (r₂ + 1) 0) →
        r₁ = r₂ ∧ α₁ = α₂ := by
    intro path hPath r₁ r₂ hr₁ hr₂ α₁ α₂ ⟨hα₁0, hα₁1⟩ ⟨hα₂0, hα₂1⟩ heq
    let N := path.map (fun p => G p.1 p.2)
    have hphi_eq : (1 - α₁) * Φ (projXY (N.getD r₁ 0)) + α₁ * Φ (projXY (N.getD (r₁ + 1) 0)) =
        (1 - α₂) * Φ (projXY (N.getD r₂ 0)) + α₂ * Φ (projXY (N.getD (r₂ + 1) 0)) := by
      have h := congrArg Φ heq
      rw [phi_affine _ _ (1 - α₁) α₁ (by ring), phi_affine _ _ (1 - α₂) α₂ (by ring)] at h
      exact h
    have hlt1 := path_phi_lt hPath (Nat.lt_succ_self r₁) hr₁
    have hlt2 := path_phi_lt hPath (Nat.lt_succ_self r₂) hr₂
    have hlo1 : Φ (projXY (N.getD r₁ 0)) ≤
        (1 - α₁) * Φ (projXY (N.getD r₁ 0)) + α₁ * Φ (projXY (N.getD (r₁ + 1) 0)) := by nlinarith
    have hhi1 : (1 - α₁) * Φ (projXY (N.getD r₁ 0)) + α₁ * Φ (projXY (N.getD (r₁ + 1) 0)) <
        Φ (projXY (N.getD (r₁ + 1) 0)) := by nlinarith
    have hlo2 : Φ (projXY (N.getD r₂ 0)) ≤
        (1 - α₂) * Φ (projXY (N.getD r₂ 0)) + α₂ * Φ (projXY (N.getD (r₂ + 1) 0)) := by nlinarith
    have hhi2 : (1 - α₂) * Φ (projXY (N.getD r₂ 0)) + α₂ * Φ (projXY (N.getD (r₂ + 1) 0)) <
        Φ (projXY (N.getD (r₂ + 1) 0)) := by nlinarith
    have hr_eq : r₁ = r₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h12 | h21
      · have hmid := path_phi_le hPath (Nat.succ_le_of_lt h12) (Nat.lt_of_succ_lt hr₂)
        linarith
      · have hmid := path_phi_le hPath (Nat.succ_le_of_lt h21) (Nat.lt_of_succ_lt hr₁)
        linarith
    subst hr_eq
    exact ⟨rfl, by nlinarith⟩

  
  have link_param_decomp : ∀ {path : List (ℕ × ℕ)}
      (hPath : ValidShellPath polys₀ i m K b G path),
      let L := path.length
      let N := path.map (fun p => G p.1 p.2)
      let X := gridLinkAt polys₀ i M G path
      let IsGridParam := fun (c_val : ℕ) (s : ℝ) =>
        c_val = i.val ∧ (m : ℝ) ≤ s ∧ s < ((m + L - 1 : ℕ) : ℝ)
      let toBgParam := fun (c_val : ℕ) (s : ℝ) =>
        if c_val = i.val then (if s < (m : ℝ) then s else s - ((L : ℝ) - 2)) else s
      (∀ (c_val : ℕ) {s₁ s₂ : ℝ},
        ¬ IsGridParam c_val s₁ → ¬ IsGridParam c_val s₂ →
        toBgParam c_val s₁ = toBgParam c_val s₂ → s₁ = s₂) ∧
      (∀ (c_idx : Fin X.length) (s : ℝ),
        s ∈ Set.Ico (0 : ℝ) ((X[c_idx.val]'c_idx.isLt).length : ℝ) →
        IsGridParam c_idx.val s →
        let k := (Int.floor s).toNat
        let r := k - m
        let α := s - (k : ℝ)
        c_idx.val = i.val ∧
        r + 1 < L ∧
        k = m + r ∧
        α ∈ Set.Ico (0 : ℝ) 1 ∧
        (X[c_idx.val]'c_idx.isLt).length = m + L ∧
        ∃ hk_lt : k < (X[c_idx.val]'c_idx.isLt).length,
          (X[c_idx.val]'c_idx.isLt)[k]'hk_lt = N.getD r 0 ∧
          (X[c_idx.val]'c_idx.isLt)[(k + 1) % (X[c_idx.val]'c_idx.isLt).length]'(
            Nat.mod_lt _ (Nat.zero_lt_of_lt hk_lt)) = N.getD (r + 1) 0 ∧
          plCurve (X[c_idx.val]'c_idx.isLt) s =
            (1 - α) • N.getD r 0 + α • N.getD (r + 1) 0 ∧
          plCurve (X[c_idx.val]'c_idx.isLt) s ∈ convexHull ℝ ({A, B, C} : Set R3)) ∧
      (∀ (c_idx : Fin X.length) (s : ℝ),
        s ∈ Set.Ico (0 : ℝ) ((X[c_idx.val]'c_idx.isLt).length : ℝ) →
        ¬ IsGridParam c_idx.val s →
        let hc₀ : c_idx.val < polys₀.length := List.length_set (as := polys₀) ▸ c_idx.isLt
        let s₀ := toBgParam c_idx.val s
        let k := (Int.floor s).toNat
        let k₀ := (Int.floor s₀).toNat
        s₀ ∈ Set.Ico (0 : ℝ) ((polys₀[c_idx.val]'hc₀).length : ℝ) ∧
        (c_idx.val = i.val → s₀ < (m : ℝ) ∨ ((m + 1 : ℕ) : ℝ) ≤ s₀) ∧
        s - (k : ℝ) = s₀ - (k₀ : ℝ) ∧
        ∃ (hk_lt : k < (X[c_idx.val]'c_idx.isLt).length)
          (hk₀_lt : k₀ < (polys₀[c_idx.val]'hc₀).length),
          (X[c_idx.val]'c_idx.isLt)[k]'hk_lt = (polys₀[c_idx.val]'hc₀)[k₀]'hk₀_lt ∧
          (X[c_idx.val]'c_idx.isLt)[(k + 1) % (X[c_idx.val]'c_idx.isLt).length]'(
            Nat.mod_lt _ (Nat.zero_lt_of_lt hk_lt)) =
            (polys₀[c_idx.val]'hc₀)[(k₀ + 1) % (polys₀[c_idx.val]'hc₀).length]'(
              Nat.mod_lt _ (Nat.zero_lt_of_lt hk₀_lt)) ∧
          plCurve (X[c_idx.val]'c_idx.isLt) s = plCurve (polys₀[c_idx.val]'hc₀) s₀ ∧
          IsBgEdgeIdx polys₀ i m c_idx.val k₀ ∧
          projXY (plCurve (X[c_idx.val]'c_idx.isLt) s) ∈ polyEdgeSeg2D polys₀ c_idx.val k₀) := by
    intro path hPath
    dsimp only
    have hL2 : 2 ≤ path.length := hPath.1
    have hmL1_cast : ((m + path.length - 1 : ℕ) : ℝ) = (m : ℝ) + (path.length : ℝ) - 1 := by
      have hnat : (m + path.length - 1) + 1 = m + path.length := by omega
      have h : (((m + path.length - 1) + 1 : ℕ) : ℝ) = ((m + path.length : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at h
      linarith
    refine ⟨?_, ?_, ?_⟩
    · 
      intro c_val s₁ s₂ hng₁ hng₂ heq
      by_cases hc : c_val = i.val
      · simp only [if_pos hc] at heq
        have h1_alt : s₁ < (m : ℝ) ∨ ((m + path.length - 1 : ℕ) : ℝ) ≤ s₁ := by
          by_cases hs : s₁ < (m : ℝ)
          · exact Or.inl hs
          · right
            by_contra hlt
            exact hng₁ ⟨hc, le_of_not_gt hs, lt_of_not_ge hlt⟩
        have h2_alt : s₂ < (m : ℝ) ∨ ((m + path.length - 1 : ℕ) : ℝ) ≤ s₂ := by
          by_cases hs : s₂ < (m : ℝ)
          · exact Or.inl hs
          · right
            by_contra hlt
            exact hng₂ ⟨hc, le_of_not_gt hs, lt_of_not_ge hlt⟩
        by_cases h1 : s₁ < (m : ℝ) <;> by_cases h2 : s₂ < (m : ℝ)
        · simp only [if_pos h1, if_pos h2] at heq; exact heq
        · simp only [if_pos h1, if_neg h2] at heq
          rcases h2_alt with h2' | h2'
          · exact False.elim (h2 h2')
          · linarith
        · simp only [if_neg h1, if_pos h2] at heq
          rcases h1_alt with h1' | h1'
          · exact False.elim (h1 h1')
          · linarith
        · simp only [if_neg h1, if_neg h2] at heq; linarith
      · simp only [if_neg hc] at heq; exact heq
    · 
      intro c_idx s hs_mem ⟨hci, hs_lo, hs_hi⟩
      let N := path.map (fun p => G p.1 p.2)
      let P := M ++ N
      have hXc : (gridLinkAt polys₀ i M G path)[c_idx.val]'c_idx.isLt = P :=
        gridLinkAt_getElem_eq c_idx.isLt hci
      have hP_len : P.length = m + path.length := by simp [P, N, m]
      have hX_len_eq : ((gridLinkAt polys₀ i M G path)[c_idx.val]'c_idx.isLt).length =
          m + path.length := by rw [hXc, hP_len]
      let k := (Int.floor s).toNat
      have hz0 : 0 ≤ Int.floor s := Int.floor_nonneg.mpr hs_mem.1
      have hkz : (k : ℤ) = Int.floor s := Int.toNat_of_nonneg hz0
      have hk_le_s : (k : ℝ) ≤ s := by
        have := Int.floor_le s
        exact_mod_cast (hkz.symm ▸ this)
      have hs_lt_k1 : s < (k : ℝ) + 1 := by
        have := Int.lt_floor_add_one s
        exact_mod_cast (hkz.symm ▸ this)
      have hm_le_k : m ≤ k := by
        have : (m : ℤ) ≤ Int.floor s := Int.le_floor.mpr hs_lo
        omega
      have hk_lt_hi : k < m + path.length - 1 := by
        have : Int.floor s < ((m + path.length - 1 : ℕ) : ℤ) := Int.floor_lt.mpr hs_hi
        omega
      let r := k - m
      have hr1 : r + 1 < path.length := by omega
      have hk_eq : k = m + r := by omega
      have hk_lt : k < ((gridLinkAt polys₀ i M G path)[c_idx.val]'c_idx.isLt).length := by
        rw [hX_len_eq]; omega
      let α := s - (k : ℝ)
      have hα_mem : α ∈ Set.Ico (0 : ℝ) 1 := ⟨by dsimp [α]; linarith, by dsimp [α]; linarith⟩
      have hPk : P[k]'(by rw [hP_len]; omega) = N.getD r 0 := by
        have hr_N : r < N.length := by simp [N]; omega
        rw [List.getD_eq_getElem N 0 hr_N]
        dsimp only [P]
        rw [List.getElem_append_right (by dsimp [m] at hk_eq; omega)]
      have hmod : (k + 1) % P.length = m + (r + 1) := by
        rw [Nat.mod_eq_of_lt (by rw [hP_len]; omega)]
        omega
      have hPk1 : P[(k + 1) % P.length]'(Nat.mod_lt _ (by rw [hP_len]; omega)) =
          N.getD (r + 1) 0 := by
        have hr1_N : r + 1 < N.length := by simp [N]; omega
        rw [List.getD_eq_getElem N 0 hr1_N]
        have hidx : P[(k + 1) % P.length]'(Nat.mod_lt _ (by rw [hP_len]; omega)) =
            P[m + (r + 1)]'(by rw [hP_len]; omega) := by simp only [hmod]
        rw [hidx]
        dsimp only [P]
        rw [List.getElem_append_right (Nat.le_add_right m (r + 1))]
        have hsub : m + (r + 1) - M.length = r + 1 := by dsimp [m]; omega
        simp only [hsub]
      have hcur_P : plCurve P s = (1 - α) • N.getD r 0 + α • N.getD (r + 1) 0 := by
        have hP_ne : P.length ≠ 0 := by rw [hP_len]; omega
        have hs_P : s ∈ Set.Ico (0 : ℝ) (P.length : ℝ) := by simpa [hXc] using hs_mem
        rw [plCurve_Ico_eq P hP_ne s hs_P]
        have hk_mod : k % P.length = k := Nat.mod_eq_of_lt (by rw [hP_len]; omega)
        change (1 - α) • P.getD (k % P.length) 0 + α • P.getD ((k + 1) % P.length) 0 =
          (1 - α) • N.getD r 0 + α • N.getD (r + 1) 0
        rw [hk_mod, List.getD_eq_getElem P 0 (by rw [hP_len]; omega),
            List.getD_eq_getElem P 0 (Nat.mod_lt _ (by rw [hP_len]; omega)),
            hPk, hPk1]
      refine ⟨hci, hr1, hk_eq, hα_mem, hX_len_eq, hk_lt, ?_, ?_, ?_, ?_⟩
      · simp only [hXc]
        exact hPk
      · simp only [hXc]
        exact hPk1
      · rw [hXc]
        exact hcur_P
      · rw [hXc, hcur_P]
        have hseg : (1 - α) • N.getD r 0 + α • N.getD (r + 1) 0 ∈
            segment ℝ (N.getD r 0) (N.getD (r + 1) 0) := by
          rw [segment_eq_image]
          exact ⟨α, ⟨hα_mem.1, hα_mem.2.le⟩, rfl⟩
        exact (convex_convexHull ℝ ({A, B, C} : Set R3)).segment_subset
          (path_mem_hull hPath (Nat.lt_of_succ_lt hr1)) (path_mem_hull hPath hr1) hseg
    · 
      intro c_idx s hs_mem hng
      let hc₀ : c_idx.val < polys₀.length := List.length_set (as := polys₀) ▸ c_idx.isLt
      let N := path.map (fun p => G p.1 p.2)
      let P := M ++ N
      let k := (Int.floor s).toNat
      have hz0 : 0 ≤ Int.floor s := Int.floor_nonneg.mpr hs_mem.1
      have hkz : (k : ℤ) = Int.floor s := Int.toNat_of_nonneg hz0
      have hk_lt : k < ((gridLinkAt polys₀ i M G path)[c_idx.val]'c_idx.isLt).length := by
        have hz_lt : Int.floor s <
            (((gridLinkAt polys₀ i M G path)[c_idx.val]'c_idx.isLt).length : ℤ) :=
          Int.floor_lt.mpr hs_mem.2
        omega
      have hk_le_s : (k : ℝ) ≤ s := by
        have := Int.floor_le s
        exact_mod_cast (hkz.symm ▸ this)
      have hs_lt_k1 : s < (k : ℝ) + 1 := by
        have := Int.lt_floor_add_one s
        exact_mod_cast (hkz.symm ▸ this)
      let s₀ : ℝ :=
        if c_idx.val = i.val then (if s < (m : ℝ) then s else s - ((path.length : ℝ) - 2)) else s
      let k₀ : ℕ := (Int.floor s₀).toNat
      have hcore :
          s₀ ∈ Set.Ico (0 : ℝ) ((polys₀[c_idx.val]'hc₀).length : ℝ) ∧
          (c_idx.val = i.val → s₀ < (m : ℝ) ∨ ((m + 1 : ℕ) : ℝ) ≤ s₀) ∧
          s - (k : ℝ) = s₀ - (k₀ : ℝ) ∧
          ∃ hk₀_lt : k₀ < (polys₀[c_idx.val]'hc₀).length,
            ((gridLinkAt polys₀ i M G path)[c_idx.val]'c_idx.isLt)[k]'hk_lt =
              (polys₀[c_idx.val]'hc₀)[k₀]'hk₀_lt ∧
            ((gridLinkAt polys₀ i M G path)[c_idx.val]'c_idx.isLt)[
              (k + 1) % ((gridLinkAt polys₀ i M G path)[c_idx.val]'c_idx.isLt).length]'(
                Nat.mod_lt _ (Nat.zero_lt_of_lt hk_lt)) =
              (polys₀[c_idx.val]'hc₀)[(k₀ + 1) % (polys₀[c_idx.val]'hc₀).length]'(
                Nat.mod_lt _ (Nat.zero_lt_of_lt hk₀_lt)) ∧
            (c_idx.val, k₀) ≠ (i.val, m) := by
        by_cases hc : c_idx.val = i.val
        · have hXc : (gridLinkAt polys₀ i M G path)[c_idx.val]'c_idx.isLt = P :=
            gridLinkAt_getElem_eq c_idx.isLt hc
          have hP₀_c : polys₀[c_idx.val]'hc₀ = P₀ := by simpa [hc] using hP₀_i
          have hP_len : P.length = m + path.length := by simp [P, N, m]
          by_cases hs_lt_m : s < (m : ℝ)
          · 
            have hs₀_eq : s₀ = s := by simp [s₀, hc, hs_lt_m]
            have hk₀_eq : k₀ = k := by simp [k₀, k, hs₀_eq]
            have hk_m : k < m := by
              have : Int.floor s < (m : ℤ) := Int.floor_lt.mpr hs_lt_m
              omega
            have hs₀_mem : s₀ ∈ Set.Ico (0 : ℝ) ((polys₀[c_idx.val]'hc₀).length : ℝ) := by
              rw [hs₀_eq, hP₀_c, hP₀_len]
              exact ⟨hs_mem.1, by push_cast; linarith⟩
            have hk₀_lt : k₀ < (polys₀[c_idx.val]'hc₀).length := by
              rw [hP₀_c, hP₀_len, hk₀_eq]; omega
            refine ⟨hs₀_mem, fun _ => Or.inl (hs₀_eq ▸ hs_lt_m), by rw [hs₀_eq, hk₀_eq],
              hk₀_lt, ?_, ?_, ?_⟩
            · have h1 : P[k]'(by rw [hP_len]; omega) = P₀[k]'(by rw [hP₀_len]; omega) := by
                simp [P, P₀, List.getElem_append_left hk_m]
              simpa [hXc, hP₀_c, hk₀_eq] using h1
            · have hmodP : (k + 1) % P.length = k + 1 := Nat.mod_eq_of_lt (by rw [hP_len]; omega)
              have hmodP₀ : (k + 1) % P₀.length = k + 1 :=
                Nat.mod_eq_of_lt (by rw [hP₀_len]; omega)
              have h2 : P[k + 1]'(by rw [hP_len]; omega) =
                  P₀[k + 1]'(by rw [hP₀_len]; omega) := by
                by_cases hk1_m : k + 1 < m
                · simp [P, P₀, List.getElem_append_left hk1_m]
                · have hk1_eq : k + 1 = m := by omega
                  have hN0 : N[0]'(by simp [N]; omega) = A := by
                    rw [← List.getD_eq_getElem N 0 (by simp [N]; omega)]
                    exact path_N_zero hPath
                  simp [P, P₀, m, hk1_eq, List.getElem_append_right (le_refl M.length), hN0]
              simpa [hXc, hP₀_c, hk₀_eq, hmodP, hmodP₀] using h2
            · intro hpair
              have := (Prod.ext_iff.mp hpair).2
              omega
          · 
            have hs_ge_hi : ((m + path.length - 1 : ℕ) : ℝ) ≤ s := by
              by_contra hlt
              exact hng ⟨hc, le_of_not_gt hs_lt_m, lt_of_not_ge hlt⟩
            have hs_lt_top : s < ((m + path.length : ℕ) : ℝ) := by
              simpa [hXc, hP_len] using hs_mem.2
            have hk_last : k = m + path.length - 1 := by
              have hge : ((m + path.length - 1 : ℕ) : ℤ) ≤ Int.floor s :=
                Int.le_floor.mpr hs_ge_hi
              have hlt : Int.floor s < ((m + path.length : ℕ) : ℤ) :=
                Int.floor_lt.mpr hs_lt_top
              omega
            have hs₀_eq : s₀ = s - ((path.length : ℝ) - 2) := by simp [s₀, hc, hs_lt_m]
            have hs₀_lo : ((m + 1 : ℕ) : ℝ) ≤ s₀ := by
              rw [hs₀_eq]
              push_cast
              linarith
            have hs₀_hi : s₀ < ((m + 2 : ℕ) : ℝ) := by
              rw [hs₀_eq]
              have : ((m + path.length : ℕ) : ℝ) = (m : ℝ) + (path.length : ℝ) := by push_cast; ring
              push_cast
              linarith
            have hs₀_mem : s₀ ∈ Set.Ico (0 : ℝ) ((polys₀[c_idx.val]'hc₀).length : ℝ) := by
              rw [hP₀_c, hP₀_len]
              have hm1_0 : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
              exact ⟨by linarith, by exact_mod_cast hs₀_hi⟩
            have hfl_s₀ : Int.floor s₀ = ((m + 1 : ℕ) : ℤ) := by
              rw [Int.floor_eq_iff]
              refine ⟨hs₀_lo, ?_⟩
              have : (((m + 1 : ℕ) : ℤ) : ℝ) + 1 = ((m + 2 : ℕ) : ℝ) := by push_cast; ring
              linarith
            have hk₀_eq : k₀ = m + 1 := by
              dsimp [k₀]
              rw [hfl_s₀]
              exact Int.toNat_natCast (m + 1)
            have hk₀_lt : k₀ < (polys₀[c_idx.val]'hc₀).length := by
              rw [hP₀_c, hP₀_len, hk₀_eq]; omega
            have hα_eq : s - (k : ℝ) = s₀ - (k₀ : ℝ) := by
              rw [hk_last, hs₀_eq, hk₀_eq, hmL1_cast]
              push_cast
              ring
            refine ⟨hs₀_mem, fun _ => Or.inr hs₀_lo, hα_eq, hk₀_lt, ?_, ?_, ?_⟩
            · have hPk : P[m + path.length - 1]'(by rw [hP_len]; omega) = C := by
                have hNL : N[path.length - 1]'(by simp [N]; omega) = C := by
                  rw [← List.getD_eq_getElem N 0 (by simp [N]; omega)]
                  exact path_N_last hPath
                have hge : M.length ≤ m + path.length - 1 := by omega
                have hsub : m + path.length - 1 - M.length = path.length - 1 := by omega
                simp [P, List.getElem_append_right hge, hsub, hNL]
              have hP₀k : P₀[m + 1]'(by rw [hP₀_len]; omega) = C := by simp [P₀, m]
              simpa [hXc, hP₀_c, hk_last, hk₀_eq, hPk, hP₀k]
            · have hmodP : (m + path.length - 1 + 1) % P.length = 0 := by
                have : m + path.length - 1 + 1 = P.length := by rw [hP_len]; omega
                rw [this, Nat.mod_self]
              have hmodP₀ : (m + 1 + 1) % P₀.length = 0 := by
                rw [hP₀_len, Nat.mod_self]
              have hP0 : P[0]'(by rw [hP_len]; omega) = P₀[0]'(by rw [hP₀_len]; omega) := by
                simp [P, P₀, List.getElem_append_left hM_len]
              simpa [hXc, hP₀_c, hk_last, hk₀_eq, hmodP, hmodP₀] using hP0
            · intro hpair
              have := (Prod.ext_iff.mp hpair).2
              omega
        · 
          have hXc : (gridLinkAt polys₀ i M G path)[c_idx.val]'c_idx.isLt =
              polys₀[c_idx.val]'hc₀ := by
            dsimp only [gridLinkAt]
            exact List.getElem_set_ne (Ne.symm hc) c_idx.isLt
          have hs₀_eq : s₀ = s := by simp [s₀, hc]
          have hk₀_eq : k₀ = k := by simp [k₀, k, hs₀_eq]
          have hs₀_mem : s₀ ∈ Set.Ico (0 : ℝ) ((polys₀[c_idx.val]'hc₀).length : ℝ) := by
            simpa [hs₀_eq, hXc] using hs_mem
          have hk₀_lt : k₀ < (polys₀[c_idx.val]'hc₀).length := by simpa [hk₀_eq, hXc] using hk_lt
          refine ⟨hs₀_mem, fun h => False.elim (hc h), by rw [hs₀_eq, hk₀_eq], hk₀_lt,
            ?_, ?_, ?_⟩
          · simp [hXc, hk₀_eq]
          · simp [hXc, hk₀_eq]
          · intro hpair
            exact hc (Prod.ext_iff.mp hpair).1
      rcases hcore with ⟨hs₀_mem, hs₀_out, hα_eq, hk₀_lt, hend0, hend1, hne_im⟩
      have hcurve : plCurve ((gridLinkAt polys₀ i M G path)[c_idx.val]'c_idx.isLt) s =
          plCurve (polys₀[c_idx.val]'hc₀) s₀ := by
        have hneX : ((gridLinkAt polys₀ i M G path)[c_idx.val]'c_idx.isLt).length ≠ 0 :=
          Nat.ne_of_gt (Nat.zero_lt_of_lt hk_lt)
        have hne₀ : (polys₀[c_idx.val]'hc₀).length ≠ 0 :=
          Nat.ne_of_gt (Nat.zero_lt_of_lt hk₀_lt)
        rw [plCurve_Ico_eq _ hneX s hs_mem, plCurve_Ico_eq _ hne₀ s₀ hs₀_mem]
        have hk_mod : k % ((gridLinkAt polys₀ i M G path)[c_idx.val]'c_idx.isLt).length = k :=
          Nat.mod_eq_of_lt hk_lt
        have hk₀_mod : k₀ % (polys₀[c_idx.val]'hc₀).length = k₀ := Nat.mod_eq_of_lt hk₀_lt
        change (1 - (s - (k : ℝ))) •
              ((gridLinkAt polys₀ i M G path)[c_idx.val]'c_idx.isLt).getD
                (k % ((gridLinkAt polys₀ i M G path)[c_idx.val]'c_idx.isLt).length) 0 +
            (s - (k : ℝ)) •
              ((gridLinkAt polys₀ i M G path)[c_idx.val]'c_idx.isLt).getD
                ((k + 1) % ((gridLinkAt polys₀ i M G path)[c_idx.val]'c_idx.isLt).length) 0 =
          (1 - (s₀ - (k₀ : ℝ))) •
              (polys₀[c_idx.val]'hc₀).getD (k₀ % (polys₀[c_idx.val]'hc₀).length) 0 +
            (s₀ - (k₀ : ℝ)) •
              (polys₀[c_idx.val]'hc₀).getD ((k₀ + 1) % (polys₀[c_idx.val]'hc₀).length) 0
        rw [hk_mod, hk₀_mod, hα_eq,
            List.getD_eq_getElem _ 0 hk_lt, List.getD_eq_getElem _ 0 hk₀_lt,
            List.getD_eq_getElem _ 0 (Nat.mod_lt _ (Nat.zero_lt_of_lt hk_lt)),
            List.getD_eq_getElem _ 0 (Nat.mod_lt _ (Nat.zero_lt_of_lt hk₀_lt)),
            hend0, hend1]
      have hP₀_getD : polys₀.getD c_idx.val [] = polys₀[c_idx.val]'hc₀ :=
        List.getD_eq_getElem polys₀ [] hc₀
      have hEdgeIdx : IsBgEdgeIdx polys₀ i m c_idx.val k₀ := by
        refine ⟨hc₀, ?_, hne_im⟩
        rw [hP₀_getD]
        exact hk₀_lt
      have hSeg2D : projXY (plCurve ((gridLinkAt polys₀ i M G path)[c_idx.val]'c_idx.isLt) s) ∈
          polyEdgeSeg2D polys₀ c_idx.val k₀ := by
        rw [hcurve]
        have hne₀ : (polys₀[c_idx.val]'hc₀).length ≠ 0 :=
          Nat.ne_of_gt (Nat.zero_lt_of_lt hk₀_lt)
        rw [plCurve_Ico_eq _ hne₀ s₀ hs₀_mem]
        have hk₀_mod : k₀ % (polys₀[c_idx.val]'hc₀).length = k₀ := Nat.mod_eq_of_lt hk₀_lt
        have hz₀ : 0 ≤ Int.floor s₀ := Int.floor_nonneg.mpr hs₀_mem.1
        have hk₀z : (k₀ : ℤ) = Int.floor s₀ := Int.toNat_of_nonneg hz₀
        have hk₀_le : (k₀ : ℝ) ≤ s₀ := by
          have := Int.floor_le s₀
          exact_mod_cast (hk₀z.symm ▸ this)
        have hs₀_lt : s₀ < (k₀ : ℝ) + 1 := by
          have := Int.lt_floor_add_one s₀
          exact_mod_cast (hk₀z.symm ▸ this)
        dsimp only [polyEdgeSeg2D]
        rw [hP₀_getD, segment_eq_image]
        refine ⟨s₀ - (k₀ : ℝ), ⟨by linarith, by linarith⟩, ?_⟩
        dsimp only
        rw [projXY_add, projXY_smul, projXY_smul]
        change (1 - (s₀ - (k₀ : ℝ))) • projXY ((polys₀[c_idx.val]'hc₀).getD k₀ 0) +
            (s₀ - (k₀ : ℝ)) • projXY ((polys₀[c_idx.val]'hc₀).getD
              ((k₀ + 1) % (polys₀[c_idx.val]'hc₀).length) 0) =
          (1 - (s₀ - (k₀ : ℝ))) • projXY ((polys₀[c_idx.val]'hc₀).getD
              (k₀ % (polys₀[c_idx.val]'hc₀).length) 0) +
            (s₀ - (k₀ : ℝ)) • projXY ((polys₀[c_idx.val]'hc₀).getD
              ((k₀ + 1) % (polys₀[c_idx.val]'hc₀).length) 0)
        rw [hk₀_mod]
      exact ⟨hs₀_mem, hs₀_out, hα_eq, hk_lt, hk₀_lt, hend0, hend1, hcurve, hEdgeIdx, hSeg2D⟩

  refine ⟨?_, ?_⟩
  · 
    
    
    intro path hPath
    let L := path.length
    let N := path.map (fun p => G p.1 p.2)
    let P := M ++ N
    let X := gridLinkAt polys₀ i M G path
    let IsGridParam := fun (c_val : ℕ) (s : ℝ) =>
      c_val = i.val ∧ (m : ℝ) ≤ s ∧ s < ((m + L - 1 : ℕ) : ℝ)
    let toBgParam := fun (c_val : ℕ) (s : ℝ) =>
      if c_val = i.val then (if s < (m : ℝ) then s else s - ((L : ℝ) - 2)) else s
    obtain ⟨toBg_inj, grid_spec, bg_spec⟩ := link_param_decomp hPath
    have hL2 : 2 ≤ path.length := hPath.1
    have hX_len : X.length = polys₀.length := List.length_set
    let iX : Fin X.length := ⟨i.val, hX_len.symm ▸ i.isLt⟩
    have hXi_eq : X[iX.val]'iX.isLt = P := gridLinkAt_getElem_eq iX.isLt rfl
    have hP_len : P.length = m + path.length := by simp [P, N, m]

    
    have int_grid_pt_avoids_bg : ∀ {r : ℕ}, 1 ≤ r → r + 1 < path.length →
        (∀ c_v < polys₀.length, ∀ k_v < (polys₀.getD c_v []).length,
          projXY (N.getD r 0) ≠ projXY ((polys₀.getD c_v []).getD k_v 0)) ∧
        (∀ c_e k_e, IsBgEdgeIdx polys₀ i m c_e k_e →
          projXY (N.getD r 0) ∉ polyEdgeSeg2D polys₀ c_e k_e) := by
      intro r hr1 hrL
      have hr_lt : r < path.length := Nat.lt_of_succ_lt hrL
      let p := path.getD r (0, 0)
      have hN_eq : N.getD r 0 = G p.1 p.2 := path_N_getD path hr_lt
      have hp_sum : p.1 + p.2 ≤ K := path_sum_le hPath hr_lt
      have hf0 : 0 < p.1 + 2 * p.2 := by
        have h := path_f_lt hPath (r₁ := 0) (r₂ := r) (by omega) hr_lt
        rw [hPath.2.1] at h
        simpa [p] using h
      have hfL : p.1 + 2 * p.2 < 2 * K := by
        have h := path_f_lt hPath (r₁ := r) (r₂ := path.length - 1) (by omega) (by omega)
        rw [hPath.2.2.1] at h
        simpa [p] using h
      have hp_ne_00 : (p.1, p.2) ≠ (0, 0) := by
        intro heq
        have h1 := (Prod.ext_iff.mp heq).1
        have h2 := (Prod.ext_iff.mp heq).2
        omega
      have hp_ne_0K : (p.1, p.2) ≠ (0, K) := by
        intro heq
        have h1 := (Prod.ext_iff.mp heq).1
        have h2 := (Prod.ext_iff.mp heq).2
        omega
      rw [hN_eq]
      by_cases hp_K0 : (p.1, p.2) = (K, 0)
      · have hp1 : p.1 = K := (Prod.ext_iff.mp hp_K0).1
        have hp2 : p.2 = 0 := (Prod.ext_iff.mp hp_K0).2
        rw [hp1, hp2, hGrid.2.2.1]
        refine ⟨?_, ?_⟩
        · intro c_v hc_v k_v hk_v heq
          have hdist := hRad.2.2.2.1 c_v hc_v k_v hk_v
          have h0 := hRad.1
          have hnorm : ‖projXY ((polys₀.getD c_v []).getD k_v 0) - projXY B‖ = 0 := by
            rw [← heq, sub_self, norm_zero]
          linarith
        · intro c_e k_e hEdge hmem
          have hdist := hRad.2.2.2.2.1 c_e k_e hEdge (projXY B) hmem
          have h0 := hRad.1
          rw [sub_self, norm_zero] at hdist
          linarith
      · have hClear : IsBgClearPt2D polys₀ i m b (projXY (G p.1 p.2)) :=
          (hGrid.2.2.2.2.1 p.1 p.2 hp_sum).2.1 hp_ne_00 hp_K0 hp_ne_0K
        refine ⟨?_, ?_⟩
        · intro c_v hc_v k_v hk_v heq
          exact hClear.1 (Or.inr ⟨c_v, hc_v, k_v, hk_v, heq⟩)
        · intro c_e k_e hEdge hmem
          exact hClear.2 c_e k_e hEdge (det2D_seg_zero hmem)

    
    have hSimpleP : IsSimplePoly P := by
      refine ⟨by rw [hP_len]; omega, ?_⟩
      intro s hs t ht hst
      have hsX : s ∈ Set.Ico (0 : ℝ) ((X[iX.val]'iX.isLt).length : ℝ) := by
        simpa only [hXi_eq] using hs
      have htX : t ∈ Set.Ico (0 : ℝ) ((X[iX.val]'iX.isLt).length : ℝ) := by
        simpa only [hXi_eq] using ht
      have hstX : plCurve (X[iX.val]'iX.isLt) s = plCurve (X[iX.val]'iX.isLt) t := by
        simpa only [hXi_eq] using hst
      by_cases hgs : IsGridParam iX.val s <;> by_cases hgt : IsGridParam iX.val t
      · 
        obtain ⟨_, hr_s, hk_s, hα_s, _, _, _, _, hcur_s, _⟩ := grid_spec iX s hsX hgs
        obtain ⟨_, hr_t, hk_t, hα_t, _, _, _, _, hcur_t, _⟩ := grid_spec iX t htX hgt
        have hproj : (1 - (s - ((Int.floor s).toNat : ℝ))) • projXY (N.getD ((Int.floor s).toNat - m) 0) +
              (s - ((Int.floor s).toNat : ℝ)) • projXY (N.getD ((Int.floor s).toNat - m + 1) 0) =
            (1 - (t - ((Int.floor t).toNat : ℝ))) • projXY (N.getD ((Int.floor t).toNat - m) 0) +
              (t - ((Int.floor t).toNat : ℝ)) • projXY (N.getD ((Int.floor t).toNat - m + 1) 0) := by
          have h := congrArg projXY hstX
          change projXY (plCurve (X[iX.val]'iX.isLt) s) =
            projXY (plCurve (X[iX.val]'iX.isLt) t) at h
          rw [hcur_s, hcur_t, projXY_add, projXY_smul, projXY_smul,
              projXY_add, projXY_smul, projXY_smul] at h
          exact h
        obtain ⟨hr_eq, hα_eq⟩ := path_chain_inj hPath hr_s hr_t hα_s hα_t hproj
        have hk_eq : (Int.floor s).toNat = (Int.floor t).toNat := by omega
        rw [hk_eq] at hα_eq
        linarith
      · 
        exfalso
        obtain ⟨_, hr_s, _, hα_s, _, _, _, _, hcur_s, hhull_s⟩ := grid_spec iX s hsX hgs
        obtain ⟨ht₀_mem, ht₀_out, _, _, _, _, _, hcur_t, _, _⟩ := bg_spec iX t htX hgt
        have hP₀_iX : polys₀[iX.val]'i.isLt = P₀ := hP₀_i
        have hhitC : plCurve P₀ (toBgParam iX.val t) = C := by
          refine ext_hit_C (toBgParam iX.val t) (by simpa only [hP₀_iX] using ht₀_mem)
            (ht₀_out rfl) ?_
          rw [← hP₀_iX, ← hcur_t, ← hstX]
          exact hhull_s
        have hC_eq : (1 - (s - ((Int.floor s).toNat : ℝ))) • N.getD ((Int.floor s).toNat - m) 0 +
            (s - ((Int.floor s).toNat : ℝ)) • N.getD ((Int.floor s).toNat - m + 1) 0 = C := by
          rw [← hcur_s, hstX, hcur_t, hP₀_iX, hhitC]
        have hphi_eq : (1 - (s - ((Int.floor s).toNat : ℝ))) *
              Φ (projXY (N.getD ((Int.floor s).toNat - m) 0)) +
            (s - ((Int.floor s).toNat : ℝ)) *
              Φ (projXY (N.getD ((Int.floor s).toNat - m + 1) 0)) = 2 * (K : ℝ) := by
          have h := congrArg (fun z => Φ (projXY z)) hC_eq
          rw [projXY_add, projXY_smul, projXY_smul,
              phi_affine _ _ _ _ (by ring), phi_C] at h
          exact h
        have hlt_step := path_phi_lt hPath (Nat.lt_succ_self ((Int.floor s).toNat - m)) hr_s
        have hle_top : Φ (projXY (N.getD ((Int.floor s).toNat - m + 1) 0)) ≤ 2 * (K : ℝ) := by
          have hle := path_phi_le hPath (r₁ := (Int.floor s).toNat - m + 1)
            (r₂ := path.length - 1) (by omega) (by omega)
          rw [path_N_last hPath, phi_C] at hle
          exact hle
        have hα0 := hα_s.1
        have hα1 := hα_s.2
        nlinarith
      · 
        exfalso
        obtain ⟨hs₀_mem, hs₀_out, _, _, _, _, _, hcur_s, _, _⟩ := bg_spec iX s hsX hgs
        obtain ⟨_, hr_t, _, hα_t, _, _, _, _, hcur_t, hhull_t⟩ := grid_spec iX t htX hgt
        have hP₀_iX : polys₀[iX.val]'i.isLt = P₀ := hP₀_i
        have hhitC : plCurve P₀ (toBgParam iX.val s) = C := by
          refine ext_hit_C (toBgParam iX.val s) (by simpa only [hP₀_iX] using hs₀_mem)
            (hs₀_out rfl) ?_
          rw [← hP₀_iX, ← hcur_s, hstX]
          exact hhull_t
        have hC_eq : (1 - (t - ((Int.floor t).toNat : ℝ))) • N.getD ((Int.floor t).toNat - m) 0 +
            (t - ((Int.floor t).toNat : ℝ)) • N.getD ((Int.floor t).toNat - m + 1) 0 = C := by
          rw [← hcur_t, ← hstX, hcur_s, hP₀_iX, hhitC]
        have hphi_eq : (1 - (t - ((Int.floor t).toNat : ℝ))) *
              Φ (projXY (N.getD ((Int.floor t).toNat - m) 0)) +
            (t - ((Int.floor t).toNat : ℝ)) *
              Φ (projXY (N.getD ((Int.floor t).toNat - m + 1) 0)) = 2 * (K : ℝ) := by
          have h := congrArg (fun z => Φ (projXY z)) hC_eq
          rw [projXY_add, projXY_smul, projXY_smul,
              phi_affine _ _ _ _ (by ring), phi_C] at h
          exact h
        have hlt_step := path_phi_lt hPath (Nat.lt_succ_self ((Int.floor t).toNat - m)) hr_t
        have hle_top : Φ (projXY (N.getD ((Int.floor t).toNat - m + 1) 0)) ≤ 2 * (K : ℝ) := by
          have hle := path_phi_le hPath (r₁ := (Int.floor t).toNat - m + 1)
            (r₂ := path.length - 1) (by omega) (by omega)
          rw [path_N_last hPath, phi_C] at hle
          exact hle
        have hα0 := hα_t.1
        have hα1 := hα_t.2
        nlinarith
      · 
        obtain ⟨hs₀_mem, _, _, _, _, _, _, hcur_s, _, _⟩ := bg_spec iX s hsX hgs
        obtain ⟨ht₀_mem, _, _, _, _, _, _, hcur_t, _, _⟩ := bg_spec iX t htX hgt
        have hP₀_iX : polys₀[iX.val]'i.isLt = P₀ := hP₀_i
        have heq₀ : plCurve P₀ (toBgParam iX.val s) = plCurve P₀ (toBgParam iX.val t) := by
          rw [← hP₀_iX, ← hcur_s, hstX, hcur_t]
        have hparam_eq := hSimple₀.2 _ (by simpa only [hP₀_iX] using hs₀_mem)
          _ (by simpa only [hP₀_iX] using ht₀_mem) heq₀
        exact toBg_inj iX.val hgs hgt hparam_eq

    
    have hP_sub : plPolyImage P ⊆
        plPolyImage (polys₀[i.val]'i.isLt) ∪ convexHull ℝ ({A, B, C} : Set R3) := by
      rintro x ⟨s, hs, rfl⟩
      have hsX : s ∈ Set.Ico (0 : ℝ) ((X[iX.val]'iX.isLt).length : ℝ) := by
        simpa only [hXi_eq] using hs
      by_cases hg : IsGridParam iX.val s
      · right
        obtain ⟨_, _, _, _, _, _, _, _, _, hhull⟩ := grid_spec iX s hsX hg
        change plCurve (X[iX.val]'iX.isLt) s ∈ convexHull ℝ ({A, B, C} : Set R3) at hhull
        rwa [hXi_eq] at hhull
      · left
        obtain ⟨hs₀_mem, _, _, _, _, _, _, hcur, _, _⟩ := bg_spec iX s hsX hg
        rw [← hXi_eq, hcur]
        exact ⟨toBgParam iX.val s, hs₀_mem, rfl⟩

    have hEmb : IsEmbeddedPolygonalLink X := by
      refine ⟨by rw [hX_len]; exact hReg₀.1.1, ?_, ?_⟩
      · intro Q hQ
        rw [List.mem_iff_getElem] at hQ
        rcases hQ with ⟨c_val, hc_lt, rfl⟩
        by_cases hci : c_val = i.val
        · have hX_eq : X[c_val]'hc_lt = P := gridLinkAt_getElem_eq hc_lt hci
          rw [hX_eq]
          exact hSimpleP
        · have hX_eq : X[c_val]'hc_lt = polys₀[c_val]'(hX_len ▸ hc_lt) := by
            dsimp only [X, gridLinkAt]
            exact List.getElem_set_ne (Ne.symm hci) hc_lt
          rw [hX_eq]
          exact hReg₀.1.2.1 _ (List.getElem_mem (hX_len ▸ hc_lt))
      · intro j₁ j₂ hj_ne
        let j₁₀ : Fin polys₀.length := ⟨j₁.val, hX_len ▸ j₁.isLt⟩
        let j₂₀ : Fin polys₀.length := ⟨j₂.val, hX_len ▸ j₂.isLt⟩
        have hj₀_ne : j₁₀ ≠ j₂₀ := by
          intro heq
          have hval := congrArg Fin.val heq
          exact hj_ne (Fin.ext hval)
        by_cases hj1i : j₁.val = i.val
        · have hj2i : j₂.val ≠ i.val := by
            intro h2; exact hj_ne (Fin.ext (hj1i.trans h2.symm))
          have hj2i₀ : j₂₀ ≠ i := fun h => hj2i (congrArg Fin.val h)
          have hX1 : X[j₁.val]'j₁.isLt = P := gridLinkAt_getElem_eq j₁.isLt hj1i
          have hX2 : X[j₂.val]'j₂.isLt = polys₀[j₂₀.val]'j₂₀.isLt := by
            dsimp only [X, gridLinkAt]
            exact List.getElem_set_ne (Ne.symm hj2i) j₂.isLt
          rw [hX1, hX2]
          exact Disjoint.mono_left hP_sub
            (Disjoint.union_left (hReg₀.1.2.2 i j₂₀ hj2i₀.symm) (hDisj₀ j₂₀ hj2i₀).symm)
        · by_cases hj2i : j₂.val = i.val
          · have hj1i₀ : j₁₀ ≠ i := fun h => hj1i (congrArg Fin.val h)
            have hX1 : X[j₁.val]'j₁.isLt = polys₀[j₁₀.val]'j₁₀.isLt := by
              dsimp only [X, gridLinkAt]
              exact List.getElem_set_ne (Ne.symm hj1i) j₁.isLt
            have hX2 : X[j₂.val]'j₂.isLt = P := gridLinkAt_getElem_eq j₂.isLt hj2i
            rw [hX1, hX2]
            exact (Disjoint.mono_left hP_sub
              (Disjoint.union_left (hReg₀.1.2.2 i j₁₀ hj1i₀.symm) (hDisj₀ j₁₀ hj1i₀).symm)).symm
          · have hX1 : X[j₁.val]'j₁.isLt = polys₀[j₁₀.val]'j₁₀.isLt := by
              dsimp only [X, gridLinkAt]
              exact List.getElem_set_ne (Ne.symm hj1i) j₁.isLt
            have hX2 : X[j₂.val]'j₂.isLt = polys₀[j₂₀.val]'j₂₀.isLt := by
              dsimp only [X, gridLinkAt]
              exact List.getElem_set_ne (Ne.symm hj2i) j₂.isLt
            rw [hX1, hX2]
            exact hReg₀.1.2.2 j₁₀ j₂₀ hj₀_ne

    
    have hNonVert : ∀ Q ∈ X, ∀ k : Fin Q.length,
        projXY (Q[(k.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) ≠
          projXY (Q[k.val]'k.isLt) := by
      intro Q hQ k
      rw [List.mem_iff_getElem] at hQ
      rcases hQ with ⟨c_val, hc_lt, rfl⟩
      let c_idx : Fin X.length := ⟨c_val, hc_lt⟩
      have hs_mem : (k.val : ℝ) ∈ Set.Ico (0 : ℝ) ((X[c_idx.val]'c_idx.isLt).length : ℝ) :=
        ⟨Nat.cast_nonneg k.val, Nat.cast_lt.mpr k.isLt⟩
      have hfl_k : (Int.floor (k.val : ℝ)).toNat = k.val := by simp
      by_cases hg : IsGridParam c_idx.val (k.val : ℝ)
      · obtain ⟨_, hr_lt, _, _, _, hk_lt, hend0, hend1, _, _⟩ :=
          grid_spec c_idx (k.val : ℝ) hs_mem hg
        change (X[c_val]'hc_lt)[(Int.floor (k.val : ℝ)).toNat]'hk_lt =
          N.getD ((Int.floor (k.val : ℝ)).toNat - m) 0 at hend0
        change (X[c_val]'hc_lt)[((Int.floor (k.val : ℝ)).toNat + 1) % (X[c_val]'hc_lt).length]'(
            Nat.mod_lt _ (Nat.zero_lt_of_lt hk_lt)) =
          N.getD ((Int.floor (k.val : ℝ)).toNat - m + 1) 0 at hend1
        have h0 : (X[c_val]'hc_lt)[k.val]'k.isLt = N.getD (k.val - m) 0 := by
          simpa only [hfl_k] using hend0
        have h1 : (X[c_val]'hc_lt)[(k.val + 1) % (X[c_val]'hc_lt).length]'(
            Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) = N.getD (k.val - m + 1) 0 := by
          simpa only [hfl_k] using hend1
        rw [h0, h1]
        intro heq
        have hr_lt' : k.val - m + 1 < path.length := by simpa only [hfl_k] using hr_lt
        have hlt := path_phi_lt hPath (Nat.lt_succ_self (k.val - m)) hr_lt'
        rw [heq] at hlt
        exact lt_irrefl _ hlt
      · obtain ⟨_, _, _, hk_lt, hk₀_lt, hend0, hend1, _, _, _⟩ :=
          bg_spec c_idx (k.val : ℝ) hs_mem hg
        let hc₀ : c_val < polys₀.length := hX_len ▸ hc_lt
        let k₀ : ℕ := (Int.floor (toBgParam c_val (k.val : ℝ))).toNat
        change (X[c_val]'hc_lt)[(Int.floor (k.val : ℝ)).toNat]'hk_lt =
          (polys₀[c_val]'hc₀)[k₀]'hk₀_lt at hend0
        change (X[c_val]'hc_lt)[((Int.floor (k.val : ℝ)).toNat + 1) % (X[c_val]'hc_lt).length]'(
            Nat.mod_lt _ (Nat.zero_lt_of_lt hk_lt)) =
          (polys₀[c_val]'hc₀)[(k₀ + 1) % (polys₀[c_val]'hc₀).length]'(
            Nat.mod_lt _ (Nat.zero_lt_of_lt hk₀_lt)) at hend1
        have h0 : (X[c_val]'hc_lt)[k.val]'k.isLt = (polys₀[c_val]'hc₀)[k₀]'hk₀_lt := by
          simpa only [hfl_k] using hend0
        have h1 : (X[c_val]'hc_lt)[(k.val + 1) % (X[c_val]'hc_lt).length]'(
            Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
            (polys₀[c_val]'hc₀)[(k₀ + 1) % (polys₀[c_val]'hc₀).length]'(
              Nat.mod_lt _ (Nat.zero_lt_of_lt hk₀_lt)) := by
          simpa only [hfl_k] using hend1
        rw [h0, h1]
        exact hReg₀.2.1 (polys₀[c_val]'hc₀) (List.getElem_mem hc₀) ⟨k₀, hk₀_lt⟩

    
    have hVertAvoid : ∀ a_idx : Fin X.length, ∀ k : Fin (X[a_idx.val]'a_idx.isLt).length,
        ∀ b_idx : Fin X.length, ∀ s ∈ Set.Ico (0 : ℝ) ((X[b_idx.val]'b_idx.isLt).length : ℝ),
          projXY ((X[a_idx.val]'a_idx.isLt)[k.val]'k.isLt) =
            projXY (plCurve (X[b_idx.val]'b_idx.isLt) s) →
          a_idx = b_idx ∧ s = (k.val : ℝ) := by
      intro a_idx k b_idx s hs hproj
      by_cases hint_v : a_idx.val = i.val ∧ m + 1 ≤ k.val ∧ k.val < m + path.length - 1
      · 
        rcases hint_v with ⟨hai, hkm1, hk_hi⟩
        let r := k.val - m
        have hr1 : 1 ≤ r := by omega
        have hrL : r + 1 < path.length := by omega
        have hk_eq : k.val = m + r := by omega
        have hXa : X[a_idx.val]'a_idx.isLt = P := gridLinkAt_getElem_eq a_idx.isLt hai
        have hv_eq : (X[a_idx.val]'a_idx.isLt)[k.val]'k.isLt = N.getD r 0 := by
          have hr_N : r < N.length := by simp [N]; omega
          have hPk : P[k.val]'(hXa ▸ k.isLt) = N.getD r 0 := by
            rw [List.getD_eq_getElem N 0 hr_N]
            dsimp only [P]
            rw [List.getElem_append_right (by dsimp [m] at hk_eq; omega)]
          simpa only [hXa] using hPk
        rw [hv_eq] at hproj
        by_cases hgb : IsGridParam b_idx.val s
        · obtain ⟨hbi, hr_s, hk_s, hα_s, _, _, _, _, hcur_s, _⟩ := grid_spec b_idx s hs hgb
          have hab : a_idx = b_idx := Fin.ext (hai.trans hbi.symm)
          change plCurve (X[b_idx.val]'b_idx.isLt) s =
            (1 - (s - ((Int.floor s).toNat : ℝ))) • N.getD ((Int.floor s).toNat - m) 0 +
              (s - ((Int.floor s).toNat : ℝ)) • N.getD ((Int.floor s).toNat - m + 1) 0 at hcur_s
          have hcomb : (1 - (0 : ℝ)) • projXY (N.getD r 0) + (0 : ℝ) • projXY (N.getD (r + 1) 0) =
              (1 - (s - ((Int.floor s).toNat : ℝ))) • projXY (N.getD ((Int.floor s).toNat - m) 0) +
                (s - ((Int.floor s).toNat : ℝ)) • projXY (N.getD ((Int.floor s).toNat - m + 1) 0) := by
            rw [hcur_s, projXY_add, projXY_smul, projXY_smul] at hproj
            simpa only [sub_zero, one_smul, zero_smul, add_zero] using hproj
          obtain ⟨hr_eq, hα_eq⟩ :=
            path_chain_inj hPath hrL hr_s ⟨le_refl 0, zero_lt_one⟩ hα_s hcomb
          have hks_eq : (Int.floor s).toNat = k.val := by omega
          rw [hks_eq] at hα_eq
          exact ⟨hab, by linarith⟩
        · exfalso
          obtain ⟨_, _, _, _, _, _, _, _, hEdge, hSeg⟩ := bg_spec b_idx s hs hgb
          change projXY (plCurve (X[b_idx.val]'b_idx.isLt) s) ∈ _ at hSeg
          rw [← hproj] at hSeg
          exact (int_grid_pt_avoids_bg hr1 hrL).2 _ _ hEdge hSeg
      · 
        let ha₀ : a_idx.val < polys₀.length := hX_len ▸ a_idx.isLt
        let hb₀ : b_idx.val < polys₀.length := hX_len ▸ b_idx.isLt
        let k_v : ℕ := if a_idx.val = i.val ∧ k.val = m + path.length - 1 then m + 1 else k.val
        have hkv_spec : ∃ hkv_lt : k_v < (polys₀[a_idx.val]'ha₀).length,
            (X[a_idx.val]'a_idx.isLt)[k.val]'k.isLt = (polys₀[a_idx.val]'ha₀)[k_v]'hkv_lt := by
          by_cases hai : a_idx.val = i.val
          · have hXa : X[a_idx.val]'a_idx.isLt = P := gridLinkAt_getElem_eq a_idx.isLt hai
            have hP₀_a : polys₀[a_idx.val]'ha₀ = P₀ := by simpa [hai] using hP₀_i
            have hk_bound : k.val < m + path.length := by simpa only [hXa, hP_len] using k.isLt
            have hk_cases : k.val < m ∨ k.val = m ∨ k.val = m + path.length - 1 := by omega
            rcases hk_cases with hkm | hkm_eq | hklast
            · have hcond : ¬ (a_idx.val = i.val ∧ k.val = m + path.length - 1) := by omega
              have hkv_eq : k_v = k.val := if_neg hcond
              refine ⟨by rw [hP₀_a, hP₀_len, hkv_eq]; omega, ?_⟩
              have h1 : P[k.val]'(by rw [hP_len]; omega) = P₀[k.val]'(by rw [hP₀_len]; omega) := by
                simp [P, P₀, List.getElem_append_left hkm]
              simpa only [hXa, hP₀_a, hkv_eq] using h1
            · have hcond : ¬ (a_idx.val = i.val ∧ k.val = m + path.length - 1) := by omega
              have hkv_eq : k_v = m := (if_neg hcond).trans hkm_eq
              refine ⟨by rw [hP₀_a, hP₀_len, hkv_eq]; omega, ?_⟩
              have hN0 : N[0]'(by simp [N]; omega) = A := by
                rw [← List.getD_eq_getElem N 0 (by simp [N]; omega)]
                exact path_N_zero hPath
              have h1 : P[m]'(by rw [hP_len]; omega) = P₀[m]'(by rw [hP₀_len]; omega) := by
                simp [P, P₀, m, List.getElem_append_right (le_refl M.length), hN0]
              simpa only [hXa, hP₀_a, hkm_eq, hkv_eq] using h1
            · have hkv_eq : k_v = m + 1 := if_pos ⟨hai, hklast⟩
              refine ⟨by rw [hP₀_a, hP₀_len, hkv_eq]; omega, ?_⟩
              have hNL : N[path.length - 1]'(by simp [N]; omega) = C := by
                rw [← List.getD_eq_getElem N 0 (by simp [N]; omega)]
                exact path_N_last hPath
              have hge : M.length ≤ m + path.length - 1 := by omega
              have hsub : m + path.length - 1 - M.length = path.length - 1 := by omega
              have hPk : P[m + path.length - 1]'(by rw [hP_len]; omega) = C := by
                simp [P, List.getElem_append_right hge, hsub, hNL]
              have hP₀k : P₀[m + 1]'(by rw [hP₀_len]; omega) = C := by simp [P₀, m]
              simpa only [hXa, hP₀_a, hklast, hkv_eq, hPk, hP₀k]
          · have hcond : ¬ (a_idx.val = i.val ∧ k.val = m + path.length - 1) := fun h => hai h.1
            have hkv_eq : k_v = k.val := if_neg hcond
            have hXa : X[a_idx.val]'a_idx.isLt = polys₀[a_idx.val]'ha₀ := by
              dsimp only [X, gridLinkAt]
              exact List.getElem_set_ne (Ne.symm hai) a_idx.isLt
            refine ⟨by simpa only [hkv_eq, hXa] using k.isLt, ?_⟩
            simp only [hXa, hkv_eq]
        rcases hkv_spec with ⟨hkv_lt, hv_eq⟩
        rw [hv_eq] at hproj
        by_cases hgb : IsGridParam b_idx.val s
        · 
          obtain ⟨hbi, hr_s, hk_s, hα_s, _, _, _, _, hcur_s, _⟩ := grid_spec b_idx s hs hgb
          let r_s := (Int.floor s).toNat - m
          let α_s := s - ((Int.floor s).toNat : ℝ)
          let q0 := projXY (N.getD r_s 0)
          let q1 := projXY (N.getD (r_s + 1) 0)
          let v_xy := projXY ((polys₀[a_idx.val]'ha₀)[k_v]'hkv_lt)
          change plCurve (X[b_idx.val]'b_idx.isLt) s =
            (1 - α_s) • N.getD r_s 0 + α_s • N.getD (r_s + 1) 0 at hcur_s
          have hv_comb : v_xy = (1 - α_s) • q0 + α_s • q1 := by
            rw [hcur_s, projXY_add, projXY_smul, projXY_smul] at hproj
            exact hproj
          have hdet0 : det2D (q1 - q0) (v_xy - q0) = 0 := by
            rw [hv_comb]
            exact det2D_comb_zero q0 q1 α_s
          have hv_bg : IsBgVertOrB2D polys₀ b v_xy := by
            right
            refine ⟨a_idx.val, ha₀, k_v, ?_, ?_⟩
            · rw [List.getD_eq_getElem polys₀ [] ha₀]; exact hkv_lt
            · rw [List.getD_eq_getElem polys₀ [] ha₀,
                  List.getD_eq_getElem (polys₀[a_idx.val]'ha₀) 0 hkv_lt]
          have hchord : IsBgClearChord2D polys₀ i m b q0 q1 := by
            dsimp only [q0, q1, N]
            rw [path_N_getD path (Nat.lt_of_succ_lt hr_s), path_N_getD path hr_s]
            exact (hPath.2.2.2.2 r_s hr_s).2
          have hq_ne : q0 ≠ q1 := hchord.1
          have hv_end : v_xy = q0 ∨ v_xy = q1 := by
            by_contra hne_both
            push_neg at hne_both
            exact hchord.2.1 v_xy hv_bg hne_both.1 hne_both.2 hdet0
          have hv_q0 : v_xy = q0 := by
            rcases hv_end with h0 | h1
            · exact h0
            · exfalso
              exact seg_ne_right hq_ne (ne_of_lt hα_s.2) (hv_comb.symm.trans h1)
          have hα_zero : α_s = 0 := by
            by_contra hne0
            exact seg_ne_left hq_ne hne0 (hv_comb.symm.trans hv_q0)
          have hrs_zero : r_s = 0 := by
            by_contra hrs_ne0
            have hrs1 : 1 ≤ r_s := by omega
            have havoid := (int_grid_pt_avoids_bg hrs1 hr_s).1 a_idx.val ha₀ k_v
              (by rw [List.getD_eq_getElem polys₀ [] ha₀]; exact hkv_lt)
            apply havoid
            rw [List.getD_eq_getElem polys₀ [] ha₀,
                List.getD_eq_getElem (polys₀[a_idx.val]'ha₀) 0 hkv_lt]
            exact hv_q0.symm
          have hs_eq_m : s = (m : ℝ) := by
            have hks_m : (Int.floor s).toNat = m := by omega
            dsimp [α_s] at hα_zero
            rw [hks_m] at hα_zero
            linarith
          have hq0_eq_A : q0 = projXY (plCurve (polys₀[i.val]'i.isLt) (m : ℝ)) := by
            have hm_lt : m < (polys₀[i.val]'i.isLt).length := by
              rw [hP₀_i, hP₀_len]; omega
            rw [plCurve_vert (polys₀[i.val]'i.isLt) m hm_lt]
            have hP₀m : (polys₀[i.val]'i.isLt)[m]'hm_lt = A := by
              simp [hP₀_i, m]
            rw [hP₀m]
            dsimp [q0]
            rw [hrs_zero, path_N_zero hPath]
          have hm_mem₀ : (m : ℝ) ∈ Set.Ico (0 : ℝ) ((polys₀[i.val]'i.isLt).length : ℝ) := by
            rw [hP₀_i, hP₀_len]
            exact ⟨Nat.cast_nonneg m, by exact_mod_cast (show m < m + 2 by omega)⟩
          obtain ⟨hai_fin, hm_eq_kv⟩ := hReg₀.2.2.1 ⟨a_idx.val, ha₀⟩ ⟨k_v, hkv_lt⟩ i (m : ℝ)
            hm_mem₀ (hv_q0.trans hq0_eq_A)
          have hai : a_idx.val = i.val := congrArg Fin.val hai_fin
          dsimp only at hm_eq_kv
          have hkv_eq_m : k_v = m := by exact_mod_cast hm_eq_kv.symm
          have hk_eq_m : k.val = m := by
            dsimp [k_v] at hkv_eq_m
            split_ifs at hkv_eq_m with hcond
            · omega
            · exact hkv_eq_m
          exact ⟨Fin.ext (hai.trans hbi.symm), by rw [hs_eq_m, hk_eq_m]⟩
        · 
          obtain ⟨hs₀_mem, hs₀_out, _, _, _, _, _, hcur_s, _, _⟩ := bg_spec b_idx s hs hgb
          change plCurve (X[b_idx.val]'b_idx.isLt) s = _ at hcur_s
          rw [hcur_s] at hproj
          obtain ⟨hab₀, hs₀_eq⟩ := hReg₀.2.2.1 ⟨a_idx.val, ha₀⟩ ⟨k_v, hkv_lt⟩
            ⟨b_idx.val, hb₀⟩ (toBgParam b_idx.val s) hs₀_mem hproj
          have hab_val : a_idx.val = b_idx.val := congrArg (@Fin.val polys₀.length) hab₀
          have hab : a_idx = b_idx := Fin.ext hab_val
          dsimp only at hs₀_eq
          refine ⟨hab, ?_⟩
          by_cases hbi : b_idx.val = i.val
          · have hai : a_idx.val = i.val := hab_val.trans hbi
            have hXa : X[a_idx.val]'a_idx.isLt = P := gridLinkAt_getElem_eq a_idx.isLt hai
            have hk_bound : k.val < m + path.length := by simpa only [hXa, hP_len] using k.isLt
            have hk_cases : k.val < m ∨ k.val = m ∨ k.val = m + path.length - 1 := by omega
            rcases hk_cases with hkm | hkm_eq | hklast
            · have hcond : ¬ (a_idx.val = i.val ∧ k.val = m + path.length - 1) := by omega
              have hkv_eq : k_v = k.val := if_neg hcond
              rw [hkv_eq] at hs₀_eq
              have hs₀_lt_m : toBgParam b_idx.val s < (m : ℝ) := by
                rw [hs₀_eq]; exact_mod_cast hkm
              dsimp [toBgParam, L] at hs₀_eq hs₀_lt_m
              rw [if_pos hbi] at hs₀_eq hs₀_lt_m
              by_cases hs_lt_m : s < (m : ℝ)
              · rw [if_pos hs_lt_m] at hs₀_eq; exact hs₀_eq
              · exfalso
                have hs_ge_hi : ((m + path.length - 1 : ℕ) : ℝ) ≤ s := by
                  by_contra hlt
                  exact hgb ⟨hbi, le_of_not_gt hs_lt_m, lt_of_not_ge hlt⟩
                have hmL1_cast : ((m + path.length - 1 : ℕ) : ℝ) = (m : ℝ) + (path.length : ℝ) - 1 := by
                  have hnat : (m + path.length - 1) + 1 = m + path.length := by omega
                  have h : (((m + path.length - 1) + 1 : ℕ) : ℝ) = ((m + path.length : ℕ) : ℝ) := by
                    exact_mod_cast hnat
                  push_cast at h; linarith
                rw [if_neg hs_lt_m] at hs₀_lt_m
                linarith
            · exfalso
              have hcond : ¬ (a_idx.val = i.val ∧ k.val = m + path.length - 1) := by omega
              have hkv_eq : k_v = m := (if_neg hcond).trans hkm_eq
              rw [hkv_eq] at hs₀_eq
              have hout := hs₀_out hbi
              change toBgParam b_idx.val s < (m : ℝ) ∨ ((m + 1 : ℕ) : ℝ) ≤ toBgParam b_idx.val s at hout
              rcases hout with hlo | hhi
              · linarith
              · have : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
                linarith
            · have hkv_eq : k_v = m + 1 := if_pos ⟨hai, hklast⟩
              rw [hkv_eq] at hs₀_eq
              dsimp [toBgParam, L] at hs₀_eq
              rw [if_pos hbi] at hs₀_eq
              by_cases hs_lt_m : s < (m : ℝ)
              · exfalso
                rw [if_pos hs_lt_m] at hs₀_eq
                have : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
                linarith
              · rw [if_neg hs_lt_m] at hs₀_eq
                have hmL1_cast : ((m + path.length - 1 : ℕ) : ℝ) = (m : ℝ) + (path.length : ℝ) - 1 := by
                  have hnat : (m + path.length - 1) + 1 = m + path.length := by omega
                  have h : (((m + path.length - 1) + 1 : ℕ) : ℝ) = ((m + path.length : ℕ) : ℝ) := by
                    exact_mod_cast hnat
                  push_cast at h; linarith
                have : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
                rw [hklast, hmL1_cast]
                linarith
          · have hai : a_idx.val ≠ i.val := fun h => hbi (hab_val.symm.trans h)
            have hkv_eq : k_v = k.val := if_neg (fun h => hai h.1)
            dsimp [toBgParam] at hs₀_eq
            rw [if_neg hbi, hkv_eq] at hs₀_eq
            exact hs₀_eq

    
    have third_witness_open : ∀ {i₁ : Fin X.length} {k₁ : Fin (X[i₁.val]'i₁.isLt).length}
        {s₁ : ℝ}, s₁ ∈ Set.Ioo (k₁.val : ℝ) ((k₁.val : ℝ) + 1) →
        ∀ (i₃ : Fin X.length) (s₃ : ℝ),
          s₃ ∈ Set.Ico (0 : ℝ) ((X[i₃.val]'i₃.isLt).length : ℝ) →
          projXY (plCurve (X[i₃.val]'i₃.isLt) s₃) =
            projXY (plCurve (X[i₁.val]'i₁.isLt) s₁) →
          let k₃ := (Int.floor s₃).toNat
          s₃ ∈ Set.Ioo (k₃ : ℝ) ((k₃ : ℝ) + 1) := by
      intro i₁ k₁ s₁ hs₁ i₃ s₃ hs₃ hproj₃
      dsimp only
      let k₃ := (Int.floor s₃).toNat
      have hz₃ : 0 ≤ Int.floor s₃ := Int.floor_nonneg.mpr hs₃.1
      have hk₃z : (k₃ : ℤ) = Int.floor s₃ := Int.toNat_of_nonneg hz₃
      have hk₃_lt : k₃ < (X[i₃.val]'i₃.isLt).length := by
        have := Int.floor_lt.mpr hs₃.2; omega
      have hk₃_le : (k₃ : ℝ) ≤ s₃ := by
        have := Int.floor_le s₃; exact_mod_cast (hk₃z.symm ▸ this)
      have hs₃_lt : s₃ < (k₃ : ℝ) + 1 := by
        have := Int.lt_floor_add_one s₃; exact_mod_cast (hk₃z.symm ▸ this)
      refine ⟨?_, hs₃_lt⟩
      rcases lt_or_eq_of_le hk₃_le with hlt | heq
      · exact hlt
      · exfalso
        have hs₁_mem := Ioo_sub_Ico k₁.isLt hs₁
        rw [← heq, plCurve_vert _ k₃ hk₃_lt] at hproj₃
        obtain ⟨_, hs₁_eq⟩ := hVertAvoid i₃ ⟨k₃, hk₃_lt⟩ i₁ s₁ hs₁_mem hproj₃
        have hk₁_lt_k₃ : k₁.val < k₃ := by exact_mod_cast (hs₁_eq ▸ hs₁.1)
        have hk₃_lt_k₁1 : k₃ < k₁.val + 1 := by
          have : (k₃ : ℝ) < ((k₁.val + 1 : ℕ) : ℝ) := by
            push_cast; linarith [hs₁.2, hs₁_eq]
          exact_mod_cast this
        omega

    
    have bg_edge_inj₀ : ∀ (c₀ : Fin polys₀.length) (k₀ : Fin (polys₀[c₀.val]'c₀.isLt).length)
        {u₁ u₂ : ℝ},
        u₁ ∈ Set.Ioo (k₀.val : ℝ) ((k₀.val : ℝ) + 1) →
        u₂ ∈ Set.Ioo (k₀.val : ℝ) ((k₀.val : ℝ) + 1) →
        projXY (plCurve (polys₀[c₀.val]'c₀.isLt) u₁) =
          projXY (plCurve (polys₀[c₀.val]'c₀.isLt) u₂) →
        u₁ = u₂ := by
      intro c₀ k₀ u₁ u₂ hu₁ hu₂ heq
      have hu₁_mem := Ioo_sub_Ico k₀.isLt hu₁
      have hu₂_mem := Ioo_sub_Ico k₀.isLt hu₂
      have hfl₁ : (Int.floor u₁).toNat = k₀.val := by
        have h : Int.floor u₁ = (k₀.val : ℤ) := Int.floor_eq_iff.mpr ⟨hu₁.1.le, hu₁.2⟩
        rw [h]; exact Int.toNat_natCast k₀.val
      have hfl₂ : (Int.floor u₂).toNat = k₀.val := by
        have h : Int.floor u₂ = (k₀.val : ℤ) := Int.floor_eq_iff.mpr ⟨hu₂.1.le, hu₂.2⟩
        rw [h]; exact Int.toNat_natCast k₀.val
      have hne₀ : (polys₀[c₀.val]'c₀.isLt).length ≠ 0 :=
        Nat.ne_of_gt (Nat.zero_lt_of_lt k₀.isLt)
      rw [plCurve_Ico_eq _ hne₀ u₁ hu₁_mem, plCurve_Ico_eq _ hne₀ u₂ hu₂_mem,
          hfl₁, hfl₂, projXY_add, projXY_smul, projXY_smul,
          projXY_add, projXY_smul, projXY_smul] at heq
      have hmod0 : k₀.val % (polys₀[c₀.val]'c₀.isLt).length = k₀.val := Nat.mod_eq_of_lt k₀.isLt
      have hne_end : projXY ((polys₀[c₀.val]'c₀.isLt).getD (k₀.val % (polys₀[c₀.val]'c₀.isLt).length) 0) ≠
          projXY ((polys₀[c₀.val]'c₀.isLt).getD ((k₀.val + 1) % (polys₀[c₀.val]'c₀.isLt).length) 0) := by
        rw [hmod0, List.getD_eq_getElem _ 0 k₀.isLt,
            List.getD_eq_getElem _ 0 (Nat.mod_lt _ (Nat.zero_lt_of_lt k₀.isLt))]
        exact (hReg₀.2.1 _ (List.getElem_mem c₀.isLt) k₀).symm
      have hα := seg_inj_2D hne_end heq
      linarith

    
    have hTrans_grid_bg : ∀ (i₁ i₂ : Fin X.length)
        (k₁ : Fin (X[i₁.val]'i₁.isLt).length)
        (k₂ : Fin (X[i₂.val]'i₂.isLt).length)
        (s₁ s₂ : ℝ),
        s₁ ∈ Set.Ioo (k₁.val : ℝ) ((k₁.val : ℝ) + 1) →
        s₂ ∈ Set.Ioo (k₂.val : ℝ) ((k₂.val : ℝ) + 1) →
        IsGridParam i₁.val s₁ →
        ¬ IsGridParam i₂.val s₂ →
        projXY (plCurve (X[i₁.val]'i₁.isLt) s₁) =
          projXY (plCurve (X[i₂.val]'i₂.isLt) s₂) →
        let P₁ := X[i₁.val]'i₁.isLt
        let P₂ := X[i₂.val]'i₂.isLt
        let d₁ := projXY (P₁[(k₁.val + 1) % P₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₁.isLt))) -
                  projXY (P₁[k₁.val]'k₁.isLt)
        let d₂ := projXY (P₂[(k₂.val + 1) % P₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₂.isLt))) -
                  projXY (P₂[k₂.val]'k₂.isLt)
        d₁.1 * d₂.2 - d₁.2 * d₂.1 ≠ 0 ∧
        (∀ i₃ : Fin X.length, ∀ s₃ ∈ Set.Ico (0 : ℝ) ((X[i₃.val]'i₃.isLt).length : ℝ),
          projXY (plCurve (X[i₃.val]'i₃.isLt) s₃) =
            projXY (plCurve (X[i₁.val]'i₁.isLt) s₁) →
          (i₃ = i₁ ∧ s₃ = s₁) ∨ (i₃ = i₂ ∧ s₃ = s₂)) := by
      intro i₁ i₂ k₁ k₂ s₁ s₂ hs₁ hs₂ hg₁ hbg₂ hproj₁₂
      dsimp only
      have hs₁_mem := Ioo_sub_Ico k₁.isLt hs₁
      have hs₂_mem := Ioo_sub_Ico k₂.isLt hs₂
      have hfl₁ : (Int.floor s₁).toNat = k₁.val := by
        have h : Int.floor s₁ = (k₁.val : ℤ) := Int.floor_eq_iff.mpr ⟨hs₁.1.le, hs₁.2⟩
        rw [h]; exact Int.toNat_natCast k₁.val
      have hfl₂ : (Int.floor s₂).toNat = k₂.val := by
        have h : Int.floor s₂ = (k₂.val : ℤ) := Int.floor_eq_iff.mpr ⟨hs₂.1.le, hs₂.2⟩
        rw [h]; exact Int.toNat_natCast k₂.val
      obtain ⟨hi₁_eq, hr₁_lt, hk₁_eq, hα₁_mem, _, hk₁_lt, hend₁_0, hend₁_1, hcur₁, _⟩ :=
        grid_spec i₁ s₁ hs₁_mem hg₁
      obtain ⟨hs₂₀_mem, _, hα₂_eq, hk₂_lt, hk₂₀_lt, hend₂_0, hend₂_1, hcur₂, hEdge₂, hSeg₂⟩ :=
        bg_spec i₂ s₂ hs₂_mem hbg₂
      let r₁ := (Int.floor s₁).toNat - m
      let α₁ := s₁ - ((Int.floor s₁).toNat : ℝ)
      let q0 := projXY (N.getD r₁ 0)
      let q1 := projXY (N.getD (r₁ + 1) 0)
      let hi₂₀ : i₂.val < polys₀.length := hX_len ▸ i₂.isLt
      let s₂₀ := toBgParam i₂.val s₂
      let k₂₀ := (Int.floor s₂₀).toNat
      have hα₁_pos : 0 < α₁ := by dsimp [α₁]; rw [hfl₁]; linarith [hs₁.1]
      have hα₁_lt1 : α₁ < 1 := hα₁_mem.2
      have hchord : IsBgClearChord2D polys₀ i m b q0 q1 := by
        dsimp only [q0, q1, N]
        rw [path_N_getD path (Nat.lt_of_succ_lt hr₁_lt), path_N_getD path hr₁_lt]
        exact (hPath.2.2.2.2 r₁ hr₁_lt).2
      have hd₁_eq : projXY ((X[i₁.val]'i₁.isLt)[(k₁.val + 1) % (X[i₁.val]'i₁.isLt).length]'(
            Nat.mod_lt _ (Nat.zero_lt_of_lt k₁.isLt))) -
          projXY ((X[i₁.val]'i₁.isLt)[k₁.val]'k₁.isLt) = q1 - q0 := by
        change (X[i₁.val]'i₁.isLt)[(Int.floor s₁).toNat]'hk₁_lt = N.getD r₁ 0 at hend₁_0
        change (X[i₁.val]'i₁.isLt)[((Int.floor s₁).toNat + 1) % (X[i₁.val]'i₁.isLt).length]'(
            Nat.mod_lt _ (Nat.zero_lt_of_lt hk₁_lt)) = N.getD (r₁ + 1) 0 at hend₁_1
        have h0 : (X[i₁.val]'i₁.isLt)[k₁.val]'k₁.isLt = N.getD r₁ 0 := by
          simpa only [hfl₁] using hend₁_0
        have h1 : (X[i₁.val]'i₁.isLt)[(k₁.val + 1) % (X[i₁.val]'i₁.isLt).length]'(
            Nat.mod_lt _ (Nat.zero_lt_of_lt k₁.isLt)) = N.getD (r₁ + 1) 0 := by
          simpa only [hfl₁] using hend₁_1
        rw [h0, h1]
      have hd₂_eq : projXY ((X[i₂.val]'i₂.isLt)[(k₂.val + 1) % (X[i₂.val]'i₂.isLt).length]'(
            Nat.mod_lt _ (Nat.zero_lt_of_lt k₂.isLt))) -
          projXY ((X[i₂.val]'i₂.isLt)[k₂.val]'k₂.isLt) =
          projXY ((polys₀.getD i₂.val []).getD ((k₂₀ + 1) % (polys₀.getD i₂.val []).length) 0) -
          projXY ((polys₀.getD i₂.val []).getD k₂₀ 0) := by
        change (X[i₂.val]'i₂.isLt)[(Int.floor s₂).toNat]'hk₂_lt =
          (polys₀[i₂.val]'hi₂₀)[k₂₀]'hk₂₀_lt at hend₂_0
        change (X[i₂.val]'i₂.isLt)[((Int.floor s₂).toNat + 1) % (X[i₂.val]'i₂.isLt).length]'(
            Nat.mod_lt _ (Nat.zero_lt_of_lt hk₂_lt)) =
          (polys₀[i₂.val]'hi₂₀)[(k₂₀ + 1) % (polys₀[i₂.val]'hi₂₀).length]'(
            Nat.mod_lt _ (Nat.zero_lt_of_lt hk₂₀_lt)) at hend₂_1
        have h0 : (X[i₂.val]'i₂.isLt)[k₂.val]'k₂.isLt = (polys₀[i₂.val]'hi₂₀)[k₂₀]'hk₂₀_lt := by
          simpa only [hfl₂] using hend₂_0
        have h1 : (X[i₂.val]'i₂.isLt)[(k₂.val + 1) % (X[i₂.val]'i₂.isLt).length]'(
            Nat.mod_lt _ (Nat.zero_lt_of_lt k₂.isLt)) =
            (polys₀[i₂.val]'hi₂₀)[(k₂₀ + 1) % (polys₀[i₂.val]'hi₂₀).length]'(
              Nat.mod_lt _ (Nat.zero_lt_of_lt hk₂₀_lt)) := by
          simpa only [hfl₂] using hend₂_1
        rw [h0, h1, List.getD_eq_getElem polys₀ [] hi₂₀,
            List.getD_eq_getElem (polys₀[i₂.val]'hi₂₀) 0 hk₂₀_lt,
            List.getD_eq_getElem (polys₀[i₂.val]'hi₂₀) 0
              (Nat.mod_lt _ (Nat.zero_lt_of_lt hk₂₀_lt))]
      refine ⟨?_, ?_⟩
      · 
        have h3 := hchord.2.2.1 i₂.val k₂₀ hEdge₂
        dsimp only [det2D] at h3
        rw [hd₁_eq, hd₂_eq]
        exact h3
      · 
        intro i₃ s₃ hs₃ hproj₃
        have hs₃_open := third_witness_open hs₁ i₃ s₃ hs₃ hproj₃
        by_cases hg₃ : IsGridParam i₃.val s₃
        · left
          obtain ⟨hi₃_eq, hr₃_lt, _, hα₃_mem, _, _, _, _, hcur₃, _⟩ := grid_spec i₃ s₃ hs₃ hg₃
          have hi₃₁ : i₃ = i₁ := Fin.ext (hi₃_eq.trans hi₁_eq.symm)
          change plCurve (X[i₃.val]'i₃.isLt) s₃ =
            (1 - (s₃ - ((Int.floor s₃).toNat : ℝ))) • N.getD ((Int.floor s₃).toNat - m) 0 +
              (s₃ - ((Int.floor s₃).toNat : ℝ)) • N.getD ((Int.floor s₃).toNat - m + 1) 0 at hcur₃
          change plCurve (X[i₁.val]'i₁.isLt) s₁ =
            (1 - α₁) • N.getD r₁ 0 + α₁ • N.getD (r₁ + 1) 0 at hcur₁
          have hcomb : (1 - (s₃ - ((Int.floor s₃).toNat : ℝ))) • projXY (N.getD ((Int.floor s₃).toNat - m) 0) +
                (s₃ - ((Int.floor s₃).toNat : ℝ)) • projXY (N.getD ((Int.floor s₃).toNat - m + 1) 0) =
              (1 - α₁) • q0 + α₁ • q1 := by
            rw [hcur₃, hcur₁, projXY_add, projXY_smul, projXY_smul,
                projXY_add, projXY_smul, projXY_smul] at hproj₃
            exact hproj₃
          obtain ⟨hr_eq, hα_eq⟩ := path_chain_inj hPath hr₃_lt hr₁_lt hα₃_mem hα₁_mem hcomb
          have hk_eq : (Int.floor s₃).toNat = (Int.floor s₁).toNat := by omega
          change s₃ - ((Int.floor s₃).toNat : ℝ) = s₁ - ((Int.floor s₁).toNat : ℝ) at hα_eq
          rw [hk_eq] at hα_eq
          exact ⟨hi₃₁, by linarith⟩
        · obtain ⟨hs₃₀_mem, _, hα₃_eq, _, hk₃₀_lt, _, _, hcur₃, hEdge₃, hSeg₃⟩ :=
            bg_spec i₃ s₃ hs₃ hg₃
          let hi₃₀ : i₃.val < polys₀.length := hX_len ▸ i₃.isLt
          let s₃₀ := toBgParam i₃.val s₃
          let k₃₀ := (Int.floor s₃₀).toNat
          by_cases hedge_eq : (i₃.val, k₃₀) = (i₂.val, k₂₀)
          · right
            have hi₃₂_val : i₃.val = i₂.val := (Prod.ext_iff.mp hedge_eq).1
            have hk₃₂ : k₃₀ = k₂₀ := (Prod.ext_iff.mp hedge_eq).2
            have hi₃₂ : i₃ = i₂ := Fin.ext hi₃₂_val
            subst hi₃₂
            change s₂ - ((Int.floor s₂).toNat : ℝ) = s₂₀ - (k₂₀ : ℝ) at hα₂_eq
            change s₃ - ((Int.floor s₃).toNat : ℝ) = s₃₀ - (k₃₀ : ℝ) at hα₃_eq
            have hs₂₀_open : s₂₀ ∈ Set.Ioo (k₂₀ : ℝ) ((k₂₀ : ℝ) + 1) := by
              rw [hfl₂] at hα₂_eq
              exact ⟨by linarith [hs₂.1], by linarith [hs₂.2]⟩
            have hs₃₀_open : s₃₀ ∈ Set.Ioo (k₂₀ : ℝ) ((k₂₀ : ℝ) + 1) := by
              rw [hk₃₂] at hα₃_eq
              exact ⟨by linarith [hs₃_open.1], by linarith [hs₃_open.2]⟩
            have heq_curve₀ : projXY (plCurve (polys₀[i₃.val]'hi₃₀) s₃₀) =
                projXY (plCurve (polys₀[i₃.val]'hi₃₀) s₂₀) := by
              change plCurve (X[i₃.val]'i₃.isLt) s₃ = plCurve (polys₀[i₃.val]'hi₃₀) s₃₀ at hcur₃
              change plCurve (X[i₃.val]'i₃.isLt) s₂ = plCurve (polys₀[i₃.val]'hi₃₀) s₂₀ at hcur₂
              rw [← hcur₃, hproj₃, hproj₁₂, hcur₂]
            have hs₀_eq := bg_edge_inj₀ ⟨i₃.val, hi₃₀⟩ ⟨k₂₀, hk₂₀_lt⟩
              hs₃₀_open hs₂₀_open heq_curve₀
            exact ⟨rfl, toBg_inj i₃.val hg₃ hbg₂ hs₀_eq⟩
          · exfalso
            let pt := projXY (plCurve (X[i₁.val]'i₁.isLt) s₁)
            change plCurve (X[i₁.val]'i₁.isLt) s₁ =
              (1 - α₁) • N.getD r₁ 0 + α₁ • N.getD (r₁ + 1) 0 at hcur₁
            have hpt_comb : pt = (1 - α₁) • q0 + α₁ • q1 := by
              dsimp [pt]
              rw [hcur₁, projXY_add, projXY_smul, projXY_smul]
            have hpt_ne0 : pt ≠ q0 := by
              rw [hpt_comb]
              exact seg_ne_left hchord.1 (ne_of_gt hα₁_pos)
            have hpt_ne1 : pt ≠ q1 := by
              rw [hpt_comb]
              exact seg_ne_right hchord.1 (ne_of_lt hα₁_lt1)
            have hpt_seg₂ : pt ∈ polyEdgeSeg2D polys₀ i₂.val k₂₀ := by
              dsimp [pt]; rw [hproj₁₂]; exact hSeg₂
            have hpt_seg₃ : pt ∈ polyEdgeSeg2D polys₀ i₃.val k₃₀ := by
              dsimp [pt]; rw [← hproj₃]; exact hSeg₃
            have hdet0 : det2D (q1 - q0) (pt - q0) = 0 := by
              rw [hpt_comb]; exact det2D_comb_zero q0 q1 α₁
            exact hchord.2.2.2 i₃.val k₃₀ i₂.val k₂₀ hEdge₃ hEdge₂ hedge_eq
              pt hpt_seg₃ hpt_seg₂ hpt_ne0 hpt_ne1 hdet0

    
    have hTrans : ∀ i₁ i₂ : Fin X.length,
        ∀ k₁ : Fin (X[i₁.val]'i₁.isLt).length,
        ∀ k₂ : Fin (X[i₂.val]'i₂.isLt).length,
        ∀ s₁ ∈ Set.Ioo (k₁.val : ℝ) ((k₁.val : ℝ) + 1),
        ∀ s₂ ∈ Set.Ioo (k₂.val : ℝ) ((k₂.val : ℝ) + 1),
          (i₁.val, s₁) ≠ (i₂.val, s₂) →
          projXY (plCurve (X[i₁.val]'i₁.isLt) s₁) =
            projXY (plCurve (X[i₂.val]'i₂.isLt) s₂) →
          let P₁ := X[i₁.val]'i₁.isLt
          let P₂ := X[i₂.val]'i₂.isLt
          let d₁ := projXY (P₁[(k₁.val + 1) % P₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₁.isLt))) -
                    projXY (P₁[k₁.val]'k₁.isLt)
          let d₂ := projXY (P₂[(k₂.val + 1) % P₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₂.isLt))) -
                    projXY (P₂[k₂.val]'k₂.isLt)
          d₁.1 * d₂.2 - d₁.2 * d₂.1 ≠ 0 ∧
          (∀ i₃ : Fin X.length, ∀ s₃ ∈ Set.Ico (0 : ℝ) ((X[i₃.val]'i₃.isLt).length : ℝ),
            projXY (plCurve (X[i₃.val]'i₃.isLt) s₃) =
              projXY (plCurve (X[i₁.val]'i₁.isLt) s₁) →
            (i₃ = i₁ ∧ s₃ = s₁) ∨ (i₃ = i₂ ∧ s₃ = s₂)) := by
      intro i₁ i₂ k₁ k₂ s₁ hs₁ s₂ hs₂ hne₁₂ hproj₁₂
      by_cases hg₁ : IsGridParam i₁.val s₁ <;> by_cases hg₂ : IsGridParam i₂.val s₂
      · 
        exfalso
        have hs₁_mem := Ioo_sub_Ico k₁.isLt hs₁
        have hs₂_mem := Ioo_sub_Ico k₂.isLt hs₂
        obtain ⟨hi₁_eq, hr₁_lt, _, hα₁_mem, _, _, _, _, hcur₁, _⟩ := grid_spec i₁ s₁ hs₁_mem hg₁
        obtain ⟨hi₂_eq, hr₂_lt, _, hα₂_mem, _, _, _, _, hcur₂, _⟩ := grid_spec i₂ s₂ hs₂_mem hg₂
        change plCurve (X[i₁.val]'i₁.isLt) s₁ =
          (1 - (s₁ - ((Int.floor s₁).toNat : ℝ))) • N.getD ((Int.floor s₁).toNat - m) 0 +
            (s₁ - ((Int.floor s₁).toNat : ℝ)) • N.getD ((Int.floor s₁).toNat - m + 1) 0 at hcur₁
        change plCurve (X[i₂.val]'i₂.isLt) s₂ =
          (1 - (s₂ - ((Int.floor s₂).toNat : ℝ))) • N.getD ((Int.floor s₂).toNat - m) 0 +
            (s₂ - ((Int.floor s₂).toNat : ℝ)) • N.getD ((Int.floor s₂).toNat - m + 1) 0 at hcur₂
        have hcomb : (1 - (s₁ - ((Int.floor s₁).toNat : ℝ))) • projXY (N.getD ((Int.floor s₁).toNat - m) 0) +
              (s₁ - ((Int.floor s₁).toNat : ℝ)) • projXY (N.getD ((Int.floor s₁).toNat - m + 1) 0) =
            (1 - (s₂ - ((Int.floor s₂).toNat : ℝ))) • projXY (N.getD ((Int.floor s₂).toNat - m) 0) +
              (s₂ - ((Int.floor s₂).toNat : ℝ)) • projXY (N.getD ((Int.floor s₂).toNat - m + 1) 0) := by
          rw [hcur₁, hcur₂, projXY_add, projXY_smul, projXY_smul,
              projXY_add, projXY_smul, projXY_smul] at hproj₁₂
          exact hproj₁₂
        obtain ⟨hr_eq, hα_eq⟩ := path_chain_inj hPath hr₁_lt hr₂_lt hα₁_mem hα₂_mem hcomb
        have hk_eq : (Int.floor s₁).toNat = (Int.floor s₂).toNat := by omega
        rw [hk_eq] at hα_eq
        exact hne₁₂ (Prod.ext (hi₁_eq.trans hi₂_eq.symm) (by linarith))
      · 
        exact hTrans_grid_bg i₁ i₂ k₁ k₂ s₁ s₂ hs₁ hs₂ hg₁ hg₂ hproj₁₂
      · 
        obtain ⟨hdet21, huniq21⟩ :=
          hTrans_grid_bg i₂ i₁ k₂ k₁ s₂ s₁ hs₂ hs₁ hg₂ hg₁ hproj₁₂.symm
        dsimp only
        refine ⟨?_, ?_⟩
        · intro h0
          apply hdet21
          linarith
        · intro i₃ s₃ hs₃ hproj₃
          exact (huniq21 i₃ s₃ hs₃ (hproj₃.trans hproj₁₂)).symm
      · 
        dsimp only
        have hs₁_mem := Ioo_sub_Ico k₁.isLt hs₁
        have hs₂_mem := Ioo_sub_Ico k₂.isLt hs₂
        have hfl₁ : (Int.floor s₁).toNat = k₁.val := by
          have h : Int.floor s₁ = (k₁.val : ℤ) := Int.floor_eq_iff.mpr ⟨hs₁.1.le, hs₁.2⟩
          rw [h]; exact Int.toNat_natCast k₁.val
        have hfl₂ : (Int.floor s₂).toNat = k₂.val := by
          have h : Int.floor s₂ = (k₂.val : ℤ) := Int.floor_eq_iff.mpr ⟨hs₂.1.le, hs₂.2⟩
          rw [h]; exact Int.toNat_natCast k₂.val
        obtain ⟨hs₁₀_mem, _, hα₁_eq, hk₁_lt, hk₁₀_lt, hend₁_0, hend₁_1, hcur₁, hEdge₁, hSeg₁⟩ :=
          bg_spec i₁ s₁ hs₁_mem hg₁
        obtain ⟨hs₂₀_mem, _, hα₂_eq, hk₂_lt, hk₂₀_lt, hend₂_0, hend₂_1, hcur₂, hEdge₂, hSeg₂⟩ :=
          bg_spec i₂ s₂ hs₂_mem hg₂
        let i₁₀ : Fin polys₀.length := ⟨i₁.val, hX_len ▸ i₁.isLt⟩
        let i₂₀ : Fin polys₀.length := ⟨i₂.val, hX_len ▸ i₂.isLt⟩
        let s₁₀ := toBgParam i₁.val s₁
        let s₂₀ := toBgParam i₂.val s₂
        let k₁₀ := (Int.floor s₁₀).toNat
        let k₂₀ := (Int.floor s₂₀).toNat
        change s₁ - ((Int.floor s₁).toNat : ℝ) = s₁₀ - (k₁₀ : ℝ) at hα₁_eq
        change s₂ - ((Int.floor s₂).toNat : ℝ) = s₂₀ - (k₂₀ : ℝ) at hα₂_eq
        change plCurve (X[i₁.val]'i₁.isLt) s₁ = plCurve (polys₀[i₁₀.val]'i₁₀.isLt) s₁₀ at hcur₁
        change plCurve (X[i₂.val]'i₂.isLt) s₂ = plCurve (polys₀[i₂₀.val]'i₂₀.isLt) s₂₀ at hcur₂
        have hs₁₀_open : s₁₀ ∈ Set.Ioo (k₁₀ : ℝ) ((k₁₀ : ℝ) + 1) := by
          rw [hfl₁] at hα₁_eq
          exact ⟨by linarith [hs₁.1], by linarith [hs₁.2]⟩
        have hs₂₀_open : s₂₀ ∈ Set.Ioo (k₂₀ : ℝ) ((k₂₀ : ℝ) + 1) := by
          rw [hfl₂] at hα₂_eq
          exact ⟨by linarith [hs₂.1], by linarith [hs₂.2]⟩
        have hne₁₂₀ : (i₁₀.val, s₁₀) ≠ (i₂₀.val, s₂₀) := by
          intro heq
          have hi_eq : i₁.val = i₂.val := (Prod.ext_iff.mp heq).1
          have hs_eq₀ : s₁₀ = s₂₀ := (Prod.ext_iff.mp heq).2
          have hg₂' : ¬ IsGridParam i₁.val s₂ := hi_eq.symm ▸ hg₂
          have hs_eq : s₁ = s₂ := toBg_inj i₁.val hg₁ hg₂' (by simpa [s₁₀, s₂₀, hi_eq] using hs_eq₀)
          exact hne₁₂ (Prod.ext hi_eq hs_eq)
        have hproj₁₂₀ : projXY (plCurve (polys₀[i₁₀.val]'i₁₀.isLt) s₁₀) =
            projXY (plCurve (polys₀[i₂₀.val]'i₂₀.isLt) s₂₀) := by
          rw [← hcur₁, hproj₁₂, hcur₂]
        obtain ⟨hdet₀, huniq₀⟩ := hReg₀.2.2.2 i₁₀ i₂₀ ⟨k₁₀, hk₁₀_lt⟩ ⟨k₂₀, hk₂₀_lt⟩
          s₁₀ hs₁₀_open s₂₀ hs₂₀_open hne₁₂₀ hproj₁₂₀
        have hd₁_eq : projXY ((X[i₁.val]'i₁.isLt)[(k₁.val + 1) % (X[i₁.val]'i₁.isLt).length]'(
              Nat.mod_lt _ (Nat.zero_lt_of_lt k₁.isLt))) -
            projXY ((X[i₁.val]'i₁.isLt)[k₁.val]'k₁.isLt) =
            projXY ((polys₀[i₁₀.val]'i₁₀.isLt)[(k₁₀ + 1) % (polys₀[i₁₀.val]'i₁₀.isLt).length]'(
              Nat.mod_lt _ (Nat.zero_lt_of_lt hk₁₀_lt))) -
            projXY ((polys₀[i₁₀.val]'i₁₀.isLt)[k₁₀]'hk₁₀_lt) := by
          change (X[i₁.val]'i₁.isLt)[(Int.floor s₁).toNat]'hk₁_lt =
            (polys₀[i₁₀.val]'i₁₀.isLt)[k₁₀]'hk₁₀_lt at hend₁_0
          change (X[i₁.val]'i₁.isLt)[((Int.floor s₁).toNat + 1) % (X[i₁.val]'i₁.isLt).length]'(
              Nat.mod_lt _ (Nat.zero_lt_of_lt hk₁_lt)) =
            (polys₀[i₁₀.val]'i₁₀.isLt)[(k₁₀ + 1) % (polys₀[i₁₀.val]'i₁₀.isLt).length]'(
              Nat.mod_lt _ (Nat.zero_lt_of_lt hk₁₀_lt)) at hend₁_1
          have h0 : (X[i₁.val]'i₁.isLt)[k₁.val]'k₁.isLt = (polys₀[i₁₀.val]'i₁₀.isLt)[k₁₀]'hk₁₀_lt := by
            simpa only [hfl₁] using hend₁_0
          have h1 : (X[i₁.val]'i₁.isLt)[(k₁.val + 1) % (X[i₁.val]'i₁.isLt).length]'(
              Nat.mod_lt _ (Nat.zero_lt_of_lt k₁.isLt)) =
              (polys₀[i₁₀.val]'i₁₀.isLt)[(k₁₀ + 1) % (polys₀[i₁₀.val]'i₁₀.isLt).length]'(
                Nat.mod_lt _ (Nat.zero_lt_of_lt hk₁₀_lt)) := by
            simpa only [hfl₁] using hend₁_1
          rw [h0, h1]
        have hd₂_eq : projXY ((X[i₂.val]'i₂.isLt)[(k₂.val + 1) % (X[i₂.val]'i₂.isLt).length]'(
              Nat.mod_lt _ (Nat.zero_lt_of_lt k₂.isLt))) -
            projXY ((X[i₂.val]'i₂.isLt)[k₂.val]'k₂.isLt) =
            projXY ((polys₀[i₂₀.val]'i₂₀.isLt)[(k₂₀ + 1) % (polys₀[i₂₀.val]'i₂₀.isLt).length]'(
              Nat.mod_lt _ (Nat.zero_lt_of_lt hk₂₀_lt))) -
            projXY ((polys₀[i₂₀.val]'i₂₀.isLt)[k₂₀]'hk₂₀_lt) := by
          change (X[i₂.val]'i₂.isLt)[(Int.floor s₂).toNat]'hk₂_lt =
            (polys₀[i₂₀.val]'i₂₀.isLt)[k₂₀]'hk₂₀_lt at hend₂_0
          change (X[i₂.val]'i₂.isLt)[((Int.floor s₂).toNat + 1) % (X[i₂.val]'i₂.isLt).length]'(
              Nat.mod_lt _ (Nat.zero_lt_of_lt hk₂_lt)) =
            (polys₀[i₂₀.val]'i₂₀.isLt)[(k₂₀ + 1) % (polys₀[i₂₀.val]'i₂₀.isLt).length]'(
              Nat.mod_lt _ (Nat.zero_lt_of_lt hk₂₀_lt)) at hend₂_1
          have h0 : (X[i₂.val]'i₂.isLt)[k₂.val]'k₂.isLt = (polys₀[i₂₀.val]'i₂₀.isLt)[k₂₀]'hk₂₀_lt := by
            simpa only [hfl₂] using hend₂_0
          have h1 : (X[i₂.val]'i₂.isLt)[(k₂.val + 1) % (X[i₂.val]'i₂.isLt).length]'(
              Nat.mod_lt _ (Nat.zero_lt_of_lt k₂.isLt)) =
              (polys₀[i₂₀.val]'i₂₀.isLt)[(k₂₀ + 1) % (polys₀[i₂₀.val]'i₂₀.isLt).length]'(
                Nat.mod_lt _ (Nat.zero_lt_of_lt hk₂₀_lt)) := by
            simpa only [hfl₂] using hend₂_1
          rw [h0, h1]
        refine ⟨by rw [hd₁_eq, hd₂_eq]; exact hdet₀, ?_⟩
        intro i₃ s₃ hs₃ hproj₃
        have hs₃_open := third_witness_open hs₁ i₃ s₃ hs₃ hproj₃
        by_cases hg₃ : IsGridParam i₃.val s₃
        · exfalso
          obtain ⟨_, hr₃_lt, _, hα₃_mem, _, _, _, _, hcur₃, _⟩ := grid_spec i₃ s₃ hs₃ hg₃
          let r₃ := (Int.floor s₃).toNat - m
          let α₃ := s₃ - ((Int.floor s₃).toNat : ℝ)
          let q0 := projXY (N.getD r₃ 0)
          let q1 := projXY (N.getD (r₃ + 1) 0)
          let pt := projXY (plCurve (X[i₁.val]'i₁.isLt) s₁)
          change plCurve (X[i₃.val]'i₃.isLt) s₃ =
            (1 - α₃) • N.getD r₃ 0 + α₃ • N.getD (r₃ + 1) 0 at hcur₃
          have hα₃_pos : 0 < α₃ := by dsimp [α₃]; linarith [hs₃_open.1]
          have hα₃_lt1 : α₃ < 1 := hα₃_mem.2
          have hchord : IsBgClearChord2D polys₀ i m b q0 q1 := by
            dsimp only [q0, q1, N]
            rw [path_N_getD path (Nat.lt_of_succ_lt hr₃_lt), path_N_getD path hr₃_lt]
            exact (hPath.2.2.2.2 r₃ hr₃_lt).2
          have hpt_comb : pt = (1 - α₃) • q0 + α₃ • q1 := by
            dsimp [pt]
            rw [← hproj₃, hcur₃, projXY_add, projXY_smul, projXY_smul]
          have hpt_ne0 : pt ≠ q0 := by
            rw [hpt_comb]; exact seg_ne_left hchord.1 (ne_of_gt hα₃_pos)
          have hpt_ne1 : pt ≠ q1 := by
            rw [hpt_comb]; exact seg_ne_right hchord.1 (ne_of_lt hα₃_lt1)
          have hedge_ne : (i₁.val, k₁₀) ≠ (i₂.val, k₂₀) := by
            intro heq
            have hi_eq : i₁.val = i₂.val := (Prod.ext_iff.mp heq).1
            have hk_eq : k₁₀ = k₂₀ := (Prod.ext_iff.mp heq).2
            have hs₂₀_open' : s₂₀ ∈ Set.Ioo (k₁₀ : ℝ) ((k₁₀ : ℝ) + 1) := by
              simpa only [hk_eq] using hs₂₀_open
            have hP_eq : polys₀[i₂₀.val]'i₂₀.isLt = polys₀[i₁₀.val]'i₁₀.isLt := by
              dsimp only [i₁₀, i₂₀]
              simp only [hi_eq]
            have hproj₁₂₀' : projXY (plCurve (polys₀[i₁₀.val]'i₁₀.isLt) s₁₀) =
                projXY (plCurve (polys₀[i₁₀.val]'i₁₀.isLt) s₂₀) := by
              rwa [hP_eq] at hproj₁₂₀
            have hs₀_eq := bg_edge_inj₀ i₁₀ ⟨k₁₀, hk₁₀_lt⟩ hs₁₀_open hs₂₀_open' hproj₁₂₀'
            exact hne₁₂₀ (Prod.ext hi_eq hs₀_eq)
          have hpt_seg₁ : pt ∈ polyEdgeSeg2D polys₀ i₁.val k₁₀ := hSeg₁
          have hpt_seg₂ : pt ∈ polyEdgeSeg2D polys₀ i₂.val k₂₀ := by
            dsimp [pt]; rw [hproj₁₂]; exact hSeg₂
          have hdet0 : det2D (q1 - q0) (pt - q0) = 0 := by
            rw [hpt_comb]; exact det2D_comb_zero q0 q1 α₃
          exact hchord.2.2.2 i₁.val k₁₀ i₂.val k₂₀ hEdge₁ hEdge₂ hedge_ne
            pt hpt_seg₁ hpt_seg₂ hpt_ne0 hpt_ne1 hdet0
        · obtain ⟨hs₃₀_mem, _, _, _, _, _, _, hcur₃, _, _⟩ := bg_spec i₃ s₃ hs₃ hg₃
          let i₃₀ : Fin polys₀.length := ⟨i₃.val, hX_len ▸ i₃.isLt⟩
          let s₃₀ := toBgParam i₃.val s₃
          change plCurve (X[i₃.val]'i₃.isLt) s₃ = plCurve (polys₀[i₃₀.val]'i₃₀.isLt) s₃₀ at hcur₃
          have hproj₃₀ : projXY (plCurve (polys₀[i₃₀.val]'i₃₀.isLt) s₃₀) =
              projXY (plCurve (polys₀[i₁₀.val]'i₁₀.isLt) s₁₀) := by
            rw [← hcur₃, hproj₃, hcur₁]
          rcases huniq₀ i₃₀ s₃₀ hs₃₀_mem hproj₃₀ with ⟨hi₃₁, hs₃₁₀⟩ | ⟨hi₃₂, hs₃₂₀⟩
          · left
            have hi_val : i₃.val = i₁.val := congrArg (@Fin.val polys₀.length) hi₃₁
            have hg₃' : ¬ IsGridParam i₁.val s₃ := hi_val ▸ hg₃
            have hs_eq := toBg_inj i₁.val hg₃' hg₁ (by simpa [s₃₀, s₁₀, hi_val] using hs₃₁₀)
            exact ⟨Fin.ext hi_val, hs_eq⟩
          · right
            have hi_val : i₃.val = i₂.val := congrArg (@Fin.val polys₀.length) hi₃₂
            have hg₃' : ¬ IsGridParam i₂.val s₃ := hi_val ▸ hg₃
            have hs_eq := toBg_inj i₂.val hg₃' hg₂ (by simpa [s₃₀, s₂₀, hi_val] using hs₃₂₀)
            exact ⟨Fin.ext hi_val, hs_eq⟩

    exact ⟨hEmb, hNonVert, hVertAvoid, hTrans⟩

  · 
    
    
    intro pre suf p_L p_M p_R hPath hM_sum hf_M hf_R hSubTri
      P_L P_M P_R PrefAll W_prev a₀ b₀
    let path₁ := pre ++ [p_L, p_R] ++ suf
    let L := path₁.length
    let N := path₁.map (fun p => G p.1 p.2)
    let P := M ++ N
    let X := gridLinkAt polys₀ i M G path₁
    let q_L := projXY P_L
    let q_M := projXY P_M
    let q_R := projXY P_R
    let r_L := pre.length
    obtain ⟨_, grid_spec, bg_spec⟩ := link_param_decomp hPath
    have hX_len : X.length = polys₀.length := List.length_set
    let iX : Fin X.length := ⟨i.val, hX_len.symm ▸ i.isLt⟩
    have hXi_eq : X[iX.val]'iX.isLt = P := gridLinkAt_getElem_eq iX.isLt rfl

    have hrL1_lt : r_L + 1 < path₁.length := by simp [path₁, r_L]
    have hrL_lt : r_L < path₁.length := Nat.lt_of_succ_lt hrL1_lt
    have hpath_rL : path₁.getD r_L (0, 0) = p_L := by
      rw [List.getD_eq_getElem path₁ (0, 0) hrL_lt]
      have h1 : (pre ++ [p_L, p_R])[r_L]'(by simp [r_L]) = p_L := by
        rw [List.getElem_append_right (le_refl pre.length)]
        simp
      rw [List.getElem_append_left (by simp [r_L])]
      exact h1
    have hpath_rL1 : path₁.getD (r_L + 1) (0, 0) = p_R := by
      rw [List.getD_eq_getElem path₁ (0, 0) hrL1_lt]
      have h1 : (pre ++ [p_L, p_R])[r_L + 1]'(by simp [r_L]) = p_R := by
        rw [List.getElem_append_right (by simp [r_L])]
        simp [r_L]
      rw [List.getElem_append_left (by simp [r_L])]
      exact h1
    have hN_rL : N.getD r_L 0 = P_L := by
      dsimp only [N]
      rw [path_N_getD path₁ hrL_lt, hpath_rL]
    have hN_rL1 : N.getD (r_L + 1) 0 = P_R := by
      dsimp only [N]
      rw [path_N_getD path₁ hrL1_lt, hpath_rL1]
    have hpL_sum : p_L.1 + p_L.2 ≤ K := by
      have h := path_sum_le hPath hrL_lt
      change (path₁.getD r_L (0, 0)).1 + (path₁.getD r_L (0, 0)).2 ≤ K at h
      rw [hpath_rL] at h
      exact h
    have hpR_sum : p_R.1 + p_R.2 ≤ K := by
      have h := path_sum_le hPath hrL1_lt
      change (path₁.getD (r_L + 1) (0, 0)).1 + (path₁.getD (r_L + 1) (0, 0)).2 ≤ K at h
      rw [hpath_rL1] at h
      exact h

    
    have hPL_hull : P_L ∈ convexHull ℝ ({A, B, C} : Set R3) :=
      (hGrid.2.2.2.2.1 p_L.1 p_L.2 hpL_sum).1
    have hPM_hull : P_M ∈ convexHull ℝ ({A, B, C} : Set R3) :=
      (hGrid.2.2.2.2.1 p_M.1 p_M.2 hM_sum).1
    have hPR_hull : P_R ∈ convexHull ℝ ({A, B, C} : Set R3) :=
      (hGrid.2.2.2.2.1 p_R.1 p_R.2 hpR_sum).1
    have hSubHull : convexHull ℝ ({P_L, P_M, P_R} : Set R3) ⊆
        convexHull ℝ ({A, B, C} : Set R3) := by
      refine convexHull_min ?_ (convex_convexHull ℝ _)
      rintro z (rfl | rfl | rfl)
      · exact hPL_hull
      · exact hPM_hull
      · exact hPR_hull

    have hphi_LM : Φ q_L < Φ q_M := by
      have heL := abs_lt.mp (hGrid.2.2.2.2.1 p_L.1 p_L.2 hpL_sum).2.2
      have heM := abs_lt.mp (hGrid.2.2.2.2.1 p_M.1 p_M.2 hM_sum).2.2
      have hfM_r : ((p_M.1 + 2 * p_M.2 : ℕ) : ℝ) = ((p_L.1 + 2 * p_L.2 : ℕ) : ℝ) + 1 := by
        exact_mod_cast hf_M
      dsimp [q_L, q_M, P_L, P_M, Φ, a, b, c] at heL heM ⊢
      linarith
    have hphi_MR : Φ q_M < Φ q_R := by
      have heM := abs_lt.mp (hGrid.2.2.2.2.1 p_M.1 p_M.2 hM_sum).2.2
      have heR := abs_lt.mp (hGrid.2.2.2.2.1 p_R.1 p_R.2 hpR_sum).2.2
      have hfM_r : ((p_M.1 + 2 * p_M.2 : ℕ) : ℝ) = ((p_L.1 + 2 * p_L.2 : ℕ) : ℝ) + 1 := by
        exact_mod_cast hf_M
      have hfR_r : ((p_R.1 + 2 * p_R.2 : ℕ) : ℝ) = ((p_L.1 + 2 * p_L.2 : ℕ) : ℝ) + 2 := by
        exact_mod_cast hf_R
      dsimp [q_M, q_R, P_M, P_R, Φ, a, b, c] at heM heR ⊢
      linarith

    have hHull_phi_3D : ∀ z ∈ convexHull ℝ ({P_L, P_M, P_R} : Set R3),
        Φ q_L ≤ Φ (projXY z) ∧ Φ (projXY z) ≤ Φ q_R := by
      have hconv_strip : Convex ℝ {z : R3 | Φ q_L ≤ Φ (projXY z) ∧ Φ (projXY z) ≤ Φ q_R} := by
        intro x hx y hy t₁ t₂ ht₁ ht₂ ht
        rcases hx with ⟨hx1, hx2⟩
        rcases hy with ⟨hy1, hy2⟩
        change Φ q_L ≤ Φ (projXY (t₁ • x + t₂ • y)) ∧
          Φ (projXY (t₁ • x + t₂ • y)) ≤ Φ q_R
        rw [projXY_add, projXY_smul, projXY_smul, phi_affine _ _ t₁ t₂ ht]
        refine ⟨?_, ?_⟩
        · calc Φ q_L = (t₁ + t₂) * Φ q_L := by rw [ht, one_mul]
            _ = t₁ * Φ q_L + t₂ * Φ q_L := add_mul t₁ t₂ (Φ q_L)
            _ ≤ t₁ * Φ (projXY x) + t₂ * Φ (projXY y) :=
              add_le_add (mul_le_mul_of_nonneg_left hx1 ht₁) (mul_le_mul_of_nonneg_left hy1 ht₂)
        · calc t₁ * Φ (projXY x) + t₂ * Φ (projXY y)
            _ ≤ t₁ * Φ q_R + t₂ * Φ q_R :=
              add_le_add (mul_le_mul_of_nonneg_left hx2 ht₁) (mul_le_mul_of_nonneg_left hy2 ht₂)
            _ = (t₁ + t₂) * Φ q_R := (add_mul t₁ t₂ (Φ q_R)).symm
            _ = Φ q_R := by rw [ht, one_mul]
      have hsub : convexHull ℝ ({P_L, P_M, P_R} : Set R3) ⊆
          {z : R3 | Φ q_L ≤ Φ (projXY z) ∧ Φ (projXY z) ≤ Φ q_R} := by
        refine convexHull_min ?_ hconv_strip
        rintro z (rfl | rfl | rfl)
        · exact ⟨le_refl _, (lt_trans hphi_LM hphi_MR).le⟩
        · exact ⟨hphi_LM.le, hphi_MR.le⟩
        · exact ⟨(lt_trans hphi_LM hphi_MR).le, le_refl _⟩
      exact fun z hz => hsub hz

    have hHull_phi_2D : ∀ p ∈ triHull2D (q_L, q_M, q_R), Φ q_L ≤ Φ p := by
      have hconv_lo : Convex ℝ {p : ℝ × ℝ | Φ q_L ≤ Φ p} := by
        intro x hx y hy t₁ t₂ ht₁ ht₂ ht
        change Φ q_L ≤ Φ x at hx
        change Φ q_L ≤ Φ y at hy
        change Φ q_L ≤ Φ (t₁ • x + t₂ • y)
        rw [phi_affine _ _ t₁ t₂ ht]
        calc Φ q_L = (t₁ + t₂) * Φ q_L := by rw [ht, one_mul]
          _ = t₁ * Φ q_L + t₂ * Φ q_L := add_mul t₁ t₂ (Φ q_L)
          _ ≤ t₁ * Φ x + t₂ * Φ y :=
            add_le_add (mul_le_mul_of_nonneg_left hx ht₁) (mul_le_mul_of_nonneg_left hy ht₂)
      have hsub : triHull2D (q_L, q_M, q_R) ⊆ {p : ℝ × ℝ | Φ q_L ≤ Φ p} := by
        dsimp only [triHull2D]
        refine convexHull_min ?_ hconv_lo
        rintro p (rfl | rfl | rfl)
        · exact le_refl (Φ q_L)
        · exact hphi_LM.le
        · exact (lt_trans hphi_LM hphi_MR).le
      exact fun p hp => hsub hp

    refine ⟨?_, ?_⟩
    · 
      change plPolyImage P ∩ convexHull ℝ ({P_L, P_M, P_R} : Set R3) = segment ℝ P_L P_R
      apply Set.Subset.antisymm
      · rintro x ⟨⟨s, hs, rfl⟩, hx_sub⟩
        have hx_abc : plCurve P s ∈ convexHull ℝ ({A, B, C} : Set R3) := hSubHull hx_sub
        obtain ⟨hphi_lo, hphi_hi⟩ := hHull_phi_3D (plCurve P s) hx_sub
        have hsX : s ∈ Set.Ico (0 : ℝ) ((X[iX.val]'iX.isLt).length : ℝ) := by
          simpa only [hXi_eq] using hs
        by_cases hg : iX.val = i.val ∧ (m : ℝ) ≤ s ∧ s < ((m + L - 1 : ℕ) : ℝ)
        · 
          obtain ⟨_, hr_lt, _, hα_mem, _, _, _, _, hcur, _⟩ := grid_spec iX s hsX hg
          let r := (Int.floor s).toNat - m
          let α := s - ((Int.floor s).toNat : ℝ)
          change plCurve (X[iX.val]'iX.isLt) s =
            (1 - α) • N.getD r 0 + α • N.getD (r + 1) 0 at hcur
          have hcurP : plCurve P s = (1 - α) • N.getD r 0 + α • N.getD (r + 1) 0 := by
            rwa [hXi_eq] at hcur
          have hphi_val : Φ (projXY (plCurve P s)) =
              (1 - α) * Φ (projXY (N.getD r 0)) + α * Φ (projXY (N.getD (r + 1) 0)) := by
            rw [hcurP, projXY_add, projXY_smul, projXY_smul, phi_affine _ _ _ _ (by ring)]
          have hstep : Φ (projXY (N.getD r 0)) < Φ (projXY (N.getD (r + 1) 0)) :=
            path_phi_lt hPath (Nat.lt_succ_self r) hr_lt
          have hα0 := hα_mem.1
          have hα1 := hα_mem.2
          by_cases hr_lo : r < r_L
          · exfalso
            have hle : Φ (projXY (N.getD (r + 1) 0)) ≤ Φ (projXY (N.getD r_L 0)) :=
              path_phi_le hPath (Nat.succ_le_of_lt hr_lo) hrL_lt
            rw [hN_rL] at hle
            change Φ (projXY P_L) ≤ Φ (projXY (plCurve P s)) at hphi_lo
            nlinarith
          · by_cases hr_eq0 : r = r_L
            · rw [hcurP, hr_eq0, hN_rL, hN_rL1, segment_eq_image]
              exact ⟨α, ⟨hα0, hα1.le⟩, rfl⟩
            · by_cases hr_eq1 : r = r_L + 1
              · have hqr_eq : N.getD r 0 = P_R := by rw [hr_eq1, hN_rL1]
                rw [hqr_eq] at hstep hphi_val
                change Φ (projXY (plCurve P s)) ≤ Φ (projXY P_R) at hphi_hi
                have hα_zero : α = 0 := by nlinarith
                rw [hcurP, hqr_eq, hα_zero]
                simpa using right_mem_segment ℝ P_L P_R
              · exfalso
                have hr_gt : r_L + 1 < r := by omega
                have hlt : Φ (projXY (N.getD (r_L + 1) 0)) < Φ (projXY (N.getD r 0)) :=
                  path_phi_lt hPath hr_gt (Nat.lt_of_succ_lt hr_lt)
                rw [hN_rL1] at hlt
                change Φ (projXY (plCurve P s)) ≤ Φ (projXY P_R) at hphi_hi
                nlinarith
        · 
          obtain ⟨hs₀_mem, hs₀_out, _, _, _, _, _, hcur, _, _⟩ := bg_spec iX s hsX hg
          have hP₀_iX : polys₀[iX.val]'i.isLt = P₀ := hP₀_i
          let s₀ := if iX.val = i.val then
            (if s < (m : ℝ) then s else s - ((path₁.length : ℝ) - 2)) else s
          change s₀ ∈ Set.Ico (0 : ℝ) ((polys₀[iX.val]'i.isLt).length : ℝ) at hs₀_mem
          change plCurve (X[iX.val]'iX.isLt) s = plCurve (polys₀[iX.val]'i.isLt) s₀ at hcur
          have hhitC : plCurve P s = C := by
            have h1 : plCurve P₀ s₀ = C := by
              refine ext_hit_C s₀ (by simpa only [hP₀_iX] using hs₀_mem) (hs₀_out rfl) ?_
              rw [← hP₀_iX, ← hcur, hXi_eq]
              exact hx_abc
            rw [← hXi_eq, hcur, hP₀_iX]
            exact h1
          rw [hhitC] at hphi_hi ⊢
          have hphi_C' : Φ (projXY C) = 2 * (K : ℝ) := phi_C
          rw [hphi_C'] at hphi_hi
          have heR := (abs_lt.mp (hGrid.2.2.2.2.1 p_R.1 p_R.2 hpR_sum).2.2).2
          change Φ q_R - ((p_R.1 + 2 * p_R.2 : ℕ) : ℝ) < 1 / 4 at heR
          have h2K_lt : ((2 * K : ℕ) : ℝ) < ((p_R.1 + 2 * p_R.2 + 1 : ℕ) : ℝ) := by
            push_cast at heR ⊢
            linarith
          have h2K_nat : 2 * K < p_R.1 + 2 * p_R.2 + 1 := Nat.cast_lt.mp h2K_lt
          have hpR_eq : p_R.1 = 0 ∧ p_R.2 = K := by omega
          have hPR_C : P_R = C := by
            dsimp [P_R]
            rw [hpR_eq.1, hpR_eq.2, hGrid.2.2.2.1]
          rw [← hPR_C]
          exact right_mem_segment ℝ P_L P_R
      · 
        intro x hx
        refine ⟨?_, ?_⟩
        · have hP_split : P = (M ++ pre.map (fun p => G p.1 p.2)) ++ [P_L, P_R] ++
              suf.map (fun p => G p.1 p.2) := by
            simp [P, N, path₁, P_L, P_R, List.map_append, List.append_assoc]
          rw [hP_split]
          exact seg_sub_plPolyImage _ P_L P_R _ hx
        · exact (convex_convexHull ℝ ({P_L, P_M, P_R} : Set R3)).segment_subset
            (subset_convexHull ℝ ({P_L, P_M, P_R} : Set R3) (Or.inl rfl))
            (subset_convexHull ℝ ({P_L, P_M, P_R} : Set R3) (Or.inr (Or.inr rfl))) hx
    · 
      let mid₀ : ℝ × ℝ := ((a₀.1 + b₀.1) / 2, (a₀.2 + b₀.2) / 2)
      intro hmid_mem
      by_cases hpre_nil : pre = []
      · 
        have hpL_00 : p_L = (0, 0) := by
          have h0 := hPath.2.1
          simpa [path₁, hpre_nil] using h0
        have hPL_A : P_L = A := by
          dsimp [P_L]
          rw [hpL_00]
          exact hGrid.2.1
        have hqL_a : q_L = a := by simp [q_L, hPL_A, a]
        have hb₀_a : b₀ = a := hqL_a
        have hPref_M : PrefAll = M := by simp [PrefAll, hpre_nil]
        have hm1_lt_M : m - 1 < M.length := by omega
        have hm1_lt_P₀ : m - 1 < (polys₀[i.val]'i.isLt).length := by
          rw [hP₀_i, hP₀_len]; omega
        have hm_lt_P₀ : m < (polys₀[i.val]'i.isLt).length := by
          rw [hP₀_i, hP₀_len]; omega
        have hW_eq : W_prev = (polys₀[i.val]'i.isLt)[m - 1]'hm1_lt_P₀ := by
          dsimp [W_prev]
          rw [hPref_M, List.getD_eq_getElem M 0 hm1_lt_M]
          simp [hP₀_i, List.getElem_append_left hm1_lt_M]
        have hP₀_m : (polys₀[i.val]'i.isLt)[m]'hm_lt_P₀ = A := by
          simp [hP₀_i, m]
        have ha₀_ne_a : a₀ ≠ a := by
          have hnv := hReg₀.2.1 (polys₀[i.val]'i.isLt) (List.getElem_mem i.isLt)
            ⟨m - 1, hm1_lt_P₀⟩
          have hmod : (m - 1 + 1) % (polys₀[i.val]'i.isLt).length = m := by
            have h1 : m - 1 + 1 = m := by omega
            rw [h1, Nat.mod_eq_of_lt hm_lt_P₀]
          intro heq
          apply hnv
          have hleft : projXY ((polys₀[i.val]'i.isLt)[(m - 1 + 1) % (polys₀[i.val]'i.isLt).length]'(
              Nat.mod_lt _ (Nat.zero_lt_of_lt hm1_lt_P₀))) = a := by
            simp [hmod, hP₀_m, a]
          have hright : projXY ((polys₀[i.val]'i.isLt)[m - 1]'hm1_lt_P₀) = a₀ := by
            simp [a₀, hW_eq]
          rw [hleft, hright, heq]
        have ha₀_bg : IsBgVertOrB2D polys₀ b a₀ := by
          right
          refine ⟨i.val, i.isLt, m - 1, ?_, ?_⟩
          · rw [List.getD_eq_getElem polys₀ [] i.isLt]; exact hm1_lt_P₀
          · rw [List.getD_eq_getElem polys₀ [] i.isLt,
                List.getD_eq_getElem (polys₀[i.val]'i.isLt) 0 hm1_lt_P₀]
            simp [a₀, hW_eq]
        have ha_bg : IsBgVertOrB2D polys₀ b a := by
          right
          refine ⟨i.val, i.isLt, m, ?_, ?_⟩
          · rw [List.getD_eq_getElem polys₀ [] i.isLt]; exact hm_lt_P₀
          · rw [List.getD_eq_getElem polys₀ [] i.isLt,
                List.getD_eq_getElem (polys₀[i.val]'i.isLt) 0 hm_lt_P₀, hP₀_m]
        have hdist_2d : 2 * δ₀ < ‖a₀ - a‖ := hRad.2.2.1 a₀ a ha₀_bg ha_bg ha₀_ne_a
        have hmid_diff : mid₀ - a = (1 / 2 : ℝ) • (a₀ - a) := by
          ext <;> simp [mid₀, hb₀_a] <;> ring
        have hmid_gt : δ₀ < ‖mid₀ - a‖ := by
          rw [hmid_diff, norm_smul]
          have hnorm_half : ‖(1 / 2 : ℝ)‖ = 1 / 2 := by norm_num
          rw [hnorm_half]
          linarith
        have hball_sub : triHull2D (q_L, q_M, q_R) ⊆ Metric.closedBall a δ₀ := by
          dsimp only [triHull2D]
          refine convexHull_min ?_ (convex_closedBall a δ₀)
          have hGA : G p_L.1 p_L.2 = A := hPL_A
          rintro p (rfl | rfl | rfl) <;> rw [Metric.mem_closedBall, dist_eq_norm]
          · rw [hqL_a, sub_self, norm_zero]
            exact hRad.1.le
          · have h1 := hSubTri.2.1
            rw [hGA] at h1
            exact h1
          · have h2 := hSubTri.2.2.2.1
            rw [hGA] at h2
            exact h2
        have hmid_le : ‖mid₀ - a‖ ≤ δ₀ := by
          have := hball_sub hmid_mem
          rwa [Metric.mem_closedBall, dist_eq_norm] at this
        linarith
      · 
        have hpre_pos : 1 ≤ pre.length := by
          cases pre with
          | nil => exact False.elim (hpre_nil rfl)
          | cons _ _ => simp
        let r_prev := pre.length - 1
        have hr_prev_lt_rL : r_prev < r_L := by dsimp [r_prev, r_L]; omega
        have hr_prev_lt_L : r_prev < path₁.length := lt_trans hr_prev_lt_rL hrL_lt
        have hPref_len : PrefAll.length - 1 = m + r_prev := by
          have hlen : PrefAll.length = m + pre.length := by simp [PrefAll, m]
          omega
        have hW_eq : W_prev = N.getD r_prev 0 := by
          dsimp [W_prev]
          rw [hPref_len, List.getD_eq_getElem PrefAll 0 (by simp [PrefAll, m]; omega)]
          have h1 : PrefAll[m + r_prev]'(by simp [PrefAll, m]; omega) =
              (pre.map (fun p => G p.1 p.2))[r_prev]'(by simp; omega) := by
            simp [PrefAll, m, List.getElem_append_right (Nat.le_add_right m r_prev)]
          rw [h1, List.getD_eq_getElem N 0 (by simp [N]; exact hr_prev_lt_L)]
          have h2 : N[r_prev]'(by simp [N]; exact hr_prev_lt_L) =
              (pre.map (fun p => G p.1 p.2))[r_prev]'(by simp; omega) := by
            have hpath_prev : path₁[r_prev]'hr_prev_lt_L = pre[r_prev]'(by omega) := by
              have ha : (pre ++ [p_L, p_R])[r_prev]'(by simp; omega) = pre[r_prev]'(by omega) :=
                List.getElem_append_left (by omega)
              rw [List.getElem_append_left (by simp; omega)]
              exact ha
            simp [N, hpath_prev]
          rw [h2]
        have hphi_prev_lt : Φ a₀ < Φ q_L := by
          have hlt := path_phi_lt hPath hr_prev_lt_rL hrL_lt
          change Φ (projXY (N.getD r_prev 0)) < Φ (projXY (N.getD r_L 0)) at hlt
          rw [← hW_eq, hN_rL] at hlt
          exact hlt
        have hmid_comb : mid₀ = (1 / 2 : ℝ) • a₀ + (1 / 2 : ℝ) • q_L := by
          ext <;> simp [mid₀, b₀, q_L] <;> ring
        have hphi_mid : Φ mid₀ = (1 / 2 : ℝ) * Φ a₀ + (1 / 2 : ℝ) * Φ q_L := by
          rw [hmid_comb]
          exact phi_affine a₀ q_L (1 / 2) (1 / 2) (by norm_num)
        have hphi_ge : Φ q_L ≤ Φ mid₀ := hHull_phi_2D mid₀ hmid_mem
        linarith


theorem subtri_cyclic_midpoint_align : ∀ (X₁ X₂ : List (List R3)) (hlen : X₁.length = X₂.length) (i : Fin X₁.length)
      (Pref : List R3) (W_prev P_L P_M P_R : R3) (Suf : List R3) (δ₀ : ℝ),
      IsRegularPolygonalLink X₁ →
      IsRegularPolygonalLink X₂ →
      X₁[i.val]'i.isLt = Pref ++ [W_prev, P_L, P_R] ++ Suf →
      X₂[i.val]'(hlen ▸ i.isLt) = Pref ++ [W_prev, P_L, P_M, P_R] ++ Suf →
      (∀ j : Fin X₁.length, j ≠ i → X₁[j.val]'j.isLt = X₂[j.val]'(hlen ▸ j.isLt)) →
      det2XY P_L P_M P_R ≠ 0 →
      plPolyImage (X₁[i.val]'i.isLt) ∩ convexHull ℝ ({P_L, P_M, P_R} : Set R3) =
        segment ℝ P_L P_R →
      (∀ j : Fin X₁.length, j ≠ i →
        Disjoint (plPolyImage (X₁[j.val]'j.isLt)) (convexHull ℝ ({P_L, P_M, P_R} : Set R3))) →
      0 < δ₀ →
      ‖projXY P_M - projXY P_L‖ ≤ δ₀ →
      ‖projXY P_R - projXY P_M‖ ≤ δ₀ →
      ‖projXY P_R - projXY P_L‖ ≤ δ₀ →
      (((projXY W_prev).1 + (projXY P_L).1) / 2,
       ((projXY W_prev).2 + (projXY P_L).2) / 2) ∉
        triHull2D (projXY P_L, projXY P_M, projXY P_R) →
      (∀ c : Fin X₁.length, c ≠ i →
        let Pc := X₁[c.val]'c.isLt
        let q₀ := projXY (Pc.getD 0 0)
        let q₁ := projXY (Pc.getD 1 0)
        let q₂ := projXY (Pc.getD 2 0)
        2 * δ₀ < ‖((q₀.1 + q₁.1) / 2, (q₀.2 + q₁.2) / 2) -
                  ((q₁.1 + q₂.1) / 2, (q₁.2 + q₂.2) / 2)‖) →
      ∃ (s : ℕ → ℕ) (iY : Fin (rotLink X₁ (fun c => s c.val)).length),
        let Y₁ := rotLink X₁ (fun c => s c.val)
        let Y₂ := rotLink X₂ (fun c => s c.val)
        iY.val = i.val ∧
        s i.val = Pref.length ∧
        (∀ c < X₁.length, s c < (X₁.getD c []).length) ∧
        Relation.ReflTransGen SymAtomicRegularStep X₁ Y₁ ∧
        Relation.ReflTransGen SymAtomicRegularStep X₂ Y₂ ∧
        CommonTriRegular Y₁ Y₂ iY [W_prev] P_L P_M P_R (Suf ++ Pref) :=
by
  have h_multi_rot : ∀ (polys : List (List R3)) (rot : Fin polys.length → ℕ),
      IsRegularPolygonalLink polys →
      IsRegularPolygonalLink (rotLink polys rot) ∧
      (∀ c : Fin polys.length,
        plPolyImage ((rotLink polys rot)[c.val]'(by simp [rotLink])) =
          plPolyImage (polys[c.val]'c.isLt)) ∧
      Relation.ReflTransGen SymAtomicRegularStep polys (rotLink polys rot) := by
    have getElem_eq_getD_zero : ∀ (P : List R3) (k : ℕ) (hk : k < P.length),
        P[k]'hk = P.getD k 0 := by
      intro P k hk
      simp [List.getD, List.getElem?_eq_getElem hk]

    have getD_cyclicShift_mod : ∀ (v : R3) (vs : List R3) (m : ℕ),
        (vs ++ [v]).getD (m % (vs.length + 1)) 0 =
          (v :: vs).getD ((m + 1) % (vs.length + 1)) 0 := by
      intro v vs m
      set n := vs.length + 1
      have h1 : m % n < (vs ++ [v]).length := by
        simp only [List.length_append, List.length_singleton]
        exact Nat.mod_lt m (Nat.succ_pos vs.length)
      have h2 : (m + 1) % n < (v :: vs).length :=
        Nat.mod_lt (m + 1) (Nat.succ_pos vs.length)
      rw [← getElem_eq_getD_zero _ _ h1, ← getElem_eq_getD_zero _ _ h2]
      by_cases hr : m % n < vs.length
      · have hmod1 : (m + 1) % n = m % n + 1 := by
          rw [← Nat.mod_add_mod m n 1, Nat.mod_eq_of_lt (by omega : m % n + 1 < n)]
        simp only [List.getElem_append_left hr, hmod1, List.getElem_cons_succ]
      · have hr_eq : m % n = vs.length := by
          have := Nat.mod_lt m (show 0 < n by omega)
          omega
        have hmod1 : (m + 1) % n = 0 := by
          rw [← Nat.mod_add_mod m n 1, hr_eq]
          exact Nat.mod_self n
        simp only [hr_eq, List.getElem_append_right (le_refl vs.length), Nat.sub_self,
          List.getElem_cons_zero, hmod1]

    have plCurve_Ico_eq : ∀ (V : List R3) (h : V.length ≠ 0) (t : ℝ),
        t ∈ Set.Ico (0 : ℝ) (V.length : ℝ) →
        plCurve V t =
          (1 - (t - ((Int.floor t).toNat : ℝ))) •
            V.getD ((Int.floor t).toNat % V.length) 0 +
          (t - ((Int.floor t).toNat : ℝ)) •
            V.getD (((Int.floor t).toNat + 1) % V.length) 0 := by
      intro V h t ht
      have hn_pos : (0 : ℝ) < (V.length : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
      have hfl : Int.floor (t / (V.length : ℝ)) = 0 := by
        rw [Int.floor_eq_zero_iff]
        exact ⟨div_nonneg ht.1 hn_pos.le, (div_lt_one hn_pos).mpr ht.2⟩
      unfold plCurve
      rw [dif_neg h]
      dsimp only
      have hs : t - (V.length : ℝ) * (Int.floor (t / (V.length : ℝ)) : ℝ) = t := by
        rw [hfl]
        simp
      simp only [hs, getElem_eq_getD_zero]

    let shiftParam : ℕ → ℝ → ℝ := fun n s =>
      if s + 1 < (n : ℝ) then s + 1 else s + 1 - (n : ℝ)
    let unshiftParam : ℕ → ℝ → ℝ := fun n t =>
      if 1 ≤ t then t - 1 else t - 1 + (n : ℝ)

    have shiftParam_mem : ∀ {n : ℕ}, 1 ≤ n → ∀ {s : ℝ},
        s ∈ Set.Ico (0 : ℝ) (n : ℝ) → shiftParam n s ∈ Set.Ico (0 : ℝ) (n : ℝ) := by
      intro n hn s ⟨hs0, hsn⟩
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      dsimp only [shiftParam]
      split_ifs with hlt <;> exact ⟨by linarith, by linarith⟩

    have unshiftParam_mem : ∀ {n : ℕ}, 1 ≤ n → ∀ {t : ℝ},
        t ∈ Set.Ico (0 : ℝ) (n : ℝ) → unshiftParam n t ∈ Set.Ico (0 : ℝ) (n : ℝ) := by
      intro n hn t ⟨ht0, htn⟩
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      dsimp only [unshiftParam]
      split_ifs with hle <;> exact ⟨by linarith, by linarith⟩

    have unshift_shift : ∀ {n : ℕ}, 1 ≤ n → ∀ {s : ℝ},
        s ∈ Set.Ico (0 : ℝ) (n : ℝ) → unshiftParam n (shiftParam n s) = s := by
      intro n hn s ⟨hs0, hsn⟩
      dsimp only [shiftParam, unshiftParam]
      split_ifs <;> linarith

    have shift_unshift : ∀ {n : ℕ}, 1 ≤ n → ∀ {t : ℝ},
        t ∈ Set.Ico (0 : ℝ) (n : ℝ) → shiftParam n (unshiftParam n t) = t := by
      intro n hn t ⟨ht0, htn⟩
      dsimp only [shiftParam, unshiftParam]
      split_ifs <;> linarith

    have shiftParam_nat : ∀ {n : ℕ} (k : ℕ), k < n →
        shiftParam n (k : ℝ) = (((k + 1) % n : ℕ) : ℝ) := by
      intro n k hk
      dsimp only [shiftParam]
      by_cases hk1 : k + 1 < n
      · have hk1_r : (k : ℝ) + 1 < (n : ℝ) := by exact_mod_cast hk1
        rw [if_pos hk1_r, Nat.mod_eq_of_lt hk1]
        push_cast
        ring
      · have hkeq : k + 1 = n := by omega
        have hnot : ¬ ((k : ℝ) + 1 < (n : ℝ)) := by
          have : (k : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hkeq
          linarith
        rw [if_neg hnot, hkeq, Nat.mod_self]
        have : (k : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hkeq
        simp [this]

    have shiftParam_Ioo : ∀ {n : ℕ} (k : ℕ), k < n → ∀ {s : ℝ},
        s ∈ Set.Ioo (k : ℝ) ((k : ℝ) + 1) →
        shiftParam n s ∈
          Set.Ioo (((k + 1) % n : ℕ) : ℝ) ((((k + 1) % n : ℕ) : ℝ) + 1) := by
      intro n k hk s ⟨hlo, hhi⟩
      dsimp only [shiftParam]
      by_cases hk1 : k + 1 < n
      · have hk2 : (k : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast (by omega : k + 2 ≤ n)
        rw [if_pos (by linarith), Nat.mod_eq_of_lt hk1]
        push_cast
        exact ⟨by linarith, by linarith⟩
      · have hkeq : k + 1 = n := by omega
        have hkeq_r : (k : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hkeq
        rw [if_neg (by linarith), hkeq, Nat.mod_self]
        push_cast
        exact ⟨by linarith, by linarith⟩

    have plCurve_cyclicShift_Ico : ∀ (v : R3) (vs : List R3) (s : ℝ),
        s ∈ Set.Ico (0 : ℝ) ((vs.length + 1 : ℕ) : ℝ) →
        plCurve (vs ++ [v]) s = plCurve (v :: vs) (shiftParam (vs.length + 1) s) := by
      intro v vs s hs
      set n := vs.length + 1
      have hlen₂ : (vs ++ [v]).length = n := by simp [n]
      have hlen₁ : (v :: vs).length = n := by simp [n]
      have hn_ne₂ : (vs ++ [v]).length ≠ 0 := by omega
      have hn_ne₁ : (v :: vs).length ≠ 0 := by omega
      have hs_mem₂ : s ∈ Set.Ico (0 : ℝ) ((vs ++ [v]).length : ℝ) := by simpa [hlen₂] using hs
      have hsh_mem : shiftParam n s ∈ Set.Ico (0 : ℝ) (n : ℝ) := shiftParam_mem (by omega) hs
      have hsh_mem₁ : shiftParam n s ∈ Set.Ico (0 : ℝ) ((v :: vs).length : ℝ) := by
        simpa [hlen₁] using hsh_mem
      rw [plCurve_Ico_eq (vs ++ [v]) hn_ne₂ s hs_mem₂,
          plCurve_Ico_eq (v :: vs) hn_ne₁ (shiftParam n s) hsh_mem₁]
      have hz_nonneg : 0 ≤ Int.floor s := Int.floor_nonneg.mpr hs.1
      have hz_lt : Int.floor s < (n : ℤ) := by
        rw [Int.floor_lt]
        simpa using hs.2
      set k : ℕ := (Int.floor s).toNat
      have hk_cast_z : (k : ℤ) = Int.floor s := Int.toNat_of_nonneg hz_nonneg
      have hk_lt : k < n := by omega
      have hk_le_s : (k : ℝ) ≤ s := by
        have := Int.floor_le s
        exact_mod_cast (hk_cast_z.symm ▸ this)
      have hs_lt_k1 : s < (k : ℝ) + 1 := by
        have := Int.lt_floor_add_one s
        exact_mod_cast (hk_cast_z.symm ▸ this)
      dsimp only [shiftParam]
      by_cases hlt : s + 1 < (n : ℝ)
      · rw [if_pos hlt]
        have hfl1 : (Int.floor (s + 1)).toNat = k + 1 := by
          rw [Int.floor_add_one, ← hk_cast_z]
          omega
        have hα : s + 1 - (((Int.floor (s + 1)).toNat : ℕ) : ℝ) = s - (k : ℝ) := by
          rw [hfl1]
          push_cast
          ring
        have hv0 : (vs ++ [v]).getD (k % (vs ++ [v]).length) 0 =
            (v :: vs).getD ((Int.floor (s + 1)).toNat % (v :: vs).length) 0 := by
          rw [hlen₂, hlen₁, hfl1]
          exact getD_cyclicShift_mod v vs k
        have hv1 : (vs ++ [v]).getD ((k + 1) % (vs ++ [v]).length) 0 =
            (v :: vs).getD (((Int.floor (s + 1)).toNat + 1) % (v :: vs).length) 0 := by
          rw [hlen₂, hlen₁, hfl1]
          exact getD_cyclicShift_mod v vs (k + 1)
        rw [hα, hv0, hv1]
      · rw [if_neg hlt]
        have hkeq : k + 1 = n := by
          by_contra hne
          have hk2 : (k : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast (by omega : k + 2 ≤ n)
          linarith
        have hkeq_r : (k : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hkeq
        have hfl0 : Int.floor (s + 1 - (n : ℝ)) = 0 := by
          rw [Int.floor_eq_zero_iff]
          exact ⟨by linarith, by linarith⟩
        have hnat0 : (Int.floor (s + 1 - (n : ℝ))).toNat = 0 := by simp [hfl0]
        have hα : s + 1 - (n : ℝ) - (((Int.floor (s + 1 - (n : ℝ))).toNat : ℕ) : ℝ) = s - (k : ℝ) := by
          rw [hnat0]
          simp only [Nat.cast_zero, sub_zero]
          linarith
        have hv0 : (vs ++ [v]).getD (k % (vs ++ [v]).length) 0 =
            (v :: vs).getD ((Int.floor (s + 1 - (n : ℝ))).toNat % (v :: vs).length) 0 := by
          rw [hlen₂, hlen₁, hnat0, ← hkeq]
          have h := getD_cyclicShift_mod v vs k
          simpa only [n, hkeq, Nat.mod_self, Nat.zero_mod] using h
        have hv1 : (vs ++ [v]).getD ((k + 1) % (vs ++ [v]).length) 0 =
            (v :: vs).getD (((Int.floor (s + 1 - (n : ℝ))).toNat + 1) % (v :: vs).length) 0 := by
          rw [hlen₂, hlen₁, hnat0, hkeq, Nat.mod_self]
          simpa only [n, Nat.zero_mod, Nat.zero_add] using getD_cyclicShift_mod v vs 0
        rw [hα, hv0, hv1]

    have plPolyImage_cyclicShift : ∀ (v : R3) (vs : List R3),
        plPolyImage (vs ++ [v]) = plPolyImage (v :: vs) := by
      intro v vs
      set n := vs.length + 1
      have hn1 : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le _)
      have hlen₂ : (vs ++ [v]).length = n := by simp [n]
      have hlen₁ : (v :: vs).length = n := by simp [n]
      ext x
      simp only [plPolyImage, Set.mem_image]
      constructor
      · rintro ⟨s, hs, rfl⟩
        have hs' : s ∈ Set.Ico (0 : ℝ) (n : ℝ) := by simpa [hlen₂] using hs
        refine ⟨shiftParam n s, ?_, (plCurve_cyclicShift_Ico v vs s hs').symm⟩
        simpa [hlen₁] using shiftParam_mem hn1 hs'
      · rintro ⟨t, ht, rfl⟩
        have ht' : t ∈ Set.Ico (0 : ℝ) (n : ℝ) := by simpa [hlen₁] using ht
        let s := unshiftParam n t
        have hs' : s ∈ Set.Ico (0 : ℝ) (n : ℝ) := unshiftParam_mem hn1 ht'
        refine ⟨s, by simpa [hlen₂] using hs', ?_⟩
        rw [plCurve_cyclicShift_Ico v vs s hs', shift_unshift hn1 ht']

    have isRegularPolygonalLink_of_cyclicShift : ∀ {A B : List (List R3)}
        (hRegA : IsRegularPolygonalLink A)
        (hlen : A.length = B.length)
        (i : Fin A.length)
        (hOther : ∀ j : Fin A.length, j ≠ i → A[j.val]'j.isLt = B[j.val]'(hlen ▸ j.isLt))
        (hShift : CyclicShiftStep (A[i.val]'i.isLt) (B[i.val]'(hlen ▸ i.isLt))),
        IsRegularPolygonalLink B := by
      intro A B hRegA hlen i hOther ⟨v, vs, hAi, hBi⟩
      set n := vs.length + 1
      have hn1 : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le _)
      have hlen_comp : ∀ j : Fin B.length,
          (B[j.val]'j.isLt).length = (A[j.val]'(hlen.symm ▸ j.isLt)).length := by
        intro j
        by_cases hj : j.val = i.val
        · have hA_eq : A[j.val]'(hlen.symm ▸ j.isLt) = v :: vs := by simpa [hj] using hAi
          have hB_eq : B[j.val]'j.isLt = vs ++ [v] := by simpa [hj] using hBi
          simp [hA_eq, hB_eq]
        · have hne : (⟨j.val, hlen.symm ▸ j.isLt⟩ : Fin A.length) ≠ i := fun heq => hj (congrArg Fin.val heq)
          rw [hOther _ hne]
      have hlen_n_A : (A[i.val]'i.isLt).length = n := by simp [hAi, n]
      have hlen_n_B : (B[i.val]'(hlen ▸ i.isLt)).length = n := by simp [hBi, n]
      let Φ : Fin B.length → ℝ → ℝ := fun j s =>
        if j.val = i.val then shiftParam n s else s
      let Φ_inv : Fin A.length → ℝ → ℝ := fun j t =>
        if j.val = i.val then unshiftParam n t else t
      have hΦ_mem : ∀ (j : Fin B.length) {s : ℝ},
          s ∈ Set.Ico (0 : ℝ) ((B[j.val]'j.isLt).length : ℝ) →
          Φ j s ∈ Set.Ico (0 : ℝ) ((A[j.val]'(hlen.symm ▸ j.isLt)).length : ℝ) := by
        intro j s hs
        dsimp only [Φ]
        split_ifs with hj
        · have hs' : s ∈ Set.Ico (0 : ℝ) (n : ℝ) := by
            have hB_eq : (B[j.val]'j.isLt).length = n := by simpa [hj] using hlen_n_B
            simpa [hB_eq] using hs
          have hA_eq : (A[j.val]'(hlen.symm ▸ j.isLt)).length = n := by simpa [hj] using hlen_n_A
          simpa [hA_eq] using shiftParam_mem hn1 hs'
        · simpa [hlen_comp j] using hs
      have hΦ_left : ∀ (j : Fin B.length) {s : ℝ},
          s ∈ Set.Ico (0 : ℝ) ((B[j.val]'j.isLt).length : ℝ) →
          Φ_inv ⟨j.val, hlen.symm ▸ j.isLt⟩ (Φ j s) = s := by
        intro j s hs
        dsimp only [Φ, Φ_inv]
        split_ifs with hj
        · have hs' : s ∈ Set.Ico (0 : ℝ) (n : ℝ) := by
            have hB_eq : (B[j.val]'j.isLt).length = n := by simpa [hj] using hlen_n_B
            simpa [hB_eq] using hs
          exact unshift_shift hn1 hs'
        · rfl
      have hΦ_curve : ∀ (j : Fin B.length) {s : ℝ},
          s ∈ Set.Ico (0 : ℝ) ((B[j.val]'j.isLt).length : ℝ) →
          plCurve (B[j.val]'j.isLt) s =
            plCurve (A[j.val]'(hlen.symm ▸ j.isLt)) (Φ j s) := by
        intro j s hs
        dsimp only [Φ]
        split_ifs with hj
        · have hA_eq : A[j.val]'(hlen.symm ▸ j.isLt) = v :: vs := by simpa [hj] using hAi
          have hB_eq : B[j.val]'j.isLt = vs ++ [v] := by simpa [hj] using hBi
          have hs' : s ∈ Set.Ico (0 : ℝ) ((vs.length + 1 : ℕ) : ℝ) := by simpa [hB_eq, n] using hs
          rw [hB_eq, hA_eq]
          exact plCurve_cyclicShift_Ico v vs s hs'
        · have hne : (⟨j.val, hlen.symm ▸ j.isLt⟩ : Fin A.length) ≠ i := fun heq => hj (congrArg Fin.val heq)
          rw [hOther _ hne]
      have hΦ_img : ∀ (j : Fin B.length),
          plPolyImage (B[j.val]'j.isLt) = plPolyImage (A[j.val]'(hlen.symm ▸ j.isLt)) := by
        intro j
        by_cases hj : j.val = i.val
        · have hA_eq : A[j.val]'(hlen.symm ▸ j.isLt) = v :: vs := by simpa [hj] using hAi
          have hB_eq : B[j.val]'j.isLt = vs ++ [v] := by simpa [hj] using hBi
          rw [hB_eq, hA_eq]
          exact plPolyImage_cyclicShift v vs
        · have hne : (⟨j.val, hlen.symm ▸ j.isLt⟩ : Fin A.length) ≠ i := fun heq => hj (congrArg Fin.val heq)
          rw [hOther _ hne]
      let κ : ∀ (j : Fin B.length), Fin (B[j.val]'j.isLt).length →
          Fin (A[j.val]'(hlen.symm ▸ j.isLt)).length := fun j k =>
        if hj : j.val = i.val then
          ⟨(k.val + 1) % (A[j.val]'(hlen.symm ▸ j.isLt)).length,
            Nat.mod_lt _ (by rw [← hlen_comp j]; exact Nat.zero_lt_of_lt k.isLt)⟩
        else
          ⟨k.val, hlen_comp j ▸ k.isLt⟩
      have hκ_vert : ∀ (j : Fin B.length) (k : Fin (B[j.val]'j.isLt).length),
          (B[j.val]'j.isLt)[k.val]'k.isLt =
            (A[j.val]'(hlen.symm ▸ j.isLt))[(κ j k).val]'(κ j k).isLt := by
        intro j k
        rw [getElem_eq_getD_zero, getElem_eq_getD_zero]
        let kv : ℕ := k.val
        dsimp only [κ]
        split_ifs with hj
        · change (B[j.val]'j.isLt).getD kv 0 =
            (A[j.val]'(hlen.symm ▸ j.isLt)).getD ((kv + 1) % (A[j.val]'(hlen.symm ▸ j.isLt)).length) 0
          have hA_eq : A[j.val]'(hlen.symm ▸ j.isLt) = v :: vs := by simpa [hj] using hAi
          have hB_eq : B[j.val]'j.isLt = vs ++ [v] := by simpa [hj] using hBi
          have hk_lt_n : kv < n := by simpa [kv, hB_eq, n] using k.isLt
          have hmod : kv % n = kv := Nat.mod_eq_of_lt hk_lt_n
          rw [hB_eq, hA_eq]
          simpa only [List.length_cons, n, hmod] using getD_cyclicShift_mod v vs kv
        · change (B[j.val]'j.isLt).getD kv 0 = (A[j.val]'(hlen.symm ▸ j.isLt)).getD kv 0
          have hne : (⟨j.val, hlen.symm ▸ j.isLt⟩ : Fin A.length) ≠ i := fun heq => hj (congrArg Fin.val heq)
          rw [hOther _ hne]
      have hκ_next : ∀ (j : Fin B.length) (k : Fin (B[j.val]'j.isLt).length),
          (B[j.val]'j.isLt)[(k.val + 1) % (B[j.val]'j.isLt).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
            (A[j.val]'(hlen.symm ▸ j.isLt))[((κ j k).val + 1) % (A[j.val]'(hlen.symm ▸ j.isLt)).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt (κ j k).isLt)) := by
        intro j k
        rw [getElem_eq_getD_zero, getElem_eq_getD_zero]
        let kv : ℕ := k.val
        dsimp only [κ]
        split_ifs with hj
        · change (B[j.val]'j.isLt).getD ((kv + 1) % (B[j.val]'j.isLt).length) 0 =
            (A[j.val]'(hlen.symm ▸ j.isLt)).getD
              (((kv + 1) % (A[j.val]'(hlen.symm ▸ j.isLt)).length + 1) %
                (A[j.val]'(hlen.symm ▸ j.isLt)).length) 0
          have hA_eq : A[j.val]'(hlen.symm ▸ j.isLt) = v :: vs := by simpa [hj] using hAi
          have hB_eq : B[j.val]'j.isLt = vs ++ [v] := by simpa [hj] using hBi
          have hmod2 : ((kv + 1) % n + 1) % n = (kv + 1 + 1) % n := Nat.mod_add_mod (kv + 1) n 1
          rw [hB_eq, hA_eq]
          have hlen_app : (vs ++ [v]).length = n := by simp [n]
          have hlen_cons : (v :: vs).length = n := by simp [n]
          rw [hlen_app, hlen_cons, hmod2]
          exact getD_cyclicShift_mod v vs (kv + 1)
        · change (B[j.val]'j.isLt).getD ((kv + 1) % (B[j.val]'j.isLt).length) 0 =
            (A[j.val]'(hlen.symm ▸ j.isLt)).getD ((kv + 1) % (A[j.val]'(hlen.symm ▸ j.isLt)).length) 0
          have hne : (⟨j.val, hlen.symm ▸ j.isLt⟩ : Fin A.length) ≠ i := fun heq => hj (congrArg Fin.val heq)
          rw [hOther _ hne]
      have hκ_param : ∀ (j : Fin B.length) (k : Fin (B[j.val]'j.isLt).length),
          ((κ j k).val : ℝ) = Φ j (k.val : ℝ) := by
        intro j k
        dsimp only [κ, Φ]
        split_ifs with hj
        · have hA_len : (A[j.val]'(hlen.symm ▸ j.isLt)).length = n := by simpa [hj] using hlen_n_A
          have hB_len : (B[j.val]'j.isLt).length = n := by simpa [hj] using hlen_n_B
          have hk_n : k.val < n := hB_len ▸ k.isLt
          simpa [hA_len] using (shiftParam_nat k.val hk_n).symm
        · rfl
      have hκ_Ioo : ∀ (j : Fin B.length) (k : Fin (B[j.val]'j.isLt).length) {s : ℝ},
          s ∈ Set.Ioo (k.val : ℝ) ((k.val : ℝ) + 1) →
          Φ j s ∈ Set.Ioo (((κ j k).val : ℝ)) (((κ j k).val : ℝ) + 1) := by
        intro j k s hs
        dsimp only [κ, Φ]
        split_ifs with hj
        · have hA_len : (A[j.val]'(hlen.symm ▸ j.isLt)).length = n := by simpa [hj] using hlen_n_A
          have hB_len : (B[j.val]'j.isLt).length = n := by simpa [hj] using hlen_n_B
          have hk_n : k.val < n := hB_len ▸ k.isLt
          simpa [hA_len] using shiftParam_Ioo k.val hk_n hs
        · exact hs
      rcases hRegA with ⟨⟨hLen1, hSimpleA, hDisjA⟩, hNonVertA, hVertAvoidA, hTransA⟩
      refine ⟨⟨hlen ▸ hLen1, ?_, ?_⟩, ?_, ?_, ?_⟩
      · intro P hP
        obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hP
        let j : Fin B.length := ⟨m, hm⟩
        have hSA := hSimpleA (A[m]'(hlen.symm ▸ hm)) (List.getElem_mem _)
        refine ⟨(hlen_comp j).symm ▸ hSA.1, ?_⟩
        intro s hs t ht heq
        rw [hΦ_curve j hs, hΦ_curve j ht] at heq
        have hΦ_eq := hSA.2 (Φ j s) (hΦ_mem j hs) (Φ j t) (hΦ_mem j ht) heq
        have hinv := congrArg (Φ_inv ⟨j.val, hlen.symm ▸ j.isLt⟩) hΦ_eq
        rwa [hΦ_left j hs, hΦ_left j ht] at hinv
      · intro j₁ j₂ hjne
        rw [hΦ_img j₁, hΦ_img j₂]
        exact hDisjA ⟨j₁.val, hlen.symm ▸ j₁.isLt⟩ ⟨j₂.val, hlen.symm ▸ j₂.isLt⟩
          (fun heq => by
            have hv := congrArg Fin.val heq
            exact hjne (Fin.ext hv))
      · intro P hP k
        obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hP
        let j : Fin B.length := ⟨m, hm⟩
        rw [hκ_vert j k, hκ_next j k]
        exact hNonVertA (A[m]'(hlen.symm ▸ hm)) (List.getElem_mem _) (κ j k)
      · intro a k b s hs hxy
        rw [hκ_vert a k, hΦ_curve b hs] at hxy
        obtain ⟨habA, hs_eq⟩ := hVertAvoidA
          ⟨a.val, hlen.symm ▸ a.isLt⟩ (κ a k)
          ⟨b.val, hlen.symm ▸ b.isLt⟩ (Φ b s) (hΦ_mem b hs) hxy
        have hab : a = b := by
          have hv := congrArg Fin.val habA
          exact Fin.ext hv
        subst hab
        rw [hκ_param a k] at hs_eq
        have hk_mem : (k.val : ℝ) ∈ Set.Ico (0 : ℝ) ((B[a.val]'a.isLt).length : ℝ) :=
          ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr k.isLt⟩
        have hinv := congrArg (Φ_inv ⟨a.val, hlen.symm ▸ a.isLt⟩) hs_eq.symm
        rw [hΦ_left a hs, hΦ_left a hk_mem] at hinv
        exact ⟨rfl, hinv.symm⟩
      · intro i₁ i₂ k₁ k₂ s₁ hs₁ s₂ hs₂ hne hxy
        have hs₁_Ico : s₁ ∈ Set.Ico (0 : ℝ) ((B[i₁.val]'i₁.isLt).length : ℝ) := by
          have hk₁_r : (k₁.val : ℝ) + 1 ≤ ((B[i₁.val]'i₁.isLt).length : ℝ) := by
            exact_mod_cast k₁.isLt
          exact ⟨le_trans (Nat.cast_nonneg _) hs₁.1.le, lt_of_lt_of_le hs₁.2 hk₁_r⟩
        have hs₂_Ico : s₂ ∈ Set.Ico (0 : ℝ) ((B[i₂.val]'i₂.isLt).length : ℝ) := by
          have hk₂_r : (k₂.val : ℝ) + 1 ≤ ((B[i₂.val]'i₂.isLt).length : ℝ) := by
            exact_mod_cast k₂.isLt
          exact ⟨le_trans (Nat.cast_nonneg _) hs₂.1.le, lt_of_lt_of_le hs₂.2 hk₂_r⟩
        have hne' : (i₁.val, Φ i₁ s₁) ≠ (i₂.val, Φ i₂ s₂) := by
          intro heq
          apply hne
          have hi_eq : i₁ = i₂ := Fin.ext (Prod.mk.inj heq).1
          subst hi_eq
          have hinv := congrArg (Φ_inv ⟨i₁.val, hlen.symm ▸ i₁.isLt⟩) (Prod.mk.inj heq).2
          rw [hΦ_left i₁ hs₁_Ico, hΦ_left i₁ hs₂_Ico] at hinv
          exact Prod.ext rfl hinv
        rw [hΦ_curve i₁ hs₁_Ico, hΦ_curve i₂ hs₂_Ico] at hxy
        obtain ⟨hdet, h3⟩ := hTransA
          ⟨i₁.val, hlen.symm ▸ i₁.isLt⟩ ⟨i₂.val, hlen.symm ▸ i₂.isLt⟩
          (κ i₁ k₁) (κ i₂ k₂)
          (Φ i₁ s₁) (hκ_Ioo i₁ k₁ hs₁)
          (Φ i₂ s₂) (hκ_Ioo i₂ k₂ hs₂)
          hne' hxy
        refine ⟨?_, ?_⟩
        · simpa only [hκ_vert i₁ k₁, hκ_next i₁ k₁, hκ_vert i₂ k₂, hκ_next i₂ k₂] using hdet
        · intro i₃ s₃ hs₃ hxy₃
          rw [hΦ_curve i₃ hs₃, hΦ_curve i₁ hs₁_Ico] at hxy₃
          rcases h3 ⟨i₃.val, hlen.symm ▸ i₃.isLt⟩ (Φ i₃ s₃) (hΦ_mem i₃ hs₃) hxy₃ with
            ⟨hi_eq, hs_eq⟩ | ⟨hi_eq, hs_eq⟩
          · left
            have hi₃₁ : i₃ = i₁ := by
              have hv := congrArg Fin.val hi_eq
              exact Fin.ext hv
            subst hi₃₁
            have hinv := congrArg (Φ_inv ⟨i₃.val, hlen.symm ▸ i₃.isLt⟩) hs_eq
            rw [hΦ_left i₃ hs₃, hΦ_left i₃ hs₁_Ico] at hinv
            exact ⟨rfl, hinv⟩
          · right
            have hi₃₂ : i₃ = i₂ := by
              have hv := congrArg Fin.val hi_eq
              exact Fin.ext hv
            subst hi₃₂
            have hinv := congrArg (Φ_inv ⟨i₃.val, hlen.symm ▸ i₃.isLt⟩) hs_eq
            rw [hΦ_left i₃ hs₃, hΦ_left i₃ hs₂_Ico] at hinv
            exact ⟨rfl, hinv⟩

    have single_cyclicShift_set : ∀ (L : List (List R3)) (c : Fin L.length) (v : R3) (vs : List R3),
        IsRegularPolygonalLink L →
        L[c.val]'c.isLt = v :: vs →
        IsRegularPolygonalLink (L.set c.val (vs ++ [v])) ∧
        SymAtomicRegularStep L (L.set c.val (vs ++ [v])) := by
      intro L c v vs hReg hLc
      let L' := L.set c.val (vs ++ [v])
      have hlen : L.length = L'.length := List.length_set.symm
      have hOther : ∀ j : Fin L.length, j ≠ c →
          L[j.val]'j.isLt = L'[j.val]'(hlen ▸ j.isLt) := by
        intro j hj
        have hne : c.val ≠ j.val := fun heq => hj (Fin.ext heq.symm)
        simp [L', List.getElem_set_ne hne]
      have hShift : CyclicShiftStep (L[c.val]'c.isLt) (L'[c.val]'(hlen ▸ c.isLt)) :=
        ⟨v, vs, hLc, by simp [L']⟩
      have hReg' : IsRegularPolygonalLink L' :=
        isRegularPolygonalLink_of_cyclicShift hReg hlen c hOther hShift
      exact ⟨hReg', Or.inl (AtomicRegularStep.cyclicShift hReg hReg' hlen c hOther hShift)⟩

    have plPolyImage_append_comm : ∀ (U V : List R3),
        plPolyImage (V ++ U) = plPolyImage (U ++ V) := by
      intro U
      induction U with
      | nil =>
          intro V
          simp
      | cons v us ih =>
          intro V
          have h1 : V ++ (v :: us) = (V ++ [v]) ++ us := by simp [List.append_assoc]
          have h2 : us ++ (V ++ [v]) = (us ++ V) ++ [v] := by simp [List.append_assoc]
          have h3 : v :: (us ++ V) = (v :: us) ++ V := rfl
          rw [h1, ih (V ++ [v]), h2, plPolyImage_cyclicShift v (us ++ V), h3]

    have plPolyImage_rotPoly : ∀ (P : List R3) (k : ℕ),
        plPolyImage (rotPoly P k) = plPolyImage P := by
      intro P k
      unfold rotPoly
      rw [plPolyImage_append_comm (P.take k) (P.drop k), List.take_append_drop]

    have block_swap_regular_and_steps :
        ∀ (U : List R3) (L : List (List R3)) (c : Fin L.length) (V : List R3),
          IsRegularPolygonalLink L →
          L[c.val]'c.isLt = U ++ V →
          IsRegularPolygonalLink (L.set c.val (V ++ U)) ∧
          Relation.ReflTransGen SymAtomicRegularStep L (L.set c.val (V ++ U)) := by
      intro U
      induction U with
      | nil =>
          intro L c V hReg hLc
          have hset : L.set c.val (V ++ []) = L := by
            rw [List.append_nil, show V = L[c.val]'c.isLt by simpa using hLc.symm]
            exact List.set_getElem_self c.isLt
          rw [hset]
          exact ⟨hReg, Relation.ReflTransGen.refl⟩
      | cons v us ih =>
          intro L c V hReg hLc
          have hLc' : L[c.val]'c.isLt = v :: (us ++ V) := by
            simpa [List.cons_append] using hLc
          obtain ⟨hReg₁, hStep₁⟩ := single_cyclicShift_set L c v (us ++ V) hReg hLc'
          let L₁ := L.set c.val ((us ++ V) ++ [v])
          let c₁ : Fin L₁.length := ⟨c.val, by simp [L₁, c.isLt]⟩
          have hL₁c : L₁[c₁.val]'c₁.isLt = us ++ (V ++ [v]) := by
            simp [L₁, c₁, List.append_assoc]
          obtain ⟨hReg₂, hCh₂⟩ := ih L₁ c₁ (V ++ [v]) hReg₁ hL₁c
          have hset₂ : L₁.set c₁.val ((V ++ [v]) ++ us) = L.set c.val (V ++ (v :: us)) := by
            dsimp only [L₁, c₁]
            rw [List.set_set]
            simp [List.append_assoc]
          rw [hset₂] at hReg₂ hCh₂
          exact ⟨hReg₂, Relation.ReflTransGen.head hStep₁ hCh₂⟩

    have single_rotPoly_step : ∀ (L : List (List R3)) (c : Fin L.length) (k : ℕ),
        IsRegularPolygonalLink L →
        IsRegularPolygonalLink (L.set c.val (rotPoly (L[c.val]'c.isLt) k)) ∧
        Relation.ReflTransGen SymAtomicRegularStep L (L.set c.val (rotPoly (L[c.val]'c.isLt) k)) := by
      intro L c k hReg
      let P := L[c.val]'c.isLt
      have hP : L[c.val]'c.isLt = P.take k ++ P.drop k := (List.take_append_drop k P).symm
      exact block_swap_regular_and_steps (P.take k) L c (P.drop k) hReg hP

    intro polys rot hReg
    let partialRot : ℕ → List (List R3) := fun m =>
      List.ofFn (fun c : Fin polys.length =>
        if c.val < m then rotPoly (polys[c.val]'c.isLt) (rot c) else polys[c.val]'c.isLt)

    have partialRot_step : ∀ m : ℕ, m ≤ polys.length →
        IsRegularPolygonalLink (partialRot m) ∧
        Relation.ReflTransGen SymAtomicRegularStep polys (partialRot m) := by
      intro m
      induction m with
      | zero =>
          intro _
          have h0 : partialRot 0 = polys := by
            apply List.ext_getElem (by simp [partialRot])
            intro j hj₁ hj₂
            simp [partialRot]
          rw [h0]
          exact ⟨hReg, Relation.ReflTransGen.refl⟩
      | succ m ih =>
          intro hm1
          have hm_lt : m < polys.length := Nat.lt_of_succ_le hm1
          have hm_le : m ≤ polys.length := Nat.le_of_lt hm_lt
          obtain ⟨hReg_m, hCh_m⟩ := ih hm_le
          let cm : Fin (partialRot m).length := ⟨m, by simp [partialRot, hm_lt]⟩
          let cm0 : Fin polys.length := ⟨m, hm_lt⟩
          obtain ⟨hReg_next, hCh_next⟩ :=
            single_rotPoly_step (partialRot m) cm (rot cm0) hReg_m
          have h_eq : (partialRot m).set cm.val (rotPoly ((partialRot m)[cm.val]'cm.isLt) (rot cm0)) =
              partialRot (m + 1) := by
            apply List.ext_getElem (by simp [partialRot])
            intro j hj₁ hj₂
            by_cases hjm : j = m
            · subst hjm
              simp [partialRot, cm, cm0]
            · have hmj : cm.val ≠ j := Ne.symm hjm
              rw [List.getElem_set_ne hmj]
              simp only [partialRot, List.getElem_ofFn]
              have hiff : (j < m + 1) ↔ (j < m) := by omega
              simp [hiff]
          rw [h_eq] at hReg_next hCh_next
          exact ⟨hReg_next, Relation.ReflTransGen.trans hCh_m hCh_next⟩

    have h_end : partialRot polys.length = rotLink polys rot := by
      apply List.ext_getElem (by simp [partialRot, rotLink])
      intro j hj₁ hj₂
      have hj : j < polys.length := by simpa [rotLink] using hj₂
      simp [partialRot, rotLink, hj]

    obtain ⟨hReg_end, hCh_end⟩ := partialRot_step polys.length le_rfl
    rw [h_end] at hReg_end hCh_end
    refine ⟨hReg_end, ?_, hCh_end⟩
    intro c
    have hget : (rotLink polys rot)[c.val]'(by simp [rotLink]) =
        rotPoly (polys[c.val]'c.isLt) (rot c) := by
      simp [rotLink]
    rw [hget]
    exact plPolyImage_rotPoly (polys[c.val]'c.isLt) (rot c)

  intro X₁ X₂ hlen i Pref W_prev P_L P_M P_R Suf δ₀
    hReg₁ hReg₂ hX₁_i hX₂_i hOther hDet hInt hDisj
    hδ₀_pos hSideML hSideRM hSideRL hMid_prev hMidOther
  set pL : ℝ × ℝ := projXY P_L
  set pM : ℝ × ℝ := projXY P_M
  set pR : ℝ × ℝ := projXY P_R
  set S : Set (ℝ × ℝ) := {pL, pM, pR}
  set T2D : Set (ℝ × ℝ) := triHull2D (pL, pM, pR)
  have hT2D_eq : T2D = convexHull ℝ S := rfl
  have hVert : ∀ u ∈ S, ∀ w ∈ S, dist u w ≤ δ₀ := by
    intro u hu w hw
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hw
    rw [dist_eq_norm]
    rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
    · simp [hδ₀_pos.le]
    · rw [norm_sub_rev]; exact hSideML
    · rw [norm_sub_rev]; exact hSideRL
    · exact hSideML
    · simp [hδ₀_pos.le]
    · rw [norm_sub_rev]; exact hSideRM
    · exact hSideRL
    · exact hSideRM
    · simp [hδ₀_pos.le]
  have hStage1 : ∀ x ∈ convexHull ℝ S, S ⊆ Metric.closedBall x δ₀ := by
    intro x hx w hw
    have hSub : convexHull ℝ S ⊆ Metric.closedBall w δ₀ :=
      convexHull_min (fun u hu => Metric.mem_closedBall.mpr (hVert u hu w hw))
        (convex_closedBall w δ₀)
    exact Metric.mem_closedBall_comm.mp (hSub hx)
  have hDiam : ∀ x ∈ T2D, ∀ y ∈ T2D, ‖x - y‖ ≤ δ₀ := by
    intro x hx y hy
    rw [hT2D_eq] at hx hy
    have hSub : convexHull ℝ S ⊆ Metric.closedBall x δ₀ :=
      convexHull_min (hStage1 x hx) (convex_closedBall x δ₀)
    have hdist : dist y x ≤ δ₀ := Metric.mem_closedBall.mp (hSub hy)
    rwa [← dist_eq_norm, dist_comm]
  let mid0 : List R3 → ℝ × ℝ := fun P =>
    let q₀ := projXY (P.getD 0 0)
    let q₁ := projXY (P.getD 1 0)
    ((q₀.1 + q₁.1) / 2, (q₀.2 + q₁.2) / 2)
  let s : ℕ → ℕ := fun c =>
    if c = i.val then Pref.length
    else @ite _ (mid0 (X₁.getD c []) ∈ T2D) (Classical.propDecidable _) 1 0
  set Y₁ : List (List R3) := rotLink X₁ (fun c => s c.val)
  set Y₂ : List (List R3) := rotLink X₂ (fun c => s c.val)
  have hlenY₁ : Y₁.length = X₁.length := by simp [Y₁, rotLink]
  have hlenY₂ : Y₂.length = X₂.length := by simp [Y₂, rotLink]
  have hlenY : Y₁.length = Y₂.length := by omega
  let iY : Fin Y₁.length := ⟨i.val, hlenY₁.symm ▸ i.isLt⟩
  have hiY_val : iY.val = i.val := rfl
  have hs_i : s i.val = Pref.length := by simp [s]
  have hs_lt : ∀ c < X₁.length, s c < (X₁.getD c []).length := by
    intro c hc
    have hgetD : X₁.getD c [] = X₁[c]'hc := by
      simp [List.getD, List.getElem?_eq_getElem hc]
    rw [hgetD]
    by_cases hci : c = i.val
    · subst hci
      rw [hs_i, hX₁_i]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · have h3 : 3 ≤ (X₁[c]'hc).length :=
        (hReg₁.1.2.1 (X₁[c]'hc) (List.getElem_mem hc)).1
      simp only [s, hci, ↓reduceIte]
      split_ifs <;> omega
  obtain ⟨hRegY₁, hImgY₁, hCh₁⟩ :=
    h_multi_rot X₁ (fun c => s c.val) hReg₁
  obtain ⟨hRegY₂, _, hCh₂⟩ :=
    h_multi_rot X₂ (fun c => s c.val) hReg₂
  have hOtherY : ∀ j : Fin Y₁.length, j ≠ iY →
      Y₁[j.val]'j.isLt = Y₂[j.val]'(hlenY ▸ j.isLt) := by
    intro j hj
    have hj₁ : j.val < X₁.length := hlenY₁ ▸ j.isLt
    have hj₂ : j.val < X₂.length := hlen ▸ hj₁
    let j₁ : Fin X₁.length := ⟨j.val, hj₁⟩
    have hj₁_ne : j₁ ≠ i := by
      intro heq
      apply hj
      have hv := congrArg Fin.val heq
      exact Fin.ext hv
    have hget1 : Y₁[j.val]'j.isLt = rotPoly (X₁[j.val]'hj₁) (s j.val) := by
      simp [Y₁, rotLink]
    have hget2 : Y₂[j.val]'(hlenY ▸ j.isLt) = rotPoly (X₂[j.val]'hj₂) (s j.val) := by
      simp [Y₂, rotLink]
    rw [hget1, hget2, hOther j₁ hj₁_ne]
  have hY₁_i : Y₁[iY.val]'iY.isLt = [W_prev] ++ [P_L, P_R] ++ (Suf ++ Pref) := by
    have hget : Y₁[iY.val]'iY.isLt = rotPoly (X₁[i.val]'i.isLt) (s i.val) := by
      simp [Y₁, rotLink, hiY_val]
    rw [hget, hs_i, hX₁_i]
    unfold rotPoly
    rw [List.append_assoc Pref [W_prev, P_L, P_R] Suf, List.drop_left, List.take_left]
    simp
  have hY₂_i : Y₂[iY.val]'(hlenY ▸ iY.isLt) = [W_prev] ++ [P_L, P_M, P_R] ++ (Suf ++ Pref) := by
    have hget : Y₂[iY.val]'(hlenY ▸ iY.isLt) = rotPoly (X₂[i.val]'(hlen ▸ i.isLt)) (s i.val) := by
      simp [Y₂, rotLink, hiY_val]
    rw [hget, hs_i, hX₂_i]
    unfold rotPoly
    rw [List.append_assoc Pref [W_prev, P_L, P_M, P_R] Suf, List.drop_left, List.take_left]
    simp
  have hIntY : plPolyImage (Y₁[iY.val]'iY.isLt) ∩ convexHull ℝ ({P_L, P_M, P_R} : Set R3) =
      segment ℝ P_L P_R := by
    have himg : plPolyImage (Y₁[iY.val]'iY.isLt) = plPolyImage (X₁[i.val]'i.isLt) :=
      hImgY₁ i
    rwa [himg]
  have hDisjY : ∀ j : Fin Y₁.length, j ≠ iY →
      Disjoint (plPolyImage (Y₁[j.val]'j.isLt)) (convexHull ℝ ({P_L, P_M, P_R} : Set R3)) := by
    intro j hj
    let j₁ : Fin X₁.length := ⟨j.val, hlenY₁ ▸ j.isLt⟩
    have hj₁_ne : j₁ ≠ i := by
      intro heq
      apply hj
      have hv := congrArg Fin.val heq
      exact Fin.ext hv
    have himg : plPolyImage (Y₁[j.val]'j.isLt) = plPolyImage (X₁[j₁.val]'j₁.isLt) :=
      hImgY₁ j₁
    rw [himg]
    exact hDisj j₁ hj₁_ne
  have hMidY : ∀ c : Fin Y₁.length,
      let Pc := Y₁[c.val]'c.isLt
      let a := projXY (Pc.getD 0 0)
      let b := projXY (Pc.getD 1 0)
      ((a.1 + b.1) / 2, (a.2 + b.2) / 2) ∉ T2D := by
    intro c
    dsimp only
    by_cases hci : c.val = i.val
    · have hc_eq : c = iY := Fin.ext hci
      subst hc_eq
      rw [hY₁_i]
      simpa [List.getD] using hMid_prev
    · have hc₁ : c.val < X₁.length := hlenY₁ ▸ c.isLt
      let c₁ : Fin X₁.length := ⟨c.val, hc₁⟩
      have hc₁_ne : c₁ ≠ i := by
        intro heq
        apply hci
        exact congrArg Fin.val heq
      set Pc₀ : List R3 := X₁[c.val]'hc₁
      have hgetD_c : X₁.getD c.val [] = Pc₀ := by
        simp [Pc₀, List.getD, List.getElem?_eq_getElem hc₁]
      have hY₁_c : Y₁[c.val]'c.isLt = rotPoly Pc₀ (s c.val) := by
        simp [Y₁, rotLink, Pc₀]
      have h3 : 3 ≤ Pc₀.length :=
        (hReg₁.1.2.1 Pc₀ (List.getElem_mem hc₁)).1
      rcases hPc₀ : Pc₀ with _ | ⟨v₀, _ | ⟨v₁, _ | ⟨v₂, rest⟩⟩⟩
      · simp [hPc₀] at h3
      · simp [hPc₀] at h3
      · simp [hPc₀] at h3
      · have hSep := hMidOther c₁ hc₁_ne
        dsimp only [c₁] at hSep
        rw [show X₁[c.val]'hc₁ = Pc₀ from rfl, hPc₀] at hSep
        simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hSep
        set m₀ : ℝ × ℝ := (((projXY v₀).1 + (projXY v₁).1) / 2, ((projXY v₀).2 + (projXY v₁).2) / 2)
        set m₁ : ℝ × ℝ := (((projXY v₁).1 + (projXY v₂).1) / 2, ((projXY v₁).2 + (projXY v₂).2) / 2)
        have hSep' : 2 * δ₀ < ‖m₀ - m₁‖ := hSep
        have hmid0_eq : mid0 (X₁.getD c.val []) = m₀ := by
          rw [hgetD_c, hPc₀]
          rfl
        by_cases hm₀ : m₀ ∈ T2D
        · have hs_c : s c.val = 1 := by
            simp only [s, hci, ↓reduceIte, hmid0_eq, hm₀]
          rw [hY₁_c, hs_c, hPc₀]
          change m₁ ∉ T2D
          intro hm₁
          have hle : ‖m₀ - m₁‖ ≤ δ₀ := hDiam m₀ hm₀ m₁ hm₁
          linarith
        · have hs_c : s c.val = 0 := by
            simp only [s, hci, ↓reduceIte, hmid0_eq, hm₀]
          rw [hY₁_c, hs_c, hPc₀]
          exact hm₀
  exact ⟨s, iY, hiY_val, hs_i, hs_lt, hCh₁, hCh₂,
    ⟨hRegY₁, hRegY₂, by simp, hDet, ⟨hlenY, hOtherY, hY₁_i, hY₂_i⟩, hIntY, hDisjY, hMidY⟩⟩

