import ChallengeDeps
import Mathlib
import Submission.RasmussenObstruction.Part03
import Submission.RasmussenObstruction.Part04

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem cyclic_shift_to_cyclic_event_sync (polys₁ polys₂ : List (List R3))
    (hReg₁ : IsRegularPolygonalLink polys₁)
    (hReg₂ : IsRegularPolygonalLink polys₂)
    (hlen : polys₁.length = polys₂.length)
    (i : Fin polys₁.length)
    (hOther : ∀ j : Fin polys₁.length, j ≠ i →
      polys₁[j.val]'j.isLt = polys₂[j.val]'(hlen ▸ j.isLt))
    (hShift : CyclicShiftStep (polys₁[i.val]'i.isLt) (polys₂[i.val]'(hlen ▸ i.isLt))) :
    CyclicEventExtractionSync polys₁ polys₂ :=
by
  
  
  
  have cdecide_true : ∀ {P : Prop} (h : P), @decide P (Classical.propDecidable P) = true := by
    intro P h
    exact @decide_eq_true P (Classical.propDecidable P) h

  have cdecide_false : ∀ {P : Prop} (h : ¬ P), @decide P (Classical.propDecidable P) = false := by
    intro P h
    exact @decide_eq_false P (Classical.propDecidable P) h

  have h_getD : ∀ {α : Type} (xs : List α) (idx : ℕ) (d : α) (h : idx < xs.length),
      xs.getD idx d = xs[idx]'h := by
    intro α xs idx d h
    simp [List.getD, List.getElem?_eq_getElem h]

  have h_getElem_congr : ∀ {α : Type} (xs : List α) (a b : ℕ)
      (ha : a < xs.length) (hb : b < xs.length), a = b → xs[a]'ha = xs[b]'hb := by
    intro α xs a b _ _ hab
    subst hab
    rfl

  have perm_flatMap_of_perm : ∀ {α β : Type} {l₁ l₂ : List α} (f : α → List β),
      l₁.Perm l₂ → (l₁.flatMap f).Perm (l₂.flatMap f) := by
    intro α β l₁ l₂ f hp
    induction hp with
    | nil => exact List.Perm.nil
    | cons x _ ih =>
        simpa only [List.flatMap_cons] using ih.append_left (f x)
    | swap x y l =>
        simp only [List.flatMap_cons, ← List.append_assoc]
        exact List.perm_append_comm.append_right (l.flatMap f)
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

  
  
  
  let P₁ : List R3 := polys₁[i.val]'i.isLt
  let P₂ : List R3 := polys₂[i.val]'(hlen ▸ i.isLt)
  have hSimple₁ : IsSimplePoly P₁ := hReg₁.1.2.1 P₁ (List.getElem_mem i.isLt)
  let L : ℕ := P₁.length
  have hL3 : 3 ≤ L := hSimple₁.1
  have hL1 : 1 ≤ L := by omega
  have hL_pos : 0 < L := by omega

  rcases hShift with ⟨v_hd, vs, hP₁_eq, hP₂_eq⟩
  change P₁ = v_hd :: vs at hP₁_eq
  change P₂ = vs ++ [v_hd] at hP₂_eq
  let m_vs : ℕ := vs.length
  have hL_vs : L = m_vs + 1 := by
    dsimp [L, m_vs]
    rw [hP₁_eq]
    simp
  have hP₂_len : P₂.length = L := by
    rw [hP₂_eq, hL_vs]
    simp [m_vs]

  have hVertShift : ∀ k < L, P₂.getD k 0 = P₁.getD ((k + 1) % L) 0 := by
    intro k hk
    have hk₂ : k < P₂.length := by rw [hP₂_len]; exact hk
    have hk₁_mod : (k + 1) % L < P₁.length := Nat.mod_lt _ hL_pos
    rw [h_getD P₂ k 0 hk₂, h_getD P₁ ((k + 1) % L) 0 hk₁_mod]
    by_cases hkm : k < m_vs
    · have hk1_lt : k + 1 < L := by omega
      have hmod : (k + 1) % L = k + 1 := Nat.mod_eq_of_lt hk1_lt
      have h_lhs : P₂[k]'hk₂ = vs[k]'hkm := by
        simp only [P₂, hP₂_eq]
        exact List.getElem_append_left hkm
      have h_rhs : P₁[(k + 1) % L]'hk₁_mod = vs[k]'hkm := by
        have h_congr : P₁[(k + 1) % L]'hk₁_mod = P₁[k + 1]'hk1_lt :=
          h_getElem_congr P₁ _ _ _ _ hmod
        rw [h_congr]
        simp only [P₁, hP₁_eq, List.getElem_cons_succ]
      rw [h_lhs, h_rhs]
    · have hk_eq : k = m_vs := by omega
      have hmod : (k + 1) % L = 0 := by
        rw [hk_eq, hL_vs, Nat.mod_self]
      have h_lhs : P₂[k]'hk₂ = v_hd := by
        have h_congr : P₂[k]'hk₂ = P₂[m_vs]'(by rw [hP₂_len]; omega) :=
          h_getElem_congr P₂ _ _ _ _ hk_eq
        rw [h_congr]
        simp only [P₂, hP₂_eq]
        rw [List.getElem_append_right (le_rfl : vs.length ≤ m_vs)]
        simp [m_vs]
      have h_rhs : P₁[(k + 1) % L]'hk₁_mod = v_hd := by
        have h_congr : P₁[(k + 1) % L]'hk₁_mod = P₁[0]'hL_pos :=
          h_getElem_congr P₁ _ _ _ _ hmod
        rw [h_congr]
        simp only [P₁, hP₁_eq, List.getElem_cons_zero]
      rw [h_lhs, h_rhs]

  have hPermPoly : (polyEdges2D P₂).Perm (polyEdges2D P₁) := by
    let e₁ : ℕ → (ℝ × ℝ) × (ℝ × ℝ) := fun k =>
      (projXY (P₁.getD k 0), projXY (P₁.getD ((k + 1) % L) 0))
    have h_p1 : polyEdges2D P₁ = (List.range L).map e₁ := rfl
    have h_p2 : polyEdges2D P₂ = ((List.range L).map (fun k => (k + 1) % L)).map e₁ := by
      unfold polyEdges2D
      rw [hP₂_len, List.map_map]
      apply List.map_congr_left
      intro k hk
      have hk_lt : k < L := List.mem_range.mp hk
      have hk1_lt : (k + 1) % L < L := Nat.mod_lt _ hL_pos
      dsimp only [Function.comp, e₁]
      rw [hVertShift k hk_lt, hVertShift ((k + 1) % L) hk1_lt]
    have h_idx_perm : ((List.range L).map (fun k => (k + 1) % L)).Perm (List.range L) := by
      rw [hL_vs]
      have h_lhs_eq : (List.range (m_vs + 1)).map (fun k => (k + 1) % (m_vs + 1)) =
          (List.range m_vs).map Nat.succ ++ [0] := by
        rw [List.range_succ, List.map_append, List.map_singleton, Nat.mod_self]
        congr 1
        apply List.map_congr_left
        intro k hk
        exact Nat.mod_eq_of_lt (Nat.succ_lt_succ (List.mem_range.mp hk))
      rw [h_lhs_eq, List.range_succ_eq_map]
      exact List.perm_append_comm
    rw [h_p2, h_p1]
    exact h_idx_perm.map e₁

  have hTakeEq : polys₂.take i.val = polys₁.take i.val := by
    apply List.ext_getElem
    · have hi₂ : i.val < polys₂.length := hlen ▸ i.isLt
      simp [Nat.le_of_lt i.isLt, Nat.le_of_lt hi₂]
    · intro k hk₁ hk₂
      have hk_lt_i : k < i.val := by simpa [Nat.le_of_lt i.isLt] using hk₂
      have hk_lt₁ : k < polys₁.length := Nat.lt_trans hk_lt_i i.isLt
      have hne : (⟨k, hk_lt₁⟩ : Fin polys₁.length) ≠ i := by
        intro heq
        have hv : k = i.val := congrArg Fin.val heq
        omega
      simp only [List.getElem_take]
      exact (hOther ⟨k, hk_lt₁⟩ hne).symm

  have hDropEq : polys₂.drop (i.val + 1) = polys₁.drop (i.val + 1) := by
    apply List.ext_getElem
    · simp [hlen]
    · intro k hk₁ hk₂
      have hk_lt₁ : i.val + 1 + k < polys₁.length := by
        simp only [List.length_drop] at hk₂
        omega
      have hne : (⟨i.val + 1 + k, hk_lt₁⟩ : Fin polys₁.length) ≠ i := by
        intro heq
        have hv : i.val + 1 + k = i.val := congrArg Fin.val heq
        omega
      simp only [List.getElem_drop]
      exact (hOther ⟨i.val + 1 + k, hk_lt₁⟩ hne).symm

  have hPermEdges : (linkEdges2D polys₂).Perm (linkEdges2D polys₁) := by
    have hi₂ : i.val < polys₂.length := hlen ▸ i.isLt
    have h_sp₁ : polys₁ = polys₁.take i.val ++ (P₁ :: polys₁.drop (i.val + 1)) := by
      conv_lhs => rw [← List.take_append_drop i.val polys₁]
      rw [List.drop_eq_getElem_cons i.isLt]
    have h_sp₂ : polys₂ = polys₁.take i.val ++ (P₂ :: polys₁.drop (i.val + 1)) := by
      conv_lhs => rw [← List.take_append_drop i.val polys₂]
      rw [List.drop_eq_getElem_cons hi₂, hTakeEq, hDropEq]
    change (polys₂.flatMap polyEdges2D).Perm (polys₁.flatMap polyEdges2D)
    conv_lhs => rw [h_sp₂]
    conv_rhs => rw [h_sp₁]
    simp only [List.flatMap_append, List.flatMap_cons]
    exact (hPermPoly.append_right _).append_left _

  have hRayEq : ∀ pt : ℝ × ℝ, rayColor polys₂ pt = rayColor polys₁ pt := by
    intro pt
    unfold rayColor
    rw [(hPermEdges.filter (fun e => rayEdgeCross e.1 e.2 pt)).length_eq]

  have hGermEq : ∀ x₀ w : ℝ × ℝ, rayGermColor polys₂ x₀ w = rayGermColor polys₁ x₀ w := by
    have hRayFun : rayColor polys₂ = rayColor polys₁ := funext hRayEq
    intro x₀ w
    unfold rayGermColor
    rw [hRayFun]

  
  
  
  let cyclicFwdEdge : ℕ → ℕ → ℕ := fun c k =>
    if c = i.val ∧ k < L then (k + 1) % L else k
  let cyclicBwdEdge : ℕ → ℕ → ℕ := fun c k =>
    if c = i.val ∧ k < L then (k + L - 1) % L else k

  have hBwdFwd : ∀ c k : ℕ, cyclicBwdEdge c (cyclicFwdEdge c k) = k := by
    intro c k
    dsimp only [cyclicFwdEdge, cyclicBwdEdge]
    by_cases hck : c = i.val ∧ k < L
    · rw [if_pos hck]
      have hmod_lt : (k + 1) % L < L := Nat.mod_lt _ hL_pos
      rw [if_pos ⟨hck.1, hmod_lt⟩]
      by_cases hk1 : k + 1 < L
      · rw [Nat.mod_eq_of_lt hk1]
        have h_add : k + 1 + L - 1 = k + L := by omega
        rw [h_add, Nat.add_mod_right, Nat.mod_eq_of_lt hck.2]
      · have hk_eq : k + 1 = L := by omega
        have hL_sub : L - 1 < L := Nat.sub_lt hL_pos Nat.zero_lt_one
        rw [hk_eq, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt hL_sub]
        omega
    · rw [if_neg hck, if_neg hck]

  have hFwdBwd : ∀ c k : ℕ, cyclicFwdEdge c (cyclicBwdEdge c k) = k := by
    intro c k
    dsimp only [cyclicFwdEdge, cyclicBwdEdge]
    by_cases hck : c = i.val ∧ k < L
    · rw [if_pos hck]
      have hmod_lt : (k + L - 1) % L < L := Nat.mod_lt _ hL_pos
      rw [if_pos ⟨hck.1, hmod_lt⟩]
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · have hL_sub : L - 1 < L := Nat.sub_lt hL_pos Nat.zero_lt_one
        rw [Nat.zero_add, Nat.mod_eq_of_lt hL_sub, Nat.sub_add_cancel hL1, Nat.mod_self]
      · have hk_sub_lt : k - 1 < L := Nat.lt_of_le_of_lt (Nat.sub_le k 1) hck.2
        have h_sub : k + L - 1 = (k - 1) + L := by omega
        rw [h_sub, Nat.add_mod_right, Nat.mod_eq_of_lt hk_sub_lt,
            Nat.sub_add_cancel hk_pos, Nat.mod_eq_of_lt hck.2]
    · rw [if_neg hck, if_neg hck]

  let mapCr₁ : RawPolyCrossing → RawPolyCrossing := fun cr =>
    { cr with kU := cyclicFwdEdge cr.cU cr.kU, kO := cyclicFwdEdge cr.cO cr.kO }
  let mapCr₂ : RawPolyCrossing → RawPolyCrossing := fun cr =>
    { cr with kU := cyclicBwdEdge cr.cU cr.kU, kO := cyclicBwdEdge cr.cO cr.kO }

  have hMap21 : ∀ cr : RawPolyCrossing, mapCr₂ (mapCr₁ cr) = cr := by
    intro cr
    cases cr
    dsimp only [mapCr₁, mapCr₂]
    rw [hBwdFwd, hBwdFwd]

  have hMap12 : ∀ cr : RawPolyCrossing, mapCr₁ (mapCr₂ cr) = cr := by
    intro cr
    cases cr
    dsimp only [mapCr₁, mapCr₂]
    rw [hFwdBwd, hFwdBwd]

  have hInj_mapCr₁ : Function.Injective mapCr₁ := by
    intro a b hab
    rw [← hMap21 a, hab, hMap21 b]

  let edgePairFromPts (cU kU cO kO : ℕ) (p1 p2 q1 q2 : R3) : Option RawPolyCrossing :=
    let a1 := projXY p1
    let a2 := projXY p2
    let b1 := projXY q1
    let b2 := projXY q2
    let dx1 := a2.1 - a1.1
    let dy1 := a2.2 - a1.2
    let dx2 := b2.1 - b1.1
    let dy2 := b2.2 - b1.2
    let det := dx1 * dy2 - dy1 * dx2
    if @decide (det = 0) (Classical.propDecidable _) then none
    else
      let rx := b1.1 - a1.1
      let ry := b1.2 - a1.2
      let s := (rx * dy2 - ry * dx2) / det
      let t := (rx * dy1 - ry * dx1) / det
      let zU := projZ p1 + s * (projZ p2 - projZ p1)
      let zO := projZ q1 + t * (projZ q2 - projZ q1)
      if @decide (0 < s ∧ s < 1 ∧ 0 < t ∧ t < 1 ∧ zU < zO) (Classical.propDecidable _) then
        let detOU := dx2 * dy1 - dy2 * dx1
        some {
          cU := cU, kU := kU, sU := s,
          cO := cO, kO := kO, sO := t,
          pt := (a1.1 + s * dx1, a1.2 + s * dy1),
          du := (dx1, dy1),
          doVec := (dx2, dy2),
          isPos := @decide (0 < detOU) (Classical.propDecidable _)
        }
      else none

  have hOptUnpack : ∀ (polys : List (List R3)) (cU kU cO kO : ℕ) (cr : RawPolyCrossing),
      edgePairCrossingOpt polys cU kU cO kO = some cr →
      cr.cU = cU ∧ cr.kU = kU ∧ cr.cO = cO ∧ cr.kO = kO ∧
      0 < cr.sU ∧ cr.sU < 1 ∧ 0 < cr.sO ∧ cr.sO < 1 := by
    intro polys cU kU cO kO cr h_opt
    change edgePairFromPts cU kU cO kO
      ((polys.getD cU []).getD kU 0)
      ((polys.getD cU []).getD ((kU + 1) % (polys.getD cU []).length) 0)
      ((polys.getD cO []).getD kO 0)
      ((polys.getD cO []).getD ((kO + 1) % (polys.getD cO []).length) 0) = some cr at h_opt
    dsimp only [edgePairFromPts] at h_opt
    split_ifs at h_opt with hdet hcond
    have h_eq := (Option.some.inj h_opt).symm
    have hc := @of_decide_eq_true _ (Classical.propDecidable _) hcond
    subst h_eq
    exact ⟨rfl, rfl, rfl, rfl, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩

  have hRawCatalog : ∀ (polys : List (List R3)),
      (rawPolyCrossings polys).Nodup ∧
      ∀ cr : RawPolyCrossing,
        cr ∈ rawPolyCrossings polys ↔
          (cr.cU < polys.length ∧
           cr.kU < (polys.getD cr.cU []).length ∧
           cr.cO < polys.length ∧
           cr.kO < (polys.getD cr.cO []).length ∧
           edgePairCrossingOpt polys cr.cU cr.kU cr.cO cr.kO = some cr) := by
    intro polys
    let f4 := fun cU kU cO kO => edgePairCrossingOpt polys cU kU cO kO
    let f3 := fun cU kU cO => (List.range (polys.getD cO []).length).filterMap (f4 cU kU cO)
    let f2 := fun cU kU => (List.range polys.length).flatMap (f3 cU kU)
    let f1 := fun cU => (List.range (polys.getD cU []).length).flatMap (f2 cU)
    let unsorted := (List.range polys.length).flatMap f1
    have h_f3_tag : ∀ cU kU cO cr, cr ∈ f3 cU kU cO →
        cr.cU = cU ∧ cr.kU = kU ∧ cr.cO = cO := by
      intro cU kU cO cr hmem
      rcases List.mem_filterMap.mp hmem with ⟨kO, _, hopt⟩
      obtain ⟨h1, h2, h3, _⟩ := hOptUnpack polys cU kU cO kO cr hopt
      exact ⟨h1, h2, h3⟩
    have h_f2_tag : ∀ cU kU cr, cr ∈ f2 cU kU → cr.cU = cU ∧ cr.kU = kU := by
      intro cU kU cr hmem
      rcases List.mem_flatMap.mp hmem with ⟨cO, _, h3⟩
      obtain ⟨h1, h2, _⟩ := h_f3_tag cU kU cO cr h3
      exact ⟨h1, h2⟩
    have h_f1_tag : ∀ cU cr, cr ∈ f1 cU → cr.cU = cU := by
      intro cU cr hmem
      rcases List.mem_flatMap.mp hmem with ⟨kU, _, h2⟩
      exact (h_f2_tag cU kU cr h2).1
    have h_f3_nodup : ∀ cU kU cO, (f3 cU kU cO).Nodup := by
      intro cU kU cO
      apply (List.nodup_range).filterMap
      intro a b cr ha hb
      have h_a := (hOptUnpack polys cU kU cO a cr ha).2.2.2.1
      have h_b := (hOptUnpack polys cU kU cO b cr hb).2.2.2.1
      exact h_a.symm.trans h_b
    have h_f2_nodup : ∀ cU kU, (f2 cU kU).Nodup := by
      intro cU kU
      refine List.nodup_flatMap.mpr ⟨fun cO _ => h_f3_nodup cU kU cO, ?_⟩
      apply (List.nodup_range).pairwise_of_forall_ne
      intro x _ y _ hne cr hx hy
      exact hne ((h_f3_tag cU kU x cr hx).2.2.symm.trans (h_f3_tag cU kU y cr hy).2.2)
    have h_f1_nodup : ∀ cU, (f1 cU).Nodup := by
      intro cU
      refine List.nodup_flatMap.mpr ⟨fun kU _ => h_f2_nodup cU kU, ?_⟩
      apply (List.nodup_range).pairwise_of_forall_ne
      intro x _ y _ hne cr hx hy
      exact hne ((h_f2_tag cU x cr hx).2.symm.trans (h_f2_tag cU y cr hy).2)
    have h_unsorted_nodup : unsorted.Nodup := by
      refine List.nodup_flatMap.mpr ⟨fun cU _ => h_f1_nodup cU, ?_⟩
      apply (List.nodup_range).pairwise_of_forall_ne
      intro x _ y _ hne cr hx hy
      exact hne ((h_f1_tag x cr hx).symm.trans (h_f1_tag y cr hy))
    refine ⟨(List.mergeSort_perm unsorted rawCrossingLe).nodup_iff.mpr h_unsorted_nodup, ?_⟩
    intro cr
    unfold rawPolyCrossings
    rw [List.mem_mergeSort]
    constructor
    · intro hmem
      rcases List.mem_flatMap.mp hmem with ⟨cU, hcU, h1⟩
      rcases List.mem_flatMap.mp h1 with ⟨kU, hkU, h2⟩
      rcases List.mem_flatMap.mp h2 with ⟨cO, hcO, h3⟩
      rcases List.mem_filterMap.mp h3 with ⟨kO, hkO, hopt⟩
      obtain ⟨ecU, ekU, ecO, ekO, _⟩ := hOptUnpack polys cU kU cO kO cr hopt
      subst ecU; subst ekU; subst ecO; subst ekO
      exact ⟨List.mem_range.mp hcU, List.mem_range.mp hkU,
             List.mem_range.mp hcO, List.mem_range.mp hkO, hopt⟩
    · rintro ⟨hcU, hkU, hcO, hkO, hopt⟩
      exact List.mem_flatMap.mpr ⟨cr.cU, List.mem_range.mpr hcU,
        List.mem_flatMap.mpr ⟨cr.kU, List.mem_range.mpr hkU,
          List.mem_flatMap.mpr ⟨cr.cO, List.mem_range.mpr hcO,
            List.mem_filterMap.mpr ⟨cr.kO, List.mem_range.mpr hkO, hopt⟩⟩⟩⟩

  have hCompOtherEq : ∀ c < polys₁.length, c ≠ i.val →
      polys₂.getD c [] = polys₁.getD c [] := by
    intro c hc hne
    have hc₂ : c < polys₂.length := hlen ▸ hc
    have hfin_ne : (⟨c, hc⟩ : Fin polys₁.length) ≠ i := fun h => hne (congrArg Fin.val h)
    rw [h_getD polys₂ c [] hc₂, h_getD polys₁ c [] hc]
    exact (hOther ⟨c, hc⟩ hfin_ne).symm

  have hCompLenEq : ∀ c < polys₁.length,
      (polys₂.getD c []).length = (polys₁.getD c []).length := by
    intro c hc
    by_cases hci : c = i.val
    · subst hci
      have hi₂ : i.val < polys₂.length := hlen ▸ i.isLt
      rw [h_getD polys₂ i.val [] hi₂, h_getD polys₁ i.val [] i.isLt]
      exact hP₂_len
    · rw [hCompOtherEq c hc hci]

  have hEdgePtsEq : ∀ c < polys₁.length, ∀ k₂ < (polys₂.getD c []).length,
      let k₁ := cyclicFwdEdge c k₂
      k₁ < (polys₁.getD c []).length ∧
      (polys₂.getD c []).getD k₂ 0 = (polys₁.getD c []).getD k₁ 0 ∧
      (polys₂.getD c []).getD ((k₂ + 1) % (polys₂.getD c []).length) 0 =
        (polys₁.getD c []).getD ((k₁ + 1) % (polys₁.getD c []).length) 0 := by
    intro c hc k₂ hk₂
    dsimp only
    by_cases hci : c = i.val
    · subst hci
      have hi₂ : i.val < polys₂.length := hlen ▸ i.isLt
      have hget₁ : polys₁.getD i.val [] = P₁ := h_getD polys₁ i.val [] i.isLt
      have hget₂ : polys₂.getD i.val [] = P₂ := h_getD polys₂ i.val [] hi₂
      rw [hget₂] at hk₂
      rw [hget₁, hget₂]
      have hk₂_L : k₂ < L := by rw [← hP₂_len]; exact hk₂
      have hfwd_eq : cyclicFwdEdge i.val k₂ = (k₂ + 1) % L := by
        dsimp only [cyclicFwdEdge]
        rw [if_pos ⟨rfl, hk₂_L⟩]
      rw [hfwd_eq, hP₂_len]
      have hk₁_L : (k₂ + 1) % L < L := Nat.mod_lt _ hL_pos
      exact ⟨hk₁_L, hVertShift k₂ hk₂_L, hVertShift ((k₂ + 1) % L) hk₁_L⟩
    · have hfwd_eq : cyclicFwdEdge c k₂ = k₂ := by
        dsimp only [cyclicFwdEdge]
        rw [if_neg (fun h => hci h.1)]
      rw [hCompOtherEq c hc hci] at hk₂
      rw [hfwd_eq, hCompOtherEq c hc hci]
      exact ⟨hk₂, rfl, rfl⟩

  have hFromPtsCov : ∀ (cU kU₁ kU₂ cO kO₁ kO₂ : ℕ) (p1 p2 q1 q2 : R3),
      kU₂ = cyclicBwdEdge cU kU₁ → kO₂ = cyclicBwdEdge cO kO₁ →
      edgePairFromPts cU kU₂ cO kO₂ p1 p2 q1 q2 =
        (edgePairFromPts cU kU₁ cO kO₁ p1 p2 q1 q2).map mapCr₂ := by
    intro cU kU₁ kU₂ cO kO₁ kO₂ p1 p2 q1 q2 hkU hkO
    subst hkU; subst hkO
    dsimp only [edgePairFromPts]
    split_ifs <;> rfl

  have hOptCov : ∀ cU < polys₁.length, ∀ kU₂ < (polys₂.getD cU []).length,
      ∀ cO < polys₁.length, ∀ kO₂ < (polys₂.getD cO []).length,
      edgePairCrossingOpt polys₂ cU kU₂ cO kO₂ =
        (edgePairCrossingOpt polys₁ cU (cyclicFwdEdge cU kU₂) cO (cyclicFwdEdge cO kO₂)).map mapCr₂ := by
    intro cU hcU kU₂ hkU₂ cO hcO kO₂ hkO₂
    obtain ⟨_, hp1, hp2⟩ := hEdgePtsEq cU hcU kU₂ hkU₂
    obtain ⟨_, hq1, hq2⟩ := hEdgePtsEq cO hcO kO₂ hkO₂
    change edgePairFromPts cU kU₂ cO kO₂
      ((polys₂.getD cU []).getD kU₂ 0)
      ((polys₂.getD cU []).getD ((kU₂ + 1) % (polys₂.getD cU []).length) 0)
      ((polys₂.getD cO []).getD kO₂ 0)
      ((polys₂.getD cO []).getD ((kO₂ + 1) % (polys₂.getD cO []).length) 0) =
      (edgePairFromPts cU (cyclicFwdEdge cU kU₂) cO (cyclicFwdEdge cO kO₂)
        ((polys₁.getD cU []).getD (cyclicFwdEdge cU kU₂) 0)
        ((polys₁.getD cU []).getD ((cyclicFwdEdge cU kU₂ + 1) % (polys₁.getD cU []).length) 0)
        ((polys₁.getD cO []).getD (cyclicFwdEdge cO kO₂) 0)
        ((polys₁.getD cO []).getD ((cyclicFwdEdge cO kO₂ + 1) % (polys₁.getD cO []).length) 0)).map mapCr₂
    rw [hp1, hp2, hq1, hq2]
    exact hFromPtsCov cU (cyclicFwdEdge cU kU₂) kU₂ cO (cyclicFwdEdge cO kO₂) kO₂ _ _ _ _
      (hBwdFwd cU kU₂).symm (hBwdFwd cO kO₂).symm

  let crs₁ := rawPolyCrossings polys₁
  let crs₂ := rawPolyCrossings polys₂
  obtain ⟨hNodup₁, hMem₁⟩ := hRawCatalog polys₁
  obtain ⟨hNodup₂, hMem₂⟩ := hRawCatalog polys₂

  have hBwdBound : ∀ c < polys₁.length, ∀ k₁ < (polys₁.getD c []).length,
      cyclicBwdEdge c k₁ < (polys₂.getD c []).length := by
    intro c hc k₁ hk₁
    rw [hCompLenEq c hc]
    dsimp only [cyclicBwdEdge]
    split_ifs with hck
    · have hget₁ : (polys₁.getD c []).length = L := by
        rw [hck.1, h_getD polys₁ i.val [] i.isLt]
      rw [hget₁]
      exact Nat.mod_lt _ hL_pos
    · exact hk₁

  have hPermCr : (crs₂.map mapCr₁).Perm crs₁ := by
    apply (List.perm_ext_iff_of_nodup (hNodup₂.map hInj_mapCr₁) hNodup₁).mpr
    intro cr₁
    rw [List.mem_map]
    constructor
    · rintro ⟨cr₂, hcr₂_mem, rfl⟩
      obtain ⟨hcU₂, hkU₂, hcO₂, hkO₂, hopt₂⟩ := (hMem₂ cr₂).mp hcr₂_mem
      have hcU₁ : cr₂.cU < polys₁.length := hlen.symm ▸ hcU₂
      have hcO₁ : cr₂.cO < polys₁.length := hlen.symm ▸ hcO₂
      have hkU₁ : cyclicFwdEdge cr₂.cU cr₂.kU < (polys₁.getD cr₂.cU []).length :=
        (hEdgePtsEq cr₂.cU hcU₁ cr₂.kU hkU₂).1
      have hkO₁ : cyclicFwdEdge cr₂.cO cr₂.kO < (polys₁.getD cr₂.cO []).length :=
        (hEdgePtsEq cr₂.cO hcO₁ cr₂.kO hkO₂).1
      rw [hOptCov cr₂.cU hcU₁ cr₂.kU hkU₂ cr₂.cO hcO₁ cr₂.kO hkO₂] at hopt₂
      rcases h_opt₁ : edgePairCrossingOpt polys₁ cr₂.cU (cyclicFwdEdge cr₂.cU cr₂.kU)
          cr₂.cO (cyclicFwdEdge cr₂.cO cr₂.kO) with _ | z
      · rw [h_opt₁] at hopt₂; simp at hopt₂
      · rw [h_opt₁, Option.map_some, Option.some.injEq] at hopt₂
        have hz_eq : mapCr₁ cr₂ = z := by rw [← hopt₂, hMap12]
        rw [hz_eq]
        have h_z_mem : z ∈ crs₁ := by
          obtain ⟨ecU, ekU, ecO, ekO, _⟩ := hOptUnpack polys₁ _ _ _ _ z h_opt₁
          apply (hMem₁ z).mpr
          rw [ecU, ekU, ecO, ekO]
          exact ⟨hcU₁, hkU₁, hcO₁, hkO₁, h_opt₁⟩
        exact h_z_mem
    · intro hcr₁_mem
      obtain ⟨hcU₁, hkU₁, hcO₁, hkO₁, hopt₁⟩ := (hMem₁ cr₁).mp hcr₁_mem
      let cr₂ := mapCr₂ cr₁
      refine ⟨cr₂, ?_, hMap12 cr₁⟩
      apply (hMem₂ cr₂).mpr
      have hcU₂ : cr₁.cU < polys₂.length := hlen ▸ hcU₁
      have hcO₂ : cr₁.cO < polys₂.length := hlen ▸ hcO₁
      have hkU₂ : cyclicBwdEdge cr₁.cU cr₁.kU < (polys₂.getD cr₁.cU []).length :=
        hBwdBound cr₁.cU hcU₁ cr₁.kU hkU₁
      have hkO₂ : cyclicBwdEdge cr₁.cO cr₁.kO < (polys₂.getD cr₁.cO []).length :=
        hBwdBound cr₁.cO hcO₁ cr₁.kO hkO₁
      refine ⟨hcU₂, hkU₂, hcO₂, hkO₂, ?_⟩
      change edgePairCrossingOpt polys₂ cr₁.cU (cyclicBwdEdge cr₁.cU cr₁.kU)
        cr₁.cO (cyclicBwdEdge cr₁.cO cr₁.kO) = some (mapCr₂ cr₁)
      rw [hOptCov cr₁.cU hcU₁ _ hkU₂ cr₁.cO hcO₁ _ hkO₂, hFwdBwd, hFwdBwd, hopt₁]
      rfl

  have h_cr : crs₂.length = crs₁.length := by
    simpa using hPermCr.length_eq

  have hCrLookup : ∀ r : Fin crs₁.length,
      ∃ idx : Fin crs₁.length,
        crs₁[idx.val]'idx.isLt =
          mapCr₁ (crs₂[r.val]'(Nat.lt_of_lt_of_eq r.isLt h_cr.symm)) := by
    intro r
    let cr₂ := crs₂[r.val]'(Nat.lt_of_lt_of_eq r.isLt h_cr.symm)
    have h_in_map : mapCr₁ cr₂ ∈ crs₂.map mapCr₁ :=
      List.mem_map_of_mem (List.getElem_mem _)
    have h_in₁ : mapCr₁ cr₂ ∈ crs₁ := hPermCr.mem_iff.mp h_in_map
    obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp h_in₁
    exact ⟨⟨idx, hidx⟩, heq⟩

  let f_cr : Fin crs₁.length → Fin crs₁.length := fun r => Classical.choose (hCrLookup r)
  have hf_cr_spec : ∀ r : Fin crs₁.length,
      crs₁[(f_cr r).val]'(f_cr r).isLt =
        mapCr₁ (crs₂[r.val]'(Nat.lt_of_lt_of_eq r.isLt h_cr.symm)) :=
    fun r => Classical.choose_spec (hCrLookup r)

  have hf_cr_inj : Function.Injective f_cr := by
    intro r₁ r₂ heq
    have h₁ := hf_cr_spec r₁
    have h₂ := hf_cr_spec r₂
    rw [heq] at h₁
    have h_map_eq := h₁.symm.trans h₂
    have h_cr₂_eq := hInj_mapCr₁ h_map_eq
    have hv : r₁.val = r₂.val := (hNodup₂.getElem_inj_iff).mp h_cr₂_eq
    exact Fin.ext hv

  let σ_cr : Equiv.Perm (Fin crs₁.length) :=
    Equiv.ofBijective f_cr (Finite.injective_iff_bijective.mp hf_cr_inj)

  have hCrRec : ∀ r : Fin crs₁.length,
      crs₂[r.val]'(Nat.lt_of_lt_of_eq r.isLt h_cr.symm) =
        mapCr₂ (crs₁[(σ_cr r).val]'(σ_cr r).isLt) := by
    intro r
    have h := hf_cr_spec r
    change crs₁[(σ_cr r).val]'(σ_cr r).isLt = _ at h
    rw [h, hMap21]

  have hCrBlock : ∀ r : Fin crs₁.length,
      let cr₂ := crs₂[r.val]'(Nat.lt_of_lt_of_eq r.isLt h_cr.symm)
      let cr₁ := crs₁[(σ_cr r).val]'(σ_cr r).isLt
      cr₂.isPos = cr₁.isPos ∧
      CrossingCornerBlock polys₂ cr₂ = CrossingCornerBlock polys₁ cr₁ := by
    intro r
    dsimp only
    rw [hCrRec r]
    refine ⟨rfl, ?_⟩
    simp only [CrossingCornerBlock, mapCr₂, hGermEq]

  
  
  
  have hPairwiseEvents : ∀ (polys : List (List R3)), IsRegularPolygonalLink polys →
      ∀ c < polys.length,
        List.Pairwise (fun e₁ e₂ => e₁.1 < e₂.1)
          (compCrossingEvents (rawPolyCrossings polys) c) := by
    intro polys hReg c hc
    let evs := compCrossingEvents (rawPolyCrossings polys) c
    have hSub := (regular_link_crossings_and_subarcs polys hReg).2 ⟨c, hc⟩
    have hAdj : ∀ u : ℕ, ∀ hu1 : u + 1 < evs.length,
        (evs[u]'(Nat.lt_of_succ_lt hu1)).1 < (evs[u + 1]'hu1).1 := by
      intro u hu1
      have h := (hSub ⟨u, Nat.lt_of_succ_lt hu1⟩).2.1
      dsimp only at h
      rw [dif_pos hu1] at h
      exact h
    have hMono : ∀ (u v : ℕ) (huv : u < v) (hv : v < evs.length),
        (evs[u]'(Nat.lt_trans huv hv)).1 < (evs[v]'hv).1 := by
      intro u v huv
      induction v with
      | zero => omega
      | succ v ih =>
          intro hv1
          rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ huv) with rfl | hlt
          · exact hAdj u hv1
          · exact lt_trans (ih hlt (Nat.lt_of_succ_lt hv1)) (hAdj v hv1)
    exact List.pairwise_iff_getElem.mpr (fun u v _ hv huv => hMono u v huv hv)

  have hSort₁ := hPairwiseEvents polys₁ hReg₁
  have hSort₂ : ∀ c < polys₁.length,
      List.Pairwise (fun e₁ e₂ => e₁.1 < e₂.1) (compCrossingEvents crs₂ c) :=
    fun c hc => hPairwiseEvents polys₂ hReg₂ c (hlen ▸ hc)

  have hEqOfLtPerm : ∀ {xs ys : List (ℝ × ℕ × ℕ × ℕ)},
      xs.Perm ys →
      xs.Pairwise (fun a b => a.1 < b.1) →
      ys.Pairwise (fun a b => a.1 < b.1) →
      xs = ys := by
    intro xs ys hp hxs hys
    exact hp.eq_of_pairwise (fun a b _ _ hab hba => False.elim (lt_asymm hab hba)) hxs hys

  let n_cr := crs₁.length
  let emitEv (cr : RawPolyCrossing) (c r_idx : ℕ) : List (ℝ × ℕ × ℕ × ℕ) :=
    (if cr.cU == c then [((cr.kU : ℝ) + cr.sU, r_idx, 0, 2)] else []) ++
    (if cr.cO == c then
      [((cr.kO : ℝ) + cr.sO, r_idx,
        if cr.isPos then 3 else 1,
        if cr.isPos then 1 else 3)]
     else [])

  have hRangeFin : ∀ k : ℕ, List.range k = (List.finRange k).map Fin.val := by
    intro k
    apply List.ext_getElem (by simp)
    intro m _ _; simp

  have hPermOfEq : ∀ {α : Type} {a b : List α}, a = b → a.Perm b := by
    intro α a b h
    subst h
    exact List.Perm.refl _

  have hCompEvPerm : ∀ (crs : List RawPolyCrossing) (c : ℕ),
      (compCrossingEvents crs c).Perm
        ((List.finRange crs.length).flatMap (fun r : Fin crs.length =>
          emitEv (crs[r.val]'r.isLt) c r.val)) := by
    intro crs c
    unfold compCrossingEvents
    dsimp only
    refine (List.mergeSort_perm _ _).trans (hPermOfEq ?_)
    rw [hRangeFin crs.length, List.flatMap_map]
    congr 1
    funext r
    simp [List.getElem?_eq_getElem r.isLt, emitEv]

  have hCompEv₂Perm : ∀ c : ℕ,
      (compCrossingEvents crs₂ c).Perm
        ((List.finRange n_cr).flatMap (fun r₂ : Fin n_cr =>
          emitEv (crs₂[r₂.val]'(Nat.lt_of_lt_of_eq r₂.isLt h_cr.symm)) c r₂.val)) := by
    intro c
    unfold compCrossingEvents
    dsimp only
    refine (List.mergeSort_perm _ _).trans (hPermOfEq ?_)
    have h_rng : List.range crs₂.length = (List.finRange n_cr).map Fin.val := by
      rw [show crs₂.length = n_cr from h_cr]
      exact hRangeFin n_cr
    rw [h_rng, List.flatMap_map]
    congr 1
    funext r₂
    have hr₂ : r₂.val < crs₂.length := Nat.lt_of_lt_of_eq r₂.isLt h_cr.symm
    simp [List.getElem?_eq_getElem hr₂, emitEv]

  have hFinPermσ : ((List.finRange n_cr).map σ_cr).Perm (List.finRange n_cr) := by
    apply (List.perm_ext_iff_of_nodup
      ((List.nodup_finRange n_cr).map σ_cr.injective)
      (List.nodup_finRange n_cr)).mpr
    intro x
    simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
    exact ⟨σ_cr.symm x, σ_cr.apply_symm_apply x⟩

  let mapEvIdx : (ℝ × ℕ × ℕ × ℕ) → (ℝ × ℕ × ℕ × ℕ) := fun ev =>
    (ev.1, if hr : ev.2.1 < n_cr then (σ_cr ⟨ev.2.1, hr⟩).val else ev.2.1, ev.2.2.1, ev.2.2.2)

  have hRotAll : ∀ c < polys₁.length,
      let evs₁ := compCrossingEvents crs₁ c
      let evs₂ := compCrossingEvents crs₂ c
      ∃ rot ≤ evs₁.length,
        evs₂.map (fun ev =>
          (if hr : ev.2.1 < crs₁.length then (σ_cr ⟨ev.2.1, hr⟩).val else ev.2.1,
           ev.2.2.1, ev.2.2.2)) =
        let ports₁ := evs₁.map (fun ev => (ev.2.1, ev.2.2.1, ev.2.2.2))
        ports₁.drop rot ++ ports₁.take rot := by
    intro c hc
    dsimp only
    let evs₁ := compCrossingEvents crs₁ c
    let evs₂ := compCrossingEvents crs₂ c
    have hPwMap₂ : (evs₂.map mapEvIdx).Pairwise (fun a b => a.1 < b.1) := by
      rw [List.pairwise_map]
      exact hSort₂ c hc
    have hMapSnd₂ : (evs₂.map mapEvIdx).map Prod.snd =
        evs₂.map (fun ev =>
          (if hr : ev.2.1 < crs₁.length then (σ_cr ⟨ev.2.1, hr⟩).val else ev.2.1,
           ev.2.2.1, ev.2.2.2)) := by
      rw [List.map_map]
      rfl
    by_cases hci : c = i.val
    · 
      subst hci
      let shiftEvTime : (ℝ × ℕ × ℕ × ℕ) → (ℝ × ℕ × ℕ × ℕ) := fun e =>
        (if @decide (e.1 < 1) (Classical.propDecidable _) then e.1 + ((L : ℝ) - 1) else e.1 - 1,
         e.2)
      have hTimeShift : ∀ k₁ < L, ∀ s : ℝ, 0 < s → s < 1 →
          ((cyclicBwdEdge i.val k₁ : ℝ) + s) =
            (if @decide ((k₁ : ℝ) + s < 1) (Classical.propDecidable _)
             then ((k₁ : ℝ) + s) + ((L : ℝ) - 1)
             else ((k₁ : ℝ) + s) - 1) := by
        intro k₁ hk₁ s hs0 hs1
        have hbwd : cyclicBwdEdge i.val k₁ = (k₁ + L - 1) % L := by
          dsimp only [cyclicBwdEdge]
          rw [if_pos ⟨rfl, hk₁⟩]
        rw [hbwd]
        rcases Nat.eq_zero_or_pos k₁ with rfl | hk₁_pos
        · have h_lt1 : ((0 : ℕ) : ℝ) + s < 1 := by simp [hs1]
          have hL_sub : L - 1 < L := Nat.sub_lt hL_pos Nat.zero_lt_one
          rw [cdecide_true h_lt1]
          simp only [↓reduceIte]
          rw [Nat.zero_add, Nat.mod_eq_of_lt hL_sub, Nat.cast_sub hL1]
          push_cast
          ring
        · have hk₁_ge1 : (1 : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hk₁_pos
          have h_nlt1 : ¬ ((k₁ : ℝ) + s < 1) := by linarith
          have hk_sub_lt : k₁ - 1 < L := Nat.lt_of_le_of_lt (Nat.sub_le k₁ 1) hk₁
          rw [cdecide_false h_nlt1]
          simp only [Bool.false_eq_true, ↓reduceIte]
          have h_sub : k₁ + L - 1 = (k₁ - 1) + L := by omega
          rw [h_sub, Nat.add_mod_right, Nat.mod_eq_of_lt hk_sub_lt, Nat.cast_sub hk₁_pos]
          ring
      have hEmitShift : ∀ r₂ : Fin n_cr,
          (emitEv (crs₂[r₂.val]'(Nat.lt_of_lt_of_eq r₂.isLt h_cr.symm)) i.val r₂.val).map mapEvIdx =
            (emitEv (crs₁[(σ_cr r₂).val]'(σ_cr r₂).isLt) i.val (σ_cr r₂).val).map shiftEvTime := by
        intro r₂
        rw [hCrRec r₂]
        set r₁ := σ_cr r₂
        set cr₁ := crs₁[r₁.val]'r₁.isLt
        have hcr₁_mem : cr₁ ∈ crs₁ := List.getElem_mem r₁.isLt
        obtain ⟨_, hkU_lt, _, hkO_lt, hopt₁⟩ := (hMem₁ cr₁).mp hcr₁_mem
        obtain ⟨_, _, _, _, hsU0, hsU1, hsO0, hsO1⟩ := hOptUnpack polys₁ _ _ _ _ cr₁ hopt₁
        have hget_i : (polys₁.getD i.val []).length = L := by
          rw [h_getD polys₁ i.val [] i.isLt]
        dsimp only [emitEv, mapCr₂]
        rw [List.map_append, List.map_append]
        congr 1
        · by_cases hcU_eq : cr₁.cU = i.val
          · have hcU : (cr₁.cU == i.val) = true := beq_iff_eq.mpr hcU_eq
            have hkU_L : cr₁.kU < L := by rw [← hget_i, ← hcU_eq]; exact hkU_lt
            rw [if_pos hcU, if_pos hcU]
            simp only [List.map_cons, List.map_nil, mapEvIdx, shiftEvTime,
              dif_pos r₂.isLt, Fin.eta]
            rw [hcU_eq, hTimeShift cr₁.kU hkU_L cr₁.sU hsU0 hsU1]
          · have hcU : (cr₁.cU == i.val) = false := beq_eq_false_iff_ne.mpr hcU_eq
            simp only [hcU, Bool.false_eq_true, ↓reduceIte, List.map_nil]
        · by_cases hcO_eq : cr₁.cO = i.val
          · have hcO : (cr₁.cO == i.val) = true := beq_iff_eq.mpr hcO_eq
            have hkO_L : cr₁.kO < L := by rw [← hget_i, ← hcO_eq]; exact hkO_lt
            rw [if_pos hcO, if_pos hcO]
            simp only [List.map_cons, List.map_nil, mapEvIdx, shiftEvTime,
              dif_pos r₂.isLt, Fin.eta]
            rw [hcO_eq, hTimeShift cr₁.kO hkO_L cr₁.sO hsO0 hsO1]
          · have hcO : (cr₁.cO == i.val) = false := beq_eq_false_iff_ne.mpr hcO_eq
            simp only [hcO, Bool.false_eq_true, ↓reduceIte, List.map_nil]
      have hPermShift : (evs₂.map mapEvIdx).Perm (evs₁.map shiftEvTime) := by
        have hp₁ : (evs₂.map mapEvIdx).Perm
            ((List.finRange n_cr).flatMap (fun r₂ : Fin n_cr =>
              (emitEv (crs₂[r₂.val]'(Nat.lt_of_lt_of_eq r₂.isLt h_cr.symm)) i.val r₂.val).map
                mapEvIdx)) := by
          simpa only [List.map_flatMap] using (hCompEv₂Perm i.val).map mapEvIdx
        have h_eq_fn : (List.finRange n_cr).flatMap (fun r₂ : Fin n_cr =>
            (emitEv (crs₂[r₂.val]'(Nat.lt_of_lt_of_eq r₂.isLt h_cr.symm)) i.val r₂.val).map
              mapEvIdx) =
            ((List.finRange n_cr).map σ_cr).flatMap (fun r₁ : Fin n_cr =>
              (emitEv (crs₁[r₁.val]'r₁.isLt) i.val r₁.val).map shiftEvTime) := by
          rw [List.flatMap_map]
          congr 1
          funext r₂
          exact hEmitShift r₂
        have hp₂ : (((List.finRange n_cr).map σ_cr).flatMap (fun r₁ : Fin n_cr =>
            (emitEv (crs₁[r₁.val]'r₁.isLt) i.val r₁.val).map shiftEvTime)).Perm
            ((List.finRange n_cr).flatMap (fun r₁ : Fin n_cr =>
              (emitEv (crs₁[r₁.val]'r₁.isLt) i.val r₁.val).map shiftEvTime)) :=
          perm_flatMap_of_perm _ hFinPermσ
        have hp₃ : ((List.finRange n_cr).flatMap (fun r₁ : Fin n_cr =>
            (emitEv (crs₁[r₁.val]'r₁.isLt) i.val r₁.val).map shiftEvTime)).Perm
            (evs₁.map shiftEvTime) := by
          rw [← List.map_flatMap]
          exact ((hCompEvPerm crs₁ i.val).symm).map shiftEvTime
        rw [h_eq_fn] at hp₁
        exact hp₁.trans (hp₂.trans hp₃)
      have hEv₁Bounds : ∀ e ∈ evs₁, 0 < e.1 ∧ e.1 < (L : ℝ) := by
        intro e he
        have he_raw : e ∈ (List.finRange n_cr).flatMap (fun r₁ : Fin n_cr =>
            emitEv (crs₁[r₁.val]'r₁.isLt) i.val r₁.val) :=
          (hCompEvPerm crs₁ i.val).mem_iff.mp he
        rcases List.mem_flatMap.mp he_raw with ⟨r₁, _, he_emit⟩
        set cr₁ := crs₁[r₁.val]'r₁.isLt
        obtain ⟨_, hkU_lt, _, hkO_lt, hopt₁⟩ := (hMem₁ cr₁).mp (List.getElem_mem r₁.isLt)
        obtain ⟨_, _, _, _, hsU0, hsU1, hsO0, hsO1⟩ := hOptUnpack polys₁ _ _ _ _ cr₁ hopt₁
        have hget_i : (polys₁.getD i.val []).length = L := by
          rw [h_getD polys₁ i.val [] i.isLt]
        dsimp only [emitEv] at he_emit
        rcases List.mem_append.mp he_emit with heU | heO
        · by_cases hcU : (cr₁.cU == i.val) = true
          · rw [if_pos hcU, List.mem_singleton] at heU
            have hcU_eq : cr₁.cU = i.val := beq_iff_eq.mp hcU
            have hkU_L : cr₁.kU < L := by rw [← hget_i, ← hcU_eq]; exact hkU_lt
            have hkU_le : (cr₁.kU : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast hkU_L
            have hkU0 : (0 : ℝ) ≤ (cr₁.kU : ℝ) := Nat.cast_nonneg _
            rw [heU]
            exact ⟨by dsimp; linarith, by dsimp; linarith⟩
          · rw [if_neg hcU] at heU
            simp at heU
        · by_cases hcO : (cr₁.cO == i.val) = true
          · rw [if_pos hcO, List.mem_singleton] at heO
            have hcO_eq : cr₁.cO = i.val := beq_iff_eq.mp hcO
            have hkO_L : cr₁.kO < L := by rw [← hget_i, ← hcO_eq]; exact hkO_lt
            have hkO_le : (cr₁.kO : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast hkO_L
            have hkO0 : (0 : ℝ) ≤ (cr₁.kO : ℝ) := Nat.cast_nonneg _
            rw [heO]
            exact ⟨by dsimp; linarith, by dsimp; linarith⟩
          · rw [if_neg hcO] at heO
            simp at heO
      have hSplitThreshold : ∀ xs : List (ℝ × ℕ × ℕ × ℕ),
          xs.Pairwise (fun a b => a.1 < b.1) →
          ∃ rot ≤ xs.length,
            (∀ e ∈ xs.take rot, e.1 < 1) ∧
            (∀ e ∈ xs.drop rot, 1 ≤ e.1) := by
        intro xs
        induction xs with
        | nil =>
            intro _
            exact ⟨0, le_rfl, by simp, by simp⟩
        | cons x tl ih =>
            intro hpw
            obtain ⟨hx_tl, hpw_tl⟩ := List.pairwise_cons.mp hpw
            by_cases hx1 : x.1 < 1
            · obtain ⟨rot', hrot'_le, htake', hdrop'⟩ := ih hpw_tl
              refine ⟨rot' + 1, Nat.succ_le_succ hrot'_le, ?_, ?_⟩
              · intro e he
                simp only [List.take_succ_cons, List.mem_cons] at he
                rcases he with rfl | he'
                · exact hx1
                · exact htake' e he'
              · intro e he
                simp only [List.drop_succ_cons] at he
                exact hdrop' e he
            · refine ⟨0, Nat.zero_le _, by simp, ?_⟩
              intro e he
              simp only [List.drop_zero, List.mem_cons] at he
              rcases he with rfl | he'
              · linarith
              · linarith [hx_tl e he']
      obtain ⟨rot, hrot_le, hTakeLt1, hDropGe1⟩ := hSplitThreshold evs₁ (hSort₁ i.val i.isLt)
      let shList := (evs₁.drop rot).map shiftEvTime ++ (evs₁.take rot).map shiftEvTime
      have hPermSh : (evs₂.map mapEvIdx).Perm shList := by
        have h_decomp : evs₁.map shiftEvTime =
            (evs₁.take rot).map shiftEvTime ++ (evs₁.drop rot).map shiftEvTime := by
          conv_lhs => rw [← List.take_append_drop rot evs₁, List.map_append]
        exact hPermShift.trans (by rw [h_decomp]; exact List.perm_append_comm)
      have hPwMonoMap : ∀ (ys : List (ℝ × ℕ × ℕ × ℕ)) (f : (ℝ × ℕ × ℕ × ℕ) → ℝ × ℕ × ℕ × ℕ),
          ys.Pairwise (fun a b => a.1 < b.1) →
          (∀ a ∈ ys, ∀ b ∈ ys, a.1 < b.1 → (f a).1 < (f b).1) →
          (ys.map f).Pairwise (fun a b => a.1 < b.1) := by
        intro ys f
        induction ys with
        | nil => intros; simp
        | cons y tl ih =>
            intro hpw hmono
            obtain ⟨hy_tl, hpw_tl⟩ := List.pairwise_cons.mp hpw
            rw [List.map_cons, List.pairwise_cons]
            refine ⟨?_, ih hpw_tl (fun a ha b hb =>
              hmono a (List.mem_cons_of_mem y ha) b (List.mem_cons_of_mem y hb))⟩
            intro z hz
            rcases List.mem_map.mp hz with ⟨b, hb, rfl⟩
            exact hmono y (List.mem_cons_self) b (List.mem_cons_of_mem y hb) (hy_tl b hb)
      have hTdPw : (evs₁.take rot ++ evs₁.drop rot).Pairwise (fun a b => a.1 < b.1) := by
        rw [List.take_append_drop]
        exact hSort₁ i.val i.isLt
      obtain ⟨hTakePw, hDropPw, _⟩ := List.pairwise_append.mp hTdPw
      have hDropTime : ∀ e ∈ evs₁.drop rot,
          (shiftEvTime e).1 = e.1 - 1 ∧ (shiftEvTime e).1 < (L : ℝ) - 1 := by
        intro e he
        have hge1 : 1 ≤ e.1 := hDropGe1 e he
        have hltL : e.1 < (L : ℝ) := (hEv₁Bounds e (List.mem_of_mem_drop he)).2
        have hnlt1 : ¬ (e.1 < 1) := by linarith
        have h1 : (shiftEvTime e).1 = e.1 - 1 := by
          dsimp only [shiftEvTime]
          rw [cdecide_false hnlt1]
          simp
        exact ⟨h1, by linarith⟩
      have hTakeTime : ∀ e ∈ evs₁.take rot,
          (shiftEvTime e).1 = e.1 + ((L : ℝ) - 1) ∧ (L : ℝ) - 1 < (shiftEvTime e).1 := by
        intro e he
        have hlt1 : e.1 < 1 := hTakeLt1 e he
        have hgt0 : 0 < e.1 := (hEv₁Bounds e (List.mem_of_mem_take he)).1
        have h1 : (shiftEvTime e).1 = e.1 + ((L : ℝ) - 1) := by
          dsimp only [shiftEvTime]
          rw [cdecide_true hlt1]
          simp
        exact ⟨h1, by linarith⟩
      have hPwSh : shList.Pairwise (fun a b => a.1 < b.1) := by
        refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
        · apply hPwMonoMap (evs₁.drop rot) shiftEvTime hDropPw
          intro a ha b hb hab
          rw [(hDropTime a ha).1, (hDropTime b hb).1]
          linarith
        · apply hPwMonoMap (evs₁.take rot) shiftEvTime hTakePw
          intro a ha b hb hab
          rw [(hTakeTime a ha).1, (hTakeTime b hb).1]
          linarith
        · intro u hu v hv
          rcases List.mem_map.mp hu with ⟨a, ha, rfl⟩
          rcases List.mem_map.mp hv with ⟨b, hb, rfl⟩
          exact lt_trans (hDropTime a ha).2 (hTakeTime b hb).2
      have hEq4 : evs₂.map mapEvIdx = shList :=
        hEqOfLtPerm hPermSh hPwMap₂ hPwSh
      refine ⟨rot, hrot_le, ?_⟩
      rw [← hMapSnd₂, hEq4]
      dsimp only [shList]
      rw [List.map_append, List.map_map, List.map_map]
      have h_snd_comp : (Prod.snd ∘ shiftEvTime) = Prod.snd := by
        funext e; rfl
      rw [h_snd_comp, ← List.map_drop, ← List.map_take]
    · 
      have hEmitId : ∀ r₂ : Fin n_cr,
          (emitEv (crs₂[r₂.val]'(Nat.lt_of_lt_of_eq r₂.isLt h_cr.symm)) c r₂.val).map mapEvIdx =
            emitEv (crs₁[(σ_cr r₂).val]'(σ_cr r₂).isLt) c (σ_cr r₂).val := by
        intro r₂
        rw [hCrRec r₂]
        set r₁ := σ_cr r₂
        set cr₁ := crs₁[r₁.val]'r₁.isLt
        dsimp only [emitEv, mapCr₂]
        rw [List.map_append]
        congr 1
        · by_cases hcU_eq : cr₁.cU = c
          · have hcU : (cr₁.cU == c) = true := beq_iff_eq.mpr hcU_eq
            have hcU_ne : cr₁.cU ≠ i.val := by rw [hcU_eq]; exact hci
            have hbwd : cyclicBwdEdge cr₁.cU cr₁.kU = cr₁.kU := by
              dsimp only [cyclicBwdEdge]; rw [if_neg (fun h => hcU_ne h.1)]
            rw [if_pos hcU, if_pos hcU]
            simp only [List.map_cons, List.map_nil, mapEvIdx, dif_pos r₂.isLt, Fin.eta, hbwd]
            rfl
          · have hcU : (cr₁.cU == c) = false := beq_eq_false_iff_ne.mpr hcU_eq
            simp only [hcU, Bool.false_eq_true, ↓reduceIte, List.map_nil]
        · by_cases hcO_eq : cr₁.cO = c
          · have hcO : (cr₁.cO == c) = true := beq_iff_eq.mpr hcO_eq
            have hcO_ne : cr₁.cO ≠ i.val := by rw [hcO_eq]; exact hci
            have hbwd : cyclicBwdEdge cr₁.cO cr₁.kO = cr₁.kO := by
              dsimp only [cyclicBwdEdge]; rw [if_neg (fun h => hcO_ne h.1)]
            rw [if_pos hcO, if_pos hcO]
            simp only [List.map_cons, List.map_nil, mapEvIdx, dif_pos r₂.isLt, Fin.eta, hbwd]
            rfl
          · have hcO : (cr₁.cO == c) = false := beq_eq_false_iff_ne.mpr hcO_eq
            simp only [hcO, Bool.false_eq_true, ↓reduceIte, List.map_nil]
      have hPermId : (evs₂.map mapEvIdx).Perm evs₁ := by
        have hp₁ : (evs₂.map mapEvIdx).Perm
            ((List.finRange n_cr).flatMap (fun r₂ : Fin n_cr =>
              (emitEv (crs₂[r₂.val]'(Nat.lt_of_lt_of_eq r₂.isLt h_cr.symm)) c r₂.val).map
                mapEvIdx)) := by
          simpa only [List.map_flatMap] using (hCompEv₂Perm c).map mapEvIdx
        have h_eq_fn : (List.finRange n_cr).flatMap (fun r₂ : Fin n_cr =>
            (emitEv (crs₂[r₂.val]'(Nat.lt_of_lt_of_eq r₂.isLt h_cr.symm)) c r₂.val).map
              mapEvIdx) =
            ((List.finRange n_cr).map σ_cr).flatMap (fun r₁ : Fin n_cr =>
              emitEv (crs₁[r₁.val]'r₁.isLt) c r₁.val) := by
          rw [List.flatMap_map]
          congr 1
          funext r₂
          exact hEmitId r₂
        have hp₂ : (((List.finRange n_cr).map σ_cr).flatMap (fun r₁ : Fin n_cr =>
            emitEv (crs₁[r₁.val]'r₁.isLt) c r₁.val)).Perm
            ((List.finRange n_cr).flatMap (fun r₁ : Fin n_cr =>
              emitEv (crs₁[r₁.val]'r₁.isLt) c r₁.val)) :=
          perm_flatMap_of_perm _ hFinPermσ
        rw [h_eq_fn] at hp₁
        exact hp₁.trans (hp₂.trans (hCompEvPerm crs₁ c).symm)
      have hEq4 : evs₂.map mapEvIdx = evs₁ :=
        hEqOfLtPerm hPermId hPwMap₂ (hSort₁ c hc)
      refine ⟨0, Nat.zero_le _, ?_⟩
      rw [← hMapSnd₂, hEq4]
      simp only [List.drop_zero, List.take_zero, List.append_nil]
      rfl

  
  
  
  have h_pl_period : ∀ (P : List R3), 1 ≤ P.length →
      ∀ (t : ℝ) (m : ℤ), plCurve P (t + (m : ℝ) * (P.length : ℝ)) = plCurve P t := by
    intro P hP t m
    have hn0 : P.length ≠ 0 := by omega
    have hn_pos : (0 : ℝ) < (P.length : ℝ) := by exact_mod_cast (show 0 < P.length by omega)
    have hn_ne : (P.length : ℝ) ≠ 0 := ne_of_gt hn_pos
    have h_div : (t + (m : ℝ) * (P.length : ℝ)) / (P.length : ℝ) =
        t / (P.length : ℝ) + (m : ℝ) := by
      rw [add_div, mul_div_cancel_right₀ _ hn_ne]
    have h_fl : Int.floor ((t + (m : ℝ) * (P.length : ℝ)) / (P.length : ℝ)) =
        Int.floor (t / (P.length : ℝ)) + m := by
      rw [h_div, Int.floor_add_intCast]
    have h_rem : (t + (m : ℝ) * (P.length : ℝ)) -
        (P.length : ℝ) * (Int.floor ((t + (m : ℝ) * (P.length : ℝ)) / (P.length : ℝ)) : ℝ) =
        t - (P.length : ℝ) * (Int.floor (t / (P.length : ℝ)) : ℝ) := by
      rw [h_fl, Int.cast_add]
      ring
    let evalS : ℝ → R3 := fun s =>
      let k : ℕ := (Int.floor s).toNat
      let α : ℝ := s - (k : ℝ)
      (1 - α) • P[k % P.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn0)) +
        α • P[(k + 1) % P.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn0))
    unfold plCurve
    rw [dif_neg hn0, dif_neg hn0]
    exact congrArg evalS h_rem

  have h_pl_half : ∀ (P : List R3), 1 ≤ P.length →
      ∀ (k : Fin P.length) (α : ℝ), 0 ≤ α → α < 1 →
        let p1 := P[k.val]'k.isLt
        let p2 := P[(k.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
        plCurve P ((k.val : ℝ) + α) = (1 - α) • p1 + α • p2 ∧
        projXY (plCurve P ((k.val : ℝ) + α)) = (1 - α) • projXY p1 + α • projXY p2 ∧
        projZ (plCurve P ((k.val : ℝ) + α)) = projZ p1 + α * (projZ p2 - projZ p1) := by
    intro P hP k α hα0 hα1
    dsimp only
    have hn0 : P.length ≠ 0 := by omega
    have hn_pos : (0 : ℝ) < (P.length : ℝ) := by exact_mod_cast (show 0 < P.length by omega)
    have hk_le : (k.val : ℝ) + 1 ≤ (P.length : ℝ) := by exact_mod_cast k.isLt
    have ht0 : 0 ≤ (k.val : ℝ) + α := by
      have hk0 : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg k.val
      linarith
    have ht_lt : (k.val : ℝ) + α < (P.length : ℝ) := by linarith
    have hfl_div : Int.floor (((k.val : ℝ) + α) / (P.length : ℝ)) = 0 := by
      rw [Int.floor_eq_iff]
      refine ⟨by exact_mod_cast div_nonneg ht0 (le_of_lt hn_pos), ?_⟩
      simpa using (div_lt_one hn_pos).mpr ht_lt
    let evalS : ℝ → R3 := fun s =>
      let m : ℕ := (Int.floor s).toNat
      let β : ℝ := s - (m : ℝ)
      (1 - β) • P[m % P.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn0)) +
        β • P[(m + 1) % P.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn0))
    have h_eq1 : plCurve P ((k.val : ℝ) + α) = evalS ((k.val : ℝ) + α) := by
      unfold plCurve
      rw [dif_neg hn0]
      apply congrArg evalS
      rw [hfl_div]
      simp
    have hfl_s : Int.floor ((k.val : ℝ) + α) = (k.val : ℤ) := by
      rw [Int.floor_eq_iff]
      exact ⟨by push_cast; linarith, by push_cast; linarith⟩
    have hm_eq : (Int.floor ((k.val : ℝ) + α)).toNat = k.val := by
      rw [hfl_s]
      exact Int.toNat_natCast k.val
    let evalM : ℕ → R3 := fun m =>
      let β : ℝ := ((k.val : ℝ) + α) - (m : ℝ)
      (1 - β) • P[m % P.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn0)) +
        β • P[(m + 1) % P.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn0))
    have h_curve : plCurve P ((k.val : ℝ) + α) =
        (1 - α) • (P[k.val]'k.isLt) +
        α • (P[(k.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) := by
      rw [h_eq1]
      change evalM (Int.floor ((k.val : ℝ) + α)).toNat = _
      rw [congrArg evalM hm_eq]
      dsimp only [evalM]
      have hβ : ((k.val : ℝ) + α) - (k.val : ℝ) = α := by ring
      have hget1 : P[k.val % P.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn0)) = P[k.val]'k.isLt :=
        h_getElem_congr P _ _ _ _ (Nat.mod_eq_of_lt k.isLt)
      rw [hβ, hget1]
    refine ⟨h_curve, ?_, ?_⟩
    · rw [h_curve]
      ext <;> simp [projXY, PiLp.add_apply, PiLp.smul_apply]
    · rw [h_curve]
      simp only [projZ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring

  have hMakeCr : ∀ (iA iB : Fin polys₁.length)
      (kA : Fin (polys₁[iA.val]'iA.isLt).length)
      (kB : Fin (polys₁[iB.val]'iB.isLt).length)
      (αA αB : ℝ),
      0 < αA → αA < 1 → 0 < αB → αB < 1 →
      let PA := polys₁[iA.val]'iA.isLt
      let PB := polys₁[iB.val]'iB.isLt
      let p1 := PA[kA.val]'kA.isLt
      let p2 := PA[(kA.val + 1) % PA.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt kA.isLt))
      let q1 := PB[kB.val]'kB.isLt
      let q2 := PB[(kB.val + 1) % PB.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt kB.isLt))
      (1 - αA) • projXY p1 + αA • projXY p2 = (1 - αB) • projXY q1 + αB • projXY q2 →
      (projXY p2 - projXY p1).1 * (projXY q2 - projXY q1).2 -
        (projXY p2 - projXY p1).2 * (projXY q2 - projXY q1).1 ≠ 0 →
      projZ p1 + αA * (projZ p2 - projZ p1) < projZ q1 + αB * (projZ q2 - projZ q1) →
      ∃ cr ∈ crs₁, cr.cU = iA.val ∧ cr.cO = iB.val := by
    intro iA iB kA kB αA αB hαA0 hαA1 hαB0 hαB1
    dsimp only
    intro hxy_eq hdet_ne hz_lt
    let PA := polys₁[iA.val]'iA.isLt
    let PB := polys₁[iB.val]'iB.isLt
    let p1 := PA[kA.val]'kA.isLt
    let p2 := PA[(kA.val + 1) % PA.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt kA.isLt))
    let q1 := PB[kB.val]'kB.isLt
    let q2 := PB[(kB.val + 1) % PB.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt kB.isLt))
    have hgetPA : polys₁.getD iA.val [] = PA := h_getD polys₁ iA.val [] iA.isLt
    have hgetPB : polys₁.getD iB.val [] = PB := h_getD polys₁ iB.val [] iB.isLt
    have hp1 : (polys₁.getD iA.val []).getD kA.val 0 = p1 := by
      rw [hgetPA, h_getD PA kA.val 0 kA.isLt]
    have hp2 : (polys₁.getD iA.val []).getD ((kA.val + 1) % (polys₁.getD iA.val []).length) 0 = p2 := by
      rw [hgetPA, h_getD PA _ 0 (Nat.mod_lt _ (Nat.zero_lt_of_lt kA.isLt))]
    have hq1 : (polys₁.getD iB.val []).getD kB.val 0 = q1 := by
      rw [hgetPB, h_getD PB kB.val 0 kB.isLt]
    have hq2 : (polys₁.getD iB.val []).getD ((kB.val + 1) % (polys₁.getD iB.val []).length) 0 = q2 := by
      rw [hgetPB, h_getD PB _ 0 (Nat.mod_lt _ (Nat.zero_lt_of_lt kB.isLt))]
    let a1 := projXY p1; let a2 := projXY p2
    let b1 := projXY q1; let b2 := projXY q2
    let dx1 := a2.1 - a1.1; let dy1 := a2.2 - a1.2
    let dx2 := b2.1 - b1.1; let dy2 := b2.2 - b1.2
    let det := dx1 * dy2 - dy1 * dx2
    have hdet : det ≠ 0 := hdet_ne
    have hx_eq : (1 - αA) * a1.1 + αA * a2.1 = (1 - αB) * b1.1 + αB * b2.1 :=
      congrArg Prod.fst hxy_eq
    have hy_eq : (1 - αA) * a1.2 + αA * a2.2 = (1 - αB) * b1.2 + αB * b2.2 :=
      congrArg Prod.snd hxy_eq
    have hrx : b1.1 - a1.1 = αA * dx1 - αB * dx2 := by
      dsimp only [dx1, dx2]; linarith
    have hry : b1.2 - a1.2 = αA * dy1 - αB * dy2 := by
      dsimp only [dy1, dy2]; linarith
    have hs_eq : ((b1.1 - a1.1) * dy2 - (b1.2 - a1.2) * dx2) / det = αA := by
      have hnum : (b1.1 - a1.1) * dy2 - (b1.2 - a1.2) * dx2 = αA * det := by
        rw [hrx, hry]; dsimp only [det]; ring
      rw [hnum, mul_div_cancel_right₀ _ hdet]
    have ht_eq : ((b1.1 - a1.1) * dy1 - (b1.2 - a1.2) * dx1) / det = αB := by
      have hnum : (b1.1 - a1.1) * dy1 - (b1.2 - a1.2) * dx1 = αB * det := by
        rw [hrx, hry]; dsimp only [det]; ring
      rw [hnum, mul_div_cancel_right₀ _ hdet]
    have h_eval : edgePairCrossingOpt polys₁ iA.val kA.val iB.val kB.val =
        edgePairFromPts iA.val kA.val iB.val kB.val p1 p2 q1 q2 := by
      change edgePairFromPts iA.val kA.val iB.val kB.val _ _ _ _ = _
      rw [hp1, hp2, hq1, hq2]
    dsimp only [edgePairFromPts] at h_eval
    rw [cdecide_false hdet] at h_eval
    simp only [Bool.false_eq_true, ↓reduceIte] at h_eval
    have h_guard : 0 < ((b1.1 - a1.1) * dy2 - (b1.2 - a1.2) * dx2) / det ∧
        ((b1.1 - a1.1) * dy2 - (b1.2 - a1.2) * dx2) / det < 1 ∧
        0 < ((b1.1 - a1.1) * dy1 - (b1.2 - a1.2) * dx1) / det ∧
        ((b1.1 - a1.1) * dy1 - (b1.2 - a1.2) * dx1) / det < 1 ∧
        projZ p1 + (((b1.1 - a1.1) * dy2 - (b1.2 - a1.2) * dx2) / det) * (projZ p2 - projZ p1) <
          projZ q1 + (((b1.1 - a1.1) * dy1 - (b1.2 - a1.2) * dx1) / det) * (projZ q2 - projZ q1) := by
      rw [hs_eq, ht_eq]
      exact ⟨hαA0, hαA1, hαB0, hαB1, hz_lt⟩
    rw [cdecide_true h_guard, if_pos rfl] at h_eval
    rcases h_opt : edgePairCrossingOpt polys₁ iA.val kA.val iB.val kB.val with _ | cr
    · rw [h_opt] at h_eval; simp at h_eval
    · obtain ⟨ecU, ekU, ecO, ekO, _⟩ := hOptUnpack polys₁ _ _ _ _ cr h_opt
      refine ⟨cr, ?_, ecU, ecO⟩
      apply (hMem₁ cr).mpr
      rw [ecU, ekU, ecO, ekO, hgetPA, hgetPB]
      exact ⟨iA.isLt, kA.isLt, iB.isLt, kB.isLt, h_opt⟩

  have hFreeGerm : ∀ c < polys₁.length,
      compCrossingEvents crs₁ c = [] →
      FreeEdge0RightGerm polys₂ c = FreeEdge0RightGerm polys₁ c := by
    intro c hc hEmpty
    by_cases hci : c = i.val
    · subst hci
      have hNoCr_i : ∀ cr ∈ crs₁, cr.cU ≠ i.val ∧ cr.cO ≠ i.val := by
        have h_perm := hCompEvPerm crs₁ i.val
        rw [hEmpty] at h_perm
        have h_len0 : ((List.finRange n_cr).flatMap (fun r₁ : Fin n_cr =>
            emitEv (crs₁[r₁.val]'r₁.isLt) i.val r₁.val)).length = 0 := by
          simpa using h_perm.symm.length_eq
        have h_nil := List.eq_nil_of_length_eq_zero h_len0
        intro cr hcr
        obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hcr
        have h_emit_nil : emitEv (crs₁[r]'hr) i.val r = [] := by
          by_contra hne
          obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
          have hx_in : x ∈ (List.finRange n_cr).flatMap (fun r₁ : Fin n_cr =>
              emitEv (crs₁[r₁.val]'r₁.isLt) i.val r₁.val) :=
            List.mem_flatMap.mpr ⟨⟨r, hr⟩, List.mem_finRange _, hx⟩
          rw [h_nil] at hx_in
          simp at hx_in
        constructor
        · intro hcU_eq
          have hcU_b : ((crs₁[r]'hr).cU == i.val) = true := beq_iff_eq.mpr hcU_eq
          dsimp only [emitEv] at h_emit_nil
          rw [if_pos hcU_b] at h_emit_nil
          simp at h_emit_nil
        · intro hcO_eq
          have hcO_b : ((crs₁[r]'hr).cO == i.val) = true := beq_iff_eq.mpr hcO_eq
          dsimp only [emitEv] at h_emit_nil
          rw [if_pos hcO_b] at h_emit_nil
          simp at h_emit_nil
      have hIsolAll : ∀ t : ℝ, (∀ m : ℤ, t ≠ (m : ℝ)) →
          ∃ k : Fin L,
            k.val = (Int.floor t % (L : ℤ)).toNat ∧
            IsIsolatedEdgeInteriorPt2D polys₁ i k (t - (Int.floor t : ℝ)) := by
        intro t ht_int
        let m₀ : ℤ := Int.floor t
        let α : ℝ := t - (m₀ : ℝ)
        have hα0 : 0 < α := by
          have hle : (m₀ : ℝ) ≤ t := Int.floor_le t
          have hne : (m₀ : ℝ) ≠ t := (ht_int m₀).symm
          have hlt : (m₀ : ℝ) < t := lt_of_le_of_ne hle hne
          dsimp [α]; linarith
        have hα1 : α < 1 := by
          have hlt : t < (m₀ : ℝ) + 1 := Int.lt_floor_add_one t
          dsimp [α]; linarith
        have hL_int_pos : (0 : ℤ) < (L : ℤ) := by exact_mod_cast hL_pos
        have hr_nonneg : 0 ≤ m₀ % (L : ℤ) := Int.emod_nonneg _ (ne_of_gt hL_int_pos)
        have hr_lt : m₀ % (L : ℤ) < (L : ℤ) := Int.emod_lt_of_pos _ hL_int_pos
        let k : Fin L := ⟨(m₀ % (L : ℤ)).toNat, (Int.toNat_lt hr_nonneg).mpr hr_lt⟩
        refine ⟨k, rfl, ⟨hα0, hα1⟩, ?_⟩
        dsimp only
        intro j s₂ hs₂ hxy_s₂
        let s₁ : ℝ := (k.val : ℝ) + α
        have hk_le : (k.val : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast k.isLt
        have hk0 : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg k.val
        have hs₁_Ioo : s₁ ∈ Set.Ioo (k.val : ℝ) ((k.val : ℝ) + 1) :=
          ⟨by dsimp [s₁]; linarith, by dsimp [s₁]; linarith⟩
        have hs₁_Ico : s₁ ∈ Set.Ico (0 : ℝ) (L : ℝ) :=
          ⟨by dsimp [s₁]; linarith, by dsimp [s₁]; linarith⟩
        obtain ⟨_, hxy_s₁, hz_s₁⟩ := h_pl_half P₁ hL1 k α (le_of_lt hα0) hα1
        let P_j := polys₁[j.val]'j.isLt
        have hPj_len3 : 3 ≤ P_j.length := (hReg₁.1.2.1 P_j (List.getElem_mem j.isLt)).1
        have hPj_len1 : 1 ≤ P_j.length := by omega
        let m_j : ℤ := Int.floor s₂
        have hm_j_nonneg : 0 ≤ m_j := Int.floor_nonneg.mpr hs₂.1
        have hm_j_lt : m_j < (P_j.length : ℤ) := by
          by_contra hge
          push_neg at hge
          have h_le_s₂ : (P_j.length : ℝ) ≤ s₂ :=
            le_trans (by exact_mod_cast hge) (Int.floor_le s₂)
          linarith [hs₂.2]
        let k_j : Fin P_j.length := ⟨m_j.toNat, (Int.toNat_lt hm_j_nonneg).mpr hm_j_lt⟩
        have hk_j_cast : (k_j.val : ℝ) = (m_j : ℝ) := by
          have : (k_j.val : ℤ) = m_j := Int.toNat_of_nonneg hm_j_nonneg
          exact_mod_cast this
        let β : ℝ := s₂ - (k_j.val : ℝ)
        have hβ0 : 0 ≤ β := by
          dsimp [β]; rw [hk_j_cast]; linarith [Int.floor_le s₂]
        have hβ1 : β < 1 := by
          dsimp [β]; rw [hk_j_cast]; linarith [Int.lt_floor_add_one s₂]
        have hs₂_decomp : s₂ = (k_j.val : ℝ) + β := by dsimp [β]; ring
        obtain ⟨_, hxy_j_half, hz_j_half⟩ := h_pl_half P_j hPj_len1 k_j β hβ0 hβ1
        have hβ_pos : 0 < β := by
          rcases eq_or_lt_of_le hβ0 with hβ_eq0 | hpos
          · exfalso
            have hvert_xy : projXY (P_j[k_j.val]'k_j.isLt) = projXY (plCurve P₁ s₁) := by
              have h0 : projXY (plCurve P_j s₂) = projXY (P_j[k_j.val]'k_j.isLt) := by
                rw [hs₂_decomp, ← hβ_eq0]
                simpa using (h_pl_half P_j hPj_len1 k_j 0 le_rfl zero_lt_one).2.1
              exact h0.symm.trans (hxy_s₂.trans hxy_s₁.symm)
            obtain ⟨_, hs₁_eq⟩ := hReg₁.2.2.1 j k_j i s₁ hs₁_Ico hvert_xy
            have hfl₁ : Int.floor s₁ = (k.val : ℤ) := by
              rw [Int.floor_eq_iff]
              exact ⟨by dsimp [s₁]; push_cast; linarith, by dsimp [s₁]; push_cast; linarith⟩
            rw [hs₁_eq, Int.floor_natCast] at hfl₁
            have hk_eq : (k.val : ℝ) = (k_j.val : ℝ) := by exact_mod_cast hfl₁.symm
            dsimp [s₁] at hs₁_eq
            linarith
          · exact hpos
        have hs₂_Ioo : s₂ ∈ Set.Ioo (k_j.val : ℝ) ((k_j.val : ℝ) + 1) :=
          ⟨by rw [hs₂_decomp]; linarith, by rw [hs₂_decomp]; linarith⟩
        have hxy_both : projXY (plCurve P₁ s₁) = projXY (plCurve P_j s₂) :=
          hxy_s₁.trans hxy_s₂.symm
        by_contra h_not
        have hne_pair : (i.val, s₁) ≠ (j.val, s₂) := by
          intro heq
          apply h_not
          exact ⟨Fin.ext (Prod.mk.inj heq).1.symm, (Prod.mk.inj heq).2.symm⟩
        have hdet : (projXY (P₁[(k.val + 1) % L]'(Nat.mod_lt _ hL_pos)) - projXY (P₁[k.val]'k.isLt)).1 *
            (projXY (P_j[(k_j.val + 1) % P_j.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k_j.isLt))) -
              projXY (P_j[k_j.val]'k_j.isLt)).2 -
            (projXY (P₁[(k.val + 1) % L]'(Nat.mod_lt _ hL_pos)) - projXY (P₁[k.val]'k.isLt)).2 *
            (projXY (P_j[(k_j.val + 1) % P_j.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k_j.isLt))) -
              projXY (P_j[k_j.val]'k_j.isLt)).1 ≠ 0 :=
          (hReg₁.2.2.2 i j k k_j s₁ hs₁_Ioo s₂ hs₂_Ioo hne_pair hxy_both).1
        have hz_ne : projZ (plCurve P₁ s₁) ≠ projZ (plCurve P_j s₂) := by
          intro hz_eq
          have h3D_eq : plCurve P₁ s₁ = plCurve P_j s₂ := by
            apply PiLp.ext
            intro idx
            fin_cases idx
            · exact congrArg Prod.fst hxy_both
            · exact congrArg Prod.snd hxy_both
            · exact hz_eq
          by_cases hij : i = j
          · subst hij
            have hs_eq := hSimple₁.2 s₁ hs₁_Ico s₂ hs₂ h3D_eq
            exact hne_pair (Prod.ext rfl hs_eq)
          · have hmem₁ : plCurve P₁ s₁ ∈ plPolyImage P₁ := ⟨s₁, hs₁_Ico, rfl⟩
            have hmem₂ : plCurve P_j s₂ ∈ plPolyImage P_j := ⟨s₂, hs₂, rfl⟩
            rw [h3D_eq] at hmem₁
            exact Set.disjoint_left.mp (hReg₁.1.2.2 i j hij) hmem₁ hmem₂
        have hxy_aff : (1 - α) • projXY (P₁[k.val]'k.isLt) +
            α • projXY (P₁[(k.val + 1) % L]'(Nat.mod_lt _ hL_pos)) =
            (1 - β) • projXY (P_j[k_j.val]'k_j.isLt) +
            β • projXY (P_j[(k_j.val + 1) % P_j.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k_j.isLt))) := by
          rw [← hxy_j_half, ← hs₂_decomp, hxy_s₂]
        have hz₁_aff : projZ (plCurve P₁ s₁) =
            projZ (P₁[k.val]'k.isLt) +
              α * (projZ (P₁[(k.val + 1) % L]'(Nat.mod_lt _ hL_pos)) - projZ (P₁[k.val]'k.isLt)) :=
          hz_s₁
        have hz₂_aff : projZ (plCurve P_j s₂) =
            projZ (P_j[k_j.val]'k_j.isLt) +
              β * (projZ (P_j[(k_j.val + 1) % P_j.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k_j.isLt))) -
                projZ (P_j[k_j.val]'k_j.isLt)) := by
          rw [hs₂_decomp]; exact hz_j_half
        rcases lt_or_gt_of_ne hz_ne with hz_lt | hz_gt
        · rw [hz₁_aff, hz₂_aff] at hz_lt
          obtain ⟨cr, hcr_mem, hcU_eq, _⟩ :=
            hMakeCr i j k k_j α β hα0 hα1 hβ_pos hβ1 hxy_aff hdet hz_lt
          exact (hNoCr_i cr hcr_mem).1 hcU_eq
        · rw [hz₁_aff, hz₂_aff] at hz_gt
          have hdet' :
              (projXY (P_j[(k_j.val + 1) % P_j.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k_j.isLt))) -
                projXY (P_j[k_j.val]'k_j.isLt)).1 *
              (projXY (P₁[(k.val + 1) % L]'(Nat.mod_lt _ hL_pos)) - projXY (P₁[k.val]'k.isLt)).2 -
              (projXY (P_j[(k_j.val + 1) % P_j.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k_j.isLt))) -
                projXY (P_j[k_j.val]'k_j.isLt)).2 *
              (projXY (P₁[(k.val + 1) % L]'(Nat.mod_lt _ hL_pos)) - projXY (P₁[k.val]'k.isLt)).1 ≠ 0 := by
            intro h0; apply hdet; linarith
          obtain ⟨cr, hcr_mem, _, hcO_eq⟩ :=
            hMakeCr j i k_j k β α hβ_pos hβ1 hα0 hα1 hxy_aff.symm hdet' hz_gt
          exact (hNoCr_i cr hcr_mem).2 hcO_eq

      have hPath₁ := (ray_color_local_constancy_and_flip.1 polys₁
        (fun P hP => (hReg₁.1.2.1 P hP).1)).2
      have hfl_14 : Int.floor (1 / 4 : ℝ) = 0 :=
        Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
      have hfl_74 : Int.floor (7 / 4 : ℝ) = 1 :=
        Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
      have h_not_int_14 : ∀ m : ℤ, (1 / 4 : ℝ) ≠ (m : ℝ) := by
        intro m hm
        have h4 : ((4 * m : ℤ) : ℝ) = (1 : ℤ) := by push_cast; linarith
        have h4z : 4 * m = 1 := Int.cast_injective h4
        omega
      have h_not_int_74 : ∀ m : ℤ, (7 / 4 : ℝ) ≠ (m : ℝ) := by
        intro m hm
        have h4 : ((4 * m : ℤ) : ℝ) = (7 : ℤ) := by push_cast; linarith
        have h4z : 4 * m = 7 := Int.cast_injective h4
        omega
      let k₀ : Fin L := ⟨0, hL_pos⟩
      let k₁_fin : Fin L := ⟨1, by omega⟩
      have ht₁_mem : (1 / 2 : ℝ) ∈
          Set.Ioo (1 / 4 : ℝ) (min (7 / 4 : ℝ) ((Int.floor (1 / 4 : ℝ) : ℝ) + 1)) := by
        rw [hfl_14]; exact ⟨by norm_num, lt_min (by norm_num) (by norm_num)⟩
      have ht₂_mem : (3 / 2 : ℝ) ∈
          Set.Ioo (max (1 / 4 : ℝ) (Int.floor (7 / 4 : ℝ) : ℝ)) (7 / 4 : ℝ) := by
        rw [hfl_74]; exact ⟨max_lt (by norm_num) (by norm_num), by norm_num⟩
      have hk₀_val : k₀.val = (Int.floor (1 / 4 : ℝ) % (L : ℤ)).toNat := by
        rw [hfl_14]; simp [k₀]
      have hk₁_val : k₁_fin.val = (Int.floor (7 / 4 : ℝ) % (L : ℤ)).toNat := by
        rw [hfl_74, Int.emod_eq_of_lt (by norm_num) (by exact_mod_cast (show 1 < L by omega))]
        rfl
      have hConst := subarc_right_germ_color_constancy polys₁ hReg₁ hPath₁ i (1 / 4) (7 / 4)
        (by norm_num) h_not_int_14 h_not_int_74 (fun t _ ht => hIsolAll t ht)
        (1 / 2) (3 / 2) k₀ k₁_fin ht₁_mem ht₂_mem hk₀_val hk₁_val
      dsimp only at hConst
      let a₁_pt := projXY (P₁.getD 0 0)
      let b₁_pt := projXY (P₁.getD 1 0)
      let a₂_pt := projXY (P₂.getD 0 0)
      let b₂_pt := projXY (P₂.getD 1 0)
      let d₁_vec := projXY (P₁[(k₀.val + 1) % L]'(Nat.mod_lt _ hL_pos)) - projXY (P₁[k₀.val]'k₀.isLt)
      let d₂_vec := projXY (P₁[(k₁_fin.val + 1) % L]'(Nat.mod_lt _ hL_pos)) - projXY (P₁[k₁_fin.val]'k₁_fin.isLt)
      have hMid0 : projXY (plCurve P₁ (1 / 2)) =
          ((a₁_pt.1 + b₁_pt.1) / 2, (a₁_pt.2 + b₁_pt.2) / 2) := by
        have h_cast : (1 / 2 : ℝ) = (k₀.val : ℝ) + (1 / 2 : ℝ) := by simp [k₀]
        rw [h_cast, (h_pl_half P₁ hL1 k₀ (1 / 2) (by norm_num) (by norm_num)).2.1]
        have hmod1 : (k₀.val + 1) % L = 1 := Nat.mod_eq_of_lt (show 1 < L by omega)
        have h_b : P₁[(k₀.val + 1) % L]'(Nat.mod_lt _ hL_pos) = P₁.getD 1 0 := by
          rw [h_getD P₁ 1 0 (by omega)]
          exact h_getElem_congr P₁ _ _ _ _ hmod1
        have h_a : P₁[k₀.val]'k₀.isLt = P₁.getD 0 0 := by
          rw [h_getD P₁ 0 0 hL_pos]
        rw [h_a, h_b]
        ext <;> { dsimp [a₁_pt, b₁_pt]; ring }
      have hP₂_0 : P₂.getD 0 0 = P₁[1]'(by omega) := by
        have hm2 : 2 ≤ m_vs := by omega
        rw [h_getD P₂ 0 0 (by rw [hP₂_len]; omega)]
        have h1 : P₂[0]'(by rw [hP₂_len]; omega) = vs[0]'(by omega) := by
          simp only [P₂, hP₂_eq]
          exact List.getElem_append_left (by omega)
        have h2 : P₁[1]'(by omega) = vs[0]'(by omega) := by
          simp only [P₁, hP₁_eq, List.getElem_cons_succ]
        rw [h1, h2]
      have hP₂_1 : P₂.getD 1 0 = P₁[2]'(by omega) := by
        have hm2 : 2 ≤ m_vs := by omega
        rw [h_getD P₂ 1 0 (by rw [hP₂_len]; omega)]
        have h1 : P₂[1]'(by rw [hP₂_len]; omega) = vs[1]'(by omega) := by
          simp only [P₂, hP₂_eq]
          exact List.getElem_append_left (by omega)
        have h2 : P₁[2]'(by omega) = vs[1]'(by omega) := by
          simp only [P₁, hP₁_eq, List.getElem_cons_succ]
        rw [h1, h2]
      have hMid1 : projXY (plCurve P₁ (3 / 2)) =
          ((a₂_pt.1 + b₂_pt.1) / 2, (a₂_pt.2 + b₂_pt.2) / 2) := by
        have h_cast : (3 / 2 : ℝ) = (k₁_fin.val : ℝ) + (1 / 2 : ℝ) := by
          dsimp [k₁_fin]; norm_num
        rw [h_cast, (h_pl_half P₁ hL1 k₁_fin (1 / 2) (by norm_num) (by norm_num)).2.1]
        have hmod2 : (k₁_fin.val + 1) % L = 2 := Nat.mod_eq_of_lt (show 2 < L by omega)
        have h_b : P₁[(k₁_fin.val + 1) % L]'(Nat.mod_lt _ hL_pos) = P₂.getD 1 0 := by
          rw [hP₂_1]
          exact h_getElem_congr P₁ _ _ _ _ hmod2
        have h_a : P₁[k₁_fin.val]'k₁_fin.isLt = P₂.getD 0 0 := by
          rw [hP₂_0]
        rw [h_a, h_b]
        ext <;> { dsimp [a₂_pt, b₂_pt]; ring }
      have hd₀_eq : (d₁_vec.2, -d₁_vec.1) = (b₁_pt.2 - a₁_pt.2, -(b₁_pt.1 - a₁_pt.1)) := by
        have hmod1 : (k₀.val + 1) % L = 1 := Nat.mod_eq_of_lt (show 1 < L by omega)
        have h_b : P₁[(k₀.val + 1) % L]'(Nat.mod_lt _ hL_pos) = P₁.getD 1 0 := by
          rw [h_getD P₁ 1 0 (by omega)]
          exact h_getElem_congr P₁ _ _ _ _ hmod1
        have h_a : P₁[k₀.val]'k₀.isLt = P₁.getD 0 0 := by
          rw [h_getD P₁ 0 0 hL_pos]
        dsimp only [d₁_vec, a₁_pt, b₁_pt]
        rw [h_a, h_b]
        rfl
      have hd₁_eq : (d₂_vec.2, -d₂_vec.1) = (b₂_pt.2 - a₂_pt.2, -(b₂_pt.1 - a₂_pt.1)) := by
        have hmod2 : (k₁_fin.val + 1) % L = 2 := Nat.mod_eq_of_lt (show 2 < L by omega)
        have h_b : P₁[(k₁_fin.val + 1) % L]'(Nat.mod_lt _ hL_pos) = P₂.getD 1 0 := by
          rw [hP₂_1]
          exact h_getElem_congr P₁ _ _ _ _ hmod2
        have h_a : P₁[k₁_fin.val]'k₁_fin.isLt = P₂.getD 0 0 := by
          rw [hP₂_0]
        dsimp only [d₂_vec, a₂_pt, b₂_pt]
        rw [h_a, h_b]
        rfl
      change rayGermColor polys₁ (projXY (plCurve P₁ (1 / 2))) (d₁_vec.2, -d₁_vec.1) =
        rayGermColor polys₁ (projXY (plCurve P₁ (3 / 2))) (d₂_vec.2, -d₂_vec.1) at hConst
      rw [hMid0, hd₀_eq, hMid1, hd₁_eq] at hConst
      unfold FreeEdge0RightGerm
      dsimp only
      have hi₂ : i.val < polys₂.length := hlen ▸ i.isLt
      rw [h_getD polys₂ i.val [] hi₂, h_getD polys₁ i.val [] i.isLt, hGermEq]
      exact hConst.symm
    · unfold FreeEdge0RightGerm
      dsimp only
      rw [hCompOtherEq c hc hci, hGermEq]

  
  
  
  refine ⟨hlen, ?_, ?_, h_cr, σ_cr, hCrBlock, ?_⟩
  · intro cr hcr
    obtain ⟨hcU, _, hcO, _⟩ := (hMem₁ cr).mp hcr
    exact ⟨hcU, hcO⟩
  · intro cr hcr
    obtain ⟨hcU, _, hcO, _⟩ := (hMem₂ cr).mp hcr
    exact ⟨hcU, hcO⟩
  · intro c hc
    exact ⟨hFreeGerm c hc, hRotAll c hc⟩


theorem tri_chords_barycentric_local_spec (polys₁ polys₂ : List (List R3)) (scs : List ℕ) (q : ℕ)
    (i : Fin polys₁.length) (L₁ : List R3) (A B C : R3) (L₂ : List R3)
    (hCom : CommonTriRegular polys₁ polys₂ i L₁ A B C L₂)
    (hSync : TriCommonSync polys₁ polys₂ scs q i L₁ A B C L₂)
    (hPrev : polyEdgeSeg2D polys₁ i.val (L₁.length - 1) ∩
      triHull2D (projXY A, projXY B, projXY C) = {projXY A})
    (hNext : polyEdgeSeg2D polys₁ i.val (L₁.length + 1) ∩
      triHull2D (projXY A, projXY B, projXY C) = {projXY C})
    (hChords : IsPreservingTriChords polys₁ i L₁ A B C) :
    PreservingChordsLocalSpec polys₁ polys₂ i L₁ A B C :=
by
  
  
  
  have hCramerPt : ∀ (a₁ a₂ b₁ b₂ : ℝ × ℝ),
      let det := (a₂.1 - a₁.1) * (b₂.2 - b₁.2) - (a₂.2 - a₁.2) * (b₂.1 - b₁.1)
      det ≠ 0 →
      let s := ((b₁.1 - a₁.1) * (b₂.2 - b₁.2) - (b₁.2 - a₁.2) * (b₂.1 - b₁.1)) / det
      let t := ((b₁.1 - a₁.1) * (a₂.2 - a₁.2) - (b₁.2 - a₁.2) * (a₂.1 - a₁.1)) / det
      (a₁.1 + s * (a₂.1 - a₁.1), a₁.2 + s * (a₂.2 - a₁.2)) = (1 - s) • a₁ + s • a₂ ∧
      (a₁.1 + s * (a₂.1 - a₁.1), a₁.2 + s * (a₂.2 - a₁.2)) = (1 - t) • b₁ + t • b₂ := by
    intro a₁ a₂ b₁ b₂ det hdet s t
    constructor
    · ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;> ring
    · ext
      · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
        apply mul_right_cancel₀ hdet
        calc (a₁.1 + s * (a₂.1 - a₁.1)) * det
            = a₁.1 * det + (s * det) * (a₂.1 - a₁.1) := by ring
          _ = a₁.1 * det + ((b₁.1 - a₁.1) * (b₂.2 - b₁.2) - (b₁.2 - a₁.2) * (b₂.1 - b₁.1)) * (a₂.1 - a₁.1) := by
              rw [div_mul_cancel₀ _ hdet]
          _ = b₁.1 * det + ((b₁.1 - a₁.1) * (a₂.2 - a₁.2) - (b₁.2 - a₁.2) * (a₂.1 - a₁.1)) * (b₂.1 - b₁.1) := by
              dsimp only [det]; ring
          _ = b₁.1 * det + (t * det) * (b₂.1 - b₁.1) := by
              rw [div_mul_cancel₀ _ hdet]
          _ = ((1 - t) * b₁.1 + t * b₂.1) * det := by ring
      · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
        apply mul_right_cancel₀ hdet
        calc (a₁.2 + s * (a₂.2 - a₁.2)) * det
            = a₁.2 * det + (s * det) * (a₂.2 - a₁.2) := by ring
          _ = a₁.2 * det + ((b₁.1 - a₁.1) * (b₂.2 - b₁.2) - (b₁.2 - a₁.2) * (b₂.1 - b₁.1)) * (a₂.2 - a₁.2) := by
              rw [div_mul_cancel₀ _ hdet]
          _ = b₁.2 * det + ((b₁.1 - a₁.1) * (a₂.2 - a₁.2) - (b₁.2 - a₁.2) * (a₂.1 - a₁.1)) * (b₂.2 - b₁.2) := by
              dsimp only [det]; ring
          _ = b₁.2 * det + (t * det) * (b₂.2 - b₁.2) := by
              rw [div_mul_cancel₀ _ hdet]
          _ = ((1 - t) * b₁.2 + t * b₂.2) * det := by ring

  have hOptSound : ∀ (polys : List (List R3)) (cU kU cO kO : ℕ) (cr : RawPolyCrossing),
      edgePairCrossingOpt polys cU kU cO kO = some cr →
      let PU := polys.getD cU []
      let PO := polys.getD cO []
      let p₁ := PU.getD kU 0
      let p₂ := PU.getD ((kU + 1) % PU.length) 0
      let q₁ := PO.getD kO 0
      let q₂ := PO.getD ((kO + 1) % PO.length) 0
      let a₁ := projXY p₁
      let a₂ := projXY p₂
      let b₁ := projXY q₁
      let b₂ := projXY q₂
      det2D (a₂ - a₁) (b₂ - b₁) ≠ 0 ∧
      0 < cr.sU ∧ cr.sU < 1 ∧ 0 < cr.sO ∧ cr.sO < 1 ∧
      cr.cU = cU ∧ cr.kU = kU ∧ cr.cO = cO ∧ cr.kO = kO ∧
      cr.pt = (1 - cr.sU) • a₁ + cr.sU • a₂ ∧
      cr.pt = (1 - cr.sO) • b₁ + cr.sO • b₂ ∧
      cr.pt ∈ polyEdgeSeg2D polys cU kU ∧
      cr.pt ∈ polyEdgeSeg2D polys cO kO ∧
      projZ p₁ + cr.sU * (projZ p₂ - projZ p₁) < projZ q₁ + cr.sO * (projZ q₂ - projZ q₁) ∧
      (cr.isPos = true ↔ 0 < det2D (b₂ - b₁) (a₂ - a₁)) := by
    intro polys cU kU cO kO cr h
    unfold edgePairCrossingOpt at h
    simp only [decide_eq_true_eq] at h
    split_ifs at h with hdet hcond
    rcases hcond with ⟨hs0, hs1, ht0, ht1, hz⟩
    injection h with hcr
    subst hcr
    dsimp only
    obtain ⟨hpt1, hpt2⟩ := hCramerPt
      (projXY ((polys.getD cU []).getD kU 0))
      (projXY ((polys.getD cU []).getD ((kU + 1) % (polys.getD cU []).length) 0))
      (projXY ((polys.getD cO []).getD kO 0))
      (projXY ((polys.getD cO []).getD ((kO + 1) % (polys.getD cO []).length) 0))
      hdet
    refine ⟨hdet, hs0, hs1, ht0, ht1, rfl, rfl, rfl, rfl, hpt1, hpt2, ?_, ?_, hz, ?_⟩
    · rw [polyEdgeSeg2D, segment_eq_image]
      exact ⟨_, ⟨le_of_lt hs0, le_of_lt hs1⟩, hpt1.symm⟩
    · rw [polyEdgeSeg2D, segment_eq_image]
      exact ⟨_, ⟨le_of_lt ht0, le_of_lt ht1⟩, hpt2.symm⟩
    · simp only [decide_eq_true_eq, det2D, Prod.fst_sub, Prod.snd_sub]

  have hOptDisj : ∀ (polys : List (List R3)) (cU kU cO kO : ℕ),
      Disjoint (polyEdgeSeg2D polys cU kU) (polyEdgeSeg2D polys cO kO) →
      edgePairCrossingOpt polys cU kU cO kO = none := by
    intro polys cU kU cO kO hDisj
    cases hOpt : edgePairCrossingOpt polys cU kU cO kO with
    | none => rfl
    | some cr =>
        have hS := hOptSound polys cU kU cO kO cr hOpt
        exact False.elim (Set.disjoint_left.mp hDisj hS.2.2.2.2.2.2.2.2.2.2.2.1 hS.2.2.2.2.2.2.2.2.2.2.2.2.1)

  have hOptEval : ∀ (polys : List (List R3)) (cU kU cO kO : ℕ) (s₀ t₀ : ℝ),
      let PU := polys.getD cU []
      let PO := polys.getD cO []
      let p₁ := PU.getD kU 0
      let p₂ := PU.getD ((kU + 1) % PU.length) 0
      let q₁ := PO.getD kO 0
      let q₂ := PO.getD ((kO + 1) % PO.length) 0
      let a₁ := projXY p₁
      let a₂ := projXY p₂
      let b₁ := projXY q₁
      let b₂ := projXY q₂
      det2D (a₂ - a₁) (b₂ - b₁) ≠ 0 →
      0 < s₀ → s₀ < 1 → 0 < t₀ → t₀ < 1 →
      (1 - s₀) • a₁ + s₀ • a₂ = (1 - t₀) • b₁ + t₀ • b₂ →
      projZ p₁ + s₀ * (projZ p₂ - projZ p₁) < projZ q₁ + t₀ * (projZ q₂ - projZ q₁) →
      edgePairCrossingOpt polys cO kO cU kU = none ∧
      ∃ cr : RawPolyCrossing,
        edgePairCrossingOpt polys cU kU cO kO = some cr ∧
        cr.cU = cU ∧ cr.kU = kU ∧ cr.sU = s₀ ∧
        cr.cO = cO ∧ cr.kO = kO ∧ cr.sO = t₀ ∧
        cr.pt = (1 - s₀) • a₁ + s₀ • a₂ ∧
        (cr.isPos = true ↔ 0 < det2D (b₂ - b₁) (a₂ - a₁)) := by
    intro polys cU kU cO kO s₀ t₀
    dsimp only
    intro hdet hs0 hs1 ht0 ht1 heq hz
    set PU := polys.getD cU []
    set PO := polys.getD cO []
    set p₁ := PU.getD kU 0
    set p₂ := PU.getD ((kU + 1) % PU.length) 0
    set q₁ := PO.getD kO 0
    set q₂ := PO.getD ((kO + 1) % PO.length) 0
    set a₁ := projXY p₁
    set a₂ := projXY p₂
    set b₁ := projXY q₁
    set b₂ := projXY q₂
    have hdet_raw : (a₂.1 - a₁.1) * (b₂.2 - b₁.2) - (a₂.2 - a₁.2) * (b₂.1 - b₁.1) ≠ 0 := hdet
    have hdet_rev : (b₂.1 - b₁.1) * (a₂.2 - a₁.2) - (b₂.2 - b₁.2) * (a₂.1 - a₁.1) ≠ 0 := by
      intro h0; apply hdet_raw; linarith
    have hx : (1 - s₀) * a₁.1 + s₀ * a₂.1 = (1 - t₀) * b₁.1 + t₀ * b₂.1 := congrArg Prod.fst heq
    have hy : (1 - s₀) * a₁.2 + s₀ * a₂.2 = (1 - t₀) * b₁.2 + t₀ * b₂.2 := congrArg Prod.snd heq
    have hrx : b₁.1 - a₁.1 = s₀ * (a₂.1 - a₁.1) - t₀ * (b₂.1 - b₁.1) := by linarith
    have hry : b₁.2 - a₁.2 = s₀ * (a₂.2 - a₁.2) - t₀ * (b₂.2 - b₁.2) := by linarith
    have hrx' : a₁.1 - b₁.1 = t₀ * (b₂.1 - b₁.1) - s₀ * (a₂.1 - a₁.1) := by linarith
    have hry' : a₁.2 - b₁.2 = t₀ * (b₂.2 - b₁.2) - s₀ * (a₂.2 - a₁.2) := by linarith
    have hs_eq : ((b₁.1 - a₁.1) * (b₂.2 - b₁.2) - (b₁.2 - a₁.2) * (b₂.1 - b₁.1)) /
        ((a₂.1 - a₁.1) * (b₂.2 - b₁.2) - (a₂.2 - a₁.2) * (b₂.1 - b₁.1)) = s₀ := by
      rw [div_eq_iff hdet_raw, hrx, hry]; ring
    have ht_eq : ((b₁.1 - a₁.1) * (a₂.2 - a₁.2) - (b₁.2 - a₁.2) * (a₂.1 - a₁.1)) /
        ((a₂.1 - a₁.1) * (b₂.2 - b₁.2) - (a₂.2 - a₁.2) * (b₂.1 - b₁.1)) = t₀ := by
      rw [div_eq_iff hdet_raw, hrx, hry]; ring
    have hs_rev : ((a₁.1 - b₁.1) * (a₂.2 - a₁.2) - (a₁.2 - b₁.2) * (a₂.1 - a₁.1)) /
        ((b₂.1 - b₁.1) * (a₂.2 - a₁.2) - (b₂.2 - b₁.2) * (a₂.1 - a₁.1)) = t₀ := by
      rw [div_eq_iff hdet_rev, hrx', hry']; ring
    have ht_rev : ((a₁.1 - b₁.1) * (b₂.2 - b₁.2) - (a₁.2 - b₁.2) * (b₂.1 - b₁.1)) /
        ((b₂.1 - b₁.1) * (a₂.2 - a₁.2) - (b₂.2 - b₁.2) * (a₂.1 - a₁.1)) = s₀ := by
      rw [div_eq_iff hdet_rev, hrx', hry']; ring
    constructor
    · unfold edgePairCrossingOpt
      simp only [decide_eq_true_eq]
      change (if (b₂.1 - b₁.1) * (a₂.2 - a₁.2) - (b₂.2 - b₁.2) * (a₂.1 - a₁.1) = 0 then none else _) = none
      rw [if_neg hdet_rev, hs_rev, ht_rev, if_neg]
      intro hbad
      linarith [hbad.2.2.2.2]
    · generalize hOpt_call : edgePairCrossingOpt polys cU kU cO kO = opt
      unfold edgePairCrossingOpt at hOpt_call
      dsimp only at hOpt_call
      simp only [decide_eq_true_eq] at hOpt_call
      have hcond_ok : 0 < ((b₁.1 - a₁.1) * (b₂.2 - b₁.2) - (b₁.2 - a₁.2) * (b₂.1 - b₁.1)) /
            ((a₂.1 - a₁.1) * (b₂.2 - b₁.2) - (a₂.2 - a₁.2) * (b₂.1 - b₁.1)) ∧
          ((b₁.1 - a₁.1) * (b₂.2 - b₁.2) - (b₁.2 - a₁.2) * (b₂.1 - b₁.1)) /
            ((a₂.1 - a₁.1) * (b₂.2 - b₁.2) - (a₂.2 - a₁.2) * (b₂.1 - b₁.1)) < 1 ∧
          0 < ((b₁.1 - a₁.1) * (a₂.2 - a₁.2) - (b₁.2 - a₁.2) * (a₂.1 - a₁.1)) /
            ((a₂.1 - a₁.1) * (b₂.2 - b₁.2) - (a₂.2 - a₁.2) * (b₂.1 - b₁.1)) ∧
          ((b₁.1 - a₁.1) * (a₂.2 - a₁.2) - (b₁.2 - a₁.2) * (a₂.1 - a₁.1)) /
            ((a₂.1 - a₁.1) * (b₂.2 - b₁.2) - (a₂.2 - a₁.2) * (b₂.1 - b₁.1)) < 1 ∧
          projZ p₁ + (((b₁.1 - a₁.1) * (b₂.2 - b₁.2) - (b₁.2 - a₁.2) * (b₂.1 - b₁.1)) /
            ((a₂.1 - a₁.1) * (b₂.2 - b₁.2) - (a₂.2 - a₁.2) * (b₂.1 - b₁.1))) * (projZ p₂ - projZ p₁) <
          projZ q₁ + (((b₁.1 - a₁.1) * (a₂.2 - a₁.2) - (b₁.2 - a₁.2) * (a₂.1 - a₁.1)) /
            ((a₂.1 - a₁.1) * (b₂.2 - b₁.2) - (a₂.2 - a₁.2) * (b₂.1 - b₁.1))) * (projZ q₂ - projZ q₁) := by
        rw [hs_eq, ht_eq]
        exact ⟨hs0, hs1, ht0, ht1, hz⟩
      change (if (a₂.1 - a₁.1) * (b₂.2 - b₁.2) - (a₂.2 - a₁.2) * (b₂.1 - b₁.1) = 0 then none else _) = opt at hOpt_call
      rw [if_neg hdet_raw, if_pos hcond_ok] at hOpt_call
      subst hOpt_call
      refine ⟨_, rfl, rfl, rfl, hs_eq, rfl, rfl, ht_eq, ?_, ?_⟩
      · dsimp only
        rw [hs_eq]
        ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;> ring
      · dsimp only [a₁, a₂, b₁, b₂, p₁, p₂, q₁, q₂, PU, PO]
        simp only [decide_eq_true_eq, det2D, Prod.fst_sub, Prod.snd_sub]

  
  
  
  rcases hCom with ⟨hReg₁, hReg₂, hm_ge1, hDet, ⟨hlen_com, _, hP₁_eq, hP₂_eq⟩, _, _, _⟩
  rcases hSync with ⟨hlen_sync, _, hCat₁, hCat₂, _, _, _, _, hShiftSpec, hExhaust₂, hBgDisj3D, _, _⟩
  rcases hCat₁ with ⟨_, hSound₁, hComp₁, _, _⟩
  rcases hCat₂ with ⟨_, hSound₂, hComp₂, _, _⟩
  rcases hChords with ⟨hVertOut, hChordHits, hChordDisj⟩

  set m := L₁.length
  set a := projXY A
  set b := projXY B
  set c := projXY C
  set T2D := triHull2D (a, b, c)
  have hD : det2D (b - a) (c - a) ≠ 0 := hDet

  
  
  
  have hBaryFrame : ∃ α β γ : ℝ × ℝ → ℝ,
      (∀ x, triBary2D a b c x = (α x, β x, γ x)) ∧
      (∀ x, α x + β x + γ x = 1) ∧
      (∀ x, α x • a + β x • b + γ x • c = x) ∧
      (∀ t x y, α ((1 - t) • x + t • y) = (1 - t) * α x + t * α y) ∧
      (∀ t x y, β ((1 - t) • x + t • y) = (1 - t) * β x + t * β y) ∧
      (∀ t x y, γ ((1 - t) • x + t • y) = (1 - t) * γ x + t * γ y) ∧
      (∀ u, α ((1 - u) • a + u • c) = 1 - u ∧ β ((1 - u) • a + u • c) = 0 ∧ γ ((1 - u) • a + u • c) = u) ∧
      (∀ v, α ((1 - v) • a + v • b) = 1 - v ∧ β ((1 - v) • a + v • b) = v ∧ γ ((1 - v) • a + v • b) = 0) ∧
      (∀ v, α ((1 - v) • b + v • c) = 0 ∧ β ((1 - v) • b + v • c) = 1 - v ∧ γ ((1 - v) • b + v • c) = v) := by
    let D := det2D (b - a) (c - a)
    have hD0 : D ≠ 0 := hD
    let β₀ : ℝ × ℝ → ℝ := fun x => det2D (x - a) (c - a) / D
    let γ₀ : ℝ × ℝ → ℝ := fun x => det2D (b - a) (x - a) / D
    let α₀ : ℝ × ℝ → ℝ := fun x => 1 - β₀ x - γ₀ x
    have hβ_aff : ∀ t x y, β₀ ((1 - t) • x + t • y) = (1 - t) * β₀ x + t * β₀ y := by
      intro t x y
      apply mul_right_cancel₀ hD0
      dsimp only [β₀]
      calc (det2D (((1 - t) • x + t • y) - a) (c - a) / D) * D
          = det2D (((1 - t) • x + t • y) - a) (c - a) := div_mul_cancel₀ _ hD0
        _ = (1 - t) * det2D (x - a) (c - a) + t * det2D (y - a) (c - a) := by
            simp only [det2D, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
              Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
        _ = (1 - t) * (det2D (x - a) (c - a) / D * D) + t * (det2D (y - a) (c - a) / D * D) := by
            rw [div_mul_cancel₀ _ hD0, div_mul_cancel₀ _ hD0]
        _ = ((1 - t) * (det2D (x - a) (c - a) / D) + t * (det2D (y - a) (c - a) / D)) * D := by ring
    have hγ_aff : ∀ t x y, γ₀ ((1 - t) • x + t • y) = (1 - t) * γ₀ x + t * γ₀ y := by
      intro t x y
      apply mul_right_cancel₀ hD0
      dsimp only [γ₀]
      calc (det2D (b - a) (((1 - t) • x + t • y) - a) / D) * D
          = det2D (b - a) (((1 - t) • x + t • y) - a) := div_mul_cancel₀ _ hD0
        _ = (1 - t) * det2D (b - a) (x - a) + t * det2D (b - a) (y - a) := by
            simp only [det2D, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
              Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
        _ = (1 - t) * (det2D (b - a) (x - a) / D * D) + t * (det2D (b - a) (y - a) / D * D) := by
            rw [div_mul_cancel₀ _ hD0, div_mul_cancel₀ _ hD0]
        _ = ((1 - t) * (det2D (b - a) (x - a) / D) + t * (det2D (b - a) (y - a) / D)) * D := by ring
    have hα_aff : ∀ t x y, α₀ ((1 - t) • x + t • y) = (1 - t) * α₀ x + t * α₀ y := by
      intro t x y
      dsimp only [α₀]
      rw [hβ_aff, hγ_aff]
      ring
    refine ⟨α₀, β₀, γ₀, fun _ => rfl, fun _ => by dsimp only [α₀]; ring, ?_,
      hα_aff, hβ_aff, hγ_aff, ?_, ?_, ?_⟩
    · intro x
      ext
      · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
        apply mul_right_cancel₀ hD0
        dsimp only [α₀, β₀, γ₀]
        calc ((1 - det2D (x - a) (c - a) / D - det2D (b - a) (x - a) / D) * a.1 +
              (det2D (x - a) (c - a) / D) * b.1 + (det2D (b - a) (x - a) / D) * c.1) * D
            = a.1 * D + (det2D (x - a) (c - a) / D * D) * (b.1 - a.1) +
              (det2D (b - a) (x - a) / D * D) * (c.1 - a.1) := by ring
          _ = a.1 * D + det2D (x - a) (c - a) * (b.1 - a.1) +
              det2D (b - a) (x - a) * (c.1 - a.1) := by rw [div_mul_cancel₀ _ hD0, div_mul_cancel₀ _ hD0]
          _ = x.1 * D := by simp only [D, det2D, Prod.fst_sub, Prod.snd_sub]; ring
      · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
        apply mul_right_cancel₀ hD0
        dsimp only [α₀, β₀, γ₀]
        calc ((1 - det2D (x - a) (c - a) / D - det2D (b - a) (x - a) / D) * a.2 +
              (det2D (x - a) (c - a) / D) * b.2 + (det2D (b - a) (x - a) / D) * c.2) * D
            = a.2 * D + (det2D (x - a) (c - a) / D * D) * (b.2 - a.2) +
              (det2D (b - a) (x - a) / D * D) * (c.2 - a.2) := by ring
          _ = a.2 * D + det2D (x - a) (c - a) * (b.2 - a.2) +
              det2D (b - a) (x - a) * (c.2 - a.2) := by rw [div_mul_cancel₀ _ hD0, div_mul_cancel₀ _ hD0]
          _ = x.2 * D := by simp only [D, det2D, Prod.fst_sub, Prod.snd_sub]; ring
    · intro u
      have hβ : β₀ ((1 - u) • a + u • c) = 0 := by
        dsimp only [β₀]; rw [div_eq_iff hD0]
        simp only [D, det2D, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      have hγ : γ₀ ((1 - u) • a + u • c) = u := by
        dsimp only [γ₀]; rw [div_eq_iff hD0]
        simp only [D, det2D, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      exact ⟨by dsimp only [α₀]; rw [hβ, hγ]; ring, hβ, hγ⟩
    · intro v
      have hβ : β₀ ((1 - v) • a + v • b) = v := by
        dsimp only [β₀]; rw [div_eq_iff hD0]
        simp only [D, det2D, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      have hγ : γ₀ ((1 - v) • a + v • b) = 0 := by
        dsimp only [γ₀]; rw [div_eq_iff hD0]
        simp only [D, det2D, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      exact ⟨by dsimp only [α₀]; rw [hβ, hγ]; ring, hβ, hγ⟩
    · intro v
      have hβ : β₀ ((1 - v) • b + v • c) = 1 - v := by
        dsimp only [β₀]; rw [div_eq_iff hD0]
        simp only [D, det2D, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      have hγ : γ₀ ((1 - v) • b + v • c) = v := by
        dsimp only [γ₀]; rw [div_eq_iff hD0]
        simp only [D, det2D, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      exact ⟨by dsimp only [α₀]; rw [hβ, hγ]; ring, hβ, hγ⟩

  rcases hBaryFrame with ⟨α, β, γ, h_tb_eq, h_sum, h_recon, h_α_aff, h_β_aff, h_γ_aff,
    h_bary_ac, h_bary_ab, h_bary_bc⟩

  have h_pz_eq : ∀ x, triPlaneZ A B C x = α x * projZ A + β x * projZ B + γ x * projZ C := by
    intro x
    unfold triPlaneZ
    change (triBary2D a b c x).1 * projZ A + (triBary2D a b c x).2.1 * projZ B +
      (triBary2D a b c x).2.2 * projZ C = _
    rw [h_tb_eq x]

  have h_pz_aff : ∀ t x y,
      triPlaneZ A B C ((1 - t) • x + t • y) =
        (1 - t) * triPlaneZ A B C x + t * triPlaneZ A B C y := by
    intro t x y
    rw [h_pz_eq, h_pz_eq, h_pz_eq, h_α_aff, h_β_aff, h_γ_aff]
    ring

  have h_conv3 : ∀ {E : Type} [AddCommGroup E] [Module ℝ E] (v₀ v₁ v₂ : E) (w₀ w₁ w₂ : ℝ),
      0 ≤ w₀ → 0 ≤ w₁ → 0 ≤ w₂ → w₀ + w₁ + w₂ = 1 →
      w₀ • v₀ + w₁ • v₁ + w₂ • v₂ ∈ convexHull ℝ ({v₀, v₁, v₂} : Set E) := by
    intro E _ _ v₀ v₁ v₂ w₀ w₁ w₂ hw₀ hw₁ hw₂ hsum
    have hv₀ : v₀ ∈ convexHull ℝ ({v₀, v₁, v₂} : Set E) := subset_convexHull ℝ _ (by simp)
    have hv₁ : v₁ ∈ convexHull ℝ ({v₀, v₁, v₂} : Set E) := subset_convexHull ℝ _ (by simp)
    have hv₂ : v₂ ∈ convexHull ℝ ({v₀, v₁, v₂} : Set E) := subset_convexHull ℝ _ (by simp)
    by_cases h12 : w₁ + w₂ = 0
    · have hw₁0 : w₁ = 0 := by linarith
      have hw₂0 : w₂ = 0 := by linarith
      have hw₀1 : w₀ = 1 := by linarith
      simpa [hw₀1, hw₁0, hw₂0] using hv₀
    · have h12_pos : 0 < w₁ + w₂ := lt_of_le_of_ne (by linarith) (Ne.symm h12)
      let u := (w₁ / (w₁ + w₂)) • v₁ + (w₂ / (w₁ + w₂)) • v₂
      have hu : u ∈ convexHull ℝ ({v₀, v₁, v₂} : Set E) :=
        (convex_convexHull ℝ _) hv₁ hv₂ (div_nonneg hw₁ (le_of_lt h12_pos))
          (div_nonneg hw₂ (le_of_lt h12_pos)) (by rw [← add_div, div_self h12])
      have hcomb : w₀ • v₀ + (w₁ + w₂) • u ∈ convexHull ℝ ({v₀, v₁, v₂} : Set E) :=
        (convex_convexHull ℝ _) hv₀ hu hw₀ (le_of_lt h12_pos) (by linarith)
      have heq_u : w₀ • v₀ + (w₁ + w₂) • u = w₀ • v₀ + w₁ • v₁ + w₂ • v₂ := by
        dsimp only [u]
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h12, mul_div_cancel₀ _ h12, add_assoc]
      rwa [← heq_u]

  have h_T2D_iff : ∀ x, x ∈ T2D ↔ (0 ≤ α x ∧ 0 ≤ β x ∧ 0 ≤ γ x) := by
    intro x
    constructor
    · intro hx
      let S : Set (ℝ × ℝ) := {y | 0 ≤ α y ∧ 0 ≤ β y ∧ 0 ≤ γ y}
      have hS_conv : Convex ℝ S := by
        intro y₁ hy₁ y₂ hy₂ r₁ r₂ hr₁ hr₂ hrsum
        have hr₁_eq : r₁ = 1 - r₂ := by linarith
        rw [hr₁_eq]
        refine ⟨?_, ?_, ?_⟩
        · rw [h_α_aff]; nlinarith [hy₁.1, hy₂.1]
        · rw [h_β_aff]; nlinarith [hy₁.2.1, hy₂.2.1]
        · rw [h_γ_aff]; nlinarith [hy₁.2.2, hy₂.2.2]
      have hsub : ({a, b, c} : Set (ℝ × ℝ)) ⊆ S := by
        intro y hy
        rcases hy with rfl | rfl | rfl
        · obtain ⟨h1, h2, h3⟩ := h_bary_ac 0; simp at h1 h2 h3; exact ⟨by linarith, by linarith, by linarith⟩
        · obtain ⟨h1, h2, h3⟩ := h_bary_ab 1; simp at h1 h2 h3; exact ⟨by linarith, by linarith, by linarith⟩
        · obtain ⟨h1, h2, h3⟩ := h_bary_ac 1; simp at h1 h2 h3; exact ⟨by linarith, by linarith, by linarith⟩
      exact convexHull_min hsub hS_conv hx
    · intro ⟨hα0, hβ0, hγ0⟩
      rw [← h_recon x]
      exact h_conv3 a b c (α x) (β x) (γ x) hα0 hβ0 hγ0 (h_sum x)

  have h_lift3D : ∀ X : R3, projXY X ∈ T2D → projZ X = triPlaneZ A B C (projXY X) →
      X ∈ convexHull ℝ ({A, B, C} : Set R3) := by
    intro X hX_xy hX_z
    obtain ⟨hα0, hβ0, hγ0⟩ := (h_T2D_iff (projXY X)).mp hX_xy
    let x := projXY X
    let Y : R3 := α x • A + β x • B + γ x • C
    have hY_mem : Y ∈ convexHull ℝ ({A, B, C} : Set R3) :=
      h_conv3 A B C (α x) (β x) (γ x) hα0 hβ0 hγ0 (h_sum x)
    have hXY : X = Y := by
      have hrec := h_recon x
      have hx0 : α x * A 0 + β x * B 0 + γ x * C 0 = X 0 := congrArg Prod.fst hrec
      have hx1 : α x * A 1 + β x * B 1 + γ x * C 1 = X 1 := congrArg Prod.snd hrec
      have hx2 : X 2 = α x * A 2 + β x * B 2 + γ x * C 2 := by
        rw [h_pz_eq] at hX_z; exact hX_z
      ext j
      fin_cases j
      · simpa [Y] using hx0.symm
      · simpa [Y] using hx1.symm
      · simpa [Y] using hx2
    rwa [hXY]

  
  
  
  have hSingleChord : ∀ (P₀ P₁ : R3),
      projXY P₀ ∉ T2D →
      projXY P₁ ∉ T2D →
      Disjoint (segment ℝ P₀ P₁) (convexHull ℝ ({A, B, C} : Set R3)) →
      (segment ℝ (projXY P₀) (projXY P₁) ∩ openSegment ℝ a c).Nonempty →
      (segment ℝ (projXY P₀) (projXY P₁) ∩
        (openSegment ℝ a b ∪ openSegment ℝ b c)).Nonempty →
      let p₀ := projXY P₀
      let p₁ := projXY P₁
      ∃ (s₁ u₁ s₂ v₁ : ℝ) (exitAB : Bool),
        0 < s₁ ∧ s₁ < 1 ∧ 0 < u₁ ∧ u₁ < 1 ∧
        0 < s₂ ∧ s₂ < 1 ∧ 0 < v₁ ∧ v₁ < 1 ∧
        (1 - s₁) • p₀ + s₁ • p₁ = (1 - u₁) • a + u₁ • c ∧
        (1 - u₁) • a + u₁ • c ∈ T2D ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1,
          (1 - s) • p₀ + s • p₁ ∈ T2D ↔ s ∈ Set.Icc (min s₁ s₂) (max s₁ s₂)) ∧
        let z_bg := fun s : ℝ => projZ P₀ + s * (projZ P₁ - projZ P₀)
        let z_ac := projZ A + u₁ * (projZ C - projZ A)
        if exitAB then
          (1 - s₂) • p₀ + s₂ • p₁ = (1 - v₁) • a + v₁ • b ∧
          (1 - v₁) • a + v₁ • b ∈ T2D ∧
          Disjoint (segment ℝ p₀ p₁) (segment ℝ b c) ∧
          det2D (c - a) (p₁ - p₀) ≠ 0 ∧
          det2D (b - a) (p₁ - p₀) ≠ 0 ∧
          0 < det2D (c - a) (p₁ - p₀) * det2D (b - a) (p₁ - p₀) ∧
          ((z_ac < z_bg s₁ ∧ projZ A + v₁ * (projZ B - projZ A) < z_bg s₂) ∨
           (z_bg s₁ < z_ac ∧ z_bg s₂ < projZ A + v₁ * (projZ B - projZ A)))
        else
          (1 - s₂) • p₀ + s₂ • p₁ = (1 - v₁) • b + v₁ • c ∧
          (1 - v₁) • b + v₁ • c ∈ T2D ∧
          Disjoint (segment ℝ p₀ p₁) (segment ℝ a b) ∧
          det2D (c - a) (p₁ - p₀) ≠ 0 ∧
          det2D (c - b) (p₁ - p₀) ≠ 0 ∧
          0 < det2D (c - a) (p₁ - p₀) * det2D (c - b) (p₁ - p₀) ∧
          ((z_ac < z_bg s₁ ∧ projZ B + v₁ * (projZ C - projZ B) < z_bg s₂) ∨
           (z_bg s₁ < z_ac ∧ z_bg s₂ < projZ B + v₁ * (projZ C - projZ B))) := by
    intro P₀ P₁ hp₀_out hp₁_out hDisj3D hHitAC hHitSub
    dsimp only
    set p₀ := projXY P₀
    set p₁ := projXY P₁
    rcases hHitAC with ⟨q₁, hq₁_seg, hq₁_ac⟩
    rw [segment_eq_image] at hq₁_seg
    rcases hq₁_seg with ⟨s₁, ⟨hs₁_ge0, hs₁_le1⟩, hq₁_p⟩
    rw [openSegment_eq_image] at hq₁_ac
    rcases hq₁_ac with ⟨u₁, ⟨hu₁_gt0, hu₁_lt1⟩, hq₁_u⟩
    dsimp only at hq₁_p hq₁_u
    have hq₁_T2D : (1 - u₁) • a + u₁ • c ∈ T2D := by
      rw [h_T2D_iff]
      obtain ⟨hα, hβ, hγ⟩ := h_bary_ac u₁
      exact ⟨by linarith, by linarith, by linarith⟩
    have hs₁_gt0 : 0 < s₁ := by
      apply lt_of_le_of_ne hs₁_ge0
      intro hs0; subst hs0
      simp at hq₁_p
      have hmem : p₀ ∈ T2D := by rwa [hq₁_p, ← hq₁_u]
      exact hp₀_out hmem
    have hs₁_lt1 : s₁ < 1 := by
      apply lt_of_le_of_ne hs₁_le1
      intro hs1; subst hs1
      simp at hq₁_p
      have hmem : p₁ ∈ T2D := by rwa [hq₁_p, ← hq₁_u]
      exact hp₁_out hmem
    have h_tau_icc : ∀ s₂ : ℝ, s₂ ≠ s₁ → ∀ s : ℝ,
        (0 ≤ (s - s₁) / (s₂ - s₁) ∧ (s - s₁) / (s₂ - s₁) ≤ 1) ↔
          s ∈ Set.Icc (min s₁ s₂) (max s₁ s₂) := by
      intro s₂ hne s
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hneg : s₂ - s₁ < 0 := by linarith
        rw [min_eq_right (le_of_lt hlt), max_eq_left (le_of_lt hlt), Set.mem_Icc]
        rw [div_nonneg_iff, div_le_iff_of_neg hneg]
        constructor
        · rintro ⟨(⟨_, hbad⟩ | ⟨h1, _⟩), h2⟩
          · linarith
          · exact ⟨by linarith, by linarith⟩
        · rintro ⟨h1, h2⟩
          exact ⟨Or.inr ⟨by linarith, le_of_lt hneg⟩, by linarith⟩
      · have hpos : 0 < s₂ - s₁ := by linarith
        rw [min_eq_left (le_of_lt hgt), max_eq_right (le_of_lt hgt), Set.mem_Icc]
        rw [div_nonneg_iff, div_le_iff₀ hpos]
        constructor
        · rintro ⟨(⟨h1, _⟩ | ⟨_, hbad⟩), h2⟩
          · exact ⟨by linarith, by linarith⟩
          · linarith
        · rintro ⟨h1, h2⟩
          exact ⟨Or.inl ⟨by linarith, le_of_lt hpos⟩, by linarith⟩
    have h_zgap : ∀ s₂ : ℝ, 0 < s₂ → s₂ < 1 →
        (1 - s₂) • p₀ + s₂ • p₁ ∈ T2D →
        let z_bg := fun s : ℝ => projZ P₀ + s * (projZ P₁ - projZ P₀)
        let z₁ := triPlaneZ A B C ((1 - s₁) • p₀ + s₁ • p₁)
        let z₂ := triPlaneZ A B C ((1 - s₂) • p₀ + s₂ • p₁)
        (z₁ < z_bg s₁ ∧ z₂ < z_bg s₂) ∨ (z_bg s₁ < z₁ ∧ z_bg s₂ < z₂) := by
      intro s₂ hs₂_gt0 hs₂_lt1 hw₁_T2D z_bg z₁ z₂
      let g₁ := z₁ - z_bg s₁
      let g₂ := z₂ - z_bg s₂
      have hg_ne : ∀ θ ∈ Set.Icc (0 : ℝ) 1, (1 - θ) * g₁ + θ * g₂ ≠ 0 := by
        rintro θ ⟨hθ0, hθ1⟩ hzero
        let sθ := (1 - θ) * s₁ + θ * s₂
        have hsθ_0 : 0 ≤ sθ := by dsimp only [sθ]; nlinarith
        have hsθ_1 : sθ ≤ 1 := by dsimp only [sθ]; nlinarith
        let Xθ : R3 := (1 - sθ) • P₀ + sθ • P₁
        have hXθ_seg : Xθ ∈ segment ℝ P₀ P₁ := by
          rw [segment_eq_image]; exact ⟨sθ, ⟨hsθ_0, hsθ_1⟩, rfl⟩
        have hφ_eq : projXY Xθ =
            (1 - θ) • ((1 - s₁) • p₀ + s₁ • p₁) + θ • ((1 - s₂) • p₀ + s₂ • p₁) := by
          ext <;> simp [Xθ, projXY, p₀, p₁, sθ] <;> ring
        have hXθ_T2D : projXY Xθ ∈ T2D := by
          rw [hφ_eq]
          have hq₁_mem : (1 - s₁) • p₀ + s₁ • p₁ ∈ T2D := by rwa [hq₁_p, ← hq₁_u]
          exact (convex_convexHull ℝ _) hq₁_mem hw₁_T2D (by linarith) hθ0 (by ring)
        have hXθ_z : projZ Xθ = triPlaneZ A B C (projXY Xθ) := by
          rw [hφ_eq, h_pz_aff]
          have hz_raw : projZ Xθ = (1 - sθ) * projZ P₀ + sθ * projZ P₁ := by
            simp [Xθ, projZ]
          rw [hz_raw]
          dsimp only [g₁, g₂, z₁, z₂, z_bg, sθ] at hzero ⊢
          linarith
        exact Set.disjoint_left.mp hDisj3D hXθ_seg (h_lift3D Xθ hXθ_T2D hXθ_z)
      have hg₁_ne : g₁ ≠ 0 := by simpa using hg_ne 0 ⟨le_rfl, zero_le_one⟩
      have hg₂_ne : g₂ ≠ 0 := by simpa using hg_ne 1 ⟨zero_le_one, le_rfl⟩
      rcases lt_or_gt_of_ne hg₁_ne with hg₁_neg | hg₁_pos
      · rcases lt_or_gt_of_ne hg₂_ne with hg₂_neg | hg₂_pos
        · left; dsimp only [g₁, g₂] at hg₁_neg hg₂_neg; exact ⟨by linarith, by linarith⟩
        · exfalso
          let θ := g₁ / (g₁ - g₂)
          have hden : g₁ - g₂ < 0 := by linarith
          have hθ0 : 0 ≤ θ := div_nonneg_of_nonpos (le_of_lt hg₁_neg) (le_of_lt hden)
          have hθ1 : θ ≤ 1 := (div_le_iff_of_neg hden).mpr (by linarith)
          apply hg_ne θ ⟨hθ0, hθ1⟩
          apply mul_right_cancel₀ (ne_of_lt hden)
          calc ((1 - g₁ / (g₁ - g₂)) * g₁ + (g₁ / (g₁ - g₂)) * g₂) * (g₁ - g₂)
              = (g₁ - g₂ - g₁ / (g₁ - g₂) * (g₁ - g₂)) * g₁ + (g₁ / (g₁ - g₂) * (g₁ - g₂)) * g₂ := by ring
            _ = 0 * (g₁ - g₂) := by rw [div_mul_cancel₀ _ (ne_of_lt hden)]; ring
      · rcases lt_or_gt_of_ne hg₂_ne with hg₂_neg | hg₂_pos
        · exfalso
          let θ := g₁ / (g₁ - g₂)
          have hden : 0 < g₁ - g₂ := by linarith
          have hθ0 : 0 ≤ θ := div_nonneg (le_of_lt hg₁_pos) (le_of_lt hden)
          have hθ1 : θ ≤ 1 := (div_le_iff₀ hden).mpr (by linarith)
          apply hg_ne θ ⟨hθ0, hθ1⟩
          apply mul_right_cancel₀ (ne_of_gt hden)
          calc ((1 - g₁ / (g₁ - g₂)) * g₁ + (g₁ / (g₁ - g₂)) * g₂) * (g₁ - g₂)
              = (g₁ - g₂ - g₁ / (g₁ - g₂) * (g₁ - g₂)) * g₁ + (g₁ / (g₁ - g₂) * (g₁ - g₂)) * g₂ := by ring
            _ = 0 * (g₁ - g₂) := by rw [div_mul_cancel₀ _ (ne_of_gt hden)]; ring
        · right; dsimp only [g₁, g₂] at hg₁_pos hg₂_pos; exact ⟨by linarith, by linarith⟩
    have h_pz_ac : triPlaneZ A B C ((1 - u₁) • a + u₁ • c) = projZ A + u₁ * (projZ C - projZ A) := by
      obtain ⟨hα, hβ, hγ⟩ := h_bary_ac u₁
      rw [h_pz_eq, hα, hβ, hγ]; ring
    rcases hHitSub with ⟨w₁, hw₁_seg, hw₁_ab | hw₁_bc⟩
    · 
      rw [segment_eq_image] at hw₁_seg
      rcases hw₁_seg with ⟨s₂, ⟨hs₂_ge0, hs₂_le1⟩, hw₁_p⟩
      rw [openSegment_eq_image] at hw₁_ab
      rcases hw₁_ab with ⟨v₁, ⟨hv₁_gt0, hv₁_lt1⟩, hw₁_v⟩
      dsimp only at hw₁_p hw₁_v
      have hw₁_T2D : (1 - v₁) • a + v₁ • b ∈ T2D := by
        rw [h_T2D_iff]
        obtain ⟨hα, hβ, hγ⟩ := h_bary_ab v₁
        exact ⟨by linarith, by linarith, by linarith⟩
      have hs₂_gt0 : 0 < s₂ := by
        apply lt_of_le_of_ne hs₂_ge0
        intro hs0; subst hs0; simp at hw₁_p
        have hmem : p₀ ∈ T2D := by rwa [hw₁_p, ← hw₁_v]
        exact hp₀_out hmem
      have hs₂_lt1 : s₂ < 1 := by
        apply lt_of_le_of_ne hs₂_le1
        intro hs1; subst hs1; simp at hw₁_p
        have hmem : p₁ ∈ T2D := by rwa [hw₁_p, ← hw₁_v]
        exact hp₁_out hmem
      have hs₂_ne_s₁ : s₂ ≠ s₁ := by
        intro heq; subst heq
        have hqw : (1 - v₁) • a + v₁ • b = (1 - u₁) • a + u₁ • c := by
          rw [hw₁_v, ← hw₁_p, hq₁_p, ← hq₁_u]
        have hβw := (h_bary_ab v₁).2.1
        have hβq := (h_bary_ac u₁).2.1
        rw [hqw] at hβw
        linarith
      have hds_ne : s₂ - s₁ ≠ 0 := sub_ne_zero.mpr hs₂_ne_s₁
      have h_reparam : ∀ s : ℝ,
          (1 - s) • p₀ + s • p₁ =
            (1 - (s - s₁) / (s₂ - s₁)) • ((1 - u₁) • a + u₁ • c) +
            ((s - s₁) / (s₂ - s₁)) • ((1 - v₁) • a + v₁ • b) := by
        intro s
        rw [hq₁_u, ← hq₁_p, hw₁_v, ← hw₁_p]
        ext
        · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
          apply mul_right_cancel₀ hds_ne
          calc ((1 - s) * p₀.1 + s * p₁.1) * (s₂ - s₁)
              = (s₂ - s₁ - (s - s₁)) * ((1 - s₁) * p₀.1 + s₁ * p₁.1) +
                (s - s₁) * ((1 - s₂) * p₀.1 + s₂ * p₁.1) := by ring
            _ = (s₂ - s₁ - (s - s₁) / (s₂ - s₁) * (s₂ - s₁)) * ((1 - s₁) * p₀.1 + s₁ * p₁.1) +
                ((s - s₁) / (s₂ - s₁) * (s₂ - s₁)) * ((1 - s₂) * p₀.1 + s₂ * p₁.1) := by
                rw [div_mul_cancel₀ _ hds_ne]
            _ = ((1 - (s - s₁) / (s₂ - s₁)) * ((1 - s₁) * p₀.1 + s₁ * p₁.1) +
                (s - s₁) / (s₂ - s₁) * ((1 - s₂) * p₀.1 + s₂ * p₁.1)) * (s₂ - s₁) := by ring
        · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
          apply mul_right_cancel₀ hds_ne
          calc ((1 - s) * p₀.2 + s * p₁.2) * (s₂ - s₁)
              = (s₂ - s₁ - (s - s₁)) * ((1 - s₁) * p₀.2 + s₁ * p₁.2) +
                (s - s₁) * ((1 - s₂) * p₀.2 + s₂ * p₁.2) := by ring
            _ = (s₂ - s₁ - (s - s₁) / (s₂ - s₁) * (s₂ - s₁)) * ((1 - s₁) * p₀.2 + s₁ * p₁.2) +
                ((s - s₁) / (s₂ - s₁) * (s₂ - s₁)) * ((1 - s₂) * p₀.2 + s₂ * p₁.2) := by
                rw [div_mul_cancel₀ _ hds_ne]
            _ = ((1 - (s - s₁) / (s₂ - s₁)) * ((1 - s₁) * p₀.2 + s₁ * p₁.2) +
                (s - s₁) / (s₂ - s₁) * ((1 - s₂) * p₀.2 + s₂ * p₁.2)) * (s₂ - s₁) := by ring
      have h_bary_s : ∀ s : ℝ,
          let τ := (s - s₁) / (s₂ - s₁)
          α ((1 - s) • p₀ + s • p₁) = (1 - τ) * (1 - u₁) + τ * (1 - v₁) ∧
          β ((1 - s) • p₀ + s • p₁) = τ * v₁ ∧
          γ ((1 - s) • p₀ + s • p₁) = (1 - τ) * u₁ := by
        intro s
        obtain ⟨hαq, hβq, hγq⟩ := h_bary_ac u₁
        obtain ⟨hαw, hβw, hγw⟩ := h_bary_ab v₁
        rw [h_reparam s, h_α_aff, h_β_aff, h_γ_aff, hαq, hβq, hγq, hαw, hβw, hγw]
        exact ⟨by ring, by ring, by ring⟩
      refine ⟨s₁, u₁, s₂, v₁, true, hs₁_gt0, hs₁_lt1, hu₁_gt0, hu₁_lt1,
        hs₂_gt0, hs₂_lt1, hv₁_gt0, hv₁_lt1, hq₁_p.trans hq₁_u.symm, hq₁_T2D, ?_, ?_⟩
      · intro s _
        rw [h_T2D_iff, ← h_tau_icc s₂ hs₂_ne_s₁ s]
        obtain ⟨hαs, hβs, hγs⟩ := h_bary_s s
        rw [hαs, hβs, hγs]
        constructor
        · rintro ⟨_, hβ0, hγ0⟩
          exact ⟨by nlinarith, by nlinarith⟩
        · rintro ⟨hτ0, hτ1⟩
          exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
      · have hp_scaled : (s₂ - s₁) • (p₁ - p₀) =
            ((1 - v₁) • a + v₁ • b) - ((1 - u₁) • a + u₁ • c) := by
          rw [hq₁_u, ← hq₁_p, hw₁_v, ← hw₁_p]
          ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
            Prod.fst_add, Prod.snd_add, smul_eq_mul] <;> ring
        have hdet_ac : det2D (c - a) (p₁ - p₀) = (-v₁ * det2D (b - a) (c - a)) / (s₂ - s₁) := by
          rw [eq_div_iff hds_ne]
          calc det2D (c - a) (p₁ - p₀) * (s₂ - s₁)
              = det2D (c - a) ((s₂ - s₁) • (p₁ - p₀)) := by
                simp only [det2D, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
            _ = det2D (c - a) (((1 - v₁) • a + v₁ • b) - ((1 - u₁) • a + u₁ • c)) := by rw [hp_scaled]
            _ = -v₁ * det2D (b - a) (c - a) := by
                simp only [det2D, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
                  Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
        have hdet_ab : det2D (b - a) (p₁ - p₀) = (-u₁ * det2D (b - a) (c - a)) / (s₂ - s₁) := by
          rw [eq_div_iff hds_ne]
          calc det2D (b - a) (p₁ - p₀) * (s₂ - s₁)
              = det2D (b - a) ((s₂ - s₁) • (p₁ - p₀)) := by
                simp only [det2D, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
            _ = det2D (b - a) (((1 - v₁) • a + v₁ • b) - ((1 - u₁) • a + u₁ • c)) := by rw [hp_scaled]
            _ = -u₁ * det2D (b - a) (c - a) := by
                simp only [det2D, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
                  Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
        have hdet_ac_ne : det2D (c - a) (p₁ - p₀) ≠ 0 := by
          rw [hdet_ac]; exact div_ne_zero (mul_ne_zero (by linarith) hD) hds_ne
        have hdet_ab_ne : det2D (b - a) (p₁ - p₀) ≠ 0 := by
          rw [hdet_ab]; exact div_ne_zero (mul_ne_zero (by linarith) hD) hds_ne
        have hdet_prod : 0 < det2D (c - a) (p₁ - p₀) * det2D (b - a) (p₁ - p₀) := by
          rw [hdet_ac, hdet_ab]
          have hsq_D : 0 < det2D (b - a) (c - a) ^ 2 := sq_pos_of_ne_zero hD
          have hsq_s : 0 < (s₂ - s₁) ^ 2 := sq_pos_of_ne_zero hds_ne
          have hnum : 0 < u₁ * v₁ * det2D (b - a) (c - a) ^ 2 :=
            mul_pos (mul_pos hu₁_gt0 hv₁_gt0) hsq_D
          have heq_p : ((-v₁ * det2D (b - a) (c - a)) / (s₂ - s₁)) *
              ((-u₁ * det2D (b - a) (c - a)) / (s₂ - s₁)) =
              (u₁ * v₁ * det2D (b - a) (c - a) ^ 2) / (s₂ - s₁) ^ 2 := by
            rw [div_mul_div_comm]; congr 1 <;> ring
          rw [heq_p]
          exact div_pos hnum hsq_s
        have hdisj_bc : Disjoint (segment ℝ p₀ p₁) (segment ℝ b c) := by
          rw [Set.disjoint_left]
          intro x hx_p hx_bc
          rw [segment_eq_image] at hx_p hx_bc
          rcases hx_p with ⟨s, _, rfl⟩
          rcases hx_bc with ⟨t, ⟨ht0, ht1⟩, hbc_eq⟩
          dsimp only at hbc_eq ⊢
          have hbc_T2D : (1 - t) • b + t • c ∈ T2D := by
            rw [h_T2D_iff]; obtain ⟨hαt, hβt, hγt⟩ := h_bary_bc t
            exact ⟨by linarith, by linarith, by linarith⟩
          rw [hbc_eq, h_T2D_iff] at hbc_T2D
          obtain ⟨hαs, hβs, hγs⟩ := h_bary_s s
          rw [hαs, hβs, hγs] at hbc_T2D
          set τ := (s - s₁) / (s₂ - s₁)
          have hτ0 : 0 ≤ τ := by nlinarith [hbc_T2D.2.1]
          have hτ1 : τ ≤ 1 := by nlinarith [hbc_T2D.2.2]
          have hα_pos : 0 < α ((1 - s) • p₀ + s • p₁) := by
            rw [hαs]
            by_cases hτ_gt : 0 < τ
            · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (by linarith))
                (mul_pos hτ_gt (by linarith))
            · have hτ_eq : τ = 0 := by linarith
              rw [hτ_eq]; linarith
          have hα_zero : α ((1 - t) • b + t • c) = 0 := (h_bary_bc t).1
          rw [hbc_eq] at hα_zero
          linarith
        have h_pz_ab : triPlaneZ A B C ((1 - v₁) • a + v₁ • b) = projZ A + v₁ * (projZ B - projZ A) := by
          obtain ⟨hα, hβ, hγ⟩ := h_bary_ab v₁
          rw [h_pz_eq, hα, hβ, hγ]; ring
        have hz_both := h_zgap s₂ hs₂_gt0 hs₂_lt1 (by rwa [hw₁_p, ← hw₁_v])
        dsimp only at hz_both
        rw [hq₁_p, ← hq₁_u, h_pz_ac, hw₁_p, ← hw₁_v, h_pz_ab] at hz_both
        exact ⟨hw₁_p.trans hw₁_v.symm, hw₁_T2D, hdisj_bc, hdet_ac_ne, hdet_ab_ne, hdet_prod, hz_both⟩
    · 
      rw [segment_eq_image] at hw₁_seg
      rcases hw₁_seg with ⟨s₂, ⟨hs₂_ge0, hs₂_le1⟩, hw₁_p⟩
      rw [openSegment_eq_image] at hw₁_bc
      rcases hw₁_bc with ⟨v₁, ⟨hv₁_gt0, hv₁_lt1⟩, hw₁_v⟩
      dsimp only at hw₁_p hw₁_v
      have hw₁_T2D : (1 - v₁) • b + v₁ • c ∈ T2D := by
        rw [h_T2D_iff]
        obtain ⟨hα, hβ, hγ⟩ := h_bary_bc v₁
        exact ⟨by linarith, by linarith, by linarith⟩
      have hs₂_gt0 : 0 < s₂ := by
        apply lt_of_le_of_ne hs₂_ge0
        intro hs0; subst hs0; simp at hw₁_p
        have hmem : p₀ ∈ T2D := by rwa [hw₁_p, ← hw₁_v]
        exact hp₀_out hmem
      have hs₂_lt1 : s₂ < 1 := by
        apply lt_of_le_of_ne hs₂_le1
        intro hs1; subst hs1; simp at hw₁_p
        have hmem : p₁ ∈ T2D := by rwa [hw₁_p, ← hw₁_v]
        exact hp₁_out hmem
      have hs₂_ne_s₁ : s₂ ≠ s₁ := by
        intro heq; subst heq
        have hqw : (1 - v₁) • b + v₁ • c = (1 - u₁) • a + u₁ • c := by
          rw [hw₁_v, ← hw₁_p, hq₁_p, ← hq₁_u]
        have hβw := (h_bary_bc v₁).2.1
        have hβq := (h_bary_ac u₁).2.1
        rw [hqw] at hβw
        linarith
      have hds_ne : s₂ - s₁ ≠ 0 := sub_ne_zero.mpr hs₂_ne_s₁
      have h_reparam : ∀ s : ℝ,
          (1 - s) • p₀ + s • p₁ =
            (1 - (s - s₁) / (s₂ - s₁)) • ((1 - u₁) • a + u₁ • c) +
            ((s - s₁) / (s₂ - s₁)) • ((1 - v₁) • b + v₁ • c) := by
        intro s
        rw [hq₁_u, ← hq₁_p, hw₁_v, ← hw₁_p]
        ext
        · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
          apply mul_right_cancel₀ hds_ne
          calc ((1 - s) * p₀.1 + s * p₁.1) * (s₂ - s₁)
              = (s₂ - s₁ - (s - s₁)) * ((1 - s₁) * p₀.1 + s₁ * p₁.1) +
                (s - s₁) * ((1 - s₂) * p₀.1 + s₂ * p₁.1) := by ring
            _ = (s₂ - s₁ - (s - s₁) / (s₂ - s₁) * (s₂ - s₁)) * ((1 - s₁) * p₀.1 + s₁ * p₁.1) +
                ((s - s₁) / (s₂ - s₁) * (s₂ - s₁)) * ((1 - s₂) * p₀.1 + s₂ * p₁.1) := by
                rw [div_mul_cancel₀ _ hds_ne]
            _ = ((1 - (s - s₁) / (s₂ - s₁)) * ((1 - s₁) * p₀.1 + s₁ * p₁.1) +
                (s - s₁) / (s₂ - s₁) * ((1 - s₂) * p₀.1 + s₂ * p₁.1)) * (s₂ - s₁) := by ring
        · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
          apply mul_right_cancel₀ hds_ne
          calc ((1 - s) * p₀.2 + s * p₁.2) * (s₂ - s₁)
              = (s₂ - s₁ - (s - s₁)) * ((1 - s₁) * p₀.2 + s₁ * p₁.2) +
                (s - s₁) * ((1 - s₂) * p₀.2 + s₂ * p₁.2) := by ring
            _ = (s₂ - s₁ - (s - s₁) / (s₂ - s₁) * (s₂ - s₁)) * ((1 - s₁) * p₀.2 + s₁ * p₁.2) +
                ((s - s₁) / (s₂ - s₁) * (s₂ - s₁)) * ((1 - s₂) * p₀.2 + s₂ * p₁.2) := by
                rw [div_mul_cancel₀ _ hds_ne]
            _ = ((1 - (s - s₁) / (s₂ - s₁)) * ((1 - s₁) * p₀.2 + s₁ * p₁.2) +
                (s - s₁) / (s₂ - s₁) * ((1 - s₂) * p₀.2 + s₂ * p₁.2)) * (s₂ - s₁) := by ring
      have h_bary_s : ∀ s : ℝ,
          let τ := (s - s₁) / (s₂ - s₁)
          α ((1 - s) • p₀ + s • p₁) = (1 - τ) * (1 - u₁) ∧
          β ((1 - s) • p₀ + s • p₁) = τ * (1 - v₁) ∧
          γ ((1 - s) • p₀ + s • p₁) = (1 - τ) * u₁ + τ * v₁ := by
        intro s
        obtain ⟨hαq, hβq, hγq⟩ := h_bary_ac u₁
        obtain ⟨hαw, hβw, hγw⟩ := h_bary_bc v₁
        rw [h_reparam s, h_α_aff, h_β_aff, h_γ_aff, hαq, hβq, hγq, hαw, hβw, hγw]
        exact ⟨by ring, by ring, by ring⟩
      refine ⟨s₁, u₁, s₂, v₁, false, hs₁_gt0, hs₁_lt1, hu₁_gt0, hu₁_lt1,
        hs₂_gt0, hs₂_lt1, hv₁_gt0, hv₁_lt1, hq₁_p.trans hq₁_u.symm, hq₁_T2D, ?_, ?_⟩
      · intro s _
        rw [h_T2D_iff, ← h_tau_icc s₂ hs₂_ne_s₁ s]
        obtain ⟨hαs, hβs, hγs⟩ := h_bary_s s
        rw [hαs, hβs, hγs]
        constructor
        · rintro ⟨hα0, hβ0, _⟩
          exact ⟨by nlinarith, by nlinarith⟩
        · rintro ⟨hτ0, hτ1⟩
          exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hp_scaled : (s₂ - s₁) • (p₁ - p₀) =
            ((1 - v₁) • b + v₁ • c) - ((1 - u₁) • a + u₁ • c) := by
          rw [hq₁_u, ← hq₁_p, hw₁_v, ← hw₁_p]
          ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
            Prod.fst_add, Prod.snd_add, smul_eq_mul] <;> ring
        have hdet_ac : det2D (c - a) (p₁ - p₀) = (-(1 - v₁) * det2D (b - a) (c - a)) / (s₂ - s₁) := by
          rw [eq_div_iff hds_ne]
          calc det2D (c - a) (p₁ - p₀) * (s₂ - s₁)
              = det2D (c - a) ((s₂ - s₁) • (p₁ - p₀)) := by
                simp only [det2D, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
            _ = det2D (c - a) (((1 - v₁) • b + v₁ • c) - ((1 - u₁) • a + u₁ • c)) := by rw [hp_scaled]
            _ = -(1 - v₁) * det2D (b - a) (c - a) := by
                simp only [det2D, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
                  Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
        have hdet_bc : det2D (c - b) (p₁ - p₀) = (-(1 - u₁) * det2D (b - a) (c - a)) / (s₂ - s₁) := by
          rw [eq_div_iff hds_ne]
          calc det2D (c - b) (p₁ - p₀) * (s₂ - s₁)
              = det2D (c - b) ((s₂ - s₁) • (p₁ - p₀)) := by
                simp only [det2D, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
            _ = det2D (c - b) (((1 - v₁) • b + v₁ • c) - ((1 - u₁) • a + u₁ • c)) := by rw [hp_scaled]
            _ = -(1 - u₁) * det2D (b - a) (c - a) := by
                simp only [det2D, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
                  Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
        have hdet_ac_ne : det2D (c - a) (p₁ - p₀) ≠ 0 := by
          rw [hdet_ac]; exact div_ne_zero (mul_ne_zero (by linarith) hD) hds_ne
        have hdet_bc_ne : det2D (c - b) (p₁ - p₀) ≠ 0 := by
          rw [hdet_bc]; exact div_ne_zero (mul_ne_zero (by linarith) hD) hds_ne
        have hdet_prod : 0 < det2D (c - a) (p₁ - p₀) * det2D (c - b) (p₁ - p₀) := by
          rw [hdet_ac, hdet_bc]
          have hsq_D : 0 < det2D (b - a) (c - a) ^ 2 := sq_pos_of_ne_zero hD
          have hsq_s : 0 < (s₂ - s₁) ^ 2 := sq_pos_of_ne_zero hds_ne
          have hnum : 0 < (1 - u₁) * (1 - v₁) * det2D (b - a) (c - a) ^ 2 :=
            mul_pos (mul_pos (by linarith) (by linarith)) hsq_D
          have heq_p : ((-(1 - v₁) * det2D (b - a) (c - a)) / (s₂ - s₁)) *
              ((-(1 - u₁) * det2D (b - a) (c - a)) / (s₂ - s₁)) =
              ((1 - u₁) * (1 - v₁) * det2D (b - a) (c - a) ^ 2) / (s₂ - s₁) ^ 2 := by
            rw [div_mul_div_comm]; congr 1 <;> ring
          rw [heq_p]
          exact div_pos hnum hsq_s
        have hdisj_ab : Disjoint (segment ℝ p₀ p₁) (segment ℝ a b) := by
          rw [Set.disjoint_left]
          intro x hx_p hx_ab
          rw [segment_eq_image] at hx_p hx_ab
          rcases hx_p with ⟨s, _, rfl⟩
          rcases hx_ab with ⟨t, ⟨ht0, ht1⟩, hab_eq⟩
          dsimp only at hab_eq ⊢
          have hab_T2D : (1 - t) • a + t • b ∈ T2D := by
            rw [h_T2D_iff]; obtain ⟨hαt, hβt, hγt⟩ := h_bary_ab t
            exact ⟨by linarith, by linarith, by linarith⟩
          rw [hab_eq, h_T2D_iff] at hab_T2D
          obtain ⟨hαs, hβs, hγs⟩ := h_bary_s s
          rw [hαs, hβs, hγs] at hab_T2D
          set τ := (s - s₁) / (s₂ - s₁)
          have hτ0 : 0 ≤ τ := by nlinarith [hab_T2D.2.1]
          have hτ1 : τ ≤ 1 := by nlinarith [hab_T2D.1]
          have hγ_pos : 0 < γ ((1 - s) • p₀ + s • p₁) := by
            rw [hγs]
            by_cases hτ_gt : 0 < τ
            · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (by linarith))
                (mul_pos hτ_gt hv₁_gt0)
            · have hτ_eq : τ = 0 := by linarith
              rw [hτ_eq]; linarith
          have hγ_zero : γ ((1 - t) • a + t • b) = 0 := (h_bary_ab t).2.2
          rw [hab_eq] at hγ_zero
          linarith
        have h_pz_bc : triPlaneZ A B C ((1 - v₁) • b + v₁ • c) = projZ B + v₁ * (projZ C - projZ B) := by
          obtain ⟨hα, hβ, hγ⟩ := h_bary_bc v₁
          rw [h_pz_eq, hα, hβ, hγ]; ring
        have hz_both := h_zgap s₂ hs₂_gt0 hs₂_lt1 (by rwa [hw₁_p, ← hw₁_v])
        dsimp only at hz_both
        rw [hq₁_p, ← hq₁_u, h_pz_ac, hw₁_p, ← hw₁_v, h_pz_bc] at hz_both
        exact ⟨hw₁_p.trans hw₁_v.symm, hw₁_T2D, hdisj_ab, hdet_ac_ne, hdet_bc_ne, hdet_prod, hz_both⟩

  
  
  
  have hExitMono2D : ∀ (u₁ u₂ v₁ v₂ : ℝ) (exitAB₁ exitAB₂ : Bool),
      0 < u₁ → u₁ < u₂ → u₂ < 1 →
      0 < v₁ → v₁ < 1 → 0 < v₂ → v₂ < 1 →
      Disjoint
        (segment ℝ ((1 - u₁) • a + u₁ • c)
          (if exitAB₁ then (1 - v₁) • a + v₁ • b else (1 - v₁) • b + v₁ • c))
        (segment ℝ ((1 - u₂) • a + u₂ • c)
          (if exitAB₂ then (1 - v₂) • a + v₂ • b else (1 - v₂) • b + v₂ • c)) →
      (if exitAB₁ then v₁ else 1 + v₁) < (if exitAB₂ then v₂ else 1 + v₂) := by
    intro u₁ u₂ v₁ v₂ exitAB₁ exitAB₂ hu₁0 hu12 hu₂1 hv₁0 hv₁1 hv₂0 hv₂1 hDisj
    let q₁ := (1 - u₁) • a + u₁ • c
    let q₂ := (1 - u₂) • a + u₂ • c
    let w₁ := if exitAB₁ then (1 - v₁) • a + v₁ • b else (1 - v₁) • b + v₁ • c
    let w₂ := if exitAB₂ then (1 - v₂) • a + v₂ • b else (1 - v₂) • b + v₂ • c
    let α₁ := if exitAB₁ then 1 - v₁ else 0
    let β₁ := if exitAB₁ then v₁ else 1 - v₁
    let γ₁ := if exitAB₁ then 0 else v₁
    have hβ₁_pos : 0 < β₁ := by cases exitAB₁ <;> simp only [β₁, ↓reduceIte, Bool.false_eq_true] <;> linarith
    have hw₁_eq : α₁ • a + β₁ • b + γ₁ • c = w₁ := by
      cases exitAB₁ <;> { ext <;> simp only [α₁, β₁, γ₁, w₁, ↓reduceIte, Bool.false_eq_true,
        Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;> ring }
    have hsum₁ : α₁ + β₁ + γ₁ = 1 := by
      cases exitAB₁ <;> simp only [α₁, β₁, γ₁, ↓reduceIte, Bool.false_eq_true] <;> ring
    have hq₂_bary : α q₂ = 1 - u₂ ∧ β q₂ = 0 ∧ γ q₂ = u₂ := h_bary_ac u₂
    have hw₂_nonneg : 0 ≤ α w₂ ∧ 0 ≤ β w₂ ∧ 0 ≤ γ w₂ := by
      cases exitAB₂
      · obtain ⟨h1, h2, h3⟩ := h_bary_bc v₂
        simp only [w₂, Bool.false_eq_true, ↓reduceIte]
        exact ⟨by linarith, by linarith, by linarith⟩
      · obtain ⟨h1, h2, h3⟩ := h_bary_ab v₂
        simp only [w₂, ↓reduceIte]
        exact ⟨by linarith, by linarith, by linarith⟩
    let L : ℝ × ℝ → ℝ := fun x => β₁ * (γ x - u₁) - (γ₁ - u₁) * β x
    have hL_q₂ : 0 < L q₂ := by
      dsimp only [L]; rw [hq₂_bary.2.1, hq₂_bary.2.2]; nlinarith
    have hL_w₂ : 0 < L w₂ := by
      by_contra hnot
      have hle : L w₂ ≤ 0 := not_lt.mp hnot
      let θ := L q₂ / (L q₂ - L w₂)
      have hden : 0 < L q₂ - L w₂ := by linarith
      have hθ0 : 0 ≤ θ := div_nonneg (le_of_lt hL_q₂) (le_of_lt hden)
      have hθ1 : θ ≤ 1 := (div_le_iff₀ hden).mpr (by linarith)
      let xθ := (1 - θ) • q₂ + θ • w₂
      have hxθ_seg2 : xθ ∈ segment ℝ q₂ w₂ := by
        rw [segment_eq_image]; exact ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      have hα_xθ : α xθ = (1 - θ) * α q₂ + θ * α w₂ := h_α_aff θ q₂ w₂
      have hβ_xθ : β xθ = (1 - θ) * β q₂ + θ * β w₂ := h_β_aff θ q₂ w₂
      have hγ_xθ : γ xθ = (1 - θ) * γ q₂ + θ * γ w₂ := h_γ_aff θ q₂ w₂
      have hα_ge0 : 0 ≤ α xθ := by rw [hα_xθ, hq₂_bary.1]; nlinarith [hw₂_nonneg.1]
      have hβ_ge0 : 0 ≤ β xθ := by rw [hβ_xθ, hq₂_bary.2.1]; nlinarith [hw₂_nonneg.2.1]
      have hγ_ge0 : 0 ≤ γ xθ := by rw [hγ_xθ, hq₂_bary.2.2]; nlinarith [hw₂_nonneg.2.2]
      have hL_xθ : L xθ = 0 := by
        have hL_aff : L xθ = (1 - θ) * L q₂ + θ * L w₂ := by
          dsimp only [L, xθ]; rw [h_β_aff, h_γ_aff]; ring
        rw [hL_aff]
        apply mul_right_cancel₀ (ne_of_gt hden)
        calc ((1 - L q₂ / (L q₂ - L w₂)) * L q₂ + (L q₂ / (L q₂ - L w₂)) * L w₂) * (L q₂ - L w₂)
            = (L q₂ - L w₂ - L q₂ / (L q₂ - L w₂) * (L q₂ - L w₂)) * L q₂ +
              (L q₂ / (L q₂ - L w₂) * (L q₂ - L w₂)) * L w₂ := by ring
          _ = 0 * (L q₂ - L w₂) := by rw [div_mul_cancel₀ _ (ne_of_gt hden)]; ring
      let lam := β xθ / β₁
      have hlam0 : 0 ≤ lam := div_nonneg hβ_ge0 (le_of_lt hβ₁_pos)
      have hβ_lam : β xθ = lam * β₁ := by
        dsimp only [lam]; exact (div_mul_cancel₀ _ (ne_of_gt hβ₁_pos)).symm
      have hγ_lam : γ xθ = (1 - lam) * u₁ + lam * γ₁ := by
        dsimp only [L] at hL_xθ
        rw [hβ_lam] at hL_xθ
        have hmul0 : β₁ * (γ xθ - ((1 - lam) * u₁ + lam * γ₁)) = 0 := by linarith
        rcases mul_eq_zero.mp hmul0 with h0 | h0
        · linarith
        · linarith
      have hα_lam : α xθ = (1 - lam) * (1 - u₁) + lam * α₁ := by
        have hs := h_sum xθ
        have hα₁_eq : α₁ = 1 - β₁ - γ₁ := by linarith [hsum₁]
        calc α xθ = 1 - β xθ - γ xθ := by linarith [hs]
          _ = 1 - lam * β₁ - ((1 - lam) * u₁ + lam * γ₁) := by rw [hβ_lam, hγ_lam]
          _ = (1 - lam) * (1 - u₁) + lam * (1 - β₁ - γ₁) := by ring
          _ = (1 - lam) * (1 - u₁) + lam * α₁ := by rw [← hα₁_eq]
      have hlam1 : lam ≤ 1 := by
        cases exitAB₁
        · simp only [α₁, Bool.false_eq_true, ↓reduceIte] at hα_lam
          nlinarith [hα_ge0]
        · simp only [γ₁, ↓reduceIte] at hγ_lam
          nlinarith [hγ_ge0]
      have hxθ_eq1 : (1 - lam) • q₁ + lam • w₁ = xθ := by
        rw [← h_recon xθ, hα_lam, hβ_lam, hγ_lam, ← hw₁_eq]
        ext <;> simp only [q₁, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;> ring
      have hxθ_seg1 : xθ ∈ segment ℝ q₁ w₁ := by
        rw [segment_eq_image]; exact ⟨lam, ⟨hlam0, hlam1⟩, hxθ_eq1⟩
      exact Set.disjoint_left.mp hDisj hxθ_seg1 hxθ_seg2
    cases exitAB₁ <;> cases exitAB₂
    · 
      obtain ⟨_, hβ, hγ⟩ := h_bary_bc v₂
      simp only [L, β₁, γ₁, w₂, Bool.false_eq_true, ↓reduceIte] at hL_w₂ ⊢
      rw [hβ, hγ] at hL_w₂
      nlinarith
    · 
      exfalso
      obtain ⟨_, hβ, hγ⟩ := h_bary_ab v₂
      simp only [L, β₁, γ₁, w₂, Bool.false_eq_true, ↓reduceIte] at hL_w₂
      rw [hβ, hγ] at hL_w₂
      have hneg : (1 - v₁) * (0 - u₁) - (v₁ - u₁) * v₂ =
          -u₁ * (1 - v₁) * (1 - v₂) - v₁ * v₂ * (1 - u₁) := by ring
      rw [hneg] at hL_w₂
      have hp1 : 0 < u₁ * (1 - v₁) * (1 - v₂) := mul_pos (mul_pos hu₁0 (by linarith)) (by linarith)
      have hp2 : 0 < v₁ * v₂ * (1 - u₁) := mul_pos (mul_pos hv₁0 hv₂0) (by linarith)
      linarith
    · 
      simp only [↓reduceIte, Bool.false_eq_true]
      linarith
    · 
      obtain ⟨_, hβ, hγ⟩ := h_bary_ab v₂
      simp only [L, β₁, γ₁, w₂, ↓reduceIte] at hL_w₂ ⊢
      rw [hβ, hγ] at hL_w₂
      nlinarith

  
  
  
  have h_getD : ∀ {α : Type} (L : List α) (n : ℕ) (d : α) (hn : n < L.length),
      L.getD n d = L[n]'hn := by
    intro α L n d hn
    simp [List.getD, List.getElem?_eq_getElem hn]

  have hi₂ : i.val < polys₂.length := hlen_com ▸ i.isLt
  have hP₁_getD : polys₁.getD i.val [] = L₁ ++ [A, C] ++ L₂ :=
    (h_getD polys₁ i.val [] i.isLt).trans hP₁_eq
  have hP₂_getD : polys₂.getD i.val [] = L₁ ++ [A, B, C] ++ L₂ :=
    (h_getD polys₂ i.val [] hi₂).trans hP₂_eq

  have hm1_P₁ : m + 1 < (polys₁.getD i.val []).length := by rw [hP₁_getD]; simp; omega
  have hm_P₁ : m < (polys₁.getD i.val []).length := by omega
  have hm2_P₂ : m + 2 < (polys₂.getD i.val []).length := by rw [hP₂_getD]; simp; omega
  have hm1_P₂ : m + 1 < (polys₂.getD i.val []).length := by omega
  have hm_P₂ : m < (polys₂.getD i.val []).length := by omega

  have hP₁_v_m : (polys₁.getD i.val []).getD m 0 = A := by
    rw [hP₁_getD]; simp [List.append_assoc, m]
  have hP₁_v_m1 : (polys₁.getD i.val []).getD ((m + 1) % (polys₁.getD i.val []).length) 0 = C := by
    rw [Nat.mod_eq_of_lt hm1_P₁, hP₁_getD]
    have hlen : (L₁ ++ [A]).length = m + 1 := by simp [m]
    rw [← hlen]
    simp [List.append_assoc]
  have hP₁_v_m1_raw : (polys₁.getD i.val []).getD (m + 1) 0 = C := by
    rwa [Nat.mod_eq_of_lt hm1_P₁] at hP₁_v_m1
  have hP₂_v_m : (polys₂.getD i.val []).getD m 0 = A := by
    rw [hP₂_getD]; simp [List.append_assoc, m]
  have hP₂_v_m1_mod : (polys₂.getD i.val []).getD ((m + 1) % (polys₂.getD i.val []).length) 0 = B := by
    rw [Nat.mod_eq_of_lt hm1_P₂, hP₂_getD]
    have hlen : (L₁ ++ [A]).length = m + 1 := by simp [m]
    rw [← hlen]
    simp [List.append_assoc]
  have hP₂_v_m1 : (polys₂.getD i.val []).getD (m + 1) 0 = B := by
    rwa [Nat.mod_eq_of_lt hm1_P₂] at hP₂_v_m1_mod
  have hP₂_v_m2_mod : (polys₂.getD i.val []).getD ((m + 2) % (polys₂.getD i.val []).length) 0 = C := by
    rw [Nat.mod_eq_of_lt hm2_P₂, hP₂_getD]
    have hlen : (L₁ ++ [A, B]).length = m + 2 := by simp [m]
    rw [← hlen]
    simp [List.append_assoc]

  
  have hShiftProps : ∀ c k, (c, k) ≠ (i.val, m) →
      let k' := shiftTriEdge i.val m c k
      (c, k') ≠ (i.val, m) ∧ (c, k') ≠ (i.val, m + 1) ∧
      ∀ k₂, (c, k₂) ≠ (i.val, m) → shiftTriEdge i.val m c k₂ = k' → k₂ = k := by
    intro c k hne
    dsimp only [shiftTriEdge]
    refine ⟨?_, ?_, ?_⟩
    · split_ifs with h1 <;> intro heq
      · have hc := (Prod.mk.inj heq).1; have hk := (Prod.mk.inj heq).2; omega
      · exact hne heq
    · split_ifs with h1 <;> intro heq
      · have hc := (Prod.mk.inj heq).1; have hk := (Prod.mk.inj heq).2; omega
      · have hc := (Prod.mk.inj heq).1; have hk := (Prod.mk.inj heq).2
        exact h1 ⟨hc, by omega⟩
    · intro k₂ _ hsh
      by_cases hc : c = i.val
      · by_cases hk₂ : m < k₂ <;> by_cases hk : m < k <;> simp [hc, hk₂, hk] at hsh <;> omega
      · simp [hc] at hsh; exact hsh

  have hBgEndAvoid : ∀ c_bg k_bg, IsNonIncBgEdgeIdx polys₁ i m c_bg k_bg →
      let P := polys₁.getD c_bg []
      projXY (P.getD k_bg 0) ∉ T2D ∧ projXY (P.getD ((k_bg + 1) % P.length) 0) ∉ T2D := by
    rintro c_bg k_bg ⟨hc_lt, hk_lt, hne_m1, hne_m, hne_mp1⟩
    dsimp only
    set P := polys₁.getD c_bg []
    have hlen_pos : 0 < P.length := Nat.zero_lt_of_lt hk_lt
    have hkn_lt : (k_bg + 1) % P.length < P.length := Nat.mod_lt _ hlen_pos
    refine ⟨hVertOut c_bg hc_lt k_bg hk_lt hne_m hne_mp1, ?_⟩
    apply hVertOut c_bg hc_lt ((k_bg + 1) % P.length) hkn_lt
    · intro heq
      have hc : c_bg = i.val := (Prod.mk.inj heq).1
      have hk : (k_bg + 1) % P.length = m := (Prod.mk.inj heq).2
      by_cases hlt1 : k_bg + 1 < P.length
      · rw [Nat.mod_eq_of_lt hlt1] at hk
        exact hne_m1 (Prod.ext hc (by omega))
      · have heq_len : k_bg + 1 = P.length := by omega
        rw [heq_len, Nat.mod_self] at hk
        omega
    · intro heq
      have hc : c_bg = i.val := (Prod.mk.inj heq).1
      have hk : (k_bg + 1) % P.length = m + 1 := (Prod.mk.inj heq).2
      by_cases hlt1 : k_bg + 1 < P.length
      · rw [Nat.mod_eq_of_lt hlt1] at hk
        exact hne_m (Prod.ext hc (by omega))
      · have heq_len : k_bg + 1 = P.length := by omega
        rw [heq_len, Nat.mod_self] at hk
        omega

  
  have hP₁_mem : polys₁.getD i.val [] ∈ polys₁ := by
    rw [h_getD polys₁ i.val [] i.isLt]
    exact List.getElem_mem i.isLt

  have hPrevAvoid : ∀ s : ℝ, 0 < s → s < 1 →
      let P₁ := polys₁.getD i.val []
      (1 - s) • projXY (P₁.getD (m - 1) 0) + s • projXY (P₁.getD ((m - 1 + 1) % P₁.length) 0) ∉ T2D := by
    intro s hs0 hs1 P₁ hmem_T
    have hm_P₁' : m < P₁.length := hm_P₁
    have hm_sub : m - 1 < P₁.length := by omega
    have hmod : (m - 1 + 1) % P₁.length = m := by
      rw [show m - 1 + 1 = m by omega]
      exact Nat.mod_eq_of_lt hm_P₁
    have hne_end : projXY (P₁.getD ((m - 1 + 1) % P₁.length) 0) ≠ projXY (P₁.getD (m - 1) 0) := by
      have hreg := hReg₁.2.1 P₁ hP₁_mem ⟨m - 1, hm_sub⟩
      rwa [← h_getD P₁ ((m - 1 + 1) % P₁.length) 0 (Nat.mod_lt _ (Nat.zero_lt_of_lt hm_sub)),
           ← h_getD P₁ (m - 1) 0 hm_sub] at hreg
    have hmem_seg : (1 - s) • projXY (P₁.getD (m - 1) 0) +
        s • projXY (P₁.getD ((m - 1 + 1) % P₁.length) 0) ∈ polyEdgeSeg2D polys₁ i.val (m - 1) := by
      rw [polyEdgeSeg2D, segment_eq_image]
      exact ⟨s, ⟨le_of_lt hs0, le_of_lt hs1⟩, rfl⟩
    have hmem_inter : (1 - s) • projXY (P₁.getD (m - 1) 0) +
        s • projXY (P₁.getD ((m - 1 + 1) % P₁.length) 0) ∈
        polyEdgeSeg2D polys₁ i.val (m - 1) ∩ T2D := ⟨hmem_seg, hmem_T⟩
    rw [hPrev, Set.mem_singleton_iff] at hmem_inter
    rw [hmod, hP₁_v_m] at hmem_inter hne_end
    apply hne_end
    have hx := congrArg Prod.fst hmem_inter
    have hy := congrArg Prod.snd hmem_inter
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at hx hy
    ext <;> nlinarith

  have hNextAvoid : ∀ s : ℝ, 0 < s → s < 1 →
      let P₁ := polys₁.getD i.val []
      (1 - s) • projXY (P₁.getD (m + 1) 0) + s • projXY (P₁.getD ((m + 1 + 1) % P₁.length) 0) ∉ T2D := by
    intro s hs0 hs1 P₁ hmem_T
    have hne_end : projXY (P₁.getD ((m + 1 + 1) % P₁.length) 0) ≠ projXY (P₁.getD (m + 1) 0) := by
      have hreg := hReg₁.2.1 P₁ hP₁_mem ⟨m + 1, hm1_P₁⟩
      rwa [← h_getD P₁ ((m + 1 + 1) % P₁.length) 0 (Nat.mod_lt _ (Nat.zero_lt_of_lt hm1_P₁)),
           ← h_getD P₁ (m + 1) 0 hm1_P₁] at hreg
    have hmem_seg : (1 - s) • projXY (P₁.getD (m + 1) 0) +
        s • projXY (P₁.getD ((m + 1 + 1) % P₁.length) 0) ∈ polyEdgeSeg2D polys₁ i.val (m + 1) := by
      rw [polyEdgeSeg2D, segment_eq_image]
      exact ⟨s, ⟨le_of_lt hs0, le_of_lt hs1⟩, rfl⟩
    have hmem_inter : (1 - s) • projXY (P₁.getD (m + 1) 0) +
        s • projXY (P₁.getD ((m + 1 + 1) % P₁.length) 0) ∈
        polyEdgeSeg2D polys₁ i.val (m + 1) ∩ T2D := ⟨hmem_seg, hmem_T⟩
    rw [hNext, Set.mem_singleton_iff] at hmem_inter
    rw [hP₁_v_m1_raw] at hmem_inter hne_end
    apply hne_end
    have hx := congrArg Prod.fst hmem_inter
    have hy := congrArg Prod.snd hmem_inter
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at hx hy
    ext <;> nlinarith

  
  have hSlotClass₁ : ∀ c < polys₁.length, ∀ k < (polys₁.getD c []).length, ∀ s : ℝ,
      0 < s → s < 1 →
      let P := polys₁.getD c []
      (1 - s) • projXY (P.getD k 0) + s • projXY (P.getD ((k + 1) % P.length) 0) ∈ T2D →
      (c, k) = (i.val, m) ∨ IsNonIncBgEdgeIdx polys₁ i m c k := by
    intro c hc k hk s hs0 hs1 P hpt_T
    by_cases hcm : (c, k) = (i.val, m)
    · exact Or.inl hcm
    · right
      refine ⟨hc, hk, ?_, hcm, ?_⟩
      · intro heq
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact hPrevAvoid s hs0 hs1 hpt_T
      · intro heq
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact hNextAvoid s hs0 hs1 hpt_T

  
  have hExhaustLoc₁ : ∀ cr₁ ∈ rawPolyCrossings polys₁, cr₁.pt ∈ T2D →
      ((cr₁.cU, cr₁.kU) = (i.val, m) ∧ IsNonIncBgEdgeIdx polys₁ i m cr₁.cO cr₁.kO ∧
        (polyEdgeSeg2D polys₁ cr₁.cO cr₁.kO ∩ T2D).Nonempty) ∨
      (IsNonIncBgEdgeIdx polys₁ i m cr₁.cU cr₁.kU ∧
        (polyEdgeSeg2D polys₁ cr₁.cU cr₁.kU ∩ T2D).Nonempty ∧ (cr₁.cO, cr₁.kO) = (i.val, m)) := by
    intro cr₁ hcr₁ hpt₁
    obtain ⟨hcU, hkU, hcO, hkO, _, _, _, _, _, hOpt⟩ := hSound₁ cr₁ hcr₁
    obtain ⟨hdet, hsU0, hsU1, hsO0, hsO1, _, _, _, _, hptU, hptO, hsegU, hsegO, _, _⟩ :=
      hOptSound polys₁ cr₁.cU cr₁.kU cr₁.cO cr₁.kO cr₁ hOpt
    have hclU := hSlotClass₁ cr₁.cU hcU cr₁.kU hkU cr₁.sU hsU0 hsU1 (hptU ▸ hpt₁)
    have hclO := hSlotClass₁ cr₁.cO hcO cr₁.kO hkO cr₁.sO hsO0 hsO1 (hptO ▸ hpt₁)
    rcases hclU with hUm | hUbg
    · rcases hclO with hOm | hObg
      · exfalso
        have hsame : (cr₁.cU, cr₁.kU) = (cr₁.cO, cr₁.kO) := hUm.trans hOm.symm
        rcases Prod.mk.inj hsame with ⟨hc_eq, hk_eq⟩
        rw [hc_eq, hk_eq] at hdet
        apply hdet; simp [det2D]; ring
      · exact Or.inl ⟨hUm, hObg, ⟨cr₁.pt, hsegO, hpt₁⟩⟩
    · rcases hclO with hOm | hObg
      · exact Or.inr ⟨hUbg, ⟨cr₁.pt, hsegU, hpt₁⟩, hOm⟩
      · exfalso
        by_cases hsame : (cr₁.cU, cr₁.kU) = (cr₁.cO, cr₁.kO)
        · rcases Prod.mk.inj hsame with ⟨hc_eq, hk_eq⟩
          rw [hc_eq, hk_eq] at hdet
          apply hdet; simp [det2D]; ring
        · exact Set.disjoint_left.mp (hChordDisj cr₁.cU cr₁.kU cr₁.cO cr₁.kO hUbg hObg hsame)
            ⟨hsegU, hpt₁⟩ ⟨hsegO, hpt₁⟩

  
  have hTriSubNoCross : ∀ s t : ℝ, 0 < s → s < 1 → 0 < t → t < 1 →
      (1 - s) • a + s • b ≠ (1 - t) • b + t • c := by
    intro s t _ _ ht0 _ heq
    have hγL := (h_bary_ab s).2.2
    have hγR := (h_bary_bc t).2.2
    rw [heq] at hγL
    linarith

  
  have hExhaustLoc₂ : ∀ cr₂ ∈ rawPolyCrossings polys₂, cr₂.pt ∈ T2D →
      ∃ c_bg k_bg, IsNonIncBgEdgeIdx polys₁ i m c_bg k_bg ∧
        (polyEdgeSeg2D polys₁ c_bg k_bg ∩ T2D).Nonempty ∧
        ((cr₂.cU = i.val ∧ (cr₂.kU = m ∨ cr₂.kU = m + 1) ∧
            (cr₂.cO, cr₂.kO) = (c_bg, shiftTriEdge i.val m c_bg k_bg)) ∨
         ((cr₂.cU, cr₂.kU) = (c_bg, shiftTriEdge i.val m c_bg k_bg) ∧
            cr₂.cO = i.val ∧ (cr₂.kO = m ∨ cr₂.kO = m + 1))) := by
    intro cr₂ hcr₂ hpt₂
    obtain ⟨hcU, hkU, hcO, hkO, _, _, _, _, _, hOpt⟩ := hSound₂ cr₂ hcr₂
    obtain ⟨hdet, hsU0, hsU1, hsO0, hsO1, _, _, _, _, hptU, hptO, hsegU, hsegO, _, _⟩ :=
      hOptSound polys₂ cr₂.cU cr₂.kU cr₂.cO cr₂.kO cr₂ hOpt
    have hSlot₂ : ∀ (c₂ k₂ : ℕ) (s : ℝ),
        c₂ < polys₂.length → k₂ < (polys₂.getD c₂ []).length →
        0 < s → s < 1 →
        (1 - s) • projXY ((polys₂.getD c₂ []).getD k₂ 0) +
          s • projXY ((polys₂.getD c₂ []).getD ((k₂ + 1) % (polys₂.getD c₂ []).length) 0) = cr₂.pt →
        (c₂ = i.val ∧ (k₂ = m ∨ k₂ = m + 1)) ∨
        (∃ k₁, IsNonIncBgEdgeIdx polys₁ i m c₂ k₁ ∧ k₂ = shiftTriEdge i.val m c₂ k₁ ∧
          cr₂.pt ∈ polyEdgeSeg2D polys₁ c₂ k₁) := by
      intro c₂ k₂ s hc₂ hk₂ hs0 hs1 hpt_eq
      rcases hExhaust₂ c₂ hc₂ k₂ hk₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨k₁, hk₁_lt, hne_m, hk₂_eq⟩
      · exact Or.inl ⟨rfl, Or.inl rfl⟩
      · exact Or.inl ⟨rfl, Or.inr rfl⟩
      · right
        have hc₂_1 : c₂ < polys₁.length := hlen_sync.symm ▸ hc₂
        obtain ⟨_, hv0, hv1, _⟩ := hShiftSpec c₂ hc₂_1 k₁ hk₁_lt hne_m
        rw [hk₂_eq, hv0, hv1] at hpt_eq
        have hpt₁_mem : (1 - s) • projXY ((polys₁.getD c₂ []).getD k₁ 0) +
            s • projXY ((polys₁.getD c₂ []).getD ((k₁ + 1) % (polys₁.getD c₂ []).length) 0) ∈ T2D := by
          rwa [hpt_eq]
        rcases hSlotClass₁ c₂ hc₂_1 k₁ hk₁_lt s hs0 hs1 hpt₁_mem with hbad | hbg
        · exact False.elim (hne_m hbad)
        · have hcr_seg₁ : cr₂.pt ∈ polyEdgeSeg2D polys₁ c₂ k₁ := by
            rw [polyEdgeSeg2D, segment_eq_image]
            exact ⟨s, ⟨le_of_lt hs0, le_of_lt hs1⟩, hpt_eq⟩
          exact ⟨k₁, hbg, hk₂_eq, hcr_seg₁⟩
    rcases hSlot₂ cr₂.cU cr₂.kU cr₂.sU hcU hkU hsU0 hsU1 hptU.symm with
      ⟨hcU_i, hkU_tri⟩ | ⟨kU₁, hbgU, hkU_sh, hsegU₁⟩
    · rcases hSlot₂ cr₂.cO cr₂.kO cr₂.sO hcO hkO hsO0 hsO1 hptO.symm with
        ⟨hcO_i, hkO_tri⟩ | ⟨kO₁, hbgO, hkO_sh, hsegO₁⟩
      · exfalso
        rcases hkU_tri with hkUm | hkUm1 <;> rcases hkO_tri with hkOm | hkOm1
        · rw [hcU_i, hcO_i, hkUm, hkOm] at hdet
          apply hdet; simp [det2D]; ring
        · rw [hcU_i, hkUm, hP₂_v_m, hP₂_v_m1_mod] at hptU
          rw [hcO_i, hkOm1, hP₂_v_m1, hP₂_v_m2_mod] at hptO
          exact hTriSubNoCross cr₂.sU cr₂.sO hsU0 hsU1 hsO0 hsO1 (hptU.symm.trans hptO)
        · rw [hcU_i, hkUm1, hP₂_v_m1, hP₂_v_m2_mod] at hptU
          rw [hcO_i, hkOm, hP₂_v_m, hP₂_v_m1_mod] at hptO
          exact hTriSubNoCross cr₂.sO cr₂.sU hsO0 hsO1 hsU0 hsU1 (hptO.symm.trans hptU)
        · rw [hcU_i, hcO_i, hkUm1, hkOm1] at hdet
          apply hdet; simp [det2D]; ring
      · exact ⟨cr₂.cO, kO₁, hbgO, ⟨cr₂.pt, hsegO₁, hpt₂⟩,
          Or.inl ⟨hcU_i, hkU_tri, Prod.ext rfl hkO_sh⟩⟩
    · rcases hSlot₂ cr₂.cO cr₂.kO cr₂.sO hcO hkO hsO0 hsO1 hptO.symm with
        ⟨hcO_i, hkO_tri⟩ | ⟨kO₁, hbgO, hkO_sh, hsegO₁⟩
      · exact ⟨cr₂.cU, kU₁, hbgU, ⟨cr₂.pt, hsegU₁, hpt₂⟩,
          Or.inr ⟨Prod.ext rfl hkU_sh, hcO_i, hkO_tri⟩⟩
      · exfalso
        by_cases hsame : (cr₂.cU, kU₁) = (cr₂.cO, kO₁)
        · rcases Prod.mk.inj hsame with ⟨hc_eq, hk_eq⟩
          have hk₂_eq : cr₂.kU = cr₂.kO := by rw [hkU_sh, hkO_sh, hc_eq, hk_eq]
          rw [hc_eq, hk₂_eq] at hdet
          apply hdet; simp [det2D]; ring
        · exact Set.disjoint_left.mp (hChordDisj cr₂.cU kU₁ cr₂.cO kO₁ hbgU hbgO hsame)
            ⟨hsegU₁, hpt₂⟩ ⟨hsegO₁, hpt₂⟩

  
  
  
  have hActiveChordMaster : ∀ c_bg k_bg,
      IsNonIncBgEdgeIdx polys₁ i m c_bg k_bg →
      (polyEdgeSeg2D polys₁ c_bg k_bg ∩ T2D).Nonempty →
      let k_bg' := shiftTriEdge i.val m c_bg k_bg
      ∃ (cr₁_star cr₂_star : RawPolyCrossing) (s₁ u₁ s₂ v₁ : ℝ) (exitAB : Bool),
        cr₁_star ∈ rawPolyCrossings polys₁ ∧
        cr₂_star ∈ rawPolyCrossings polys₂ ∧
        IsTriChordLocalPair polys₁ i m T2D cr₁_star cr₂_star ∧
        0 < s₁ ∧ s₁ < 1 ∧ 0 < u₁ ∧ u₁ < 1 ∧
        0 < s₂ ∧ s₂ < 1 ∧ 0 < v₁ ∧ v₁ < 1 ∧
        ((1 - u₁) • a + u₁ • c) ∈ polyEdgeSeg2D polys₁ c_bg k_bg ∩ T2D ∧
        (if exitAB then (1 - v₁) • a + v₁ • b else (1 - v₁) • b + v₁ • c) ∈
          polyEdgeSeg2D polys₁ c_bg k_bg ∩ T2D ∧
        triChordParam1 i.val m cr₁_star = (m : ℝ) + u₁ ∧
        triChordParam2 i.val m cr₂_star = (m : ℝ) + (if exitAB then v₁ else 1 + v₁) ∧
        (∀ cr₁ ∈ rawPolyCrossings polys₁,
          (((cr₁.cU, cr₁.kU) = (i.val, m) ∧ (cr₁.cO, cr₁.kO) = (c_bg, k_bg)) ∨
           ((cr₁.cU, cr₁.kU) = (c_bg, k_bg) ∧ (cr₁.cO, cr₁.kO) = (i.val, m))) →
          cr₁ = cr₁_star) ∧
        (∀ cr₂ ∈ rawPolyCrossings polys₂,
          ((cr₂.cU = i.val ∧ (cr₂.kU = m ∨ cr₂.kU = m + 1) ∧ (cr₂.cO, cr₂.kO) = (c_bg, k_bg')) ∨
           ((cr₂.cU, cr₂.kU) = (c_bg, k_bg') ∧ cr₂.cO = i.val ∧ (cr₂.kO = m ∨ cr₂.kO = m + 1))) →
          cr₂ = cr₂_star) := by
    intro c_bg k_bg hBg hNonempty k_bg'
    have ⟨hc_bg, hk_bg, _, hne_m, _⟩ := hBg
    have hc_bg₂ : c_bg < polys₂.length := hlen_sync ▸ hc_bg
    obtain ⟨hp₀_out, hp₁_out⟩ := hBgEndAvoid c_bg k_bg hBg
    obtain ⟨hk_bg'_lt, hv0_sh, hv1_sh, hseg_sh⟩ := hShiftSpec c_bg hc_bg k_bg hk_bg hne_m
    obtain ⟨hHitAC, hHitSub⟩ := hChordHits c_bg k_bg hBg hNonempty
    have hDisj3D := hBgDisj3D c_bg k_bg hBg
    set P_bg := polys₁.getD c_bg []
    set P₀ := P_bg.getD k_bg 0
    set P₁ := P_bg.getD ((k_bg + 1) % P_bg.length) 0
    obtain ⟨s₁, u₁, s₂, v₁, exitAB, hs₁0, hs₁1, hu₁0, hu₁1, hs₂0, hs₂1, hv₁0, hv₁1,
      hq₁_eq, hq₁_T2D, hIcc_iff, hExitBranch⟩ :=
      hSingleChord P₀ P₁ hp₀_out hp₁_out hDisj3D hHitAC hHitSub
    obtain ⟨hne_sh_m, hne_sh_m1, _⟩ := hShiftProps c_bg k_bg hne_m
    have hq₁_seg_bg : (1 - u₁) • a + u₁ • c ∈ polyEdgeSeg2D polys₁ c_bg k_bg := by
      rw [polyEdgeSeg2D, segment_eq_image]
      exact ⟨s₁, ⟨le_of_lt hs₁0, le_of_lt hs₁1⟩, hq₁_eq⟩
    
    let k_tri : ℕ := if exitAB then m else m + 1
    let k_oth : ℕ := if exitAB then m + 1 else m
    let SubA : R3 := if exitAB then A else B
    let SubB : R3 := if exitAB then B else C
    let w_pt : ℝ × ℝ := if exitAB then (1 - v₁) • a + v₁ • b else (1 - v₁) • b + v₁ • c
    have hk_tri_lt : k_tri < (polys₂.getD i.val []).length := by
      cases exitAB <;> simp only [k_tri, ↓reduceIte, Bool.false_eq_true]
      · exact hm1_P₂
      · exact hm_P₂
    have hk_tri_or : k_tri = m ∨ k_tri = m + 1 := by
      cases exitAB <;> simp [k_tri]
    have hSub_v0 : (polys₂.getD i.val []).getD k_tri 0 = SubA := by
      cases exitAB
      · simp only [k_tri, SubA, Bool.false_eq_true, ↓reduceIte]; exact hP₂_v_m1
      · simp only [k_tri, SubA, ↓reduceIte]; exact hP₂_v_m
    have hSub_v1 : (polys₂.getD i.val []).getD ((k_tri + 1) % (polys₂.getD i.val []).length) 0 = SubB := by
      cases exitAB
      · simp only [k_tri, SubB, Bool.false_eq_true, ↓reduceIte]; exact hP₂_v_m2_mod
      · simp only [k_tri, SubB, ↓reduceIte]; exact hP₂_v_m1_mod
    have hOth_seg : polyEdgeSeg2D polys₂ i.val k_oth =
        if exitAB then segment ℝ b c else segment ℝ a b := by
      cases exitAB
      · simp only [k_oth, polyEdgeSeg2D, Bool.false_eq_true, ↓reduceIte]
        rw [hP₂_v_m, hP₂_v_m1_mod]
      · simp only [k_oth, polyEdgeSeg2D, ↓reduceIte]
        rw [hP₂_v_m1, hP₂_v_m2_mod]
    have hBranchUnpack :
        (1 - s₂) • projXY P₀ + s₂ • projXY P₁ = (1 - v₁) • projXY SubA + v₁ • projXY SubB ∧
        w_pt = (1 - v₁) • projXY SubA + v₁ • projXY SubB ∧
        w_pt ∈ T2D ∧
        Disjoint (polyEdgeSeg2D polys₂ c_bg k_bg') (polyEdgeSeg2D polys₂ i.val k_oth) ∧
        det2D (c - a) (projXY P₁ - projXY P₀) ≠ 0 ∧
        det2D (projXY SubB - projXY SubA) (projXY P₁ - projXY P₀) ≠ 0 ∧
        0 < det2D (c - a) (projXY P₁ - projXY P₀) *
            det2D (projXY SubB - projXY SubA) (projXY P₁ - projXY P₀) ∧
        ((projZ A + u₁ * (projZ C - projZ A) < projZ P₀ + s₁ * (projZ P₁ - projZ P₀) ∧
          projZ SubA + v₁ * (projZ SubB - projZ SubA) < projZ P₀ + s₂ * (projZ P₁ - projZ P₀)) ∨
         (projZ P₀ + s₁ * (projZ P₁ - projZ P₀) < projZ A + u₁ * (projZ C - projZ A) ∧
          projZ P₀ + s₂ * (projZ P₁ - projZ P₀) < projZ SubA + v₁ * (projZ SubB - projZ SubA))) := by
      rw [hseg_sh, hOth_seg]
      cases exitAB
      · dsimp only [SubA, SubB, w_pt, polyEdgeSeg2D, Bool.false_eq_true, ↓reduceIte] at hExitBranch ⊢
        rcases hExitBranch with ⟨hw_eq, hw_T, hdisj, hd1, hd2, hprod, hz⟩
        exact ⟨hw_eq, rfl, hw_T, hdisj, hd1, hd2, hprod, hz⟩
      · dsimp only [SubA, SubB, w_pt, polyEdgeSeg2D, ↓reduceIte] at hExitBranch ⊢
        rcases hExitBranch with ⟨hw_eq, hw_T, hdisj, hd1, hd2, hprod, hz⟩
        exact ⟨hw_eq, rfl, hw_T, hdisj, hd1, hd2, hprod, hz⟩
    rcases hBranchUnpack with ⟨hw_eq, hw_def, hw_T2D, hDisjOth, hdet_ac, hdet_sub, hdet_prod, hz_cases⟩
    have hw_seg_bg : w_pt ∈ polyEdgeSeg2D polys₁ c_bg k_bg := by
      rw [polyEdgeSeg2D, segment_eq_image]
      exact ⟨s₂, ⟨le_of_lt hs₂0, le_of_lt hs₂1⟩, hw_eq.trans hw_def.symm⟩
    have hOthNone1 : edgePairCrossingOpt polys₂ i.val k_oth c_bg k_bg' = none :=
      hOptDisj polys₂ i.val k_oth c_bg k_bg' hDisjOth.symm
    have hOthNone2 : edgePairCrossingOpt polys₂ c_bg k_bg' i.val k_oth = none :=
      hOptDisj polys₂ c_bg k_bg' i.val k_oth hDisjOth
    have hdet_ac_rev : det2D (projXY P₁ - projXY P₀) (c - a) ≠ 0 := by
      intro h0; apply hdet_ac; simp only [det2D] at h0 ⊢; linarith
    have hdet_sub_rev : det2D (projXY P₁ - projXY P₀) (projXY SubB - projXY SubA) ≠ 0 := by
      intro h0; apply hdet_sub; simp only [det2D] at h0 ⊢; linarith
    have hParam2_eq : (k_tri : ℝ) + v₁ = (m : ℝ) + (if exitAB then v₁ else 1 + v₁) := by
      cases exitAB
      · simp [k_tri]; ring
      · simp [k_tri]
    have hOr_sub : ∀ k₂ : ℕ, (k₂ = m ∨ k₂ = m + 1) ↔ (k₂ = k_tri ∨ k₂ = k_oth) := by
      intro k₂; cases exitAB <;> dsimp only [k_tri, k_oth, ↓reduceIte, Bool.false_eq_true] <;> tauto
    
    rcases hz_cases with ⟨hz1_U, hz2_U⟩ | ⟨hz1_O, hz2_O⟩
    · 
      have hEval1 : edgePairCrossingOpt polys₁ c_bg k_bg i.val m = none ∧
          ∃ cr₁ : RawPolyCrossing,
            edgePairCrossingOpt polys₁ i.val m c_bg k_bg = some cr₁ ∧
            cr₁.cU = i.val ∧ cr₁.kU = m ∧ cr₁.sU = u₁ ∧
            cr₁.cO = c_bg ∧ cr₁.kO = k_bg ∧ cr₁.sO = s₁ ∧
            cr₁.pt = (1 - u₁) • a + u₁ • c ∧
            (cr₁.isPos = true ↔ 0 < det2D (projXY P₁ - projXY P₀) (c - a)) := by
        have h := hOptEval polys₁ i.val m c_bg k_bg u₁ s₁
        dsimp only at h
        rw [hP₁_v_m, hP₁_v_m1] at h
        exact h hdet_ac hu₁0 hu₁1 hs₁0 hs₁1 hq₁_eq.symm hz1_U
      obtain ⟨hRevNone1, cr₁_star, hOpt1_some, hcU1, hkU1, hsU1, hcO1, hkO1, hsO1, hpt1, hisPos1⟩ := hEval1
      have hEval2 : edgePairCrossingOpt polys₂ c_bg k_bg' i.val k_tri = none ∧
          ∃ cr₂ : RawPolyCrossing,
            edgePairCrossingOpt polys₂ i.val k_tri c_bg k_bg' = some cr₂ ∧
            cr₂.cU = i.val ∧ cr₂.kU = k_tri ∧ cr₂.sU = v₁ ∧
            cr₂.cO = c_bg ∧ cr₂.kO = k_bg' ∧ cr₂.sO = s₂ ∧
            cr₂.pt = (1 - v₁) • projXY SubA + v₁ • projXY SubB ∧
            (cr₂.isPos = true ↔ 0 < det2D (projXY P₁ - projXY P₀) (projXY SubB - projXY SubA)) := by
        have h := hOptEval polys₂ i.val k_tri c_bg k_bg' v₁ s₂
        dsimp only at h
        rw [hSub_v0, hSub_v1, hv0_sh, hv1_sh] at h
        exact h hdet_sub hv₁0 hv₁1 hs₂0 hs₂1 hw_eq.symm hz2_U
      obtain ⟨hRevNone2, cr₂_star, hOpt2_some, hcU2, hkU2, hsU2, hcO2, hkO2, hsO2, hpt2, hisPos2⟩ := hEval2
      have hcr₁_mem : cr₁_star ∈ rawPolyCrossings polys₁ :=
        hComp₁ i.val i.isLt m hm_P₁ c_bg hc_bg k_bg hk_bg cr₁_star hOpt1_some
      have hcr₂_mem : cr₂_star ∈ rawPolyCrossings polys₂ :=
        hComp₂ i.val hi₂ k_tri hk_tri_lt c_bg hc_bg₂ k_bg' hk_bg'_lt cr₂_star hOpt2_some
      have hisPos_eq : cr₂_star.isPos = cr₁_star.isPos := by
        apply Bool.eq_iff_iff.mpr
        rw [hisPos2, hisPos1]
        have hskew1 : det2D (projXY P₁ - projXY P₀) (c - a) = -det2D (c - a) (projXY P₁ - projXY P₀) := by
          simp only [det2D]; ring
        have hskew2 : det2D (projXY P₁ - projXY P₀) (projXY SubB - projXY SubA) =
            -det2D (projXY SubB - projXY SubA) (projXY P₁ - projXY P₀) := by
          simp only [det2D]; ring
        rw [hskew1, hskew2]
        constructor <;> intro hpos <;> nlinarith [hdet_prod]
      have hPair : IsTriChordLocalPair polys₁ i m T2D cr₁_star cr₂_star := by
        refine ⟨hpt1 ▸ hq₁_T2D, (hpt2.trans hw_def.symm) ▸ hw_T2D, hisPos_eq, Or.inl ?_⟩
        refine ⟨Prod.ext hcU1 hkU1, ?_, hcU2, hkU2 ▸ hk_tri_or, ?_, ?_⟩
        · rw [hcO1, hkO1]; exact hBg
        · rw [hcO2, hkO2, hcO1, hkO1]
        · dsimp only
          intro s hs
          rw [hcO1, hkO1, hsO1, hsO2]
          exact hIcc_iff s hs
      have hP1 : triChordParam1 i.val m cr₁_star = (m : ℝ) + u₁ := by
        unfold triChordParam1
        rw [if_pos (Prod.ext hcU1 hkU1), hsU1]
      have hP2 : triChordParam2 i.val m cr₂_star = (m : ℝ) + (if exitAB then v₁ else 1 + v₁) := by
        unfold triChordParam2
        rw [if_pos ⟨hcU2, hkU2 ▸ hk_tri_or⟩, hkU2, hsU2, hParam2_eq]
      refine ⟨cr₁_star, cr₂_star, s₁, u₁, s₂, v₁, exitAB,
        hcr₁_mem, hcr₂_mem, hPair, hs₁0, hs₁1, hu₁0, hu₁1, hs₂0, hs₂1, hv₁0, hv₁1,
        ⟨hq₁_seg_bg, hq₁_T2D⟩, ⟨hw_seg_bg, hw_T2D⟩, hP1, hP2, ?_, ?_⟩
      · intro cr₁ hmem₁ hslots
        have hOpt := (hSound₁ cr₁ hmem₁).2.2.2.2.2.2.2.2.2
        rcases hslots with ⟨hU, hO⟩ | ⟨hU, hO⟩
        · rcases Prod.mk.inj hU with ⟨hcU_eq, hkU_eq⟩
          rcases Prod.mk.inj hO with ⟨hcO_eq, hkO_eq⟩
          rw [hcU_eq, hkU_eq, hcO_eq, hkO_eq, hOpt1_some] at hOpt
          injection hOpt with h; exact h.symm
        · rcases Prod.mk.inj hU with ⟨hcU_eq, hkU_eq⟩
          rcases Prod.mk.inj hO with ⟨hcO_eq, hkO_eq⟩
          rw [hcU_eq, hkU_eq, hcO_eq, hkO_eq, hRevNone1] at hOpt
          cases hOpt
      · intro cr₂ hmem₂ hslots
        have hOpt := (hSound₂ cr₂ hmem₂).2.2.2.2.2.2.2.2.2
        rcases hslots with ⟨hU_c, hU_k, hO⟩ | ⟨hU, hO_c, hO_k⟩
        · rcases Prod.mk.inj hO with ⟨hcO_eq, hkO_eq⟩
          rw [hU_c, hcO_eq, hkO_eq] at hOpt
          rcases (hOr_sub cr₂.kU).mp hU_k with hk_t | hk_o
          · rw [hk_t, hOpt2_some] at hOpt; injection hOpt with h; exact h.symm
          · rw [hk_o, hOthNone1] at hOpt; cases hOpt
        · rcases Prod.mk.inj hU with ⟨hcU_eq, hkU_eq⟩
          rw [hcU_eq, hkU_eq, hO_c] at hOpt
          rcases (hOr_sub cr₂.kO).mp hO_k with hk_t | hk_o
          · rw [hk_t, hRevNone2] at hOpt; cases hOpt
          · rw [hk_o, hOthNone2] at hOpt; cases hOpt
    · 
      have hEval1 : edgePairCrossingOpt polys₁ i.val m c_bg k_bg = none ∧
          ∃ cr₁ : RawPolyCrossing,
            edgePairCrossingOpt polys₁ c_bg k_bg i.val m = some cr₁ ∧
            cr₁.cU = c_bg ∧ cr₁.kU = k_bg ∧ cr₁.sU = s₁ ∧
            cr₁.cO = i.val ∧ cr₁.kO = m ∧ cr₁.sO = u₁ ∧
            cr₁.pt = (1 - s₁) • projXY P₀ + s₁ • projXY P₁ ∧
            (cr₁.isPos = true ↔ 0 < det2D (c - a) (projXY P₁ - projXY P₀)) := by
        have h := hOptEval polys₁ c_bg k_bg i.val m s₁ u₁
        dsimp only at h
        rw [hP₁_v_m, hP₁_v_m1] at h
        exact h hdet_ac_rev hs₁0 hs₁1 hu₁0 hu₁1 hq₁_eq hz1_O
      obtain ⟨hRevNone1, cr₁_star, hOpt1_some, hcU1, hkU1, hsU1, hcO1, hkO1, hsO1, hpt1, hisPos1⟩ := hEval1
      have hEval2 : edgePairCrossingOpt polys₂ i.val k_tri c_bg k_bg' = none ∧
          ∃ cr₂ : RawPolyCrossing,
            edgePairCrossingOpt polys₂ c_bg k_bg' i.val k_tri = some cr₂ ∧
            cr₂.cU = c_bg ∧ cr₂.kU = k_bg' ∧ cr₂.sU = s₂ ∧
            cr₂.cO = i.val ∧ cr₂.kO = k_tri ∧ cr₂.sO = v₁ ∧
            cr₂.pt = (1 - s₂) • projXY P₀ + s₂ • projXY P₁ ∧
            (cr₂.isPos = true ↔ 0 < det2D (projXY SubB - projXY SubA) (projXY P₁ - projXY P₀)) := by
        have h := hOptEval polys₂ c_bg k_bg' i.val k_tri s₂ v₁
        dsimp only at h
        rw [hSub_v0, hSub_v1, hv0_sh, hv1_sh] at h
        exact h hdet_sub_rev hs₂0 hs₂1 hv₁0 hv₁1 hw_eq hz2_O
      obtain ⟨hRevNone2, cr₂_star, hOpt2_some, hcU2, hkU2, hsU2, hcO2, hkO2, hsO2, hpt2, hisPos2⟩ := hEval2
      have hcr₁_mem : cr₁_star ∈ rawPolyCrossings polys₁ :=
        hComp₁ c_bg hc_bg k_bg hk_bg i.val i.isLt m hm_P₁ cr₁_star hOpt1_some
      have hcr₂_mem : cr₂_star ∈ rawPolyCrossings polys₂ :=
        hComp₂ c_bg hc_bg₂ k_bg' hk_bg'_lt i.val hi₂ k_tri hk_tri_lt cr₂_star hOpt2_some
      have hisPos_eq : cr₂_star.isPos = cr₁_star.isPos := by
        apply Bool.eq_iff_iff.mpr
        rw [hisPos2, hisPos1]
        constructor <;> intro hpos <;> nlinarith [hdet_prod]
      have hPair : IsTriChordLocalPair polys₁ i m T2D cr₁_star cr₂_star := by
        refine ⟨(hpt1.trans hq₁_eq) ▸ hq₁_T2D, (hpt2.trans (hw_eq.trans hw_def.symm)) ▸ hw_T2D,
          hisPos_eq, Or.inr ?_⟩
        refine ⟨?_, Prod.ext hcO1 hkO1, ?_, hcO2, hkO2 ▸ hk_tri_or, ?_⟩
        · rw [hcU1, hkU1]; exact hBg
        · rw [hcU2, hkU2, hcU1, hkU1]
        · dsimp only
          intro s hs
          rw [hcU1, hkU1, hsU1, hsU2]
          exact hIcc_iff s hs
      have hP1 : triChordParam1 i.val m cr₁_star = (m : ℝ) + u₁ := by
        unfold triChordParam1
        rw [if_neg (by rw [hcU1, hkU1]; exact hne_m), hsO1]
      have hP2 : triChordParam2 i.val m cr₂_star = (m : ℝ) + (if exitAB then v₁ else 1 + v₁) := by
        unfold triChordParam2
        have hnot_tri : ¬ (cr₂_star.cU = i.val ∧ (cr₂_star.kU = m ∨ cr₂_star.kU = m + 1)) := by
          rintro ⟨hc_eq, hk_eq | hk_eq⟩
          · exact hne_sh_m (Prod.ext (hcU2.symm.trans hc_eq) (hkU2.symm.trans hk_eq))
          · exact hne_sh_m1 (Prod.ext (hcU2.symm.trans hc_eq) (hkU2.symm.trans hk_eq))
        rw [if_neg hnot_tri, hkO2, hsO2, hParam2_eq]
      refine ⟨cr₁_star, cr₂_star, s₁, u₁, s₂, v₁, exitAB,
        hcr₁_mem, hcr₂_mem, hPair, hs₁0, hs₁1, hu₁0, hu₁1, hs₂0, hs₂1, hv₁0, hv₁1,
        ⟨hq₁_seg_bg, hq₁_T2D⟩, ⟨hw_seg_bg, hw_T2D⟩, hP1, hP2, ?_, ?_⟩
      · intro cr₁ hmem₁ hslots
        have hOpt := (hSound₁ cr₁ hmem₁).2.2.2.2.2.2.2.2.2
        rcases hslots with ⟨hU, hO⟩ | ⟨hU, hO⟩
        · rcases Prod.mk.inj hU with ⟨hcU_eq, hkU_eq⟩
          rcases Prod.mk.inj hO with ⟨hcO_eq, hkO_eq⟩
          rw [hcU_eq, hkU_eq, hcO_eq, hkO_eq, hRevNone1] at hOpt
          cases hOpt
        · rcases Prod.mk.inj hU with ⟨hcU_eq, hkU_eq⟩
          rcases Prod.mk.inj hO with ⟨hcO_eq, hkO_eq⟩
          rw [hcU_eq, hkU_eq, hcO_eq, hkO_eq, hOpt1_some] at hOpt
          injection hOpt with h; exact h.symm
      · intro cr₂ hmem₂ hslots
        have hOpt := (hSound₂ cr₂ hmem₂).2.2.2.2.2.2.2.2.2
        rcases hslots with ⟨hU_c, hU_k, hO⟩ | ⟨hU, hO_c, hO_k⟩
        · rcases Prod.mk.inj hO with ⟨hcO_eq, hkO_eq⟩
          rw [hU_c, hcO_eq, hkO_eq] at hOpt
          rcases (hOr_sub cr₂.kU).mp hU_k with hk_t | hk_o
          · rw [hk_t, hRevNone2] at hOpt; cases hOpt
          · rw [hk_o, hOthNone1] at hOpt; cases hOpt
        · rcases Prod.mk.inj hU with ⟨hcU_eq, hkU_eq⟩
          rw [hcU_eq, hkU_eq, hO_c] at hOpt
          rcases (hOr_sub cr₂.kO).mp hO_k with hk_t | hk_o
          · rw [hk_t, hOpt2_some] at hOpt; injection hOpt with h; exact h.symm
          · rw [hk_o, hOthNone2] at hOpt; cases hOpt

  
  have hBgUniq₁_pf : ∀ cr₁ ∈ rawPolyCrossings polys₁, ∀ cr₁' ∈ rawPolyCrossings polys₁,
      cr₁.pt ∈ T2D → cr₁'.pt ∈ T2D →
      ∀ c_bg k_bg, IsNonIncBgEdgeIdx polys₁ i m c_bg k_bg →
        ((cr₁.cU, cr₁.kU) = (c_bg, k_bg) ∨ (cr₁.cO, cr₁.kO) = (c_bg, k_bg)) →
        ((cr₁'.cU, cr₁'.kU) = (c_bg, k_bg) ∨ (cr₁'.cO, cr₁'.kO) = (c_bg, k_bg)) →
        cr₁ = cr₁' := by
    intro cr₁ hmem₁ cr₁' hmem₁' hpt₁ hpt₁' c_bg k_bg hBg hsl₁ hsl₁'
    have hne_m : (c_bg, k_bg) ≠ (i.val, m) := hBg.2.2.2.1
    have h1 : (((cr₁.cU, cr₁.kU) = (i.val, m) ∧ (cr₁.cO, cr₁.kO) = (c_bg, k_bg)) ∨
               ((cr₁.cU, cr₁.kU) = (c_bg, k_bg) ∧ (cr₁.cO, cr₁.kO) = (i.val, m))) ∧
              (polyEdgeSeg2D polys₁ c_bg k_bg ∩ T2D).Nonempty := by
      rcases hExhaustLoc₁ cr₁ hmem₁ hpt₁ with ⟨hUm, _, hne⟩ | ⟨_, hne, hOm⟩
      · rcases hsl₁ with hU | hO
        · exact False.elim (hne_m (hU.symm.trans hUm))
        · exact ⟨Or.inl ⟨hUm, hO⟩, by rwa [Prod.mk.inj hO |>.1, Prod.mk.inj hO |>.2] at hne⟩
      · rcases hsl₁ with hU | hO
        · exact ⟨Or.inr ⟨hU, hOm⟩, by rwa [Prod.mk.inj hU |>.1, Prod.mk.inj hU |>.2] at hne⟩
        · exact False.elim (hne_m (hO.symm.trans hOm))
    have h2 : ((cr₁'.cU, cr₁'.kU) = (i.val, m) ∧ (cr₁'.cO, cr₁'.kO) = (c_bg, k_bg)) ∨
              ((cr₁'.cU, cr₁'.kU) = (c_bg, k_bg) ∧ (cr₁'.cO, cr₁'.kO) = (i.val, m)) := by
      rcases hExhaustLoc₁ cr₁' hmem₁' hpt₁' with ⟨hUm, _, _⟩ | ⟨_, _, hOm⟩
      · rcases hsl₁' with hU | hO
        · exact False.elim (hne_m (hU.symm.trans hUm))
        · exact Or.inl ⟨hUm, hO⟩
      · rcases hsl₁' with hU | hO
        · exact Or.inr ⟨hU, hOm⟩
        · exact False.elim (hne_m (hO.symm.trans hOm))
    obtain ⟨cr₁_star, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hUniq1, _⟩ :=
      hActiveChordMaster c_bg k_bg hBg h1.2
    exact (hUniq1 cr₁ hmem₁ h1.1).trans (hUniq1 cr₁' hmem₁' h2).symm

  refine ⟨?_, ?_, hBgUniq₁_pf, ?_, ?_⟩
  · 
    intro cr₁ hmem₁ hpt₁
    rcases hExhaustLoc₁ cr₁ hmem₁ hpt₁ with ⟨hUm, hBg, hne⟩ | ⟨hBg, hne, hOm⟩
    · obtain ⟨cr₁_star, cr₂_star, _, _, _, _, _, _, hmem₂, hPair, _, _, _, _, _, _, _, _, _, _, _, _, hUniq1, _⟩ :=
        hActiveChordMaster cr₁.cO cr₁.kO hBg hne
      have heq := hUniq1 cr₁ hmem₁ (Or.inl ⟨hUm, rfl⟩)
      exact ⟨cr₂_star, hmem₂, heq ▸ hPair⟩
    · obtain ⟨cr₁_star, cr₂_star, _, _, _, _, _, _, hmem₂, hPair, _, _, _, _, _, _, _, _, _, _, _, _, hUniq1, _⟩ :=
        hActiveChordMaster cr₁.cU cr₁.kU hBg hne
      have heq := hUniq1 cr₁ hmem₁ (Or.inr ⟨rfl, hOm⟩)
      exact ⟨cr₂_star, hmem₂, heq ▸ hPair⟩
  · 
    intro cr₂ hmem₂ hpt₂
    obtain ⟨c_bg, k_bg, hBg, hne, hslots₂⟩ := hExhaustLoc₂ cr₂ hmem₂ hpt₂
    obtain ⟨cr₁_star, cr₂_star, _, _, _, _, _, hmem₁, _, hPair, _, _, _, _, _, _, _, _, _, _, _, _, _, hUniq2⟩ :=
      hActiveChordMaster c_bg k_bg hBg hne
    have heq := hUniq2 cr₂ hmem₂ hslots₂
    exact ⟨cr₁_star, hmem₁, heq ▸ hPair⟩
  · 
    intro cr₂ hmem₂ cr₂' hmem₂' hpt₂ hpt₂' c_bg k_bg hBg k_bg' hsl₂ hsl₂'
    have hne_m : (c_bg, k_bg) ≠ (i.val, m) := hBg.2.2.2.1
    obtain ⟨hne_sh_m, hne_sh_m1, hsh_inj⟩ := hShiftProps c_bg k_bg hne_m
    have h_pin : ∀ cr ∈ rawPolyCrossings polys₂, cr.pt ∈ T2D →
        ((cr.cU, cr.kU) = (c_bg, k_bg') ∨ (cr.cO, cr.kO) = (c_bg, k_bg')) →
        (polyEdgeSeg2D polys₁ c_bg k_bg ∩ T2D).Nonempty ∧
        ((cr.cU = i.val ∧ (cr.kU = m ∨ cr.kU = m + 1) ∧ (cr.cO, cr.kO) = (c_bg, k_bg')) ∨
         ((cr.cU, cr.kU) = (c_bg, k_bg') ∧ cr.cO = i.val ∧ (cr.kO = m ∨ cr.kO = m + 1))) := by
      intro cr hmem hpt hsl
      obtain ⟨c₀, k₀, hBg₀, hne₀, hslots₀⟩ := hExhaustLoc₂ cr hmem hpt
      rcases hslots₀ with ⟨hUc, hUk, hO⟩ | ⟨hU, hOc, hOk⟩
      · rcases hsl with hU_hit | hO_hit
        · exfalso
          rcases hUk with hkm | hkm1
          · exact hne_sh_m (hU_hit.symm.trans (Prod.ext hUc hkm))
          · exact hne_sh_m1 (hU_hit.symm.trans (Prod.ext hUc hkm1))
        · have heq_sh := hO.symm.trans hO_hit
          rcases Prod.mk.inj heq_sh with ⟨rfl, hk_sh_eq⟩
          have hk_eq : k₀ = k_bg := hsh_inj k₀ hBg₀.2.2.2.1 hk_sh_eq
          subst hk_eq
          exact ⟨hne₀, Or.inl ⟨hUc, hUk, hO_hit⟩⟩
      · rcases hsl with hU_hit | hO_hit
        · have heq_sh := hU.symm.trans hU_hit
          rcases Prod.mk.inj heq_sh with ⟨rfl, hk_sh_eq⟩
          have hk_eq : k₀ = k_bg := hsh_inj k₀ hBg₀.2.2.2.1 hk_sh_eq
          subst hk_eq
          exact ⟨hne₀, Or.inr ⟨hU_hit, hOc, hOk⟩⟩
        · exfalso
          rcases hOk with hkm | hkm1
          · exact hne_sh_m (hO_hit.symm.trans (Prod.ext hOc hkm))
          · exact hne_sh_m1 (hO_hit.symm.trans (Prod.ext hOc hkm1))
    obtain ⟨hne_act, h1⟩ := h_pin cr₂ hmem₂ hpt₂ hsl₂
    obtain ⟨_, h2⟩ := h_pin cr₂' hmem₂' hpt₂' hsl₂'
    obtain ⟨_, cr₂_star, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hUniq2⟩ :=
      hActiveChordMaster c_bg k_bg hBg hne_act
    exact (hUniq2 cr₂ hmem₂ h1).trans (hUniq2 cr₂' hmem₂' h2).symm
  · 
    intro cr₁ hmem₁ cr₂ hmem₂ cr₁' hmem₁' cr₂' hmem₂' hPair hPair' hlt1
    
    have hPairExtract : ∀ (x₁ x₂ : RawPolyCrossing),
        x₁ ∈ rawPolyCrossings polys₁ → x₂ ∈ rawPolyCrossings polys₂ →
        IsTriChordLocalPair polys₁ i m T2D x₁ x₂ →
        ∃ (c_bg k_bg : ℕ) (u v : ℝ) (exitAB : Bool),
          IsNonIncBgEdgeIdx polys₁ i m c_bg k_bg ∧
          ((x₁.cU, x₁.kU) = (c_bg, k_bg) ∨ (x₁.cO, x₁.kO) = (c_bg, k_bg)) ∧
          0 < u ∧ u < 1 ∧ 0 < v ∧ v < 1 ∧
          ((1 - u) • a + u • c) ∈ polyEdgeSeg2D polys₁ c_bg k_bg ∩ T2D ∧
          (if exitAB then (1 - v) • a + v • b else (1 - v) • b + v • c) ∈
            polyEdgeSeg2D polys₁ c_bg k_bg ∩ T2D ∧
          triChordParam1 i.val m x₁ = (m : ℝ) + u ∧
          triChordParam2 i.val m x₂ = (m : ℝ) + (if exitAB then v else 1 + v) := by
      intro x₁ x₂ hx₁ hx₂ hp
      have hOpt₁ := (hSound₁ x₁ hx₁).2.2.2.2.2.2.2.2.2
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hsegU, hsegO, _, _⟩ :=
        hOptSound polys₁ x₁.cU x₁.kU x₁.cO x₁.kO x₁ hOpt₁
      rcases hp with ⟨hpt₁, _, _, ⟨hUm, hBg, hU2_c, hU2_k, hO2, _⟩ | ⟨hBg, hOm, hU2, hO2_c, hO2_k, _⟩⟩
      · have hne : (polyEdgeSeg2D polys₁ x₁.cO x₁.kO ∩ T2D).Nonempty := ⟨x₁.pt, hsegO, hpt₁⟩
        obtain ⟨x₁_s, x₂_s, _, u, _, v, exitAB, _, _, _, _, _, hu0, hu1, _, _, hv0, hv1,
          hq_mem, hw_mem, hP1, hP2, hUniq1, hUniq2⟩ :=
          hActiveChordMaster x₁.cO x₁.kO hBg hne
        have heq1 := hUniq1 x₁ hx₁ (Or.inl ⟨hUm, rfl⟩)
        have heq2 := hUniq2 x₂ hx₂ (Or.inl ⟨hU2_c, hU2_k, hO2⟩)
        subst heq1; subst heq2
        exact ⟨x₁.cO, x₁.kO, u, v, exitAB, hBg, Or.inr rfl, hu0, hu1, hv0, hv1,
          hq_mem, hw_mem, hP1, hP2⟩
      · have hne : (polyEdgeSeg2D polys₁ x₁.cU x₁.kU ∩ T2D).Nonempty := ⟨x₁.pt, hsegU, hpt₁⟩
        obtain ⟨x₁_s, x₂_s, _, u, _, v, exitAB, _, _, _, _, _, hu0, hu1, _, _, hv0, hv1,
          hq_mem, hw_mem, hP1, hP2, hUniq1, hUniq2⟩ :=
          hActiveChordMaster x₁.cU x₁.kU hBg hne
        have heq1 := hUniq1 x₁ hx₁ (Or.inr ⟨rfl, hOm⟩)
        have heq2 := hUniq2 x₂ hx₂ (Or.inr ⟨hU2, hO2_c, hO2_k⟩)
        subst heq1; subst heq2
        exact ⟨x₁.cU, x₁.kU, u, v, exitAB, hBg, Or.inl rfl, hu0, hu1, hv0, hv1,
          hq_mem, hw_mem, hP1, hP2⟩
    obtain ⟨c₁, k₁, u₁, v₁, exitAB₁, hBg₁, hsl₁, hu₁0, _, hv₁0, hv₁1, hq₁_mem, hw₁_mem, hP1_1, hP2_1⟩ :=
      hPairExtract cr₁ cr₂ hmem₁ hmem₂ hPair
    obtain ⟨c₂, k₂, u₂, v₂, exitAB₂, hBg₂, hsl₂, _, hu₂1, hv₂0, hv₂1, hq₂_mem, hw₂_mem, hP1_2, hP2_2⟩ :=
      hPairExtract cr₁' cr₂' hmem₁' hmem₂' hPair'
    rw [hP1_1, hP1_2] at hlt1
    have hu12 : u₁ < u₂ := by linarith
    have hbg_ne : (c₁, k₁) ≠ (c₂, k₂) := by
      intro heq
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      have hcr_eq := hBgUniq₁_pf cr₁ hmem₁ cr₁' hmem₁' hPair.1 hPair'.1 c₁ k₁ hBg₁ hsl₁ hsl₂
      subst hcr_eq
      rw [hP1_1] at hP1_2
      linarith
    have hDisjInter := hChordDisj c₁ k₁ c₂ k₂ hBg₁ hBg₂ hbg_ne
    have hConv₁ : Convex ℝ (polyEdgeSeg2D polys₁ c₁ k₁ ∩ T2D) :=
      (convex_segment _ _).inter (convex_convexHull ℝ _)
    have hConv₂ : Convex ℝ (polyEdgeSeg2D polys₁ c₂ k₂ ∩ T2D) :=
      (convex_segment _ _).inter (convex_convexHull ℝ _)
    have hSub₁ := hConv₁.segment_subset hq₁_mem hw₁_mem
    have hSub₂ := hConv₂.segment_subset hq₂_mem hw₂_mem
    have hDisjChords := Disjoint.mono hSub₁ hSub₂ hDisjInter
    have hlt_exit := hExitMono2D u₁ u₂ v₁ v₂ exitAB₁ exitAB₂ hu₁0 hu12 hu₂1 hv₁0 hv₁1 hv₂0 hv₂1 hDisjChords
    rw [hP2_1, hP2_2]
    linarith


theorem tri_chords_exterior_germ_corner_sync (polys₁ polys₂ : List (List R3)) (scs : List ℕ) (q : ℕ)
    (i : Fin polys₁.length) (L₁ : List R3) (A B C : R3) (L₂ : List R3)
    (hCom : CommonTriRegular polys₁ polys₂ i L₁ A B C L₂)
    (hSync : TriCommonSync polys₁ polys₂ scs q i L₁ A B C L₂)
    (hLocal : PreservingChordsLocalSpec polys₁ polys₂ i L₁ A B C) :
    ∀ cr₁ ∈ rawPolyCrossings polys₁, ∀ cr₂ ∈ rawPolyCrossings polys₂,
      IsTriChordLocalPair polys₁ i L₁.length (triHull2D (projXY A, projXY B, projXY C)) cr₁ cr₂ →
      CrossingCornerBlock polys₂ cr₂ = CrossingCornerBlock polys₁ cr₁ :=
by
  
  
  
  have cdecide_true : ∀ {P : Prop} (h : P), @decide P (Classical.propDecidable P) = true :=
    fun h => @decide_eq_true _ (Classical.propDecidable _) h

  have h_getD : ∀ {α : Type} (xs : List α) (idx : ℕ) (d : α) (h : idx < xs.length),
      xs.getD idx d = xs[idx]'h := by
    intro α xs idx d h
    simp [List.getD, List.getElem?_eq_getElem h]

  have h_getElem_congr : ∀ {α : Type} (xs : List α) (a b : ℕ)
      (ha : a < xs.length) (hb : b < xs.length), a = b → xs[a]'ha = xs[b]'hb := by
    intro α xs a b _ _ hab
    subst hab
    rfl

  have projXY_aff : ∀ (p q : R3) (β : ℝ),
      projXY ((1 - β) • p + β • q) = (1 - β) • projXY p + β • projXY q := by
    intro p q β
    ext <;> simp [projXY]

  have projZ_aff : ∀ (p q : R3) (β : ℝ),
      projZ ((1 - β) • p + β • q) = projZ p + β * (projZ q - projZ p) := by
    intro p q β
    simp only [projZ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

  have r3_ext_xyz : ∀ (p q : R3), projXY p = projXY q → projZ p = projZ q → p = q := by
    intro p q hxy hz
    have h0 : p 0 = q 0 := congrArg Prod.fst hxy
    have h1 : p 1 = q 1 := congrArg Prod.snd hxy
    have h2 : p 2 = q 2 := hz
    ext idx
    fin_cases idx
    · exact h0
    · exact h1
    · exact h2

  have plCurve_edge_eval0 : ∀ (Q : List R3) (m : ℕ) (hm : m < Q.length) (β : ℝ),
      β ∈ Set.Ico (0 : ℝ) 1 →
      plCurve Q ((m : ℝ) + β) =
        (1 - β) • (Q[m]'hm) +
        β • (Q[(m + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hm))) := by
    intro Q m hm β ⟨hβ0, hβ1⟩
    have hlen_pos : 0 < Q.length := Nat.zero_lt_of_lt hm
    have hlen_ne : Q.length ≠ 0 := Nat.ne_of_gt hlen_pos
    have hn_pos : (0 : ℝ) < (Q.length : ℝ) := Nat.cast_pos.mpr hlen_pos
    have hm1_le : (m : ℝ) + 1 ≤ (Q.length : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt hm)
    let t : ℝ := (m : ℝ) + β
    have ht0 : 0 ≤ t := by dsimp [t]; positivity
    have ht_lt : t < (Q.length : ℝ) := by dsimp [t]; linarith
    have hfl_div : Int.floor (t / (Q.length : ℝ)) = 0 := by
      apply Int.floor_eq_iff.mpr
      exact ⟨by simpa using div_nonneg ht0 (le_of_lt hn_pos),
             by simpa using (div_lt_one hn_pos).mpr ht_lt⟩
    let s_val : ℝ := t - (Q.length : ℝ) * (Int.floor (t / (Q.length : ℝ)) : ℝ)
    have hs_eq : s_val = (m : ℝ) + β := by
      dsimp [s_val, t]
      rw [hfl_div]
      simp
    have hfl_s : Int.floor s_val = (m : ℤ) := by
      rw [hs_eq]
      exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    let k_val : ℕ := (Int.floor s_val).toNat
    have hk_eq : k_val = m := by
      dsimp [k_val]
      rw [hfl_s, Int.toNat_natCast]
    let α_val : ℝ := s_val - (k_val : ℝ)
    have hα_eq : α_val = β := by
      dsimp [α_val]
      rw [hs_eq, hk_eq]
      ring
    have hk_mod0 : k_val % Q.length = m := by
      rw [hk_eq, Nat.mod_eq_of_lt hm]
    have hk_mod1 : (k_val + 1) % Q.length = (m + 1) % Q.length := by
      rw [hk_eq]
    unfold plCurve
    simp only [hlen_ne, ↓reduceDIte]
    change (1 - α_val) • (Q[k_val % Q.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hlen_ne))) +
      α_val • (Q[(k_val + 1) % Q.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hlen_ne))) = _
    rw [hα_eq,
        h_getElem_congr Q _ m _ hm hk_mod0,
        h_getElem_congr Q _ ((m + 1) % Q.length) _ _ hk_mod1]

  have param_decomp_Ico : ∀ (Q : List R3), 0 < Q.length →
      ∀ s₂ ∈ Set.Ico (0 : ℝ) (Q.length : ℝ),
        ∃ (k₂ : Fin Q.length) (β : ℝ),
          β ∈ Set.Ico (0 : ℝ) 1 ∧ s₂ = (k₂.val : ℝ) + β := by
    intro Q hQ_pos s₂ ⟨hs₂_0, hs₂_lt⟩
    let z₂ : ℤ := Int.floor s₂
    have hz₂_0 : 0 ≤ z₂ := Int.floor_nonneg.mpr hs₂_0
    have hz₂_lt : z₂ < (Q.length : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hs₂_lt)
    have hk₂_lt : z₂.toNat < Q.length := (Int.toNat_lt hz₂_0).mpr hz₂_lt
    let k₂ : Fin Q.length := ⟨z₂.toNat, hk₂_lt⟩
    have hk₂_cast : (k₂.val : ℝ) = (z₂ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hz₂_0
    have hfl_le : (z₂ : ℝ) ≤ s₂ := Int.floor_le s₂
    have hlt_fl1 : s₂ < (z₂ : ℝ) + 1 := Int.lt_floor_add_one s₂
    refine ⟨k₂, s₂ - (k₂.val : ℝ), ⟨by linarith, by linarith⟩, by ring⟩

  
  
  
  have hEdgeCrossMake : ∀ (polys : List (List R3)), RegularCrossingCatalog polys →
      ∀ (cU kU cO kO : ℕ) (s t : ℝ),
        cU < polys.length → kU < (polys.getD cU []).length →
        cO < polys.length → kO < (polys.getD cO []).length →
        s ∈ Set.Ioo (0 : ℝ) 1 → t ∈ Set.Ioo (0 : ℝ) 1 →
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
        (a2.1 - a1.1) * (b2.2 - b1.2) - (a2.2 - a1.2) * (b2.1 - b1.1) ≠ 0 →
        (1 - s) • a1 + s • a2 = (1 - t) • b1 + t • b2 →
        projZ p1 + s * (projZ p2 - projZ p1) < projZ q1 + t * (projZ q2 - projZ q1) →
        ∃ cr ∈ rawPolyCrossings polys,
          (cr.cU, cr.kU, cr.sU) = (cU, kU, s) ∧
          (cr.cO, cr.kO, cr.sO) = (cO, kO, t) := by
    intro polys hCat cU kU cO kO s t hcU hkU hcO hkO ⟨hs0, hs1⟩ ⟨ht0, ht1⟩
    dsimp only
    intro hdet hxy hz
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
    have hxy1 : (1 - s) * a1.1 + s * a2.1 = (1 - t) * b1.1 + t * b2.1 :=
      congrArg Prod.fst hxy
    have hxy2 : (1 - s) * a1.2 + s * a2.2 = (1 - t) * b1.2 + t * b2.2 :=
      congrArg Prod.snd hxy
    have hrx : rx = s * dx1 - t * dx2 := by dsimp [rx, dx1, dx2]; linarith
    have hry : ry = s * dy1 - t * dy2 := by dsimp [ry, dy1, dy2]; linarith
    have hs_cramer : (rx * dy2 - ry * dx2) / det = s := by
      have hnum : rx * dy2 - ry * dx2 = s * det := by
        rw [hrx, hry]; dsimp [det]; ring
      rw [hnum, mul_div_cancel_right₀ s hdet]
    have ht_cramer : (rx * dy1 - ry * dx1) / det = t := by
      have hnum : rx * dy1 - ry * dx1 = t * det := by
        rw [hrx, hry]; dsimp [det]; ring
      rw [hnum, mul_div_cancel_right₀ t hdet]
    let cr_out : RawPolyCrossing := {
      cU := cU, kU := kU, sU := s,
      cO := cO, kO := kO, sO := t,
      pt := (a1.1 + s * dx1, a1.2 + s * dy1),
      du := (dx1, dy1),
      doVec := (dx2, dy2),
      isPos := @decide (0 < dx2 * dy1 - dy2 * dx1) (Classical.propDecidable _)
    }
    have hopt : edgePairCrossingOpt polys cU kU cO kO = some cr_out := by
      unfold edgePairCrossingOpt
      dsimp only
      change (if @decide (det = 0) (Classical.propDecidable _) then none
        else
          let s' := (rx * dy2 - ry * dx2) / det
          let t' := (rx * dy1 - ry * dx1) / det
          let zU := projZ p1 + s' * (projZ p2 - projZ p1)
          let zO := projZ q1 + t' * (projZ q2 - projZ q1)
          if @decide (0 < s' ∧ s' < 1 ∧ 0 < t' ∧ t' < 1 ∧ zU < zO) (Classical.propDecidable _) then
            some {
              cU := cU, kU := kU, sU := s',
              cO := cO, kO := kO, sO := t',
              pt := (a1.1 + s' * dx1, a1.2 + s' * dy1),
              du := (dx1, dy1),
              doVec := (dx2, dy2),
              isPos := @decide (0 < dx2 * dy1 - dy2 * dx1) (Classical.propDecidable _)
            }
          else none) = some cr_out
      split_ifs with h1
      · exact False.elim (hdet (@of_decide_eq_true _ (Classical.propDecidable _) h1))
      · dsimp only [cr_out]
        simp only [hs_cramer, ht_cramer]
        split_ifs with h2
        · rfl
        · exact False.elim (h2 (decide_eq_true ⟨hs0, hs1, ht0, ht1, hz⟩))
    exact ⟨cr_out, hCat.2.2.1 cU hcU kU hkU cO hcO kO hkO cr_out hopt, rfl, rfl⟩

  have isolated_of_param_not_in_crossings : ∀ (polys : List (List R3)),
      IsRegularPolygonalLink polys →
      RegularCrossingCatalog polys →
      ∀ (c : Fin polys.length) (k : Fin (polys[c.val]'c.isLt).length) (α : ℝ),
        α ∈ Set.Ioo (0 : ℝ) 1 →
        (∀ cr ∈ rawPolyCrossings polys,
          (cr.cU, cr.kU, cr.sU) ≠ (c.val, k.val, α) ∧
          (cr.cO, cr.kO, cr.sO) ≠ (c.val, k.val, α)) →
        IsIsolatedEdgeInteriorPt2D polys c k α := by
    intro polys hReg hCat c k α hα hNoCr
    refine ⟨hα, ?_⟩
    dsimp only
    let P := polys[c.val]'c.isLt
    let p₁ := P[k.val]'k.isLt
    let p₂ := P[(k.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
    let qa := projXY p₁
    let qb := projXY p₂
    let pStar := (1 - α) • qa + α • qb
    let s₁ : ℝ := (k.val : ℝ) + α
    have hα_Ico : α ∈ Set.Ico (0 : ℝ) 1 := ⟨le_of_lt hα.1, hα.2⟩
    have hs₁_Ioo : s₁ ∈ Set.Ioo (k.val : ℝ) ((k.val : ℝ) + 1) := by
      dsimp [s₁]; exact ⟨by linarith [hα.1], by linarith [hα.2]⟩
    have hs₁_Ico : s₁ ∈ Set.Ico (0 : ℝ) (P.length : ℝ) := by
      have hk0_ge : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg k.val
      have hk1_le : (k.val : ℝ) + 1 ≤ (P.length : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt k.isLt)
      dsimp [s₁]
      exact ⟨by linarith [hα.1], by linarith [hα.2]⟩
    have hpl₁ : plCurve P s₁ = (1 - α) • p₁ + α • p₂ :=
      plCurve_edge_eval0 P k.val k.isLt α hα_Ico
    have hxy₁ : projXY (plCurve P s₁) = pStar := by
      rw [hpl₁, projXY_aff]
    intro j s₂ hs₂ hxy₂
    let Q := polys[j.val]'j.isLt
    have hSimpleQ : IsSimplePoly Q := hReg.1.2.1 Q (List.getElem_mem j.isLt)
    have hQ_pos : 0 < Q.length := by have := hSimpleQ.1; omega
    obtain ⟨k₂, β, hβ_Ico, hs₂_eq⟩ := param_decomp_Ico Q hQ_pos s₂ hs₂
    let q₁ := Q[k₂.val]'k₂.isLt
    let q₂ := Q[(k₂.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₂.isLt))
    let qa₂ := projXY q₁
    let qb₂ := projXY q₂
    have hpl₂ : plCurve Q s₂ = (1 - β) • q₁ + β • q₂ := by
      rw [hs₂_eq]
      exact plCurve_edge_eval0 Q k₂.val k₂.isLt β hβ_Ico
    have hβ_pos : 0 < β := by
      rcases eq_or_lt_of_le hβ_Ico.1 with hβ0 | hpos
      · exfalso
        have hq₁_xy : projXY q₁ = projXY (plCurve P s₁) := by
          have hpl₂_0 : projXY (plCurve Q s₂) = projXY q₁ := by
            rw [hpl₂, ← hβ0]
            simp
          rw [← hpl₂_0, hxy₂, hxy₁]
        have hv := (hReg.2.2.1 j k₂ c s₁ hs₁_Ico hq₁_xy).2
        have hfl₁ : Int.floor s₁ = (k.val : ℤ) := by
          dsimp [s₁]
          exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith [hα.1], by push_cast; linarith [hα.2]⟩
        have hfl₂ : Int.floor s₁ = (k₂.val : ℤ) := by
          rw [hv, Int.floor_natCast]
        have hk_eq_val : k.val = k₂.val := Int.ofNat.inj (hfl₁.symm.trans hfl₂)
        have hk_cast : (k.val : ℝ) = (k₂.val : ℝ) := by exact_mod_cast hk_eq_val
        dsimp [s₁] at hv
        linarith [hα.1]
      · exact hpos
    have hβ_Ioo : β ∈ Set.Ioo (0 : ℝ) 1 := ⟨hβ_pos, hβ_Ico.2⟩
    have hs₂_Ioo : s₂ ∈ Set.Ioo (k₂.val : ℝ) ((k₂.val : ℝ) + 1) := by
      rw [hs₂_eq]
      exact ⟨by linarith [hβ_pos], by linarith [hβ_Ico.2]⟩
    by_contra h_not
    have hne_pair : (c.val, s₁) ≠ (j.val, s₂) := by
      intro heq
      apply h_not
      exact ⟨Fin.ext (Prod.mk.inj heq).1.symm, (Prod.mk.inj heq).2.symm⟩
    have hdet : (qb.1 - qa.1) * (qb₂.2 - qa₂.2) - (qb.2 - qa.2) * (qb₂.1 - qa₂.1) ≠ 0 :=
      (hReg.2.2.2 c j k k₂ s₁ hs₁_Ioo s₂ hs₂_Ioo hne_pair (hxy₁.trans hxy₂.symm)).1
    let z₁ : ℝ := projZ p₁ + α * (projZ p₂ - projZ p₁)
    let z₂ : ℝ := projZ q₁ + β * (projZ q₂ - projZ q₁)
    have hz_ne : z₁ ≠ z₂ := by
      intro hz_eq
      have hz_pl : projZ (plCurve P s₁) = projZ (plCurve Q s₂) := by
        rw [hpl₁, hpl₂, projZ_aff, projZ_aff]
        exact hz_eq
      have h3D_eq : plCurve P s₁ = plCurve Q s₂ :=
        r3_ext_xyz _ _ (hxy₁.trans hxy₂.symm) hz_pl
      by_cases hjc : j = c
      · subst hjc
        have hs_eq := hSimpleQ.2 s₂ hs₂ s₁ hs₁_Ico h3D_eq.symm
        exact h_not ⟨rfl, hs_eq⟩
      · have hDisj := hReg.1.2.2 c j (Ne.symm hjc)
        have hmemP : plCurve P s₁ ∈ plPolyImage P := ⟨s₁, hs₁_Ico, rfl⟩
        have hmemQ : plCurve P s₁ ∈ plPolyImage Q := ⟨s₂, hs₂, h3D_eq.symm⟩
        exact Set.disjoint_left.mp hDisj hmemP hmemQ
    have hxy_aff : (1 - α) • qa + α • qb = (1 - β) • qa₂ + β • qb₂ := by
      have h2 : projXY (plCurve Q s₂) = (1 - β) • qa₂ + β • qb₂ := by
        rw [hpl₂, projXY_aff]
      exact (hxy₂.symm.trans h2)
    have hgetP : polys.getD c.val [] = P := h_getD polys c.val [] c.isLt
    have hgetQ : polys.getD j.val [] = Q := h_getD polys j.val [] j.isLt
    have hp1_eq : (polys.getD c.val []).getD k.val 0 = p₁ := by
      rw [hgetP, h_getD P k.val 0 k.isLt]
    have hp2_eq : (polys.getD c.val []).getD ((k.val + 1) % (polys.getD c.val []).length) 0 = p₂ := by
      rw [hgetP, h_getD P ((k.val + 1) % P.length) 0 (Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))]
    have hq1_eq : (polys.getD j.val []).getD k₂.val 0 = q₁ := by
      rw [hgetQ, h_getD Q k₂.val 0 k₂.isLt]
    have hq2_eq : (polys.getD j.val []).getD ((k₂.val + 1) % (polys.getD j.val []).length) 0 = q₂ := by
      rw [hgetQ, h_getD Q ((k₂.val + 1) % Q.length) 0 (Nat.mod_lt _ (Nat.zero_lt_of_lt k₂.isLt))]
    have hk_getD : k.val < (polys.getD c.val []).length := by rw [hgetP]; exact k.isLt
    have hk₂_getD : k₂.val < (polys.getD j.val []).length := by rw [hgetQ]; exact k₂.isLt
    rcases lt_or_gt_of_ne hz_ne with hz_lt | hz_gt
    · obtain ⟨cr, hcr_mem, hcr_U, _⟩ := hEdgeCrossMake polys hCat c.val k.val j.val k₂.val α β
        c.isLt hk_getD j.isLt hk₂_getD hα hβ_Ioo
        (by rw [hp1_eq, hp2_eq, hq1_eq, hq2_eq]; exact hdet)
        (by rw [hp1_eq, hp2_eq, hq1_eq, hq2_eq]; exact hxy_aff)
        (by rw [hp1_eq, hp2_eq, hq1_eq, hq2_eq]; exact hz_lt)
      exact (hNoCr cr hcr_mem).1 hcr_U
    · have hdet_rev : (qb₂.1 - qa₂.1) * (qb.2 - qa.2) - (qb₂.2 - qa₂.2) * (qb.1 - qa.1) ≠ 0 := by
        intro h0; apply hdet; linarith
      obtain ⟨cr, hcr_mem, _, hcr_O⟩ := hEdgeCrossMake polys hCat j.val k₂.val c.val k.val β α
        j.isLt hk₂_getD c.isLt hk_getD hβ_Ioo hα
        (by rw [hp1_eq, hp2_eq, hq1_eq, hq2_eq]; exact hdet_rev)
        (by rw [hp1_eq, hp2_eq, hq1_eq, hq2_eq]; exact hxy_aff.symm)
        (by rw [hp1_eq, hp2_eq, hq1_eq, hq2_eq]; exact hz_gt)
      exact (hNoCr cr hcr_mem).2 hcr_O

  
  
  
  have single_link_pre_crossing_block_eq : ∀ (polys : List (List R3)),
      IsRegularPolygonalLink polys →
      ∀ cr ∈ rawPolyCrossings polys,
      ∀ (c : Fin polys.length) (k : Fin (polys[c.val]'c.isLt).length) (isUnder : Bool) (α₀ α_star : ℝ),
        (c.val, k.val) = (if isUnder then (cr.cU, cr.kU) else (cr.cO, cr.kO)) →
        let s := if isUnder then cr.sU else cr.sO
        0 ≤ α₀ → α₀ < α_star → α_star < s →
        (∀ α ∈ Set.Ioo α₀ s, IsIsolatedEdgeInteriorPt2D polys c k α) →
        let P := polys[c.val]'c.isLt
        let a := projXY (P[k.val]'k.isLt)
        let b := projXY (P[(k.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))
        let d := b - a
        let g := rayGermColor polys ((1 - α_star) • a + α_star • b) (d.2, -d.1)
        CrossingCornerBlock polys cr = (if isUnder then [g, !g, g, !g] else [!g, g, !g, g]) := by
    intro polys hReg cr hcr c k isUnder α₀ α_star hIdx
    dsimp only
    intro hα₀ hα_lt hα_s hIso
    let s : ℝ := if isUnder then cr.sU else cr.sO
    let P := polys[c.val]'c.isLt
    let a := projXY (P[k.val]'k.isLt)
    let b := projXY (P[(k.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))
    let d := b - a
    let g := rayGermColor polys ((1 - α_star) • a + α_star • b) (d.2, -d.1)
    have hLen3 : ∀ Q ∈ polys, 3 ≤ Q.length := fun Q hQ => (hReg.1.2.1 Q hQ).1
    have hPath := (ray_color_local_constancy_and_flip.1 polys hLen3).2
    have hFlip := ray_color_local_constancy_and_flip.2 polys hReg
    obtain ⟨r_val, hr_lt, hcr_eq⟩ := List.mem_iff_getElem.mp hcr
    have hSpec := (regular_link_crossings_and_subarcs polys hReg).1 ⟨r_val, hr_lt⟩
    dsimp only at hSpec
    rw [hcr_eq] at hSpec
    obtain ⟨iU, iO, kU, kO, hiU, hkU, hiO, hkO, hne_UO, hsU0, hsU1, hsO0, hsO1,
      hdu, hdo, hptU, hptO, hdet, hpos, huniq⟩ := hSpec
    have hs1 : s < 1 := by
      dsimp [s]; cases isUnder <;> assumption
    have hs0 : 0 < s := by
      dsimp [s]; cases isUnder <;> assumption
    have hpt_eq_UO := hptU.symm.trans hptO
    have hdet' :
        (projXY ((polys[iO.val]'iO.isLt)[(kO.val + 1) % (polys[iO.val]'iO.isLt).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt kO.isLt))) -
         projXY ((polys[iO.val]'iO.isLt)[kO.val]'kO.isLt)).1 *
        (projXY ((polys[iU.val]'iU.isLt)[(kU.val + 1) % (polys[iU.val]'iU.isLt).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt kU.isLt))) -
         projXY ((polys[iU.val]'iU.isLt)[kU.val]'kU.isLt)).2 -
        (projXY ((polys[iO.val]'iO.isLt)[(kO.val + 1) % (polys[iO.val]'iO.isLt).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt kO.isLt))) -
         projXY ((polys[iO.val]'iO.isLt)[kO.val]'kO.isLt)).2 *
        (projXY ((polys[iU.val]'iU.isLt)[(kU.val + 1) % (polys[iU.val]'iU.isLt).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt kU.isLt))) -
         projXY ((polys[iU.val]'iU.isLt)[kU.val]'kU.isLt)).1 ≠ 0 := by
      rw [← hdu, ← hdo]; exact hdet
    have hpos' : cr.isPos = true ↔
        0 < (projXY ((polys[iO.val]'iO.isLt)[(kO.val + 1) % (polys[iO.val]'iO.isLt).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt kO.isLt))) -
             projXY ((polys[iO.val]'iO.isLt)[kO.val]'kO.isLt)).1 *
            (projXY ((polys[iU.val]'iU.isLt)[(kU.val + 1) % (polys[iU.val]'iU.isLt).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt kU.isLt))) -
             projXY ((polys[iU.val]'iU.isLt)[kU.val]'kU.isLt)).2 -
            (projXY ((polys[iO.val]'iO.isLt)[(kO.val + 1) % (polys[iO.val]'iO.isLt).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt kO.isLt))) -
             projXY ((polys[iO.val]'iO.isLt)[kO.val]'kO.isLt)).2 *
            (projXY ((polys[iU.val]'iU.isLt)[(kU.val + 1) % (polys[iU.val]'iU.isLt).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt kU.isLt))) -
             projXY ((polys[iU.val]'iU.isLt)[kU.val]'kU.isLt)).1 := by
      rw [← hdu, ← hdo]; exact hpos
    have huniq' : ∀ (j : Fin polys.length),
        ∀ s' ∈ Set.Ico (0 : ℝ) ((polys[j.val]'j.isLt).length : ℝ),
          projXY (plCurve (polys[j.val]'j.isLt) s') =
            (1 - cr.sU) • projXY ((polys[iU.val]'iU.isLt)[kU.val]'kU.isLt) +
              cr.sU • projXY ((polys[iU.val]'iU.isLt)[(kU.val + 1) % (polys[iU.val]'iU.isLt).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt kU.isLt))) →
          (j = iU ∧ s' = (kU.val : ℝ) + cr.sU) ∨ (j = iO ∧ s' = (kO.val : ℝ) + cr.sO) :=
      fun j s' hs' hxy => huniq j s' hs' (hxy.trans hptU.symm)
    have hQ := crossing_quadrants_cb1_and_port_germs polys hReg hPath hFlip
      iU iO kU kO cr.sU cr.sO cr.isPos
      hne_UO hsU0 hsU1 hsO0 hsO1 hpt_eq_UO hdet' hpos' huniq'
    dsimp only at hQ
    rw [← hdu, ← hdo, ← hptU] at hQ
    rcases hQ with ⟨hCB1, _, _, hGermInU, hGermInO⟩

    let r0 := (-cr.du.1, -cr.du.2)
    let r2 := cr.du
    let r1 := if cr.isPos then cr.doVec else (-cr.doVec.1, -cr.doVec.2)
    let r3 := if cr.isPos then (-cr.doVec.1, -cr.doVec.2) else cr.doVec
    let rays := [r0, r1, r2, r3]
    let col := fun j : ℕ =>
      let u := rays.getD j (0, 0)
      let v := rays.getD ((j + 1) % 4) (0, 0)
      rayGermColor polys cr.pt (u.1 + v.1, u.2 + v.2)
    have hcol1 : col 1 = !col 0 := hCB1 0 (by decide)
    have hcol2 : col 2 = col 0 := by
      have h := hCB1 1 (by decide)
      change col 2 = !col 1 at h
      rw [h, hcol1, Bool.not_not]
    have hcol3 : col 3 = !col 0 := by
      have h := hCB1 2 (by decide)
      change col 3 = !col 2 at h
      rw [h, hcol2]
    have hBlockCol0 : CrossingCornerBlock polys cr = [col 0, !col 0, col 0, !col 0] := by
      change [col 0, col 1, col 2, col 3] = [col 0, !col 0, col 0, !col 0]
      rw [hcol1, hcol2, hcol3]
    have hColOver : col (if cr.isPos then 3 else 1) = !col 0 := by
      cases cr.isPos <;> simp [hcol1, hcol3]

    
    let α_lo : ℝ := (α₀ + α_star) / 2
    let a_sub : ℝ := (k.val : ℝ) + α_lo
    let b_sub : ℝ := (k.val : ℝ) + s
    have hα_lo_pos : 0 < α_lo := by dsimp [α_lo]; linarith
    have hα₀_lo : α₀ < α_lo := by dsimp [α_lo]; linarith
    have hlo_star : α_lo < α_star := by dsimp [α_lo]; linarith

    have hk_unit_props : ∀ γ ∈ Set.Ioo (0 : ℝ) 1,
        Int.floor ((k.val : ℝ) + γ) = (k.val : ℤ) ∧
        (Int.floor ((k.val : ℝ) + γ) % (P.length : ℤ)).toNat = k.val ∧
        (∀ m_z : ℤ, (k.val : ℝ) + γ ≠ (m_z : ℝ)) := by
      intro γ ⟨hγ0, hγ1⟩
      have hfl : Int.floor ((k.val : ℝ) + γ) = (k.val : ℤ) :=
        Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
      have hmod : (Int.floor ((k.val : ℝ) + γ) % (P.length : ℤ)).toNat = k.val := by
        rw [hfl, Int.emod_eq_of_lt (Int.natCast_nonneg k.val) (Int.ofNat_lt.mpr k.isLt),
            Int.toNat_natCast]
      refine ⟨hfl, hmod, ?_⟩
      intro m_z heq
      have hfl_m : Int.floor ((k.val : ℝ) + γ) = m_z := by
        rw [heq, Int.floor_intCast]
      have hm_eq : m_z = (k.val : ℤ) := hfl_m.symm.trans hfl
      subst hm_eq
      push_cast at heq
      linarith

    obtain ⟨hfl_a, hmod_a, ha_int⟩ := hk_unit_props α_lo ⟨hα_lo_pos, by linarith⟩
    obtain ⟨hfl_b, hmod_b, hb_int⟩ := hk_unit_props s ⟨hs0, hs1⟩
    have hab_lt : a_sub < b_sub := by dsimp [a_sub, b_sub]; linarith
    have hSubIso : ∀ t ∈ Set.Ioo a_sub b_sub, (∀ m_z : ℤ, t ≠ (m_z : ℝ)) →
        ∃ k' : Fin P.length,
          k'.val = (Int.floor t % (P.length : ℤ)).toNat ∧
          IsIsolatedEdgeInteriorPt2D polys c k' (t - (Int.floor t : ℝ)) := by
      intro t ⟨ht_a, ht_b⟩ _
      let γ : ℝ := t - (k.val : ℝ)
      have ht_eq : t = (k.val : ℝ) + γ := by dsimp [γ]; ring
      have hγ_lo : α_lo < γ := by dsimp [γ, a_sub] at ht_a ⊢; linarith
      have hγ_s : γ < s := by dsimp [γ, b_sub] at ht_b ⊢; linarith
      obtain ⟨hfl_t, hmod_t, _⟩ := hk_unit_props γ ⟨by linarith, by linarith⟩
      refine ⟨k, ?_, ?_⟩
      · rw [ht_eq]; exact hmod_t.symm
      · have hdiff : t - (Int.floor t : ℝ) = γ := by
          rw [ht_eq, hfl_t]; push_cast; ring
        rw [hdiff]
        exact hIso γ ⟨lt_trans hα₀_lo hγ_lo, hγ_s⟩

    have hGermTransport : ∀ β ∈ Set.Ioo α_lo s,
        g = rayGermColor polys ((1 - β) • a + β • b) (d.2, -d.1) := by
      intro β ⟨hβ_lo, hβ_s⟩
      let t₁ : ℝ := (k.val : ℝ) + α_star
      let t₂ : ℝ := (k.val : ℝ) + β
      have ht₁_mem : t₁ ∈ Set.Ioo a_sub (min b_sub ((Int.floor a_sub : ℝ) + 1)) := by
        refine ⟨by dsimp [t₁, a_sub]; linarith, lt_min ?_ ?_⟩
        · dsimp [t₁, b_sub]; linarith
        · have hfl_a' : Int.floor a_sub = (k.val : ℤ) := hfl_a
          rw [hfl_a']
          push_cast
          dsimp [t₁]
          linarith
      have ht₂_mem : t₂ ∈ Set.Ioo (max a_sub (Int.floor b_sub : ℝ)) b_sub := by
        refine ⟨max_lt ?_ ?_, by dsimp [t₂, b_sub]; linarith⟩
        · dsimp [t₂, a_sub]; linarith
        · have hfl_b' : Int.floor b_sub = (k.val : ℤ) := hfl_b
          rw [hfl_b']
          push_cast
          dsimp [t₂]
          linarith
      have hConst := subarc_right_germ_color_constancy polys hReg hPath c a_sub b_sub
        hab_lt ha_int hb_int hSubIso t₁ t₂ k k ht₁_mem ht₂_mem hmod_a.symm hmod_b.symm
      dsimp only at hConst
      have hpl_t₁ : projXY (plCurve P t₁) = (1 - α_star) • a + α_star • b := by
        dsimp [t₁, a, b]
        rw [plCurve_edge_eval0 P k.val k.isLt α_star ⟨by linarith, by linarith⟩, projXY_aff]
      have hpl_t₂ : projXY (plCurve P t₂) = (1 - β) • a + β • b := by
        dsimp [t₂, a, b]
        rw [plCurve_edge_eval0 P k.val k.isLt β ⟨by linarith, by linarith⟩, projXY_aff]
      rw [hpl_t₁, hpl_t₂] at hConst
      exact hConst

    cases isUnder with
    | true =>
      simp only [↓reduceIte] at hIdx ⊢
      have hc_eq : iU = c := Fin.ext (hiU.trans (Prod.mk.inj hIdx).1.symm)
      subst hc_eq
      have hk_eq : kU = k := Fin.ext (hkU.trans (Prod.mk.inj hIdx).2.symm)
      subst hk_eq
      have hs_eq : s = cr.sU := rfl
      rcases hGermInU with ⟨τ₀, hτ₀_pos, hτ₀_germ⟩
      let τ : ℝ := min τ₀ (cr.sU - α_star) / 2
      have hgap_pos : 0 < cr.sU - α_star := by linarith [hα_s]
      have hτ_pos : 0 < τ := by dsimp [τ]; exact half_pos (lt_min hτ₀_pos hgap_pos)
      have hτ_lt_τ₀ : τ < τ₀ := by
        have hle : min τ₀ (cr.sU - α_star) ≤ τ₀ := min_le_left _ _
        dsimp [τ]; linarith
      have hτ_lt_gap : τ < cr.sU - α_star := by
        have hle : min τ₀ (cr.sU - α_star) ≤ cr.sU - α_star := min_le_right _ _
        dsimp [τ]; linarith
      let β : ℝ := cr.sU - τ
      have hβ_mem : β ∈ Set.Ioo α_lo s := by
        rw [hs_eq]; dsimp [β]; exact ⟨by linarith, by linarith⟩
      have hpt_sub : (1 - β) • a + β • b = cr.pt - τ • cr.du := by
        rw [hptU, hdu]
        ext <;> dsimp [β, a, b] <;> ring
      have hd_du : d = cr.du := hdu.symm
      have hg_eq : g = col 0 := by
        rw [hGermTransport β hβ_mem, hpt_sub, hd_du]
        exact hτ₀_germ τ ⟨hτ_pos, hτ_lt_τ₀⟩
      rw [hBlockCol0, ← hg_eq]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hIdx ⊢
      have hc_eq : iO = c := Fin.ext (hiO.trans (Prod.mk.inj hIdx).1.symm)
      subst hc_eq
      have hk_eq : kO = k := Fin.ext (hkO.trans (Prod.mk.inj hIdx).2.symm)
      subst hk_eq
      have hs_eq : s = cr.sO := rfl
      rcases hGermInO with ⟨τ₀, hτ₀_pos, hτ₀_germ⟩
      let τ : ℝ := min τ₀ (cr.sO - α_star) / 2
      have hgap_pos : 0 < cr.sO - α_star := by linarith [hα_s]
      have hτ_pos : 0 < τ := by dsimp [τ]; exact half_pos (lt_min hτ₀_pos hgap_pos)
      have hτ_lt_τ₀ : τ < τ₀ := by
        have hle : min τ₀ (cr.sO - α_star) ≤ τ₀ := min_le_left _ _
        dsimp [τ]; linarith
      have hτ_lt_gap : τ < cr.sO - α_star := by
        have hle : min τ₀ (cr.sO - α_star) ≤ cr.sO - α_star := min_le_right _ _
        dsimp [τ]; linarith
      let β : ℝ := cr.sO - τ
      have hβ_mem : β ∈ Set.Ioo α_lo s := by
        rw [hs_eq]; dsimp [β]; exact ⟨by linarith, by linarith⟩
      have hpt_sub : (1 - β) • a + β • b = cr.pt - τ • cr.doVec := by
        rw [hptO, hdo]
        ext <;> dsimp [β, a, b] <;> ring
      have hd_do : d = cr.doVec := hdo.symm
      have hg_eq : g = !col 0 := by
        rw [hGermTransport β hβ_mem, hpt_sub, hd_do]
        exact (hτ₀_germ τ ⟨hτ_pos, hτ_lt_τ₀⟩).trans hColOver
      have hcol0_eq : col 0 = !g := by rw [hg_eq, Bool.not_not]
      rw [hBlockCol0, hcol0_eq, Bool.not_not]

  
  
  
  have hCrPtAndNe : ∀ (polys : List (List R3)), IsRegularPolygonalLink polys →
      ∀ cr ∈ rawPolyCrossings polys,
        (cr.cU, cr.kU) ≠ (cr.cO, cr.kO) ∧
        0 < cr.sU ∧ cr.sU < 1 ∧ 0 < cr.sO ∧ cr.sO < 1 ∧
        cr.pt = (1 - cr.sU) • projXY ((polys.getD cr.cU []).getD cr.kU 0) +
                  cr.sU • projXY ((polys.getD cr.cU []).getD ((cr.kU + 1) % (polys.getD cr.cU []).length) 0) ∧
        cr.pt = (1 - cr.sO) • projXY ((polys.getD cr.cO []).getD cr.kO 0) +
                  cr.sO • projXY ((polys.getD cr.cO []).getD ((cr.kO + 1) % (polys.getD cr.cO []).length) 0) := by
    intro polys hReg cr hcr
    obtain ⟨r_val, hr_lt, hcr_eq⟩ := List.mem_iff_getElem.mp hcr
    have hSpec := (regular_link_crossings_and_subarcs polys hReg).1 ⟨r_val, hr_lt⟩
    dsimp only at hSpec
    rw [hcr_eq] at hSpec
    obtain ⟨⟨cU_v, hcU_lt⟩, ⟨cO_v, hcO_lt⟩, ⟨kU_v, hkU_lt⟩, ⟨kO_v, hkO_lt⟩,
      hiU, hkU, hiO, hkO, hne, hsU0, hsU1, hsO0, hsO1,
      _, _, hptU, hptO, _⟩ := hSpec
    dsimp only at hiU hkU hiO hkO hne hptU hptO
    subst hiU; subst hiO; subst hkU; subst hkO
    rw [h_getD polys cr.cU [] hcU_lt, h_getD polys cr.cO [] hcO_lt,
        h_getD (polys[cr.cU]'hcU_lt) cr.kU 0 hkU_lt,
        h_getD (polys[cr.cU]'hcU_lt) ((cr.kU + 1) % (polys[cr.cU]'hcU_lt).length) 0
          (Nat.mod_lt _ (Nat.zero_lt_of_lt hkU_lt)),
        h_getD (polys[cr.cO]'hcO_lt) cr.kO 0 hkO_lt,
        h_getD (polys[cr.cO]'hcO_lt) ((cr.kO + 1) % (polys[cr.cO]'hcO_lt).length) 0
          (Nat.mod_lt _ (Nat.zero_lt_of_lt hkO_lt))]
    exact ⟨hne, hsU0, hsU1, hsO0, hsO1, hptU, hptO⟩

  have h_foldr_nonneg : ∀ xs : List ℝ, 0 ≤ xs.foldr max 0 := by
    intro xs
    induction xs with
    | nil => exact le_rfl
    | cons x xs ih =>
        simp only [List.foldr_cons]
        exact le_trans ih (le_max_right _ _)

  have h_foldr_lt : ∀ (xs : List ℝ) (B : ℝ), 0 < B → (∀ x ∈ xs, x < B) → xs.foldr max 0 < B := by
    intro xs B hB hall
    induction xs with
    | nil => exact hB
    | cons x xs ih =>
        simp only [List.foldr_cons]
        exact max_lt (hall x (by simp)) (ih (fun y hy => hall y (by simp [hy])))

  have h_foldr_ge : ∀ (xs : List ℝ) (x : ℝ), x ∈ xs → x ≤ xs.foldr max 0 := by
    intro xs x hx
    induction xs with
    | nil => simp at hx
    | cons y xs ih =>
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact le_max_left _ _
        · exact le_trans (ih hx') (le_max_right _ _)

  have hReg₁ : IsRegularPolygonalLink polys₁ := hCom.1
  have hReg₂ : IsRegularPolygonalLink polys₂ := hCom.2.1
  rcases hSync with ⟨hlen₁₂, _, hCat₁, hCat₂, _, _, hGermExt, _, hShiftEdge, _⟩
  rcases hLocal with ⟨_, _, hBgUniq₁, hBgUniq₂, _⟩

  intro cr₁ hcr₁ cr₂ hcr₂ hPair
  let m : ℕ := L₁.length
  let T2D := triHull2D (projXY A, projXY B, projXY C)
  let crs₁ := rawPolyCrossings polys₁
  let crs₂ := rawPolyCrossings polys₂
  rcases hPair with ⟨hcr₁_T2D, hcr₂_T2D, _, hPairBranch⟩

  have hUnified : ∃ (isUnder : Bool) (c_bg k_bg : ℕ),
      let k_bg' := shiftTriEdge i.val m c_bg k_bg
      let s₁ := if isUnder then cr₁.sU else cr₁.sO
      let s₂ := if isUnder then cr₂.sU else cr₂.sO
      let P := polys₁.getD c_bg []
      let p₀ := projXY (P.getD k_bg 0)
      let p₁ := projXY (P.getD ((k_bg + 1) % P.length) 0)
      IsNonIncBgEdgeIdx polys₁ i m c_bg k_bg ∧
      (if isUnder then (cr₁.cU, cr₁.kU) else (cr₁.cO, cr₁.kO)) = (c_bg, k_bg) ∧
      (if isUnder then (cr₂.cU, cr₂.kU) else (cr₂.cO, cr₂.kO)) = (c_bg, k_bg') ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        (1 - s) • p₀ + s • p₁ ∈ T2D ↔ s ∈ Set.Icc (min s₁ s₂) (max s₁ s₂)) := by
    rcases hPairBranch with ⟨_, hBgO, _, _, hcr₂_O, hHullO⟩ | ⟨hBgU, _, hcr₂_U, _, _, hHullU⟩
    · exact ⟨false, cr₁.cO, cr₁.kO, hBgO, rfl, hcr₂_O, hHullO⟩
    · exact ⟨true, cr₁.cU, cr₁.kU, hBgU, rfl, hcr₂_U, hHullU⟩

  obtain ⟨isUnder, c_bg, k_bg, hBg, hSlot₁, hSlot₂, hHullIff⟩ := hUnified
  let k_bg' := shiftTriEdge i.val m c_bg k_bg
  let s₁ : ℝ := if isUnder then cr₁.sU else cr₁.sO
  let s₂ : ℝ := if isUnder then cr₂.sU else cr₂.sO

  have hc_bg₁ : c_bg < polys₁.length := hBg.1
  have hk_bg₁ : k_bg < (polys₁.getD c_bg []).length := hBg.2.1
  have hne_m : (c_bg, k_bg) ≠ (i.val, m) := hBg.2.2.2.1
  have hc_bg₂ : c_bg < polys₂.length := hlen₁₂ ▸ hc_bg₁

  obtain ⟨hk_bg₂, hPt0_eq, hPt1_eq, _⟩ := hShiftEdge c_bg hc_bg₁ k_bg hk_bg₁ hne_m

  let c₁ : Fin polys₁.length := ⟨c_bg, hc_bg₁⟩
  have hget_P₁ : polys₁.getD c_bg [] = polys₁[c₁.val]'c₁.isLt := h_getD polys₁ c_bg [] hc_bg₁
  have hk₁_lt : k_bg < (polys₁[c₁.val]'c₁.isLt).length := by rw [← hget_P₁]; exact hk_bg₁
  let k₁ : Fin (polys₁[c₁.val]'c₁.isLt).length := ⟨k_bg, hk₁_lt⟩

  let c₂ : Fin polys₂.length := ⟨c_bg, hc_bg₂⟩
  have hget_P₂ : polys₂.getD c_bg [] = polys₂[c₂.val]'c₂.isLt := h_getD polys₂ c_bg [] hc_bg₂
  have hk₂_lt : k_bg' < (polys₂[c₂.val]'c₂.isLt).length := by rw [← hget_P₂]; exact hk_bg₂
  let k₂ : Fin (polys₂[c₂.val]'c₂.isLt).length := ⟨k_bg', hk₂_lt⟩

  let p₀ : ℝ × ℝ := projXY ((polys₁.getD c_bg []).getD k_bg 0)
  let p₁ : ℝ × ℝ := projXY ((polys₁.getD c_bg []).getD ((k_bg + 1) % (polys₁.getD c_bg []).length) 0)

  have ha₁_eq : projXY ((polys₁[c₁.val]'c₁.isLt)[k₁.val]'k₁.isLt) = p₀ := by
    dsimp [p₀, c₁, k₁]
    rw [hget_P₁, h_getD (polys₁[c_bg]'hc_bg₁) k_bg 0 hk₁_lt]
  have hb₁_eq : projXY ((polys₁[c₁.val]'c₁.isLt)[(k₁.val + 1) % (polys₁[c₁.val]'c₁.isLt).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₁.isLt))) = p₁ := by
    dsimp [p₁, c₁, k₁]
    rw [hget_P₁, h_getD (polys₁[c_bg]'hc_bg₁) ((k_bg + 1) % (polys₁[c_bg]'hc_bg₁).length) 0
      (Nat.mod_lt _ (Nat.zero_lt_of_lt hk₁_lt))]

  have ha₂_eq : projXY ((polys₂[c₂.val]'c₂.isLt)[k₂.val]'k₂.isLt) = p₀ := by
    dsimp [p₀, c₂, k₂]
    rw [← hPt0_eq, hget_P₂, h_getD (polys₂[c_bg]'hc_bg₂) k_bg' 0 hk₂_lt]
  have hb₂_eq : projXY ((polys₂[c₂.val]'c₂.isLt)[(k₂.val + 1) % (polys₂[c₂.val]'c₂.isLt).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₂.isLt))) = p₁ := by
    dsimp [p₁, c₂, k₂]
    rw [← hPt1_eq, hget_P₂, h_getD (polys₂[c_bg]'hc_bg₂) ((k_bg' + 1) % (polys₂[c_bg]'hc_bg₂).length) 0
      (Nat.mod_lt _ (Nat.zero_lt_of_lt hk₂_lt))]

  obtain ⟨hne₁, hsU0_₁, hsU1_₁, hsO0_₁, hsO1_₁, _, _⟩ := hCrPtAndNe polys₁ hReg₁ cr₁ hcr₁
  obtain ⟨hne₂, hsU0_₂, hsU1_₂, hsO0_₂, hsO1_₂, _, _⟩ := hCrPtAndNe polys₂ hReg₂ cr₂ hcr₂

  have hs₁_0 : 0 < s₁ := by dsimp [s₁]; cases isUnder <;> assumption
  have hs₁_1 : s₁ < 1 := by dsimp [s₁]; cases isUnder <;> assumption
  have hs₂_0 : 0 < s₂ := by dsimp [s₂]; cases isUnder <;> assumption
  have hs₂_1 : s₂ < 1 := by dsimp [s₂]; cases isUnder <;> assumption

  let s_min : ℝ := min s₁ s₂
  let s_max : ℝ := max s₁ s₂
  have hs_min_pos : 0 < s_min := lt_min hs₁_0 hs₂_0
  have hs_max_lt1 : s_max < 1 := max_lt hs₁_1 hs₂_1

  let allParams : List ℝ := (crs₁ ++ crs₂).flatMap (fun cr => [cr.sU, cr.sO])
  let earlier : List ℝ := allParams.filter (fun s => @decide (s < s_min) (Classical.propDecidable _))
  let α₀ : ℝ := earlier.foldr max 0
  let α_star : ℝ := (α₀ + s_min) / 2

  have hα₀_nonneg : 0 ≤ α₀ := h_foldr_nonneg earlier
  have hα₀_lt_min : α₀ < s_min := by
    apply h_foldr_lt earlier s_min hs_min_pos
    intro x hx
    exact @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hx).2

  have hParamClamp : ∀ cr' ∈ crs₁ ++ crs₂, ∀ α : ℝ,
      (α = cr'.sU ∨ α = cr'.sO) → α₀ < α → s_min ≤ α := by
    intro cr' hcr' α hα_slot hα₀_lt_α
    by_contra h_not_le
    have hlt : α < s_min := lt_of_not_ge h_not_le
    have hmem_all : α ∈ allParams := by
      refine List.mem_flatMap.mpr ⟨cr', hcr', ?_⟩
      rcases hα_slot with rfl | rfl <;> simp
    have hmem_ear : α ∈ earlier :=
      List.mem_filter.mpr ⟨hmem_all, cdecide_true hlt⟩
    have hle : α ≤ α₀ := h_foldr_ge earlier α hmem_ear
    linarith

  have hα₀_lt_star : α₀ < α_star := by dsimp [α_star]; linarith
  have hstar_lt_min : α_star < s_min := by dsimp [α_star]; linarith
  have hstar_lt_s₁ : α_star < s₁ := lt_of_lt_of_le hstar_lt_min (min_le_left s₁ s₂)
  have hstar_lt_s₂ : α_star < s₂ := lt_of_lt_of_le hstar_lt_min (min_le_right s₁ s₂)

  let x_star : ℝ × ℝ := (1 - α_star) • p₀ + α_star • p₁
  have hx_star_not_T2D : x_star ∉ T2D := by
    intro hin
    have hIcc01 : α_star ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hIcc_mm : α_star ∈ Set.Icc s_min s_max := (hHullIff α_star hIcc01).mp hin
    linarith [hIcc_mm.1]

  let d_bg : ℝ × ℝ := p₁ - p₀
  have hGermEqExt :
      rayGermColor polys₂ x_star (d_bg.2, -d_bg.1) =
        rayGermColor polys₁ x_star (d_bg.2, -d_bg.1) :=
    hGermExt x_star hx_star_not_T2D (d_bg.2, -d_bg.1)

  
  have hNoCr₁ : ∀ α ∈ Set.Ioo α₀ s₁, ∀ cr' ∈ crs₁,
      (cr'.cU, cr'.kU, cr'.sU) ≠ (c₁.val, k₁.val, α) ∧
      (cr'.cO, cr'.kO, cr'.sO) ≠ (c₁.val, k₁.val, α) := by
    intro α ⟨hα_gt, hα_lt₁⟩ cr' hcr'
    have hNotMatch : ¬ ((cr'.cU, cr'.kU, cr'.sU) = (c_bg, k_bg, α) ∨
                        (cr'.cO, cr'.kO, cr'.sO) = (c_bg, k_bg, α)) := by
      intro hMatch3
      have hα_or : α = cr'.sU ∨ α = cr'.sO := by
        rcases hMatch3 with hU | hO
        · exact Or.inl (Prod.mk.inj (Prod.mk.inj hU).2).2.symm
        · exact Or.inr (Prod.mk.inj (Prod.mk.inj hO).2).2.symm
      have hs_min_le : s_min ≤ α :=
        hParamClamp cr' (List.mem_append_left crs₂ hcr') α hα_or hα_gt
      have hs₁_le_max : s₁ ≤ s_max := le_max_left s₁ s₂
      have hα_Icc01 : α ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hα_mm : α ∈ Set.Icc s_min s_max := ⟨hs_min_le, by linarith⟩
      have hpt_in : (1 - α) • p₀ + α • p₁ ∈ T2D := (hHullIff α hα_Icc01).mpr hα_mm
      obtain ⟨_, _, _, _, _, hptU', hptO'⟩ := hCrPtAndNe polys₁ hReg₁ cr' hcr'
      have hcr'_pt : cr'.pt = (1 - α) • p₀ + α • p₁ ∧
          ((cr'.cU, cr'.kU) = (c_bg, k_bg) ∨ (cr'.cO, cr'.kO) = (c_bg, k_bg)) := by
        rcases hMatch3 with hU | hO
        · have hcU : cr'.cU = c_bg := (Prod.mk.inj hU).1
          have hkU : cr'.kU = k_bg := (Prod.mk.inj (Prod.mk.inj hU).2).1
          have hsU : cr'.sU = α := (Prod.mk.inj (Prod.mk.inj hU).2).2
          rw [hcU, hkU, hsU] at hptU'
          exact ⟨hptU', Or.inl (Prod.ext hcU hkU)⟩
        · have hcO : cr'.cO = c_bg := (Prod.mk.inj hO).1
          have hkO : cr'.kO = k_bg := (Prod.mk.inj (Prod.mk.inj hO).2).1
          have hsO : cr'.sO = α := (Prod.mk.inj (Prod.mk.inj hO).2).2
          rw [hcO, hkO, hsO] at hptO'
          exact ⟨hptO', Or.inr (Prod.ext hcO hkO)⟩
      have hcr'_T2D : cr'.pt ∈ T2D := by rw [hcr'_pt.1]; exact hpt_in
      have hcr₁_slot : (cr₁.cU, cr₁.kU) = (c_bg, k_bg) ∨ (cr₁.cO, cr₁.kO) = (c_bg, k_bg) := by
        cases isUnder with
        | true => exact Or.inl hSlot₁
        | false => exact Or.inr hSlot₁
      have hcr'_eq : cr' = cr₁ :=
        hBgUniq₁ cr' hcr' cr₁ hcr₁ hcr'_T2D hcr₁_T2D c_bg k_bg hBg hcr'_pt.2 hcr₁_slot
      subst hcr'_eq
      cases isUnder with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hSlot₁
        rcases hMatch3 with hU | hO
        · have hU2 : (cr'.cU, cr'.kU) = (c_bg, k_bg) :=
            Prod.ext (Prod.mk.inj hU).1 (Prod.mk.inj (Prod.mk.inj hU).2).1
          exact hne₁ (hU2.trans hSlot₁.symm)
        · have hsO : cr'.sO = α := (Prod.mk.inj (Prod.mk.inj hO).2).2
          have hs₁_eq : s₁ = cr'.sO := rfl
          linarith
      | true =>
        simp only [↓reduceIte] at hSlot₁
        rcases hMatch3 with hU | hO
        · have hsU : cr'.sU = α := (Prod.mk.inj (Prod.mk.inj hU).2).2
          have hs₁_eq : s₁ = cr'.sU := rfl
          linarith
        · have hO2 : (cr'.cO, cr'.kO) = (c_bg, k_bg) :=
            Prod.ext (Prod.mk.inj hO).1 (Prod.mk.inj (Prod.mk.inj hO).2).1
          exact hne₁ (hSlot₁.trans hO2.symm)
    exact ⟨fun h => hNotMatch (Or.inl h), fun h => hNotMatch (Or.inr h)⟩

  
  have hNoCr₂ : ∀ α ∈ Set.Ioo α₀ s₂, ∀ cr' ∈ crs₂,
      (cr'.cU, cr'.kU, cr'.sU) ≠ (c₂.val, k₂.val, α) ∧
      (cr'.cO, cr'.kO, cr'.sO) ≠ (c₂.val, k₂.val, α) := by
    intro α ⟨hα_gt, hα_lt₂⟩ cr' hcr'
    have hNotMatch : ¬ ((cr'.cU, cr'.kU, cr'.sU) = (c_bg, k_bg', α) ∨
                        (cr'.cO, cr'.kO, cr'.sO) = (c_bg, k_bg', α)) := by
      intro hMatch3
      have hα_or : α = cr'.sU ∨ α = cr'.sO := by
        rcases hMatch3 with hU | hO
        · exact Or.inl (Prod.mk.inj (Prod.mk.inj hU).2).2.symm
        · exact Or.inr (Prod.mk.inj (Prod.mk.inj hO).2).2.symm
      have hs_min_le : s_min ≤ α :=
        hParamClamp cr' (List.mem_append_right crs₁ hcr') α hα_or hα_gt
      have hs₂_le_max : s₂ ≤ s_max := le_max_right s₁ s₂
      have hα_Icc01 : α ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hα_mm : α ∈ Set.Icc s_min s_max := ⟨hs_min_le, by linarith⟩
      have hpt_in : (1 - α) • p₀ + α • p₁ ∈ T2D := (hHullIff α hα_Icc01).mpr hα_mm
      obtain ⟨_, _, _, _, _, hptU', hptO'⟩ := hCrPtAndNe polys₂ hReg₂ cr' hcr'
      have hcr'_pt : cr'.pt = (1 - α) • p₀ + α • p₁ ∧
          ((cr'.cU, cr'.kU) = (c_bg, k_bg') ∨ (cr'.cO, cr'.kO) = (c_bg, k_bg')) := by
        rcases hMatch3 with hU | hO
        · have hcU : cr'.cU = c_bg := (Prod.mk.inj hU).1
          have hkU : cr'.kU = k_bg' := (Prod.mk.inj (Prod.mk.inj hU).2).1
          have hsU : cr'.sU = α := (Prod.mk.inj (Prod.mk.inj hU).2).2
          rw [hcU, hkU, hsU, hPt0_eq, hPt1_eq] at hptU'
          exact ⟨hptU', Or.inl (Prod.ext hcU hkU)⟩
        · have hcO : cr'.cO = c_bg := (Prod.mk.inj hO).1
          have hkO : cr'.kO = k_bg' := (Prod.mk.inj (Prod.mk.inj hO).2).1
          have hsO : cr'.sO = α := (Prod.mk.inj (Prod.mk.inj hO).2).2
          rw [hcO, hkO, hsO, hPt0_eq, hPt1_eq] at hptO'
          exact ⟨hptO', Or.inr (Prod.ext hcO hkO)⟩
      have hcr'_T2D : cr'.pt ∈ T2D := by rw [hcr'_pt.1]; exact hpt_in
      have hcr₂_slot : (cr₂.cU, cr₂.kU) = (c_bg, k_bg') ∨ (cr₂.cO, cr₂.kO) = (c_bg, k_bg') := by
        cases isUnder with
        | true => exact Or.inl hSlot₂
        | false => exact Or.inr hSlot₂
      have hcr'_eq : cr' = cr₂ :=
        hBgUniq₂ cr' hcr' cr₂ hcr₂ hcr'_T2D hcr₂_T2D c_bg k_bg hBg hcr'_pt.2 hcr₂_slot
      subst hcr'_eq
      cases isUnder with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hSlot₂
        rcases hMatch3 with hU | hO
        · have hU2 : (cr'.cU, cr'.kU) = (c_bg, k_bg') :=
            Prod.ext (Prod.mk.inj hU).1 (Prod.mk.inj (Prod.mk.inj hU).2).1
          exact hne₂ (hU2.trans hSlot₂.symm)
        · have hsO : cr'.sO = α := (Prod.mk.inj (Prod.mk.inj hO).2).2
          have hs₂_eq : s₂ = cr'.sO := rfl
          linarith
      | true =>
        simp only [↓reduceIte] at hSlot₂
        rcases hMatch3 with hU | hO
        · have hsU : cr'.sU = α := (Prod.mk.inj (Prod.mk.inj hU).2).2
          have hs₂_eq : s₂ = cr'.sU := rfl
          linarith
        · have hO2 : (cr'.cO, cr'.kO) = (c_bg, k_bg') :=
            Prod.ext (Prod.mk.inj hO).1 (Prod.mk.inj (Prod.mk.inj hO).2).1
          exact hne₂ (hSlot₂.trans hO2.symm)
    exact ⟨fun h => hNotMatch (Or.inl h), fun h => hNotMatch (Or.inr h)⟩

  have hIso₁ : ∀ α ∈ Set.Ioo α₀ s₁, IsIsolatedEdgeInteriorPt2D polys₁ c₁ k₁ α := by
    intro α hα
    exact isolated_of_param_not_in_crossings polys₁ hReg₁ hCat₁ c₁ k₁ α
      ⟨lt_of_le_of_lt hα₀_nonneg hα.1, lt_trans hα.2 hs₁_1⟩ (hNoCr₁ α hα)

  have hIso₂ : ∀ α ∈ Set.Ioo α₀ s₂, IsIsolatedEdgeInteriorPt2D polys₂ c₂ k₂ α := by
    intro α hα
    exact isolated_of_param_not_in_crossings polys₂ hReg₂ hCat₂ c₂ k₂ α
      ⟨lt_of_le_of_lt hα₀_nonneg hα.1, lt_trans hα.2 hs₂_1⟩ (hNoCr₂ α hα)

  have hBlock₁ := single_link_pre_crossing_block_eq polys₁ hReg₁ cr₁ hcr₁ c₁ k₁ isUnder α₀ α_star
    hSlot₁.symm hα₀_nonneg hα₀_lt_star hstar_lt_s₁ hIso₁
  have hBlock₂ := single_link_pre_crossing_block_eq polys₂ hReg₂ cr₂ hcr₂ c₂ k₂ isUnder α₀ α_star
    hSlot₂.symm hα₀_nonneg hα₀_lt_star hstar_lt_s₂ hIso₂
  dsimp only at hBlock₁ hBlock₂
  rw [ha₁_eq, hb₁_eq] at hBlock₁
  rw [ha₂_eq, hb₂_eq] at hBlock₂
  change CrossingCornerBlock polys₁ cr₁ =
    (if isUnder then
      [rayGermColor polys₁ x_star (d_bg.2, -d_bg.1), !rayGermColor polys₁ x_star (d_bg.2, -d_bg.1),
       rayGermColor polys₁ x_star (d_bg.2, -d_bg.1), !rayGermColor polys₁ x_star (d_bg.2, -d_bg.1)]
     else
      [!rayGermColor polys₁ x_star (d_bg.2, -d_bg.1), rayGermColor polys₁ x_star (d_bg.2, -d_bg.1),
       !rayGermColor polys₁ x_star (d_bg.2, -d_bg.1), rayGermColor polys₁ x_star (d_bg.2, -d_bg.1)]) at hBlock₁
  change CrossingCornerBlock polys₂ cr₂ =
    (if isUnder then
      [rayGermColor polys₂ x_star (d_bg.2, -d_bg.1), !rayGermColor polys₂ x_star (d_bg.2, -d_bg.1),
       rayGermColor polys₂ x_star (d_bg.2, -d_bg.1), !rayGermColor polys₂ x_star (d_bg.2, -d_bg.1)]
     else
      [!rayGermColor polys₂ x_star (d_bg.2, -d_bg.1), rayGermColor polys₂ x_star (d_bg.2, -d_bg.1),
       !rayGermColor polys₂ x_star (d_bg.2, -d_bg.1), rayGermColor polys₂ x_star (d_bg.2, -d_bg.1)]) at hBlock₂
  rw [hBlock₂, hBlock₁, hGermEqExt]


theorem cyclic_event_sync_of_chords_local_spec (polys₁ polys₂ : List (List R3)) (scs : List ℕ) (q : ℕ)
    (i : Fin polys₁.length) (L₁ : List R3) (A B C : R3) (L₂ : List R3)
    (hSync : TriCommonSync polys₁ polys₂ scs q i L₁ A B C L₂)
    (hLocal : PreservingChordsLocalSpec polys₁ polys₂ i L₁ A B C)
    (hCorner : ∀ cr₁ ∈ rawPolyCrossings polys₁, ∀ cr₂ ∈ rawPolyCrossings polys₂,
      IsTriChordLocalPair polys₁ i L₁.length (triHull2D (projXY A, projXY B, projXY C)) cr₁ cr₂ →
      CrossingCornerBlock polys₂ cr₂ = CrossingCornerBlock polys₁ cr₁) :
    CyclicEventExtractionSync polys₁ polys₂ :=
by
  let m := L₁.length
  let T2D := triHull2D (projXY A, projXY B, projXY C)
  let crs₁ := rawPolyCrossings polys₁
  let crs₂ := rawPolyCrossings polys₂
  rcases hSync with ⟨hLen, _, hCat₁, hCat₂, _, _, _, hFree, _, _, _, hExtFwd, hExtBwd⟩
  rcases hLocal with ⟨hLocFwd, hLocBwd, hBgUniq₁, hBgUniq₂, hTriMono⟩
  rcases hCat₁ with ⟨hNodup₁, hCrSpec₁, _, _, hPairEv₁⟩
  rcases hCat₂ with ⟨hNodup₂, hCrSpec₂, _, _, hPairEv₂⟩

  
  have shiftTriEdge_ne_tri : ∀ c k : ℕ, (c, k) ≠ (i.val, m) →
      ¬ (c = i.val ∧ (shiftTriEdge i.val m c k = m ∨ shiftTriEdge i.val m c k = m + 1)) := by
    rintro c k hne ⟨rfl, hslot⟩
    have hkm : k ≠ m := fun h => hne (by rw [h])
    unfold shiftTriEdge at hslot
    split_ifs at hslot with hlt <;> omega

  
  have shiftTriEdge_inj : ∀ c k₁ k₂ : ℕ,
      (c, k₁) ≠ (i.val, m) → (c, k₂) ≠ (i.val, m) →
      shiftTriEdge i.val m c k₁ = shiftTriEdge i.val m c k₂ → k₁ = k₂ := by
    intro c k₁ k₂ hne₁ hne₂ heq
    unfold shiftTriEdge at heq
    by_cases hc : c = i.val
    · subst hc
      have hk₁ : k₁ ≠ m := fun h => hne₁ (by rw [h])
      have hk₂ : k₂ ≠ m := fun h => hne₂ (by rw [h])
      split_ifs at heq <;> omega
    · simp [hc] at heq
      exact heq

  
  have opt_props : ∀ (polys : List (List R3)) (cr : RawPolyCrossing),
      edgePairCrossingOpt polys cr.cU cr.kU cr.cO cr.kO = some cr →
      (cr.cU, cr.kU) ≠ (cr.cO, cr.kO) ∧
      (let PU := polys.getD cr.cU []
       cr.pt = (1 - cr.sU) • projXY (PU.getD cr.kU 0) +
         cr.sU • projXY (PU.getD ((cr.kU + 1) % PU.length) 0)) ∧
      (let PO := polys.getD cr.cO []
       cr.pt = (1 - cr.sO) • projXY (PO.getD cr.kO 0) +
         cr.sO • projXY (PO.getD ((cr.kO + 1) % PO.length) 0)) := by
    intro polys cr hOpt
    dsimp only [edgePairCrossingOpt] at hOpt ⊢
    set a1 := projXY ((polys.getD cr.cU []).getD cr.kU 0) with ha1
    set a2 := projXY ((polys.getD cr.cU []).getD ((cr.kU + 1) % (polys.getD cr.cU []).length) 0) with ha2
    set b1 := projXY ((polys.getD cr.cO []).getD cr.kO 0) with hb1
    set b2 := projXY ((polys.getD cr.cO []).getD ((cr.kO + 1) % (polys.getD cr.cO []).length) 0) with hb2
    set dx1 := a2.1 - a1.1 with hdx1
    set dy1 := a2.2 - a1.2 with hdy1
    set dx2 := b2.1 - b1.1 with hdx2
    set dy2 := b2.2 - b1.2 with hdy2
    set det := dx1 * dy2 - dy1 * dx2 with hdet_def
    set rx := b1.1 - a1.1 with hrx
    set ry := b1.2 - a1.2 with hry
    set s := (rx * dy2 - ry * dx2) / det with hs_def
    set t := (rx * dy1 - ry * dx1) / det with ht_def
    split_ifs at hOpt with hdet_dec hcond
    have hdet0 : det ≠ 0 := fun hz => hdet_dec (decide_eq_true hz)
    injection hOpt with hcr_eq
    have hsU : cr.sU = s := (congrArg RawPolyCrossing.sU hcr_eq).symm
    have hsO : cr.sO = t := (congrArg RawPolyCrossing.sO hcr_eq).symm
    have hpt : cr.pt = (a1.1 + s * dx1, a1.2 + s * dy1) := (congrArg RawPolyCrossing.pt hcr_eq).symm
    refine ⟨?_, ?_, ?_⟩
    · intro heq
      rcases Prod.mk.inj heq with ⟨hc_eq, hk_eq⟩
      apply hdet0
      rw [hdet_def, hdx1, hdy1, hdx2, hdy2, ha1, ha2, hb1, hb2, hc_eq, hk_eq]
      ring
    · rw [hpt, hsU]
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hdx1]; ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hdy1]; ring
    · rw [hpt, hsO]
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        apply mul_right_cancel₀ hdet0
        have hlhs : (a1.1 + s * dx1) * det = a1.1 * det + (rx * dy2 - ry * dx2) * dx1 := by
          rw [hs_def]
          calc (a1.1 + (rx * dy2 - ry * dx2) / det * dx1) * det
              = a1.1 * det + ((rx * dy2 - ry * dx2) / det * det) * dx1 := by ring
            _ = a1.1 * det + (rx * dy2 - ry * dx2) * dx1 := by rw [div_mul_cancel₀ _ hdet0]
        have hrhs : ((1 - t) * b1.1 + t * b2.1) * det =
            (det - (rx * dy1 - ry * dx1)) * b1.1 + (rx * dy1 - ry * dx1) * b2.1 := by
          rw [ht_def]
          calc ((1 - (rx * dy1 - ry * dx1) / det) * b1.1 + (rx * dy1 - ry * dx1) / det * b2.1) * det
              = (det - ((rx * dy1 - ry * dx1) / det * det)) * b1.1 +
                  ((rx * dy1 - ry * dx1) / det * det) * b2.1 := by ring
            _ = (det - (rx * dy1 - ry * dx1)) * b1.1 + (rx * dy1 - ry * dx1) * b2.1 := by
                rw [div_mul_cancel₀ _ hdet0]
        rw [hlhs, hrhs, hdet_def, hdx1, hdy1, hdx2, hdy2, hrx, hry]
        ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        apply mul_right_cancel₀ hdet0
        have hlhs : (a1.2 + s * dy1) * det = a1.2 * det + (rx * dy2 - ry * dx2) * dy1 := by
          rw [hs_def]
          calc (a1.2 + (rx * dy2 - ry * dx2) / det * dy1) * det
              = a1.2 * det + ((rx * dy2 - ry * dx2) / det * det) * dy1 := by ring
            _ = a1.2 * det + (rx * dy2 - ry * dx2) * dy1 := by rw [div_mul_cancel₀ _ hdet0]
        have hrhs : ((1 - t) * b1.2 + t * b2.2) * det =
            (det - (rx * dy1 - ry * dx1)) * b1.2 + (rx * dy1 - ry * dx1) * b2.2 := by
          rw [ht_def]
          calc ((1 - (rx * dy1 - ry * dx1) / det) * b1.2 + (rx * dy1 - ry * dx1) / det * b2.2) * det
              = (det - ((rx * dy1 - ry * dx1) / det * det)) * b1.2 +
                  ((rx * dy1 - ry * dx1) / det * det) * b2.2 := by ring
            _ = (det - (rx * dy1 - ry * dx1)) * b1.2 + (rx * dy1 - ry * dx1) * b2.2 := by
                rw [div_mul_cancel₀ _ hdet0]
        rw [hlhs, hrhs, hdet_def, hdx1, hdy1, hdx2, hdy2, hrx, hry]
        ring

  
  let shiftCr (cr : RawPolyCrossing) : RawPolyCrossing :=
    { cr with kU := shiftTriEdge i.val m cr.cU cr.kU,
              kO := shiftTriEdge i.val m cr.cO cr.kO }
  let MatchCrossing (cr₁ cr₂ : RawPolyCrossing) : Prop :=
    (cr₁.pt ∉ T2D ∧ cr₂.pt ∉ T2D ∧ cr₂ = shiftCr cr₁) ∨
    IsTriChordLocalPair polys₁ i m T2D cr₁ cr₂

  have hMatchFwd : ∀ cr₁ ∈ crs₁, ∃ cr₂ ∈ crs₂, MatchCrossing cr₁ cr₂ := by
    intro cr₁ hcr₁
    by_cases hpt : cr₁.pt ∈ T2D
    · obtain ⟨cr₂, hcr₂, hPair⟩ := hLocFwd cr₁ hcr₁ hpt
      exact ⟨cr₂, hcr₂, Or.inr hPair⟩
    · obtain ⟨_, _, hcr₂, _⟩ := hExtFwd cr₁ hcr₁ hpt
      exact ⟨shiftCr cr₁, hcr₂, Or.inl ⟨hpt, hpt, rfl⟩⟩

  have hMatchBwd : ∀ cr₂ ∈ crs₂, ∃ cr₁ ∈ crs₁, MatchCrossing cr₁ cr₂ := by
    intro cr₂ hcr₂
    by_cases hpt : cr₂.pt ∈ T2D
    · obtain ⟨cr₁, hcr₁, hPair⟩ := hLocBwd cr₂ hcr₂ hpt
      exact ⟨cr₁, hcr₁, Or.inr hPair⟩
    · obtain ⟨cr₁, hcr₁, hpt₁, rfl⟩ := hExtBwd cr₂ hcr₂ hpt
      exact ⟨cr₁, hcr₁, Or.inl ⟨hpt₁, hpt, rfl⟩⟩

  have hMatchRightUniq : ∀ cr₁ ∈ crs₁, ∀ cr₂ ∈ crs₂, ∀ cr₂' ∈ crs₂,
      MatchCrossing cr₁ cr₂ → MatchCrossing cr₁ cr₂' → cr₂ = cr₂' := by
    intro cr₁ _ cr₂ hcr₂ cr₂' hcr₂' hm₁ hm₂
    rcases hm₁ with ⟨hnot₁, _, rfl⟩ | hPair
    · rcases hm₂ with ⟨_, _, rfl⟩ | hPair'
      · rfl
      · exact False.elim (hnot₁ hPair'.1)
    · rcases hm₂ with ⟨hnot₁, _, _⟩ | hPair'
      · exact False.elim (hnot₁ hPair.1)
      · rcases hPair with ⟨_, hpt₂, _, ⟨hcU₁, hBg₁, _, _, heqO, _⟩ | ⟨hBg₂, _, heqU, _, _, _⟩⟩
        · rcases hPair' with ⟨_, hpt₂', _, ⟨_, _, _, _, heqO', _⟩ | ⟨hBg₂', _, _, _, _, _⟩⟩
          · exact hBgUniq₂ cr₂ hcr₂ cr₂' hcr₂' hpt₂ hpt₂' cr₁.cO cr₁.kO hBg₁
              (Or.inr heqO) (Or.inr heqO')
          · exact False.elim (hBg₂'.2.2.2.1 hcU₁)
        · rcases hPair' with ⟨_, hpt₂', _, ⟨hcU₁', _, _, _, _, _⟩ | ⟨_, _, heqU', _, _, _⟩⟩
          · exact False.elim (hBg₂.2.2.2.1 hcU₁')
          · exact hBgUniq₂ cr₂ hcr₂ cr₂' hcr₂' hpt₂ hpt₂' cr₁.cU cr₁.kU hBg₂
              (Or.inl heqU) (Or.inl heqU')

  have hMatchLeftUniq : ∀ cr₁ ∈ crs₁, ∀ cr₁' ∈ crs₁, ∀ cr₂ ∈ crs₂,
      MatchCrossing cr₁ cr₂ → MatchCrossing cr₁' cr₂ → cr₁ = cr₁' := by
    intro cr₁ hcr₁ cr₁' hcr₁' cr₂ _ hm₁ hm₂
    rcases hm₁ with ⟨hnot₁, hnot₂, heq₂⟩ | hPair
    · rcases hm₂ with ⟨hnot₁', _, heq₂'⟩ | hPair'
      · obtain ⟨hneU, hneO, _, _⟩ := hExtFwd cr₁ hcr₁ hnot₁
        obtain ⟨hneU', hneO', _, _⟩ := hExtFwd cr₁' hcr₁' hnot₁'
        have hsh : shiftCr cr₁ = shiftCr cr₁' := heq₂.symm.trans heq₂'
        dsimp only [shiftCr] at hsh
        injection hsh with hcU hkU_sh hsU hcO hkO_sh hsO hpt hdu hdo hisPos
        rw [← hcU] at hneU' hkU_sh
        rw [← hcO] at hneO' hkO_sh
        have hkU : cr₁.kU = cr₁'.kU := shiftTriEdge_inj cr₁.cU cr₁.kU cr₁'.kU hneU hneU' hkU_sh
        have hkO : cr₁.kO = cr₁'.kO := shiftTriEdge_inj cr₁.cO cr₁.kO cr₁'.kO hneO hneO' hkO_sh
        cases cr₁; cases cr₁'
        dsimp only at hcU hcO hkU hkO hsU hsO hpt hdu hdo hisPos
        subst hcU; subst hcO; subst hkU; subst hkO
        subst hsU; subst hsO; subst hpt; subst hdu; subst hdo; subst hisPos
        rfl
      · exact False.elim (hnot₂ hPair'.2.1)
    · rcases hm₂ with ⟨_, hnot₂, _⟩ | hPair'
      · exact False.elim (hnot₂ hPair.2.1)
      · rcases hPair with ⟨hpt₁, _, _, ⟨_, hBg₁, hcU₂, hkU₂_or, heqO, _⟩ | ⟨hBg₂, _, heqU, _, _, _⟩⟩
        · rcases hPair' with ⟨hpt₁', _, _, ⟨_, hBg₁', _, _, heqO', _⟩ | ⟨hBg₂', _, heqU', _, _, _⟩⟩
          · have heqO_both : (cr₁.cO, shiftTriEdge i.val m cr₁.cO cr₁.kO) =
                (cr₁'.cO, shiftTriEdge i.val m cr₁'.cO cr₁'.kO) :=
              heqO.symm.trans heqO'
            rcases Prod.mk.inj heqO_both with ⟨hcO, hkO_sh⟩
            have hneO : (cr₁.cO, cr₁.kO) ≠ (i.val, m) := hBg₁.2.2.2.1
            have hneO' : (cr₁.cO, cr₁'.kO) ≠ (i.val, m) := by
              rw [hcO]; exact hBg₁'.2.2.2.1
            rw [← hcO] at hkO_sh
            have hkO : cr₁.kO = cr₁'.kO := shiftTriEdge_inj cr₁.cO cr₁.kO cr₁'.kO hneO hneO' hkO_sh
            exact hBgUniq₁ cr₁ hcr₁ cr₁' hcr₁' hpt₁ hpt₁' cr₁.cO cr₁.kO hBg₁
              (Or.inr rfl) (Or.inr (Prod.ext hcO.symm hkO.symm))
          · have hbad : cr₁'.cU = i.val ∧
                (shiftTriEdge i.val m cr₁'.cU cr₁'.kU = m ∨
                 shiftTriEdge i.val m cr₁'.cU cr₁'.kU = m + 1) := by
              rcases Prod.mk.inj heqU' with ⟨hcU₂', hkU₂'⟩
              exact ⟨hcU₂' ▸ hcU₂, hkU₂' ▸ hkU₂_or⟩
            exact False.elim (shiftTriEdge_ne_tri cr₁'.cU cr₁'.kU hBg₂'.2.2.2.1 hbad)
        · rcases hPair' with ⟨hpt₁', _, _, ⟨_, _, hcU₂', hkU₂_or', _, _⟩ | ⟨hBg₂', _, heqU', _, _, _⟩⟩
          · have hbad : cr₁.cU = i.val ∧
                (shiftTriEdge i.val m cr₁.cU cr₁.kU = m ∨
                 shiftTriEdge i.val m cr₁.cU cr₁.kU = m + 1) := by
              rcases Prod.mk.inj heqU with ⟨hcU₂, hkU₂⟩
              exact ⟨hcU₂ ▸ hcU₂', hkU₂ ▸ hkU₂_or'⟩
            exact False.elim (shiftTriEdge_ne_tri cr₁.cU cr₁.kU hBg₂.2.2.2.1 hbad)
          · have heqU_both : (cr₁.cU, shiftTriEdge i.val m cr₁.cU cr₁.kU) =
                (cr₁'.cU, shiftTriEdge i.val m cr₁'.cU cr₁'.kU) :=
              heqU.symm.trans heqU'
            rcases Prod.mk.inj heqU_both with ⟨hcU, hkU_sh⟩
            have hneU : (cr₁.cU, cr₁.kU) ≠ (i.val, m) := hBg₂.2.2.2.1
            have hneU' : (cr₁.cU, cr₁'.kU) ≠ (i.val, m) := by
              rw [hcU]; exact hBg₂'.2.2.2.1
            rw [← hcU] at hkU_sh
            have hkU : cr₁.kU = cr₁'.kU := shiftTriEdge_inj cr₁.cU cr₁.kU cr₁'.kU hneU hneU' hkU_sh
            exact hBgUniq₁ cr₁ hcr₁ cr₁' hcr₁' hpt₁ hpt₁' cr₁.cU cr₁.kU hBg₂
              (Or.inl rfl) (Or.inl (Prod.ext hcU.symm hkU.symm))

  have hEx₁ : ∀ r₂ : Fin crs₂.length, ∃ r₁ : Fin crs₁.length,
      MatchCrossing (crs₁[r₁.val]'r₁.isLt) (crs₂[r₂.val]'r₂.isLt) := by
    intro r₂
    obtain ⟨cr₁, hcr₁, hm⟩ := hMatchBwd (crs₂[r₂.val]'r₂.isLt) (List.getElem_mem r₂.isLt)
    obtain ⟨idx₁, hidx₁, rfl⟩ := List.mem_iff_getElem.mp hcr₁
    exact ⟨⟨idx₁, hidx₁⟩, hm⟩

  have hEx₂ : ∀ r₁ : Fin crs₁.length, ∃ r₂ : Fin crs₂.length,
      MatchCrossing (crs₁[r₁.val]'r₁.isLt) (crs₂[r₂.val]'r₂.isLt) := by
    intro r₁
    obtain ⟨cr₂, hcr₂, hm⟩ := hMatchFwd (crs₁[r₁.val]'r₁.isLt) (List.getElem_mem r₁.isLt)
    obtain ⟨idx₂, hidx₂, rfl⟩ := List.mem_iff_getElem.mp hcr₂
    exact ⟨⟨idx₂, hidx₂⟩, hm⟩

  let toFin₁ : Fin crs₂.length → Fin crs₁.length := fun r₂ => Classical.choose (hEx₁ r₂)
  let toFin₂ : Fin crs₁.length → Fin crs₂.length := fun r₁ => Classical.choose (hEx₂ r₁)

  have hLInv : Function.LeftInverse toFin₂ toFin₁ := by
    intro r₂
    have hm₁ := Classical.choose_spec (hEx₁ r₂)
    have hm₂ := Classical.choose_spec (hEx₂ (toFin₁ r₂))
    have heq : crs₂[(toFin₂ (toFin₁ r₂)).val]'(toFin₂ (toFin₁ r₂)).isLt =
        crs₂[r₂.val]'r₂.isLt :=
      hMatchRightUniq _ (List.getElem_mem _) _ (List.getElem_mem _) _ (List.getElem_mem _) hm₂ hm₁
    exact Fin.ext ((List.Nodup.getElem_inj_iff hNodup₂).mp heq)

  have hRInv : Function.RightInverse toFin₂ toFin₁ := by
    intro r₁
    have hm₂ := Classical.choose_spec (hEx₂ r₁)
    have hm₁ := Classical.choose_spec (hEx₁ (toFin₂ r₁))
    have heq : crs₁[(toFin₁ (toFin₂ r₁)).val]'(toFin₁ (toFin₂ r₁)).isLt =
        crs₁[r₁.val]'r₁.isLt :=
      hMatchLeftUniq _ (List.getElem_mem _) _ (List.getElem_mem _) _ (List.getElem_mem _) hm₁ hm₂
    exact Fin.ext ((List.Nodup.getElem_inj_iff hNodup₁).mp heq)

  let e_cr : Fin crs₂.length ≃ Fin crs₁.length := ⟨toFin₁, toFin₂, hLInv, hRInv⟩
  have h_cr : crs₂.length = crs₁.length := by
    simpa only [Fintype.card_fin] using Fintype.card_congr e_cr
  let σ_cr : Equiv.Perm (Fin crs₁.length) := (finCongr h_cr.symm).trans e_cr

  have hσ_match : ∀ r : Fin crs₁.length,
      MatchCrossing (crs₁[(σ_cr r).val]'(σ_cr r).isLt)
        (crs₂[r.val]'(Nat.lt_of_lt_of_eq r.isLt h_cr.symm)) := by
    intro r
    exact Classical.choose_spec (hEx₁ ⟨r.val, Nat.lt_of_lt_of_eq r.isLt h_cr.symm⟩)

  have hMatchAttrs : ∀ cr₁ ∈ crs₁, ∀ cr₂ ∈ crs₂, MatchCrossing cr₁ cr₂ →
      cr₂.isPos = cr₁.isPos ∧
      CrossingCornerBlock polys₂ cr₂ = CrossingCornerBlock polys₁ cr₁ ∧
      cr₂.cU = cr₁.cU ∧ cr₂.cO = cr₁.cO := by
    intro cr₁ hcr₁ cr₂ hcr₂ hm
    rcases hm with ⟨hnot₁, _, rfl⟩ | hPair
    · obtain ⟨_, _, _, hBlk⟩ := hExtFwd cr₁ hcr₁ hnot₁
      exact ⟨rfl, hBlk, rfl, rfl⟩
    · refine ⟨hPair.2.2.1, hCorner cr₁ hcr₁ cr₂ hcr₂ hPair, ?_, ?_⟩
      · rcases hPair.2.2.2 with hB₁ | hB₂
        · exact hB₁.2.2.1.trans (Prod.mk.inj hB₁.1).1.symm
        · exact (Prod.mk.inj hB₂.2.2.1).1
      · rcases hPair.2.2.2 with hB₁ | hB₂
        · exact (Prod.mk.inj hB₁.2.2.2.2.1).1
        · exact hB₂.2.2.2.1.trans (Prod.mk.inj hB₂.2.1).1.symm

  
  have perm_flatMap : ∀ {α β : Type} {l₁ l₂ : List α} (g : α → List β),
      l₁.Perm l₂ → (l₁.flatMap g).Perm (l₂.flatMap g) := by
    intro α β l₁ l₂ g hp
    induction hp with
    | nil => exact List.Perm.nil
    | cons x _ ih => simpa only [List.flatMap_cons] using ih.append_left (g x)
    | swap x y l =>
        simp only [List.flatMap_cons, ← List.append_assoc]
        exact List.perm_append_comm.append_right (l.flatMap g)
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

  have flatMap_congr_mem : ∀ {α β : Type} (l : List α) (f g : α → List β),
      (∀ x ∈ l, f x = g x) → l.flatMap f = l.flatMap g := by
    intro α β l f g hfg
    induction l with
    | nil => rfl
    | cons hd tl ih =>
        simp only [List.flatMap_cons]
        rw [hfg hd List.mem_cons_self, ih (fun x hx => hfg x (List.mem_cons_of_mem hd hx))]

  
  have hCompSync : ∀ c < polys₁.length,
      let evs₁ := compCrossingEvents crs₁ c
      let evs₂ := compCrossingEvents crs₂ c
      evs₂.map (fun ev =>
        (if hr : ev.2.1 < crs₁.length then (σ_cr ⟨ev.2.1, hr⟩).val else ev.2.1,
         ev.2.2.1, ev.2.2.2)) =
      let ports₁ := evs₁.map (fun ev => (ev.2.1, ev.2.2.1, ev.2.2.2))
      ports₁.drop 0 ++ ports₁.take 0 := by
    intro c hc
    have hc₂ : c < polys₂.length := hLen ▸ hc
    let evs₁ := compCrossingEvents crs₁ c
    let evs₂ := compCrossingEvents crs₂ c
    let evChunk (crs : List RawPolyCrossing) (r : ℕ) : List (ℝ × ℕ × ℕ × ℕ) :=
      match crs[r]? with
      | none => []
      | some cr =>
          (if cr.cU == c then [((cr.kU : ℝ) + cr.sU, r, 0, 2)] else []) ++
          (if cr.cO == c then
            [((cr.kO : ℝ) + cr.sO, r,
              if cr.isPos then 3 else 1,
              if cr.isPos then 1 else 3)]
           else [])
    let mapEvTo1 (ev : ℝ × ℕ × ℕ × ℕ) : ℝ × ℕ × ℕ × ℕ :=
      if hr : ev.2.1 < crs₁.length then
        let r₁ := σ_cr ⟨ev.2.1, hr⟩
        let cr₁ := crs₁[r₁.val]'r₁.isLt
        let t₁ := if ev.2.2.1 = 0 then (cr₁.kU : ℝ) + cr₁.sU else (cr₁.kO : ℝ) + cr₁.sO
        (t₁, r₁.val, ev.2.2.1, ev.2.2.2)
      else ev

    let f_idx (r : ℕ) : ℕ := if hr : r < crs₁.length then (σ_cr ⟨r, hr⟩).val else r
    let g_idx (r₁ : ℕ) : ℕ := if hr₁ : r₁ < crs₁.length then (σ_cr.symm ⟨r₁, hr₁⟩).val else r₁

    have hChunkMap : ∀ r ∈ List.range crs₁.length,
        (evChunk crs₂ r).map mapEvTo1 = evChunk crs₁ (f_idx r) := by
      intro r hr_mem
      have hr : r < crs₁.length := List.mem_range.mp hr_mem
      have hr₂ : r < crs₂.length := Nat.lt_of_lt_of_eq hr h_cr.symm
      let rFin : Fin crs₁.length := ⟨r, hr⟩
      have hfr : f_idx r = (σ_cr rFin).val := by simp only [f_idx, hr, ↓reduceDIte, rFin]
      rw [hfr]
      have hm := hσ_match rFin
      obtain ⟨hisPos, _, hcU, hcO⟩ := hMatchAttrs _ (List.getElem_mem _) _ (List.getElem_mem _) hm
      dsimp only [evChunk]
      rw [List.getElem?_eq_getElem hr₂, List.getElem?_eq_getElem (σ_cr rFin).isLt]
      dsimp only
      rw [List.map_append, hcU, hcO, hisPos]
      congr 1
      · cases hU : (crs₁[(σ_cr rFin).val]'(σ_cr rFin).isLt).cU == c
        · rfl
        · simp only [↓reduceIte, List.map_cons, List.map_nil, mapEvTo1, hr, ↓reduceDIte]
          rfl
      · cases hO : (crs₁[(σ_cr rFin).val]'(σ_cr rFin).isLt).cO == c
        · rfl
        · have hne0 : (if (crs₁[(σ_cr rFin).val]'(σ_cr rFin).isLt).isPos then 3 else 1) ≠ 0 := by
            cases (crs₁[(σ_cr rFin).val]'(σ_cr rFin).isLt).isPos <;> decide
          simp only [↓reduceIte, List.map_cons, List.map_nil, mapEvTo1, hr, ↓reduceDIte, hne0]
          rfl

    have hgf_idx : ∀ x : ℕ, g_idx (f_idx x) = x := by
      intro x
      dsimp only [f_idx, g_idx]
      split_ifs with hx hx'
      · exact congrArg Fin.val (σ_cr.symm_apply_apply ⟨x, hx⟩)
      · exact False.elim (hx' (σ_cr ⟨x, hx⟩).isLt)
      · rfl

    have hfg_idx : ∀ x : ℕ, f_idx (g_idx x) = x := by
      intro x
      dsimp only [f_idx, g_idx]
      split_ifs with hx hx'
      · exact congrArg Fin.val (σ_cr.apply_symm_apply ⟨x, hx⟩)
      · exact False.elim (hx' (σ_cr.symm ⟨x, hx⟩).isLt)
      · rfl

    have hf_inj : Function.Injective f_idx :=
      Function.LeftInverse.injective hgf_idx

    have hPermRange : ((List.range crs₁.length).map f_idx).Perm (List.range crs₁.length) := by
      rw [List.perm_ext_iff_of_nodup (List.nodup_range.map hf_inj) List.nodup_range]
      intro a
      simp only [List.mem_map, List.mem_range]
      constructor
      · rintro ⟨x, hx, rfl⟩
        simp only [f_idx, hx, ↓reduceDIte]
        exact (σ_cr ⟨x, hx⟩).isLt
      · intro ha
        refine ⟨g_idx a, ?_, hfg_idx a⟩
        simp only [g_idx, ha, ↓reduceDIte]
        exact (σ_cr.symm ⟨a, ha⟩).isLt

    have hRawMapEq : ((List.range crs₂.length).flatMap (evChunk crs₂)).map mapEvTo1 =
        ((List.range crs₁.length).map f_idx).flatMap (evChunk crs₁) := by
      rw [h_cr, List.map_flatMap, List.flatMap_map]
      exact flatMap_congr_mem (List.range crs₁.length) _ _ hChunkMap

    have hPermEv : (evs₂.map mapEvTo1).Perm evs₁ := by
      have hp₂ : (evs₂.map mapEvTo1).Perm
          (((List.range crs₂.length).flatMap (evChunk crs₂)).map mapEvTo1) :=
        (List.mergeSort_perm _ polyEventLe).map mapEvTo1
      rw [hRawMapEq] at hp₂
      exact hp₂.trans ((perm_flatMap (evChunk crs₁) hPermRange).trans
        (List.mergeSort_perm _ polyEventLe).symm)

    
    have hEvWitness : ∀ e ∈ evs₂,
        ∃ (r : Fin crs₁.length) (isU : Bool),
          let cr₂ := crs₂[r.val]'(Nat.lt_of_lt_of_eq r.isLt h_cr.symm)
          let cr₁ := crs₁[(σ_cr r).val]'(σ_cr r).isLt
          let k₁ := if isU then cr₁.kU else cr₁.kO
          let s₁ := if isU then cr₁.sU else cr₁.sO
          let k₂ := if isU then cr₂.kU else cr₂.kO
          let s₂ := if isU then cr₂.sU else cr₂.sO
          let P₁_c := polys₁.getD c []
          let p₀ := projXY (P₁_c.getD k₁ 0)
          let p₁ := projXY (P₁_c.getD ((k₁ + 1) % P₁_c.length) 0)
          (if isU then cr₁.cU else cr₁.cO) = c ∧
          0 < s₁ ∧ s₁ < 1 ∧ 0 < s₂ ∧ s₂ < 1 ∧
          (mapEvTo1 e).1 = (k₁ : ℝ) + s₁ ∧
          e.1 = (k₂ : ℝ) + s₂ ∧
          cr₁.pt = (1 - s₁) • p₀ + s₁ • p₁ := by
      intro e he
      have he_raw : e ∈ (List.range crs₂.length).flatMap (evChunk crs₂) :=
        List.mem_mergeSort.mp he
      rw [List.mem_flatMap] at he_raw
      rcases he_raw with ⟨r_raw, hr_mem, he_ch⟩
      have hr₂ : r_raw < crs₂.length := List.mem_range.mp hr_mem
      have hr₁ : r_raw < crs₁.length := Nat.lt_of_lt_of_eq hr₂ h_cr
      let r : Fin crs₁.length := ⟨r_raw, hr₁⟩
      let cr₂ := crs₂[r.val]'hr₂
      let cr₁ := crs₁[(σ_cr r).val]'(σ_cr r).isLt
      have hcr₁_mem : cr₁ ∈ crs₁ := List.getElem_mem (σ_cr r).isLt
      have hcr₂_mem : cr₂ ∈ crs₂ := List.getElem_mem hr₂
      obtain ⟨_, _, _, _, hsU₁_0, hsU₁_1, hsO₁_0, hsO₁_1, _, hOpt₁⟩ := hCrSpec₁ cr₁ hcr₁_mem
      obtain ⟨_, _, _, _, hsU₂_0, hsU₂_1, hsO₂_0, hsO₂_1, _, _⟩ := hCrSpec₂ cr₂ hcr₂_mem
      obtain ⟨_, hPtU₁, hPtO₁⟩ := opt_props polys₁ cr₁ hOpt₁
      obtain ⟨_, _, hcU_eq, hcO_eq⟩ := hMatchAttrs cr₁ hcr₁_mem cr₂ hcr₂_mem (hσ_match r)
      dsimp only [evChunk] at he_ch
      rw [List.getElem?_eq_getElem hr₂] at he_ch
      dsimp only at he_ch
      rcases List.mem_append.mp he_ch with heU | heO
      · cases hU : (crs₂[r_raw]'hr₂).cU == c
        · rw [hU] at heU; cases heU
        · rw [hU] at heU
          simp only [↓reduceIte, List.mem_singleton] at heU
          subst heU
          have hcU₁ : cr₁.cU = c := hcU_eq.symm.trans (beq_iff_eq.mp hU)
          refine ⟨r, true, ?_⟩
          dsimp only
          simp only [↓reduceIte]
          refine ⟨hcU₁, hsU₁_0, hsU₁_1, hsU₂_0, hsU₂_1, ?_, rfl, ?_⟩
          · simp only [mapEvTo1, hr₁, ↓reduceDIte, ↓reduceIte]; rfl
          · dsimp only at hPtU₁
            rw [← hcU₁]
            exact hPtU₁
      · cases hO : (crs₂[r_raw]'hr₂).cO == c
        · rw [hO] at heO; cases heO
        · rw [hO] at heO
          simp only [↓reduceIte, List.mem_singleton] at heO
          subst heO
          have hcO₁ : cr₁.cO = c := hcO_eq.symm.trans (beq_iff_eq.mp hO)
          have hne0 : (if (crs₂[r_raw]'hr₂).isPos then 3 else 1) ≠ 0 := by
            cases (crs₂[r_raw]'hr₂).isPos <;> decide
          refine ⟨r, false, ?_⟩
          dsimp only
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨hcO₁, hsO₁_0, hsO₁_1, hsO₂_0, hsO₂_1, ?_, rfl, ?_⟩
          · simp only [mapEvTo1, hr₁, ↓reduceDIte, hne0, ↓reduceIte]; rfl
          · dsimp only at hPtO₁
            rw [← hcO₁]
            exact hPtO₁

    
    have hLemmaA : ∀ (r : Fin crs₁.length) (isU : Bool),
        let cr₂ := crs₂[r.val]'(Nat.lt_of_lt_of_eq r.isLt h_cr.symm)
        let cr₁ := crs₁[(σ_cr r).val]'(σ_cr r).isLt
        let k₁ := if isU then cr₁.kU else cr₁.kO
        let s₁ := if isU then cr₁.sU else cr₁.sO
        let k₂ := if isU then cr₂.kU else cr₂.kO
        let s₂ := if isU then cr₂.sU else cr₂.sO
        let P₁_c := polys₁.getD c []
        let p₀ := projXY (P₁_c.getD k₁ 0)
        let p₁ := projXY (P₁_c.getD ((k₁ + 1) % P₁_c.length) 0)
        (if isU then cr₁.cU else cr₁.cO) = c →
        (c, k₁) ≠ (i.val, m) →
        k₂ = shiftTriEdge i.val m c k₁ ∧
        ((cr₁.pt ∉ T2D ∧ s₂ = s₁) ∨
         (cr₁.pt ∈ T2D ∧ IsNonIncBgEdgeIdx polys₁ i m c k₁ ∧
          ∀ s ∈ Set.Icc (0 : ℝ) 1,
            (1 - s) • p₀ + s • p₁ ∈ T2D ↔ s ∈ Set.Icc (min s₁ s₂) (max s₁ s₂))) := by
      intro r isU
      dsimp only
      intro hc_role hne
      have hm := hσ_match r
      rcases hm with ⟨hnot₁, _, heq₂⟩ | ⟨hpt₁, _, _, hB₁ | hB₂⟩
      · cases isU
        · simp only [Bool.false_eq_true, ↓reduceIte] at hc_role hne ⊢
          subst hc_role
          rw [heq₂]
          exact ⟨rfl, Or.inl ⟨hnot₁, rfl⟩⟩
        · simp only [↓reduceIte] at hc_role hne ⊢
          subst hc_role
          rw [heq₂]
          exact ⟨rfl, Or.inl ⟨hnot₁, rfl⟩⟩
      · cases isU
        · simp only [Bool.false_eq_true, ↓reduceIte] at hc_role hne ⊢
          subst hc_role
          rcases hB₁ with ⟨_, hBg, _, _, heqO, hIcc⟩
          exact ⟨(Prod.mk.inj heqO).2, Or.inr ⟨hpt₁, hBg, hIcc⟩⟩
        · simp only [↓reduceIte] at hc_role hne
          subst hc_role
          exact False.elim (hne hB₁.1)
      · cases isU
        · simp only [Bool.false_eq_true, ↓reduceIte] at hc_role hne
          subst hc_role
          exact False.elim (hne hB₂.2.1)
        · simp only [↓reduceIte] at hc_role hne ⊢
          subst hc_role
          rcases hB₂ with ⟨hBg, _, heqU, _, _, hIcc⟩
          exact ⟨(Prod.mk.inj heqU).2, Or.inr ⟨hpt₁, hBg, hIcc⟩⟩

    
    have hLemmaB : ∀ (r : Fin crs₁.length) (isU : Bool),
        let cr₂ := crs₂[r.val]'(Nat.lt_of_lt_of_eq r.isLt h_cr.symm)
        let cr₁ := crs₁[(σ_cr r).val]'(σ_cr r).isLt
        let k₁ := if isU then cr₁.kU else cr₁.kO
        let s₁ := if isU then cr₁.sU else cr₁.sO
        let k₂ := if isU then cr₂.kU else cr₂.kO
        let s₂ := if isU then cr₂.sU else cr₂.sO
        (if isU then cr₁.cU else cr₁.cO) = c →
        (c, k₁) = (i.val, m) →
        IsTriChordLocalPair polys₁ i m T2D cr₁ cr₂ ∧
        (k₁ : ℝ) + s₁ = triChordParam1 i.val m cr₁ ∧
        (k₂ : ℝ) + s₂ = triChordParam2 i.val m cr₂ ∧
        (m : ℝ) < (k₂ : ℝ) + s₂ ∧ (k₂ : ℝ) + s₂ < (m : ℝ) + 2 := by
      intro r isU
      dsimp only
      intro hc_role heq_tri
      let cr₂ := crs₂[r.val]'(Nat.lt_of_lt_of_eq r.isLt h_cr.symm)
      let cr₁ := crs₁[(σ_cr r).val]'(σ_cr r).isLt
      have hcr₁_mem : cr₁ ∈ crs₁ := List.getElem_mem (σ_cr r).isLt
      have hcr₂_mem : cr₂ ∈ crs₂ := List.getElem_mem _
      obtain ⟨_, _, _, _, hsU₂_0, hsU₂_1, hsO₂_0, hsO₂_1, _, _⟩ := hCrSpec₂ cr₂ hcr₂_mem
      have hm := hσ_match r
      rcases hm with ⟨hnot₁, _, _⟩ | hPair
      · obtain ⟨hneU, hneO, _, _⟩ := hExtFwd cr₁ hcr₁_mem hnot₁
        cases isU
        · simp only [Bool.false_eq_true, ↓reduceIte] at hc_role heq_tri
          subst hc_role; exact False.elim (hneO heq_tri)
        · simp only [↓reduceIte] at hc_role heq_tri
          subst hc_role; exact False.elim (hneU heq_tri)
      · refine ⟨hPair, ?_⟩
        rcases hPair with ⟨_, _, _, ⟨hcU₁_eq, hBg₁, hcU₂_eq, hkU₂_or, _, _⟩ | ⟨hBg₂, _, heqU₂, _, hkO₂_or, _⟩⟩
        · cases isU
          · simp only [Bool.false_eq_true, ↓reduceIte] at hc_role heq_tri
            subst hc_role
            exact False.elim (hBg₁.2.2.2.1 heq_tri)
          · simp only [↓reduceIte] at hc_role heq_tri ⊢
            rcases Prod.mk.inj heq_tri with ⟨_, hk₁_eq⟩
            have hcond₂ : (crs₂[r.val]'(Nat.lt_of_lt_of_eq r.isLt h_cr.symm)).cU = i.val ∧
                ((crs₂[r.val]'(Nat.lt_of_lt_of_eq r.isLt h_cr.symm)).kU = m ∨
                 (crs₂[r.val]'(Nat.lt_of_lt_of_eq r.isLt h_cr.symm)).kU = m + 1) :=
              ⟨hcU₂_eq, hkU₂_or⟩
            refine ⟨?_, ?_, ?_, ?_⟩
            · unfold triChordParam1
              simp only [hcU₁_eq, ↓reduceIte]
              rw [hk₁_eq]
            · unfold triChordParam2
              simp only [hcond₂, and_self, ↓reduceIte]
            · rcases hkU₂_or with hk₂ | hk₂ <;> rw [hk₂] <;> push_cast <;> linarith
            · rcases hkU₂_or with hk₂ | hk₂ <;> rw [hk₂] <;> push_cast <;> linarith
        · cases isU
          · simp only [Bool.false_eq_true, ↓reduceIte] at hc_role heq_tri ⊢
            rcases Prod.mk.inj heq_tri with ⟨_, hk₁_eq⟩
            have hnot_cond₂ : ¬ ((crs₂[r.val]'(Nat.lt_of_lt_of_eq r.isLt h_cr.symm)).cU = i.val ∧
                ((crs₂[r.val]'(Nat.lt_of_lt_of_eq r.isLt h_cr.symm)).kU = m ∨
                 (crs₂[r.val]'(Nat.lt_of_lt_of_eq r.isLt h_cr.symm)).kU = m + 1)) := by
              rcases Prod.mk.inj heqU₂ with ⟨hcU₂, hkU₂⟩
              rw [hcU₂, hkU₂]
              exact shiftTriEdge_ne_tri cr₁.cU cr₁.kU hBg₂.2.2.2.1
            refine ⟨?_, ?_, ?_, ?_⟩
            · unfold triChordParam1
              simp only [hBg₂.2.2.2.1, ↓reduceIte, hk₁_eq]
            · unfold triChordParam2
              simp only [hnot_cond₂, ↓reduceIte]
            · rcases hkO₂_or with hk₂ | hk₂ <;> rw [hk₂] <;> push_cast <;> linarith
            · rcases hkO₂_or with hk₂ | hk₂ <;> rw [hk₂] <;> push_cast <;> linarith
          · simp only [↓reduceIte] at hc_role heq_tri
            subst hc_role
            exact False.elim (hBg₂.2.2.2.1 heq_tri)

    
    have hLemmaC : ∀ (r r' : Fin crs₁.length) (isU isU' : Bool),
        let cr₂ := crs₂[r.val]'(Nat.lt_of_lt_of_eq r.isLt h_cr.symm)
        let cr₁ := crs₁[(σ_cr r).val]'(σ_cr r).isLt
        let cr₂' := crs₂[r'.val]'(Nat.lt_of_lt_of_eq r'.isLt h_cr.symm)
        let cr₁' := crs₁[(σ_cr r').val]'(σ_cr r').isLt
        let k₁ := if isU then cr₁.kU else cr₁.kO
        let s₁ := if isU then cr₁.sU else cr₁.sO
        let s₂ := if isU then cr₂.sU else cr₂.sO
        let k₁' := if isU' then cr₁'.kU else cr₁'.kO
        let s₁' := if isU' then cr₁'.sU else cr₁'.sO
        let s₂' := if isU' then cr₂'.sU else cr₂'.sO
        let P₁_c := polys₁.getD c []
        let p₀ := projXY (P₁_c.getD k₁ 0)
        let p₁ := projXY (P₁_c.getD ((k₁ + 1) % P₁_c.length) 0)
        (if isU then cr₁.cU else cr₁.cO) = c →
        (if isU' then cr₁'.cU else cr₁'.cO) = c →
        k₁' = k₁ →
        (c, k₁) ≠ (i.val, m) →
        0 < s₁ → s₁ < 1 → 0 < s₁' → s₁' < 1 →
        cr₁.pt = (1 - s₁) • p₀ + s₁ • p₁ →
        cr₁'.pt = (1 - s₁') • p₀ + s₁' • p₁ →
        s₁ < s₁' → s₂ < s₂' := by
      intro r r' isU isU'
      dsimp only
      let cr₂ := crs₂[r.val]'(Nat.lt_of_lt_of_eq r.isLt h_cr.symm)
      let cr₁ := crs₁[(σ_cr r).val]'(σ_cr r).isLt
      let cr₂' := crs₂[r'.val]'(Nat.lt_of_lt_of_eq r'.isLt h_cr.symm)
      let cr₁' := crs₁[(σ_cr r').val]'(σ_cr r').isLt
      let k₁ := if isU then cr₁.kU else cr₁.kO
      let s₁ := if isU then cr₁.sU else cr₁.sO
      let s₂ := if isU then cr₂.sU else cr₂.sO
      let k₁' := if isU' then cr₁'.kU else cr₁'.kO
      let s₁' := if isU' then cr₁'.sU else cr₁'.sO
      let s₂' := if isU' then cr₂'.sU else cr₂'.sO
      let P₁_c := polys₁.getD c []
      intro hc₁ hc₁' hk_eq hne hs₁_0 hs₁_1 hs₁'_0 hs₁'_1 hpt₁_eq hpt₁'_eq hslt
      have hA₁ := (hLemmaA r isU hc₁ hne).2
      change (if isU then cr₁.cU else cr₁.cO) = c at hc₁
      change (if isU' then cr₁'.cU else cr₁'.cO) = c at hc₁'
      change k₁' = k₁ at hk_eq
      change (c, k₁) ≠ (i.val, m) at hne
      change 0 < s₁ at hs₁_0; change s₁ < 1 at hs₁_1
      change 0 < s₁' at hs₁'_0; change s₁' < 1 at hs₁'_1
      change s₁ < s₁' at hslt
      change cr₁.pt = (1 - s₁) • projXY (P₁_c.getD k₁ 0) +
        s₁ • projXY (P₁_c.getD ((k₁ + 1) % P₁_c.length) 0) at hpt₁_eq
      change cr₁'.pt = (1 - s₁') • projXY (P₁_c.getD k₁ 0) +
        s₁' • projXY (P₁_c.getD ((k₁ + 1) % P₁_c.length) 0) at hpt₁'_eq
      change (cr₁.pt ∉ T2D ∧ s₂ = s₁) ∨
        (cr₁.pt ∈ T2D ∧ IsNonIncBgEdgeIdx polys₁ i m c k₁ ∧
         ∀ s ∈ Set.Icc (0 : ℝ) 1,
           (1 - s) • projXY (P₁_c.getD k₁ 0) +
             s • projXY (P₁_c.getD ((k₁ + 1) % P₁_c.length) 0) ∈ T2D ↔
           s ∈ Set.Icc (min s₁ s₂) (max s₁ s₂)) at hA₁
      have hne' : (c, k₁') ≠ (i.val, m) := by
        rw [hk_eq]; exact hne
      have hA₂ := (hLemmaA r' isU' hc₁' hne').2
      change (cr₁'.pt ∉ T2D ∧ s₂' = s₁') ∨
        (cr₁'.pt ∈ T2D ∧ IsNonIncBgEdgeIdx polys₁ i m c k₁' ∧
         ∀ s ∈ Set.Icc (0 : ℝ) 1,
           (1 - s) • projXY (P₁_c.getD k₁' 0) +
             s • projXY (P₁_c.getD ((k₁' + 1) % P₁_c.length) 0) ∈ T2D ↔
           s ∈ Set.Icc (min s₁' s₂') (max s₁' s₂')) at hA₂
      rw [hk_eq] at hA₂
      change s₂ < s₂'
      rcases hA₁ with ⟨hnot₁, hs₂_eq⟩ | ⟨hpt₁_in, hBg, hIcc₁⟩
      · rcases hA₂ with ⟨_, hs₂'_eq⟩ | ⟨_, _, hIcc₂⟩
        · linarith
        · have hs₁_mem : s₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hs₁_0, le_of_lt hs₁_1⟩
          have hnot_icc : s₁ ∉ Set.Icc (min s₁' s₂') (max s₁' s₂') := by
            intro hmem
            apply hnot₁
            rw [hpt₁_eq]
            exact (hIcc₂ s₁ hs₁_mem).mpr hmem
          have hle_max : s₁ ≤ max s₁' s₂' := le_trans (le_of_lt hslt) (le_max_left s₁' s₂')
          have hlt_min : s₁ < min s₁' s₂' := by
            by_contra hge
            exact hnot_icc ⟨not_lt.mp hge, hle_max⟩
          have hmin_le : min s₁' s₂' ≤ s₂' := min_le_right s₁' s₂'
          linarith
      · rcases hA₂ with ⟨hnot₁', hs₂'_eq⟩ | ⟨hpt₁'_in, _, _⟩
        · have hs₁'_mem : s₁' ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hs₁'_0, le_of_lt hs₁'_1⟩
          have hnot_icc : s₁' ∉ Set.Icc (min s₁ s₂) (max s₁ s₂) := by
            intro hmem
            apply hnot₁'
            rw [hpt₁'_eq]
            exact (hIcc₁ s₁' hs₁'_mem).mpr hmem
          have hmin_le : min s₁ s₂ ≤ s₁' := le_trans (min_le_left s₁ s₂) (le_of_lt hslt)
          have hgt_max : max s₁ s₂ < s₁' := by
            by_contra hle
            exact hnot_icc ⟨hmin_le, not_lt.mp hle⟩
          have hle_max : s₂ ≤ max s₁ s₂ := le_max_right s₁ s₂
          linarith
        · have hcr₁_mem : cr₁ ∈ crs₁ := List.getElem_mem _
          have hcr₁'_mem : cr₁' ∈ crs₁ := List.getElem_mem _
          have hhit₁ : (cr₁.cU, cr₁.kU) = (c, k₁) ∨ (cr₁.cO, cr₁.kO) = (c, k₁) := by
            dsimp only [k₁]
            cases isU <;> simp only [Bool.false_eq_true, ↓reduceIte] at hc₁ ⊢
            · exact Or.inr (Prod.ext hc₁ rfl)
            · exact Or.inl (Prod.ext hc₁ rfl)
          have hhit₂ : (cr₁'.cU, cr₁'.kU) = (c, k₁) ∨ (cr₁'.cO, cr₁'.kO) = (c, k₁) := by
            rw [← hk_eq]
            dsimp only [k₁']
            cases isU' <;> simp only [Bool.false_eq_true, ↓reduceIte] at hc₁' ⊢
            · exact Or.inr (Prod.ext hc₁' rfl)
            · exact Or.inl (Prod.ext hc₁' rfl)
          have hcr_eq : cr₁ = cr₁' :=
            hBgUniq₁ cr₁ hcr₁_mem cr₁' hcr₁'_mem hpt₁_in hpt₁'_in c k₁ hBg hhit₁ hhit₂
          obtain ⟨_, _, _, _, _, _, _, _, _, hOpt₁⟩ := hCrSpec₁ cr₁ hcr₁_mem
          have hne_uo : (cr₁.cU, cr₁.kU) ≠ (cr₁.cO, cr₁.kO) := (opt_props polys₁ cr₁ hOpt₁).1
          dsimp only [s₁, s₁'] at hslt
          dsimp only [k₁, k₁'] at hk_eq
          rw [← hcr_eq] at hslt hk_eq hc₁'
          cases isU <;> cases isU' <;>
            simp only [Bool.false_eq_true, ↓reduceIte] at hslt hk_eq hc₁ hc₁'
          · exact False.elim (lt_irrefl _ hslt)
          · exact False.elim (hne_uo (Prod.ext (hc₁'.trans hc₁.symm) hk_eq))
          · exact False.elim (hne_uo (Prod.ext (hc₁.trans hc₁'.symm) hk_eq.symm))
          · exact False.elim (lt_irrefl _ hslt)

    
    have hMono12 : ∀ a ∈ evs₂, ∀ b ∈ evs₂, (mapEvTo1 a).1 < (mapEvTo1 b).1 → a.1 < b.1 := by
      intro a ha b hb hLt
      obtain ⟨r, isU, hc₁, hs₁_0, hs₁_1, hs₂_0, hs₂_1, hmap_a, ha_1, hpt_a⟩ := hEvWitness a ha
      obtain ⟨r', isU', hc₁', hs₁'_0, hs₁'_1, hs₂'_0, hs₂'_1, hmap_b, hb_1, hpt_b⟩ := hEvWitness b hb
      let cr₂ := crs₂[r.val]'(Nat.lt_of_lt_of_eq r.isLt h_cr.symm)
      let cr₁ := crs₁[(σ_cr r).val]'(σ_cr r).isLt
      let cr₂' := crs₂[r'.val]'(Nat.lt_of_lt_of_eq r'.isLt h_cr.symm)
      let cr₁' := crs₁[(σ_cr r').val]'(σ_cr r').isLt
      let k₁ := if isU then cr₁.kU else cr₁.kO
      let s₁ := if isU then cr₁.sU else cr₁.sO
      let k₂ := if isU then cr₂.kU else cr₂.kO
      let s₂ := if isU then cr₂.sU else cr₂.sO
      let k₁' := if isU' then cr₁'.kU else cr₁'.kO
      let s₁' := if isU' then cr₁'.sU else cr₁'.sO
      let k₂' := if isU' then cr₂'.kU else cr₂'.kO
      let s₂' := if isU' then cr₂'.sU else cr₂'.sO
      let P₁_c := polys₁.getD c []
      change 0 < s₁ at hs₁_0; change s₁ < 1 at hs₁_1
      change 0 < s₂ at hs₂_0; change s₂ < 1 at hs₂_1
      change 0 < s₁' at hs₁'_0; change s₁' < 1 at hs₁'_1
      change 0 < s₂' at hs₂'_0; change s₂' < 1 at hs₂'_1
      change (mapEvTo1 a).1 = (k₁ : ℝ) + s₁ at hmap_a
      change (mapEvTo1 b).1 = (k₁' : ℝ) + s₁' at hmap_b
      change a.1 = (k₂ : ℝ) + s₂ at ha_1
      change b.1 = (k₂' : ℝ) + s₂' at hb_1
      change cr₁.pt = (1 - s₁) • projXY (P₁_c.getD k₁ 0) +
        s₁ • projXY (P₁_c.getD ((k₁ + 1) % P₁_c.length) 0) at hpt_a
      change cr₁'.pt = (1 - s₁') • projXY (P₁_c.getD k₁' 0) +
        s₁' • projXY (P₁_c.getD ((k₁' + 1) % P₁_c.length) 0) at hpt_b
      rw [hmap_a, hmap_b] at hLt
      rw [ha_1, hb_1]
      have hk_le : k₁ ≤ k₁' := by
        have hcast : (k₁ : ℝ) < ((k₁' + 1 : ℕ) : ℝ) := by push_cast; linarith
        have hlt_succ : k₁ < k₁' + 1 := Nat.cast_lt.mp hcast
        omega
      by_cases hci : c = i.val
      · 
        rcases lt_trichotomy k₁ m with hk₁_lt | hk₁_eq | hk₁_gt
        · 
          have hne_a : (c, k₁) ≠ (i.val, m) := fun h => by
            have := (Prod.mk.inj h).2; omega
          have hk₂_eq : k₂ = k₁ := by
            have h := (hLemmaA r isU hc₁ hne_a).1
            change k₂ = shiftTriEdge i.val m c k₁ at h
            unfold shiftTriEdge at h
            split_ifs at h with hcond
            · omega
            · exact h
          have ha_lt_m : (k₂ : ℝ) + s₂ < (m : ℝ) := by
            have hk₁_succ : (k₁ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (show k₁ + 1 ≤ m by omega)
            rw [hk₂_eq]; linarith
          rcases lt_trichotomy k₁' m with hk₁'_lt | hk₁'_eq | hk₁'_gt
          · 
            have hne_b : (c, k₁') ≠ (i.val, m) := fun h => by
              have := (Prod.mk.inj h).2; omega
            have hk₂'_eq : k₂' = k₁' := by
              have h := (hLemmaA r' isU' hc₁' hne_b).1
              change k₂' = shiftTriEdge i.val m c k₁' at h
              unfold shiftTriEdge at h
              split_ifs at h with hcond
              · omega
              · exact h
            rw [hk₂_eq, hk₂'_eq]
            rcases eq_or_lt_of_le hk_le with hk_eq | hk_lt
            · rw [← hk_eq] at hLt hpt_b ⊢
              have hslt : s₁ < s₁' := by linarith
              have hs₂_lt := hLemmaC r r' isU isU' hc₁ hc₁' hk_eq.symm hne_a
                hs₁_0 hs₁_1 hs₁'_0 hs₁'_1 hpt_a hpt_b hslt
              linarith
            · have hstep : (k₁ : ℝ) + 1 ≤ (k₁' : ℝ) := by exact_mod_cast (show k₁ + 1 ≤ k₁' by omega)
              linarith
          · 
            obtain ⟨_, _, hP2_b, hb_gt_m, _⟩ := hLemmaB r' isU' hc₁' (Prod.ext hci hk₁'_eq)
            change (m : ℝ) < (k₂' : ℝ) + s₂' at hb_gt_m
            linarith
          · 
            have hne_b : (c, k₁') ≠ (i.val, m) := fun h => by
              have := (Prod.mk.inj h).2; omega
            have hk₂'_eq : k₂' = k₁' + 1 := by
              have h := (hLemmaA r' isU' hc₁' hne_b).1
              change k₂' = shiftTriEdge i.val m c k₁' at h
              unfold shiftTriEdge at h
              split_ifs at h with hcond
              · exact h
              · exact False.elim (hcond ⟨hci, hk₁'_gt⟩)
            have hb_ge : (m : ℝ) + 2 ≤ (k₂' : ℝ) := by
              exact_mod_cast (show m + 2 ≤ k₂' by omega)
            linarith
        · 
          obtain ⟨hPair_a, hP1_a, hP2_a, _, ha_lt_m2⟩ := hLemmaB r isU hc₁ (Prod.ext hci hk₁_eq)
          change (k₁ : ℝ) + s₁ = triChordParam1 i.val m cr₁ at hP1_a
          change (k₂ : ℝ) + s₂ = triChordParam2 i.val m cr₂ at hP2_a
          change (k₂ : ℝ) + s₂ < (m : ℝ) + 2 at ha_lt_m2
          rcases lt_trichotomy k₁' m with hk₁'_lt | hk₁'_eq | hk₁'_gt
          · omega
          · 
            obtain ⟨hPair_b, hP1_b, hP2_b, _, _⟩ := hLemmaB r' isU' hc₁' (Prod.ext hci hk₁'_eq)
            change (k₁' : ℝ) + s₁' = triChordParam1 i.val m cr₁' at hP1_b
            change (k₂' : ℝ) + s₂' = triChordParam2 i.val m cr₂' at hP2_b
            rw [hP1_a, hP1_b] at hLt
            rw [hP2_a, hP2_b]
            exact hTriMono cr₁ (List.getElem_mem _) cr₂ (List.getElem_mem _)
              cr₁' (List.getElem_mem _) cr₂' (List.getElem_mem _) hPair_a hPair_b hLt
          · 
            have hne_b : (c, k₁') ≠ (i.val, m) := fun h => by
              have := (Prod.mk.inj h).2; omega
            have hk₂'_eq : k₂' = k₁' + 1 := by
              have h := (hLemmaA r' isU' hc₁' hne_b).1
              change k₂' = shiftTriEdge i.val m c k₁' at h
              unfold shiftTriEdge at h
              split_ifs at h with hcond
              · exact h
              · exact False.elim (hcond ⟨hci, hk₁'_gt⟩)
            have hb_ge : (m : ℝ) + 2 ≤ (k₂' : ℝ) := by
              exact_mod_cast (show m + 2 ≤ k₂' by omega)
            linarith
        · 
          have hk₁'_gt : m < k₁' := by omega
          have hne_a : (c, k₁) ≠ (i.val, m) := fun h => by
            have := (Prod.mk.inj h).2; omega
          have hne_b : (c, k₁') ≠ (i.val, m) := fun h => by
            have := (Prod.mk.inj h).2; omega
          have hk₂_eq : k₂ = k₁ + 1 := by
            have h := (hLemmaA r isU hc₁ hne_a).1
            change k₂ = shiftTriEdge i.val m c k₁ at h
            unfold shiftTriEdge at h
            split_ifs at h with hcond
            · exact h
            · exact False.elim (hcond ⟨hci, hk₁_gt⟩)
          have hk₂'_eq : k₂' = k₁' + 1 := by
            have h := (hLemmaA r' isU' hc₁' hne_b).1
            change k₂' = shiftTriEdge i.val m c k₁' at h
            unfold shiftTriEdge at h
            split_ifs at h with hcond
            · exact h
            · exact False.elim (hcond ⟨hci, hk₁'_gt⟩)
          rcases eq_or_lt_of_le hk_le with hk_eq | hk_lt
          · rw [hk₂_eq, hk₂'_eq, ← hk_eq]
            rw [← hk_eq] at hLt hpt_b
            have hslt : s₁ < s₁' := by linarith
            have hs₂_lt := hLemmaC r r' isU isU' hc₁ hc₁' hk_eq.symm hne_a
              hs₁_0 hs₁_1 hs₁'_0 hs₁'_1 hpt_a hpt_b hslt
            linarith
          · have hstep : (k₂ : ℝ) + 1 ≤ (k₂' : ℝ) := by
              exact_mod_cast (show k₂ + 1 ≤ k₂' by omega)
            linarith
      · 
        have hne_a : (c, k₁) ≠ (i.val, m) := fun h => hci (Prod.mk.inj h).1
        have hne_b : (c, k₁') ≠ (i.val, m) := fun h => hci (Prod.mk.inj h).1
        have hk₂_eq : k₂ = k₁ := by
          have h := (hLemmaA r isU hc₁ hne_a).1
          change k₂ = shiftTriEdge i.val m c k₁ at h
          unfold shiftTriEdge at h
          split_ifs at h with hcond
          · exact False.elim (hci hcond.1)
          · exact h
        have hk₂'_eq : k₂' = k₁' := by
          have h := (hLemmaA r' isU' hc₁' hne_b).1
          change k₂' = shiftTriEdge i.val m c k₁' at h
          unfold shiftTriEdge at h
          split_ifs at h with hcond
          · exact False.elim (hci hcond.1)
          · exact h
        rw [hk₂_eq, hk₂'_eq]
        rcases eq_or_lt_of_le hk_le with hk_eq | hk_lt
        · rw [← hk_eq] at hLt hpt_b ⊢
          have hslt : s₁ < s₁' := by linarith
          have hs₂_lt := hLemmaC r r' isU isU' hc₁ hc₁' hk_eq.symm hne_a
            hs₁_0 hs₁_1 hs₁'_0 hs₁'_1 hpt_a hpt_b hslt
          linarith
        · have hstep : (k₁ : ℝ) + 1 ≤ (k₁' : ℝ) := by exact_mod_cast (show k₁ + 1 ≤ k₁' by omega)
          linarith

    
    have hPair₁ : List.Pairwise (fun x y => x.1 < y.1) evs₁ := hPairEv₁ c hc
    have hPair₂ : List.Pairwise (fun x y => x.1 < y.1) evs₂ := hPairEv₂ c hc₂

    have hNodupFst₁ : (evs₁.map Prod.fst).Nodup := by
      rw [List.Nodup, List.pairwise_map]
      exact hPair₁.imp (fun h => ne_of_lt h)

    have hNodupMap : ((evs₂.map mapEvTo1).map Prod.fst).Nodup :=
      (hPermEv.map Prod.fst).nodup_iff.mpr hNodupFst₁

    have hMono21 : ∀ a ∈ evs₂, ∀ b ∈ evs₂, a.1 < b.1 → (mapEvTo1 a).1 < (mapEvTo1 b).1 := by
      intro a ha b hb hab
      obtain ⟨ia, hia, rfl⟩ := List.mem_iff_getElem.mp ha
      obtain ⟨ib, hib, rfl⟩ := List.mem_iff_getElem.mp hb
      have hne_idx : ia ≠ ib := by
        intro heq; subst heq; exact lt_irrefl _ hab
      rcases lt_trichotomy (mapEvTo1 (evs₂[ia]'hia)).1 (mapEvTo1 (evs₂[ib]'hib)).1 with
        hlt | heq | hgt
      · exact hlt
      · exfalso
        apply hne_idx
        have hlen_m : ((evs₂.map mapEvTo1).map Prod.fst).length = evs₂.length := by simp
        have hia_m : ia < ((evs₂.map mapEvTo1).map Prod.fst).length := hlen_m ▸ hia
        have hib_m : ib < ((evs₂.map mapEvTo1).map Prod.fst).length := hlen_m ▸ hib
        have hget_eq : ((evs₂.map mapEvTo1).map Prod.fst)[ia]'hia_m =
            ((evs₂.map mapEvTo1).map Prod.fst)[ib]'hib_m := by
          simpa using heq
        exact (List.Nodup.getElem_inj_iff hNodupMap).mp hget_eq
      · exfalso
        exact lt_asymm hab (hMono12 _ (List.getElem_mem hib) _ (List.getElem_mem hia) hgt)

    have hPairMap : List.Pairwise (fun x y => x.1 < y.1) (evs₂.map mapEvTo1) :=
      List.pairwise_map.mpr (hPair₂.imp_of_mem (fun {a b} ha hb hab => hMono21 a ha b hb hab))

    have hEvEq : evs₂.map mapEvTo1 = evs₁ :=
      hPermEv.eq_of_pairwise (fun _ _ _ _ h1 h2 => False.elim (lt_asymm h1 h2)) hPairMap hPair₁

    dsimp only
    rw [List.drop_zero, List.take_zero, List.append_nil]
    change evs₂.map _ = evs₁.map (fun ev => (ev.2.1, ev.2.2.1, ev.2.2.2))
    rw [← hEvEq, List.map_map]
    congr 1
    funext ev
    dsimp only [Function.comp_apply, mapEvTo1]
    split_ifs <;> rfl

  
  refine ⟨hLen, ?_, ?_, h_cr, σ_cr, ?_, ?_⟩
  · intro cr hcr
    exact ⟨(hCrSpec₁ cr hcr).1, (hCrSpec₁ cr hcr).2.2.1⟩
  · intro cr hcr
    exact ⟨(hCrSpec₂ cr hcr).1, (hCrSpec₂ cr hcr).2.2.1⟩
  · intro r
    obtain ⟨hisPos, hBlk, _, _⟩ :=
      hMatchAttrs _ (List.getElem_mem _) _ (List.getElem_mem _) (hσ_match r)
    exact ⟨hisPos, hBlk⟩
  · intro c hc
    exact ⟨fun _ => hFree c hc, 0, Nat.zero_le _, hCompSync c hc⟩


theorem preserving_tri_chords_to_cyclic_event_sync (polys₁ polys₂ : List (List R3)) (scs : List ℕ) (q : ℕ)
    (i : Fin polys₁.length) (L₁ : List R3) (A B C : R3) (L₂ : List R3)
    (hCom : CommonTriRegular polys₁ polys₂ i L₁ A B C L₂)
    (hSync : TriCommonSync polys₁ polys₂ scs q i L₁ A B C L₂)
    (hPrev : polyEdgeSeg2D polys₁ i.val (L₁.length - 1) ∩
      triHull2D (projXY A, projXY B, projXY C) = {projXY A})
    (hNext : polyEdgeSeg2D polys₁ i.val (L₁.length + 1) ∩
      triHull2D (projXY A, projXY B, projXY C) = {projXY C})
    (hChords : IsPreservingTriChords polys₁ i L₁ A B C) :
    CyclicEventExtractionSync polys₁ polys₂ :=
by
  have hLocal := tri_chords_barycentric_local_spec polys₁ polys₂ scs q i L₁ A B C L₂
    hCom hSync hPrev hNext hChords
  have hCorner := tri_chords_exterior_germ_corner_sync polys₁ polys₂ scs q i L₁ A B C L₂
    hCom hSync hLocal
  exact cyclic_event_sync_of_chords_local_spec polys₁ polys₂ scs q i L₁ A B C L₂
    hSync hLocal hCorner

