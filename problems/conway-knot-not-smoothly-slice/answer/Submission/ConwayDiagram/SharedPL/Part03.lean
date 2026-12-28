import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part02

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem simplicial_apex_peel_carrier_paste : ∀ (N : ℕ) (tris : List (Finset (Fin N))) (cyc : List (Fin N))
      (Q : List (ℝ × ℝ)) (i : Fin cyc.length) (f₀ : Finset (Fin N)) (w : Fin N)
      (hiQ : i.val < Q.length) (hjQ : (i.val + 1) % cyc.length < Q.length)
      (pTris' : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
      (Φ' : ℝ × ℝ → (Fin N → ℝ))
      (q_w : ℝ × ℝ) (F_pert : ℝ × ℝ → ℝ × ℝ),
      IsCombDisk2 N tris →
      IsBdryCycleWalk2 N tris cyc →
      Q.length = cyc.length →
      IsInteriorApexPeel N tris cyc i f₀ w →
      (let q_i : ℝ × ℝ := Q[i.val]'hiQ
       let q_next : ℝ × ℝ := Q[(i.val + 1) % cyc.length]'hjQ
       let m_i : ℝ × ℝ := (1 / 2 : ℝ) • q_i + (1 / 2 : ℝ) • q_next
       let Q' : List (ℝ × ℝ) := Q.take (i.val + 1) ++ [m_i] ++ Q.drop (i.val + 1)
       let cyc' : List (Fin N) := cyc.take (i.val + 1) ++ [w] ++ cyc.drop (i.val + 1)
       convexHull ℝ {q : ℝ × ℝ | q ∈ Q'} = convexHull ℝ {q : ℝ × ℝ | q ∈ Q} →
       polyDirEdges Q' =
         (polyDirEdges Q).take i.val ++ [(q_i, m_i), (m_i, q_next)] ++
           (polyDirEdges Q).drop (i.val + 1) →
       ConvexDiskParamData N (tris.erase f₀) cyc' Q' pTris' Φ' →
       IsApexStarPerturbMap Q ⟨i.val, hiQ⟩ pTris' q_w F_pert →
       ∃ Φ : ℝ × ℝ → (Fin N → ℝ),
         ConvexDiskParamData N tris cyc Q
           (pTris'.map (iapPertTri m_i q_w) ++ [(q_i, q_next, q_w)]) Φ) :=
by
  classical
  intro N tris cyc Q i f₀ w hiQ hjQ pTris' Φ' q_w F_pert _hDisk hWalk hQLen hPeel
  dsimp only
  intro hHullEq _hDirEdges hData' hPert
  let M : ℕ := cyc.length
  have hM3 : 3 ≤ M := hWalk.1
  have hM_pos : 0 < M := by omega
  have hQ_pos : 0 < Q.length := by omega
  have hIdxCongr : ∀ {α : Type} (L : List α) (k₁ k₂ : ℕ)
      (h₁ : k₁ < L.length) (h₂ : k₂ < L.length), k₁ = k₂ → L[k₁]'h₁ = L[k₂]'h₂ := by
    rintro _ L k₁ _ h₁ _ rfl
    rfl
  let q_i : ℝ × ℝ := Q[i.val]'hiQ
  let q_next : ℝ × ℝ := Q[(i.val + 1) % M]'hjQ
  let m_i : ℝ × ℝ := (1 / 2 : ℝ) • q_i + (1 / 2 : ℝ) • q_next
  let Q' : List (ℝ × ℝ) := Q.take (i.val + 1) ++ [m_i] ++ Q.drop (i.val + 1)
  let cyc' : List (Fin N) := cyc.take (i.val + 1) ++ [w] ++ cyc.drop (i.val + 1)
  let tris' : List (Finset (Fin N)) := tris.erase f₀
  let T_new : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := (q_i, q_next, q_w)
  let pTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) := pTris'.map (iapPertTri m_i q_w) ++ [T_new]
  let C : Set (ℝ × ℝ) := convexHull ℝ {q : ℝ × ℝ | q ∈ Q}
  let b₀ : Fin N := cyc[i.val]'i.isLt
  let b₁ : Fin N := cyc[(i.val + 1) % M]'(Nat.mod_lt _ hM_pos)
  let e_v : Fin N → (Fin N → ℝ) := stdSimplexVert N
  have he_v : ∀ (v j : Fin N), e_v v j = if j = v then (1 : ℝ) else 0 := fun _ _ => rfl
  have hstd_v : ∀ (v j : Fin N), stdSimplexVert N v j = if j = v then (1 : ℝ) else 0 :=
    fun _ _ => rfl

  
  have hNextEq :
      Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hiQ)) = q_next :=
    hIdxCongr Q ((i.val + 1) % Q.length) ((i.val + 1) % M)
      (Nat.mod_lt _ (Nat.zero_lt_of_lt hiQ)) hjQ (congrArg ((i.val + 1) % ·) hQLen)
  unfold IsApexStarPerturbMap at hPert
  dsimp only at hPert
  rw [hNextEq] at hPert
  rcases hPert with ⟨hConf, hDetNew, _hqwNotEdge, _hContF, hInjF, hImgF, hBinv,
    hSpokesF, hOtherEdgesF, hSeamInter⟩
  rcases hConf with ⟨hConfDet, hConfDist, hConfInter, hConfDisj, hConfCov, hConfBdry, hConfPerm⟩
  unfold ConvexDiskParamData at hData'
  dsimp only at hData'
  rw [hHullEq] at hData'
  rcases hData' with ⟨_hQ'LenM', _hDet', _hDist', _hInter', _hDisj', hCov', _hBdry', _hPerm',
    _hCont', hInj', hImg', hAff', hProp', hEdgeAff'⟩
  rcases hPeel with ⟨hf₀_mem, hw_not_cyc, hf₀_eq, _hEraseLen, _hDisk', _hWalk',
    hCarrierUnion, hCarrierInter, hBdryEdges'⟩
  have hf₀_b01w : f₀ = ({b₀, b₁, w} : Finset (Fin N)) := hf₀_eq

  have hClause7 : ∀ (r : Fin M) (hrQ : r.val < Q.length) (hrjQ : (r.val + 1) % M < Q.length),
      ∃ T ∈ pTris, Q[r.val]'hrQ ∈ tri2Verts T ∧ Q[(r.val + 1) % M]'hrjQ ∈ tri2Verts T := by
    intro r hrQ hrjQ
    obtain ⟨T, hT, h1, h2⟩ := hConfBdry ⟨r.val, hrQ⟩
    refine ⟨T, hT, h1, ?_⟩
    have hEq := hIdxCongr Q ((r.val + 1) % Q.length) ((r.val + 1) % M)
      (Nat.mod_lt _ (Nat.zero_lt_of_lt hrQ)) hrjQ (by dsimp only [M]; rw [hQLen])
    rwa [← hEq]

  have hC_union : C = (F_pert '' C) ∪ triHull2D T_new := by
    ext y
    have h1 : y ∈ C ↔ ∃ T_out ∈ pTris, y ∈ triHull2D T_out := by
      change y ∈ C ↔ y ∈ {p : ℝ × ℝ | ∃ T_out ∈ pTris, p ∈ triHull2D T_out}
      rw [← hConfCov]
    have h2 : y ∈ F_pert '' C ↔ ∃ T ∈ pTris', y ∈ triHull2D (iapPertTri m_i q_w T) := by
      change y ∈ F_pert '' C ↔
        y ∈ {p : ℝ × ℝ | ∃ T ∈ pTris', p ∈ triHull2D (iapPertTri m_i q_w T)}
      rw [← hImgF]
    rw [Set.mem_union, h1, h2]
    dsimp only [pTris]
    simp only [List.mem_append, List.mem_map, List.mem_singleton]
    constructor
    · rintro ⟨T_out, (⟨T, hT, rfl⟩ | rfl), hy⟩
      · exact Or.inl ⟨T, hT, hy⟩
      · exact Or.inr hy
    · rintro (⟨T, hT, hy⟩ | hy)
      · exact ⟨iapPertTri m_i q_w T, Or.inl ⟨T, hT, rfl⟩, hy⟩
      · exact ⟨T_new, Or.inr rfl, hy⟩

  have hTriSubC' : ∀ T ∈ pTris', triHull2D T ⊆ C := by
    intro T hT x hx
    dsimp only [C]
    rw [hCov']
    exact ⟨T, hT, hx⟩
  have hConvC : Convex ℝ C := convex_convexHull ℝ {q : ℝ × ℝ | q ∈ Q}
  have hq_i_C : q_i ∈ C := subset_convexHull ℝ {q : ℝ × ℝ | q ∈ Q} (List.getElem_mem _)
  have hq_next_C : q_next ∈ C := subset_convexHull ℝ {q : ℝ × ℝ | q ∈ Q} (List.getElem_mem _)
  have hmi_C : m_i ∈ C := hConvC hq_i_C hq_next_C (by norm_num) (by norm_num) (by norm_num)
  have hSegC : ∀ {a b : ℝ × ℝ} {α : ℝ},
      a ∈ C → b ∈ C → α ∈ Set.Icc (0 : ℝ) 1 → (1 - α) • a + α • b ∈ C := by
    intro a b α ha hb hα
    exact hConvC ha hb (by linarith [hα.2]) hα.1 (by ring)

  
  have hInsLen : ∀ {α : Type} (L : List α) (k : ℕ) (x : α),
      k < L.length →
      (L.take (k + 1) ++ [x] ++ L.drop (k + 1)).length = L.length + 1 := by
    intro α L k x hk
    simp only [List.length_append, List.length_take, List.length_drop, List.length_singleton]
    omega

  have hInsPairs : ∀ {α : Type} (L : List α) (k : ℕ) (x : α) (hk : k < L.length),
      let L' := L.take (k + 1) ++ [x] ++ L.drop (k + 1)
      have hL_pos : 0 < L.length := Nat.zero_lt_of_lt hk
      have hL'_pos : 0 < L'.length := by rw [hInsLen L k x hk]; omega
      (∀ (hk' : k < L'.length),
        L'[k]'hk' = L[k]'hk ∧
        L'[(k + 1) % L'.length]'(Nat.mod_lt _ hL'_pos) = x) ∧
      (∀ (hk1' : k + 1 < L'.length),
        L'[k + 1]'hk1' = x ∧
        L'[(k + 2) % L'.length]'(Nat.mod_lt _ hL'_pos) =
          L[(k + 1) % L.length]'(Nat.mod_lt _ hL_pos)) ∧
      (∀ (r : ℕ) (hr : r < L.length), r ≠ k →
        let idx' := if r < k then r else r + 1
        ∀ (hidx' : idx' < L'.length),
          L'[idx']'hidx' = L[r]'hr ∧
          L'[(idx' + 1) % L'.length]'(Nat.mod_lt _ hL'_pos) =
            L[(r + 1) % L.length]'(Nat.mod_lt _ hL_pos)) := by
    intro α L k x hk L' hL_pos hL'_pos
    have hL'len : L'.length = L.length + 1 := hInsLen L k x hk
    have hPlen : (L.take (k + 1)).length = k + 1 := by
      simp only [List.length_take]; omega
    have hP1len : (L.take (k + 1) ++ [x]).length = k + 2 := by
      simp only [List.length_append, List.length_take, List.length_singleton]; omega
    have hInsLe : ∀ (j : ℕ) (hj : j ≤ k) (hj' : j < L'.length),
        L'[j]'hj' = L[j]'(by omega) := by
      intro j hj hj'
      dsimp only [L']
      rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
        List.getElem_take]
    have hInsMid : ∀ (hm' : k + 1 < L'.length), L'[k + 1]'hm' = x := by
      intro hm'
      dsimp only [L']
      rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      have h0 : k + 1 - (L.take (k + 1)).length = 0 := by omega
      rw [hIdxCongr [x] _ 0 _ (by simp) h0]
      rfl
    have hInsGe : ∀ (j : ℕ) (hj1 : k + 1 ≤ j) (hjL : j < L.length) (hj' : j + 1 < L'.length),
        L'[j + 1]'hj' = L[j]'hjL := by
      intro j hj1 hjL hj'
      dsimp only [L']
      rw [List.getElem_append_right (by omega), List.getElem_drop]
      exact hIdxCongr L _ j _ hjL (by omega)
    refine ⟨?_, ?_, ?_⟩
    · intro hk'
      refine ⟨hInsLe k le_rfl hk', ?_⟩
      have hmod : (k + 1) % L'.length = k + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hIdxCongr L' _ (k + 1) _ (by omega) hmod]
      exact hInsMid (by omega)
    · intro hk1'
      refine ⟨hInsMid hk1', ?_⟩
      by_cases hk1 : k + 1 < L.length
      · have hmod1 : (k + 2) % L'.length = (k + 1) + 1 := Nat.mod_eq_of_lt (by omega)
        have hmod2 : (k + 1) % L.length = k + 1 := Nat.mod_eq_of_lt hk1
        rw [hIdxCongr L' _ ((k + 1) + 1) _ (by omega) hmod1,
          hInsGe (k + 1) le_rfl hk1 (by omega)]
        exact hIdxCongr L (k + 1) ((k + 1) % L.length) hk1 _ hmod2.symm
      · have hk_eq : k + 1 = L.length := by omega
        have hmod1 : (k + 2) % L'.length = 0 := by
          have : k + 2 = L'.length := by omega
          rw [this, Nat.mod_self]
        have hmod2 : (k + 1) % L.length = 0 := by rw [hk_eq, Nat.mod_self]
        rw [hIdxCongr L' _ 0 _ (by omega) hmod1, hInsLe 0 (by omega) (by omega)]
        exact hIdxCongr L 0 ((k + 1) % L.length) hL_pos _ hmod2.symm
    · intro r hr hr_ne idx' hidx'
      by_cases hrk : r < k
      · have hidx_eq : idx' = r := by dsimp only [idx']; simp only [hrk, ↓reduceIte]
        have hmod1 : (idx' + 1) % L'.length = r + 1 := by
          rw [hidx_eq]
          exact Nat.mod_eq_of_lt (by omega)
        have hmod2 : (r + 1) % L.length = r + 1 := Nat.mod_eq_of_lt (by omega)
        refine ⟨?_, ?_⟩
        · rw [hIdxCongr L' idx' r hidx' (by omega) hidx_eq]
          exact hInsLe r (by omega) (by omega)
        · rw [hIdxCongr L' _ (r + 1) _ (by omega) hmod1, hInsLe (r + 1) (by omega) (by omega)]
          exact hIdxCongr L (r + 1) ((r + 1) % L.length) (by omega) _ hmod2.symm
      · have hidx_eq : idx' = r + 1 := by dsimp only [idx']; simp only [hrk, ↓reduceIte]
        have hk1_le : k + 1 ≤ r := by omega
        refine ⟨?_, ?_⟩
        · rw [hIdxCongr L' idx' (r + 1) hidx' (by omega) hidx_eq]
          exact hInsGe r hk1_le hr (by omega)
        · by_cases hr1 : r + 1 < L.length
          · have hmod1 : (idx' + 1) % L'.length = (r + 1) + 1 := by
              rw [hidx_eq]
              exact Nat.mod_eq_of_lt (by omega)
            have hmod2 : (r + 1) % L.length = r + 1 := Nat.mod_eq_of_lt hr1
            rw [hIdxCongr L' _ ((r + 1) + 1) _ (by omega) hmod1,
              hInsGe (r + 1) (by omega) hr1 (by omega)]
            exact hIdxCongr L (r + 1) ((r + 1) % L.length) hr1 _ hmod2.symm
          · have hr_eq : r + 1 = L.length := by omega
            have hmod1 : (idx' + 1) % L'.length = 0 := by
              have : idx' + 1 = L'.length := by omega
              rw [this, Nat.mod_self]
            have hmod2 : (r + 1) % L.length = 0 := by rw [hr_eq, Nat.mod_self]
            rw [hIdxCongr L' _ 0 _ (by omega) hmod1, hInsLe 0 (by omega) (by omega)]
            exact hIdxCongr L 0 ((r + 1) % L.length) hL_pos _ hmod2.symm

  have hCyc'Len : cyc'.length = M + 1 := hInsLen cyc i.val w i.isLt
  have hQ'Len : Q'.length = Q.length + 1 := hInsLen Q i.val m_i hiQ
  have hQ'EqCyc' : Q'.length = cyc'.length := by rw [hQ'Len, hCyc'Len, hQLen]
  obtain ⟨hQP1, hQP2, hQP3⟩ := hInsPairs Q i.val m_i hiQ
  obtain ⟨hCP1, hCP2, hCP3⟩ := hInsPairs cyc i.val w i.isLt

  have hPhi'_spoke1 : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      Φ' ((1 - α) • q_i + α • m_i) = (1 - α) • e_v b₀ + α • e_v w := by
    intro α hα
    have hi_cyc' : i.val < cyc'.length := by omega
    have hi_Q' : i.val < Q'.length := by omega
    have hij_Q' : (i.val + 1) % cyc'.length < Q'.length := by
      rw [hQ'EqCyc']
      exact Nat.mod_lt _ (by omega)
    have hRaw := hEdgeAff' ⟨i.val, hi_cyc'⟩ hi_Q' hij_Q' α hα
    dsimp only at hRaw
    have hq0 : Q'[i.val]'hi_Q' = q_i := (hQP1 hi_Q').1
    have hq1 : Q'[(i.val + 1) % cyc'.length]'hij_Q' = m_i := by
      rw [hIdxCongr Q' _ ((i.val + 1) % Q'.length) hij_Q' _
        (congrArg ((i.val + 1) % ·) hQ'EqCyc'.symm)]
      exact (hQP1 hi_Q').2
    have hc0 : cyc'[i.val]'hi_cyc' = b₀ := (hCP1 hi_cyc').1
    have hc1 : cyc'[(i.val + 1) % cyc'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi_cyc')) = w :=
      (hCP1 hi_cyc').2
    rw [hq0, hq1, hc0, hc1] at hRaw
    exact hRaw

  have hPhi'_spoke2 : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      Φ' ((1 - α) • m_i + α • q_next) = (1 - α) • e_v w + α • e_v b₁ := by
    intro α hα
    have hi1_cyc' : i.val + 1 < cyc'.length := by omega
    have hi1_Q' : i.val + 1 < Q'.length := by omega
    have hij1_Q' : (i.val + 2) % cyc'.length < Q'.length := by
      rw [hQ'EqCyc']
      exact Nat.mod_lt _ (by omega)
    have hRaw := hEdgeAff' ⟨i.val + 1, hi1_cyc'⟩ hi1_Q' hij1_Q' α hα
    dsimp only at hRaw
    have hq0 : Q'[i.val + 1]'hi1_Q' = m_i := (hQP2 hi1_Q').1
    have hq1 : Q'[(i.val + 2) % cyc'.length]'hij1_Q' = q_next := by
      rw [hIdxCongr Q' _ ((i.val + 2) % Q'.length) hij1_Q' _
        (congrArg ((i.val + 2) % ·) hQ'EqCyc'.symm)]
      exact (hQP2 hi1_Q').2.trans hNextEq
    have hc0 : cyc'[i.val + 1]'hi1_cyc' = w := (hCP2 hi1_cyc').1
    have hc1 : cyc'[(i.val + 2) % cyc'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi1_cyc')) = b₁ :=
      (hCP2 hi1_cyc').2
    rw [hq0, hq1, hc0, hc1] at hRaw
    exact hRaw

  have hPhi'_surv : ∀ (r : Fin M) (hrQ : r.val < Q.length) (hrjQ : (r.val + 1) % M < Q.length),
      r.val ≠ i.val → ∀ α ∈ Set.Icc (0 : ℝ) 1,
      Φ' ((1 - α) • (Q[r.val]'hrQ) + α • (Q[(r.val + 1) % M]'hrjQ)) =
        (1 - α) • e_v (cyc[r.val]'r.isLt) +
        α • e_v (cyc[(r.val + 1) % M]'(Nat.mod_lt _ hM_pos)) := by
    intro r hrQ hrjQ hri α hα
    let idx_val : ℕ := if r.val < i.val then r.val else r.val + 1
    have hidx_cyc' : idx_val < cyc'.length := by dsimp only [idx_val]; split_ifs <;> omega
    have hidx_Q' : idx_val < Q'.length := by dsimp only [idx_val]; split_ifs <;> omega
    have hidxj_Q' : (idx_val + 1) % cyc'.length < Q'.length := by
      rw [hQ'EqCyc']
      exact Nat.mod_lt _ (by omega)
    have hRaw := hEdgeAff' ⟨idx_val, hidx_cyc'⟩ hidx_Q' hidxj_Q' α hα
    dsimp only at hRaw
    have hq0 : Q'[idx_val]'hidx_Q' = Q[r.val]'hrQ := (hQP3 r.val hrQ hri hidx_Q').1
    have hq1 : Q'[(idx_val + 1) % cyc'.length]'hidxj_Q' = Q[(r.val + 1) % M]'hrjQ := by
      rw [hIdxCongr Q' _ ((idx_val + 1) % Q'.length) hidxj_Q' _
        (congrArg ((idx_val + 1) % ·) hQ'EqCyc'.symm)]
      exact (hQP3 r.val hrQ hri hidx_Q').2.trans
        (hIdxCongr Q _ _ _ hrjQ (by dsimp only [M]; rw [hQLen]))
    have hc0 : cyc'[idx_val]'hidx_cyc' = cyc[r.val]'r.isLt := (hCP3 r.val r.isLt hri hidx_cyc').1
    have hc1 :
        cyc'[(idx_val + 1) % cyc'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hidx_cyc')) =
        cyc[(r.val + 1) % M]'(Nat.mod_lt _ hM_pos) :=
      (hCP3 r.val r.isLt hri hidx_cyc').2
    rw [hq0, hq1, hc0, hc1] at hRaw
    exact hRaw

  have hEdgeSetQ' : ∀ x ∈ polyEdgeSet2D Q',
      x ∈ segment ℝ q_i m_i ∨
      x ∈ segment ℝ m_i q_next ∨
      ∃ r : Fin Q.length, r.val ≠ i.val ∧
        x ∈ segment ℝ (Q[r.val]'r.isLt)
          (Q[(r.val + 1) % Q.length]'(Nat.mod_lt _ hQ_pos)) := by
    intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨idx, hseg⟩
    have hidx_lt : idx.val < Q.length + 1 := by omega
    by_cases h_eq0 : idx.val = i.val
    · left
      have hi_Q' : i.val < Q'.length := by omega
      have ha : Q'[idx.val]'idx.isLt = q_i :=
        (hIdxCongr Q' idx.val i.val idx.isLt hi_Q' h_eq0).trans (hQP1 hi_Q').1
      have hb : Q'[(idx.val + 1) % Q'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt)) = m_i := by
        rw [hIdxCongr Q' _ ((i.val + 1) % Q'.length) _ _ (by rw [h_eq0])]
        exact (hQP1 hi_Q').2
      rwa [ha, hb] at hseg
    · by_cases h_eq1 : idx.val = i.val + 1
      · right; left
        have hi1_Q' : i.val + 1 < Q'.length := by omega
        have ha : Q'[idx.val]'idx.isLt = m_i :=
          (hIdxCongr Q' idx.val (i.val + 1) idx.isLt hi1_Q' h_eq1).trans (hQP2 hi1_Q').1
        have hb :
            Q'[(idx.val + 1) % Q'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt)) = q_next := by
          rw [hIdxCongr Q' _ ((i.val + 2) % Q'.length) _ _ (by rw [h_eq1])]
          exact (hQP2 hi1_Q').2.trans hNextEq
        rwa [ha, hb] at hseg
      · right; right
        by_cases h_lt : idx.val < i.val
        · let r : Fin Q.length := ⟨idx.val, by omega⟩
          refine ⟨r, h_eq0, ?_⟩
          have hidx_r : (if r.val < i.val then r.val else r.val + 1) = idx.val := by
            dsimp only [r]; simp only [h_lt, ↓reduceIte]
          have hP := hQP3 r.val r.isLt h_eq0 (hidx_r.symm ▸ idx.isLt)
          have ha : Q'[idx.val]'idx.isLt = Q[r.val]'r.isLt := by
            rw [← hP.1]
            exact hIdxCongr Q' _ _ _ _ hidx_r.symm
          have hb : Q'[(idx.val + 1) % Q'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt)) =
              Q[(r.val + 1) % Q.length]'(Nat.mod_lt _ hQ_pos) := by
            rw [← hP.2]
            exact hIdxCongr Q' _ _ _ _ (by rw [hidx_r])
          rwa [ha, hb] at hseg
        · have hge2 : i.val + 2 ≤ idx.val := by omega
          let r : Fin Q.length := ⟨idx.val - 1, by omega⟩
          have hr_ne : r.val ≠ i.val := by dsimp only [r]; omega
          have hr_not_lt : ¬ (r.val < i.val) := by dsimp only [r]; omega
          refine ⟨r, hr_ne, ?_⟩
          have hidx_r : (if r.val < i.val then r.val else r.val + 1) = idx.val := by
            simp only [hr_not_lt, ↓reduceIte]
            dsimp only [r]; omega
          have hP := hQP3 r.val r.isLt hr_ne (hidx_r.symm ▸ idx.isLt)
          have ha : Q'[idx.val]'idx.isLt = Q[r.val]'r.isLt := by
            rw [← hP.1]
            exact hIdxCongr Q' _ _ _ _ hidx_r.symm
          have hb : Q'[(idx.val + 1) % Q'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt)) =
              Q[(r.val + 1) % Q.length]'(Nat.mod_lt _ hQ_pos) := by
            rw [← hP.2]
            exact hIdxCongr Q' _ _ _ _ (by rw [hidx_r])
          rwa [ha, hb] at hseg

  
  have hb₀₁ : b₀ ≠ b₁ := by
    intro hEq
    have hIdxEq : i.val = (i.val + 1) % M :=
      (List.Nodup.getElem_inj_iff hWalk.2.1).mp hEq
    by_cases hi1 : i.val + 1 < M
    · rw [Nat.mod_eq_of_lt hi1] at hIdxEq
      omega
    · have hiM : i.val + 1 = M := by omega
      rw [hiM, Nat.mod_self] at hIdxEq
      omega
  have hb₀w : b₀ ≠ w := fun h => hw_not_cyc (h ▸ List.getElem_mem _)
  have hb₁w : b₁ ≠ w := fun h => hw_not_cyc (h ▸ List.getElem_mem _)

  let Δ_new : ℝ := det2D (q_next - q_i) (q_w - q_i)
  have hΔ_ne : Δ_new ≠ 0 := ne_of_gt hDetNew
  let lam1 : ℝ × ℝ → ℝ := fun y => det2D (y - q_i) (q_w - q_i) / Δ_new
  let lam2 : ℝ × ℝ → ℝ := fun y => det2D (q_next - q_i) (y - q_i) / Δ_new
  let lam0 : ℝ × ℝ → ℝ := fun y => 1 - lam1 y - lam2 y

  have hCramerRecon : ∀ y : ℝ × ℝ,
      lam0 y • q_i + lam1 y • q_next + lam2 y • q_w = y := by
    intro y
    have h1 : lam1 y * Δ_new = det2D (y - q_i) (q_w - q_i) := div_mul_cancel₀ _ hΔ_ne
    have h2 : lam2 y * Δ_new = det2D (q_next - q_i) (y - q_i) := div_mul_cancel₀ _ hΔ_ne
    have h0 : lam0 y * Δ_new = Δ_new - lam1 y * Δ_new - lam2 y * Δ_new := by
      dsimp only [lam0]; ring
    have hRearr : ∀ a b c : ℝ,
        (lam0 y * a + lam1 y * b + lam2 y * c) * Δ_new =
          (lam0 y * Δ_new) * a + (lam1 y * Δ_new) * b + (lam2 y * Δ_new) * c :=
      fun _ _ _ => by ring
    ext <;>
    · apply mul_right_cancel₀ hΔ_ne
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      rw [hRearr, h0, h1, h2]
      dsimp only [Δ_new, det2D]
      simp only [Prod.fst_sub, Prod.snd_sub]
      ring

  have hCramerUniq : ∀ {c₀ c₁ c₂ : ℝ}, c₀ + c₁ + c₂ = 1 →
      let y := c₀ • q_i + c₁ • q_next + c₂ • q_w
      lam0 y = c₀ ∧ lam1 y = c₁ ∧ lam2 y = c₂ := by
    intro c₀ c₁ c₂ hsum y
    have hc₀ : c₀ = 1 - c₁ - c₂ := by linarith
    have h1 : lam1 y = c₁ := by
      dsimp only [lam1]
      rw [div_eq_iff hΔ_ne]
      dsimp only [y, Δ_new, det2D]
      rw [hc₀]
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
      ring
    have h2 : lam2 y = c₂ := by
      dsimp only [lam2]
      rw [div_eq_iff hΔ_ne]
      dsimp only [y, Δ_new, det2D]
      rw [hc₀]
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
      ring
    exact ⟨by dsimp only [lam0]; rw [h1, h2, hc₀], h1, h2⟩

  have hMemTnew : ∀ y : ℝ × ℝ,
      y ∈ triHull2D T_new ↔ 0 ≤ lam0 y ∧ 0 ≤ lam1 y ∧ 0 ≤ lam2 y := by
    intro y
    constructor
    · intro hy
      let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ lam0 p ∧ 0 ≤ lam1 p ∧ 0 ≤ lam2 p}
      have hConvS : Convex ℝ S := by
        intro x₁ hx₁ x₂ hx₂ a b ha hb hab
        have hb_eq : b = 1 - a := by linarith
        have hdet1 : det2D ((a • x₁ + b • x₂) - q_i) (q_w - q_i) =
            a * det2D (x₁ - q_i) (q_w - q_i) + b * det2D (x₂ - q_i) (q_w - q_i) := by
          rw [hb_eq]
          dsimp only [det2D]
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
            Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
          ring
        have hdet2 : det2D (q_next - q_i) ((a • x₁ + b • x₂) - q_i) =
            a * det2D (q_next - q_i) (x₁ - q_i) + b * det2D (q_next - q_i) (x₂ - q_i) := by
          rw [hb_eq]
          dsimp only [det2D]
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
            Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
          ring
        have hl1 : lam1 (a • x₁ + b • x₂) = a * lam1 x₁ + b * lam1 x₂ := by
          dsimp only [lam1]; rw [hdet1]; ring
        have hl2 : lam2 (a • x₁ + b • x₂) = a * lam2 x₁ + b * lam2 x₂ := by
          dsimp only [lam2]; rw [hdet2]; ring
        have hl0 : lam0 (a • x₁ + b • x₂) = a * lam0 x₁ + b * lam0 x₂ := by
          dsimp only [lam0]
          rw [hl1, hl2, hb_eq]
          ring
        refine ⟨?_, ?_, ?_⟩
        · rw [hl0]; exact add_nonneg (mul_nonneg ha hx₁.1) (mul_nonneg hb hx₂.1)
        · rw [hl1]; exact add_nonneg (mul_nonneg ha hx₁.2.1) (mul_nonneg hb hx₂.2.1)
        · rw [hl2]; exact add_nonneg (mul_nonneg ha hx₁.2.2) (mul_nonneg hb hx₂.2.2)
      have hSubS : ({q_i, q_next, q_w} : Set (ℝ × ℝ)) ⊆ S := by
        intro p hp
        rcases hp with rfl | rfl | rfl
        · have h := hCramerUniq (c₀ := 1) (c₁ := 0) (c₂ := 0) (by ring)
          simp only [one_smul, zero_smul, add_zero] at h
          exact ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2]⟩
        · have h := hCramerUniq (c₀ := 0) (c₁ := 1) (c₂ := 0) (by ring)
          simp only [one_smul, zero_smul, zero_add, add_zero] at h
          exact ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2]⟩
        · have h := hCramerUniq (c₀ := 0) (c₁ := 0) (c₂ := 1) (by ring)
          simp only [one_smul, zero_smul, zero_add] at h
          exact ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2]⟩
      exact convexHull_min hSubS hConvS hy
    · rintro ⟨h0, h1, h2⟩
      let w_f : Fin 3 → ℝ := fun k =>
        if k.val = 0 then lam0 y else if k.val = 1 then lam1 y else lam2 y
      let z_f : Fin 3 → ℝ × ℝ := fun k =>
        if k.val = 0 then q_i else if k.val = 1 then q_next else q_w
      have hmem := (convex_convexHull ℝ ({q_i, q_next, q_w} : Set (ℝ × ℝ))).sum_mem
        (t := Finset.univ) (w := w_f) (z := z_f)
        (fun k _ => by fin_cases k <;> dsimp only [w_f] <;> norm_num <;> assumption)
        (by rw [Fin.sum_univ_three]; dsimp only [w_f]; norm_num; dsimp only [lam0]; ring)
        (fun k _ => by
          fin_cases k <;>
          · dsimp only [z_f]; norm_num
            exact subset_convexHull ℝ ({q_i, q_next, q_w} : Set (ℝ × ℝ)) (by simp))
      rw [Fin.sum_univ_three] at hmem
      dsimp only [w_f, z_f] at hmem
      norm_num at hmem
      rwa [hCramerRecon y] at hmem

  let L_new : (ℝ × ℝ) →ₗ[ℝ] (Fin N → ℝ) := {
    toFun := fun v =>
      (det2D v (q_w - q_i) / Δ_new) • (e_v b₁ - e_v b₀) +
      (det2D (q_next - q_i) v / Δ_new) • (e_v w - e_v b₀)
    map_add' := fun u v => by
      ext j
      simp only [det2D, Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul]
      ring
    map_smul' := fun r v => by
      ext j
      simp only [det2D, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, Pi.add_apply,
        Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
  }
  let A_new : (ℝ × ℝ) →ᵃ[ℝ] (Fin N → ℝ) := {
    toFun := fun y => lam0 y • e_v b₀ + lam1 y • e_v b₁ + lam2 y • e_v w
    linear := L_new
    map_vadd' := fun p v => by
      ext j
      change (lam0 (v + p) • e_v b₀ + lam1 (v + p) • e_v b₁ + lam2 (v + p) • e_v w) j =
        (((det2D v (q_w - q_i) / Δ_new) • (e_v b₁ - e_v b₀) +
          (det2D (q_next - q_i) v / Δ_new) • (e_v w - e_v b₀)) +
         (lam0 p • e_v b₀ + lam1 p • e_v b₁ + lam2 p • e_v w)) j
      dsimp only [lam0, lam1, lam2, det2D]
      simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
  }

  have hA_coord : ∀ y : ℝ × ℝ,
      (A_new y) b₀ = lam0 y ∧ (A_new y) b₁ = lam1 y ∧ (A_new y) w = lam2 y := by
    intro y
    refine ⟨?_, ?_, ?_⟩
    · change (lam0 y • e_v b₀ + lam1 y • e_v b₁ + lam2 y • e_v w) b₀ = lam0 y
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, he_v, ↓reduceIte,
        hb₀₁, hb₀w, mul_one, mul_zero, add_zero]
    · change (lam0 y • e_v b₀ + lam1 y • e_v b₁ + lam2 y • e_v w) b₁ = lam1 y
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, he_v, ↓reduceIte,
        hb₀₁.symm, hb₁w, mul_one, mul_zero, zero_add, add_zero]
    · change (lam0 y • e_v b₀ + lam1 y • e_v b₁ + lam2 y • e_v w) w = lam2 y
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, he_v, ↓reduceIte,
        hb₀w.symm, hb₁w.symm, mul_one, mul_zero, zero_add]

  have hInjA : Function.Injective A_new := by
    intro y₁ y₂ hEq
    have hc1 := hA_coord y₁
    have hc2 := hA_coord y₂
    have hl0 : lam0 y₁ = lam0 y₂ := by rw [← hc1.1, ← hc2.1, hEq]
    have hl1 : lam1 y₁ = lam1 y₂ := by rw [← hc1.2.1, ← hc2.2.1, hEq]
    have hl2 : lam2 y₁ = lam2 y₂ := by rw [← hc1.2.2, ← hc2.2.2, hEq]
    calc y₁ = lam0 y₁ • q_i + lam1 y₁ • q_next + lam2 y₁ • q_w := (hCramerRecon y₁).symm
      _ = lam0 y₂ • q_i + lam1 y₂ • q_next + lam2 y₂ • q_w := by rw [hl0, hl1, hl2]
      _ = y₂ := hCramerRecon y₂

  have hImgA : A_new '' (triHull2D T_new) = simplexCarrier N f₀ := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨h0, h1, h2⟩ := (hMemTnew y).mp hy
      refine ⟨?_, ?_, ?_⟩
      · intro j
        change 0 ≤ (lam0 y • e_v b₀ + lam1 y • e_v b₁ + lam2 y • e_v w) j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, he_v]
        refine add_nonneg (add_nonneg ?_ ?_) ?_
        · split_ifs <;> linarith
        · split_ifs <;> linarith
        · split_ifs <;> linarith
      · have hEach : ∀ (c : ℝ) (v : Fin N),
            (∑ j : Fin N, (c • e_v v) j) = c := by
          intro c v
          have hite : (fun j : Fin N => (c • e_v v) j) = (fun j : Fin N => if j = v then c else 0) := by
            ext j
            simp only [Pi.smul_apply, smul_eq_mul, he_v]
            split_ifs <;> ring
          rw [hite, Finset.sum_ite_eq']
          simp only [Finset.mem_univ, ↓reduceIte]
        change (∑ j : Fin N, (lam0 y • e_v b₀ + lam1 y • e_v b₁ + lam2 y • e_v w) j) = 1
        simp only [Pi.add_apply, Finset.sum_add_distrib, hEach]
        dsimp only [lam0]; ring
      · intro j hj
        rw [hf₀_b01w] at hj
        have hjb0 : j ≠ b₀ := fun h => hj (by simp [h])
        have hjb1 : j ≠ b₁ := fun h => hj (by simp [h])
        have hjw : j ≠ w := fun h => hj (by simp [h])
        change (lam0 y • e_v b₀ + lam1 y • e_v b₁ + lam2 y • e_v w) j = 0
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, he_v, hjb0, hjb1, hjw, ↓reduceIte,
          mul_zero, add_zero]
    · rintro ⟨hz_nonneg, hz_sum, hz_supp⟩
      have hsum_f0 : ∑ j ∈ f₀, z j = 1 := by
        rw [Finset.sum_subset (Finset.subset_univ f₀) (fun j _ hj => hz_supp j hj)]
        exact hz_sum
      rw [hf₀_b01w] at hsum_f0
      have hb0_notin : b₀ ∉ ({b₁, w} : Finset (Fin N)) := by simp [hb₀₁, hb₀w]
      rw [Finset.sum_insert hb0_notin, Finset.sum_pair hb₁w, ← add_assoc] at hsum_f0
      let y : ℝ × ℝ := z b₀ • q_i + z b₁ • q_next + z w • q_w
      obtain ⟨hl0, hl1, hl2⟩ := hCramerUniq hsum_f0
      have hy_mem : y ∈ triHull2D T_new :=
        (hMemTnew y).mpr ⟨hl0 ▸ hz_nonneg b₀, hl1 ▸ hz_nonneg b₁, hl2 ▸ hz_nonneg w⟩
      refine ⟨y, hy_mem, ?_⟩
      ext j
      change (lam0 y • e_v b₀ + lam1 y • e_v b₁ + lam2 y • e_v w) j = z j
      rw [hl0, hl1, hl2]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, he_v]
      by_cases hj0 : j = b₀
      · subst hj0
        simp only [↓reduceIte, hb₀₁, hb₀w, mul_one, mul_zero, add_zero]
      · by_cases hj1 : j = b₁
        · subst hj1
          simp only [↓reduceIte, hb₀₁.symm, hb₁w, mul_one, mul_zero, zero_add, add_zero]
        · by_cases hjw : j = w
          · subst hjw
            simp only [↓reduceIte, hb₀w.symm, hb₁w.symm, mul_one, mul_zero, zero_add]
          · have hj_not_f0 : j ∉ f₀ := by
              rw [hf₀_b01w]; simp [hj0, hj1, hjw]
            simp only [hj0, hj1, hjw, ↓reduceIte, mul_zero, add_zero, hz_supp j hj_not_f0]

  have hA_edge : ∀ α : ℝ,
      A_new ((1 - α) • q_i + α • q_next) = (1 - α) • e_v b₀ + α • e_v b₁ := by
    intro α
    have h := hCramerUniq (c₀ := 1 - α) (c₁ := α) (c₂ := 0) (by ring)
    simp only [zero_smul, add_zero] at h
    change lam0 _ • e_v b₀ + lam1 _ • e_v b₁ + lam2 _ • e_v w = _
    rw [h.1, h.2.1, h.2.2, zero_smul, add_zero]

  have hA_spoke1 : ∀ α : ℝ,
      A_new ((1 - α) • q_i + α • q_w) = (1 - α) • e_v b₀ + α • e_v w := by
    intro α
    have h := hCramerUniq (c₀ := 1 - α) (c₁ := 0) (c₂ := α) (by ring)
    simp only [zero_smul, add_zero] at h
    change lam0 _ • e_v b₀ + lam1 _ • e_v b₁ + lam2 _ • e_v w = _
    rw [h.1, h.2.1, h.2.2, zero_smul, add_zero]

  have hA_spoke2 : ∀ α : ℝ,
      A_new ((1 - α) • q_w + α • q_next) = (1 - α) • e_v w + α • e_v b₁ := by
    intro α
    have h := hCramerUniq (c₀ := 0) (c₁ := α) (c₂ := 1 - α) (by ring)
    simp only [zero_smul, zero_add] at h
    have hswap : α • q_next + (1 - α) • q_w = (1 - α) • q_w + α • q_next := add_comm _ _
    rw [hswap] at h
    change lam0 _ • e_v b₀ + lam1 _ • e_v b₁ + lam2 _ • e_v w = _
    rw [h.1, h.2.1, h.2.2, zero_smul, zero_add, add_comm]

  
  let Φ : ℝ × ℝ → (Fin N → ℝ) := fun y =>
    if hy : y ∈ F_pert '' C then
      Φ' (Classical.choose hy)
    else if y ∈ triHull2D T_new then
      A_new y
    else
      0

  have hPhiF : ∀ x ∈ C, Φ (F_pert x) = Φ' x := by
    intro x hx
    have hy : F_pert x ∈ F_pert '' C := ⟨x, hx, rfl⟩
    dsimp only [Φ]
    simp only [hy, ↓reduceDIte]
    obtain ⟨hx', hEq⟩ := Classical.choose_spec hy
    rw [hInjF hx' hx hEq]

  have hPhiNew : Set.EqOn Φ A_new (triHull2D T_new) := by
    intro y hy_new
    by_cases hy : y ∈ F_pert '' C
    · rcases hy with ⟨x, hx_C, rfl⟩
      rw [hPhiF x hx_C]
      have hInter : F_pert x ∈ (F_pert '' C) ∩ triHull2D T_new := ⟨⟨x, hx_C, rfl⟩, hy_new⟩
      rw [hSeamInter] at hInter
      rcases hInter with hSeg1 | hSeg2
      · rw [segment_eq_image] at hSeg1
        rcases hSeg1 with ⟨α, hα, hα_eq⟩
        dsimp only at hα_eq
        let x_α : ℝ × ℝ := (1 - α) • q_i + α • m_i
        have hx_α_C : x_α ∈ C := hSegC hq_i_C hmi_C hα
        have hFx_α : F_pert x_α = F_pert x := ((hSpokesF α hα).1).trans hα_eq
        have hx_eq : x = x_α := hInjF hx_C hx_α_C hFx_α.symm
        rw [← hα_eq, hx_eq, hPhi'_spoke1 α hα, hA_spoke1 α]
      · rw [segment_eq_image] at hSeg2
        rcases hSeg2 with ⟨α, hα, hα_eq⟩
        dsimp only at hα_eq
        let x_α : ℝ × ℝ := (1 - α) • m_i + α • q_next
        have hx_α_C : x_α ∈ C := hSegC hmi_C hq_next_C hα
        have hFx_α : F_pert x_α = F_pert x := ((hSpokesF α hα).2).trans hα_eq
        have hx_eq : x = x_α := hInjF hx_C hx_α_C hFx_α.symm
        rw [← hα_eq, hx_eq, hPhi'_spoke2 α hα, hA_spoke2 α]
    · dsimp only [Φ]
      simp only [hy, hy_new, ↓reduceDIte, ↓reduceIte]

  
  have hClause12 : ∀ T_out ∈ pTris,
      (∃ A : (ℝ × ℝ) →ᵃ[ℝ] (Fin N → ℝ), Set.EqOn Φ A (triHull2D T_out)) ∧
      (∃ f ∈ tris, Φ '' (triHull2D T_out) ⊆ simplexCarrier N f) := by
    intro T_out hT_out
    dsimp only [pTris] at hT_out
    rcases List.mem_append.mp hT_out with hMap | hNew
    · rcases List.mem_map.mp hMap with ⟨T, hT_mem, rfl⟩
      obtain ⟨B_inv, hB_sub, hB_right⟩ := hBinv T hT_mem
      obtain ⟨⟨A_T, hEq_AT⟩, ⟨f, hf_mem', hSub_f⟩⟩ := hAff' T hT_mem
      have hSub_T_C : triHull2D T ⊆ C := hTriSubC' T hT_mem
      refine ⟨⟨A_T.comp B_inv, ?_⟩, ⟨f, List.mem_of_mem_erase hf_mem', ?_⟩⟩
      · intro y hy
        have hBy_T : B_inv y ∈ triHull2D T := hB_sub (Set.mem_image_of_mem B_inv hy)
        have hBy_C : B_inv y ∈ C := hSub_T_C hBy_T
        calc Φ y = Φ (F_pert (B_inv y)) := by rw [hB_right y hy]
          _ = Φ' (B_inv y) := hPhiF (B_inv y) hBy_C
          _ = A_T (B_inv y) := hEq_AT hBy_T
          _ = (A_T.comp B_inv) y := rfl
      · rintro z ⟨y, hy, rfl⟩
        have hBy_T : B_inv y ∈ triHull2D T := hB_sub (Set.mem_image_of_mem B_inv hy)
        have hBy_C : B_inv y ∈ C := hSub_T_C hBy_T
        have hEqPhi : Φ y = Φ' (B_inv y) := by
          calc Φ y = Φ (F_pert (B_inv y)) := by rw [hB_right y hy]
            _ = Φ' (B_inv y) := hPhiF (B_inv y) hBy_C
        rw [hEqPhi]
        exact hSub_f (Set.mem_image_of_mem Φ' hBy_T)
    · rw [List.mem_singleton] at hNew
      subst hNew
      refine ⟨⟨A_new, hPhiNew⟩, ⟨f₀, hf₀_mem, ?_⟩⟩
      rw [hPhiNew.image_eq, hImgA]

  have hClosedTri : ∀ T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ), IsClosed (triHull2D T) := by
    intro T
    have hFin : ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)).Finite :=
      ((Set.finite_singleton T.2.2).insert T.2.1).insert T.1
    exact (Set.Finite.isCompact_convexHull ℝ hFin).isClosed

  have hContList : ∀ L : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      (∀ T ∈ L, ∃ A : (ℝ × ℝ) →ᵃ[ℝ] (Fin N → ℝ), Set.EqOn Φ A (triHull2D T)) →
      IsClosed {p : ℝ × ℝ | ∃ T ∈ L, p ∈ triHull2D T} ∧
      ContinuousOn Φ {p : ℝ × ℝ | ∃ T ∈ L, p ∈ triHull2D T} := by
    intro L
    induction L with
    | nil =>
      intro _
      have hEmpty : {p : ℝ × ℝ | ∃ T ∈ ([] : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
          p ∈ triHull2D T} = ∅ := by
        ext p; simp
      rw [hEmpty]
      exact ⟨isClosed_empty, continuousOn_empty Φ⟩
    | cons T rest ih =>
      intro hAffL
      obtain ⟨hClRest, hContRest⟩ := ih (fun T' hT' => hAffL T' (List.mem_cons_of_mem T hT'))
      obtain ⟨A_T, hEq_T⟩ := hAffL T List.mem_cons_self
      have hSetEq : {p : ℝ × ℝ | ∃ T' ∈ T :: rest, p ∈ triHull2D T'} =
          triHull2D T ∪ {p : ℝ × ℝ | ∃ T' ∈ rest, p ∈ triHull2D T'} := by
        ext p
        simp only [Set.mem_ofPred_eq, List.mem_cons, Set.mem_union]
        constructor
        · rintro ⟨T', rfl | hT', hp⟩
          · exact Or.inl hp
          · exact Or.inr ⟨T', hT', hp⟩
        · rintro (hp | ⟨T', hT', hp⟩)
          · exact ⟨T, Or.inl rfl, hp⟩
          · exact ⟨T', Or.inr hT', hp⟩
      rw [hSetEq]
      have hContT : ContinuousOn Φ (triHull2D T) :=
        A_T.continuous_of_finiteDimensional.continuousOn.congr hEq_T
      exact ⟨(hClosedTri T).union hClRest,
        hContT.union_of_isClosed hContRest (hClosedTri T) hClRest⟩

  have hClause9 : ContinuousOn Φ C := by
    dsimp only [C]
    rw [hConfCov]
    exact (hContList pTris (fun T hT => (hClause12 T hT).1)).2

  have hClause11 : Φ '' C = surf2Carrier N tris := by
    rw [hC_union, Set.image_union]
    have h1 : Φ '' (F_pert '' C) = surf2Carrier N tris' := by
      rw [← Set.image_comp]
      have hCongr : (Φ ∘ F_pert) '' C = Φ' '' C :=
        Set.image_congr (fun x hx => hPhiF x hx)
      rw [hCongr, hImg']
    have h2 : Φ '' (triHull2D T_new) = simplexCarrier N f₀ := by
      rw [hPhiNew.image_eq, hImgA]
    rw [h1, h2, ← hCarrierUnion]

  have hClause14 : ∀ (r : Fin M) (hrQ : r.val < Q.length) (hrjQ : (r.val + 1) % M < Q.length),
      ∀ α ∈ Set.Icc (0 : ℝ) 1,
        Φ ((1 - α) • (Q[r.val]'hrQ) + α • (Q[(r.val + 1) % M]'hrjQ)) =
          (1 - α) • stdSimplexVert N (cyc[r.val]'r.isLt) +
          α • stdSimplexVert N (cyc[(r.val + 1) % M]'(Nat.mod_lt _ hM_pos)) := by
    intro r hrQ hrjQ α hα
    by_cases hri : r.val = i.val
    · have hq0 : Q[r.val]'hrQ = q_i := hIdxCongr Q r.val i.val hrQ hiQ hri
      have hq1 : Q[(r.val + 1) % M]'hrjQ = q_next :=
        hIdxCongr Q _ _ hrjQ hjQ (by rw [hri])
      have hc0 : cyc[r.val]'r.isLt = b₀ := hIdxCongr cyc r.val i.val r.isLt i.isLt hri
      have hc1 : cyc[(r.val + 1) % M]'(Nat.mod_lt _ hM_pos) = b₁ :=
        hIdxCongr cyc _ _ _ _ (by rw [hri])
      rw [hq0, hq1, hc0, hc1]
      have hqi_T : q_i ∈ triHull2D T_new :=
        subset_convexHull ℝ ({q_i, q_next, q_w} : Set (ℝ × ℝ)) (by simp)
      have hqn_T : q_next ∈ triHull2D T_new :=
        subset_convexHull ℝ ({q_i, q_next, q_w} : Set (ℝ × ℝ)) (by simp)
      have hp_T : (1 - α) • q_i + α • q_next ∈ triHull2D T_new :=
        (convex_convexHull ℝ ({q_i, q_next, q_w} : Set (ℝ × ℝ)))
          hqi_T hqn_T (by linarith [hα.2]) hα.1 (by ring)
      rw [hPhiNew hp_T, hA_edge α]
    · let p : ℝ × ℝ := (1 - α) • (Q[r.val]'hrQ) + α • (Q[(r.val + 1) % M]'hrjQ)
      have hqr0_C : Q[r.val]'hrQ ∈ C :=
        subset_convexHull ℝ {q : ℝ × ℝ | q ∈ Q} (List.getElem_mem _)
      have hqr1_C : Q[(r.val + 1) % M]'hrjQ ∈ C :=
        subset_convexHull ℝ {q : ℝ × ℝ | q ∈ Q} (List.getElem_mem _)
      have hp_C : p ∈ C := hSegC hqr0_C hqr1_C hα
      have hOther := hOtherEdgesF ⟨r.val, hrQ⟩ hri α hα
      rw [hIdxCongr Q ((r.val + 1) % Q.length) ((r.val + 1) % M) _ hrjQ
        (by dsimp only [M]; rw [hQLen])] at hOther
      calc Φ p = Φ (F_pert p) := by rw [hOther]
        _ = Φ' p := hPhiF p hp_C
        _ = (1 - α) • stdSimplexVert N (cyc[r.val]'r.isLt) +
            α • stdSimplexVert N (cyc[(r.val + 1) % M]'(Nat.mod_lt _ hM_pos)) :=
          hPhi'_surv r hrQ hrjQ hri α hα

  
  have hCarrierPair : ∀ {u v : Fin N}, u ≠ v → ∀ {z : Fin N → ℝ},
      z ∈ simplexCarrier N ({u, v} : Finset (Fin N)) →
      z v ∈ Set.Icc (0 : ℝ) 1 ∧ z = (1 - z v) • e_v u + (z v) • e_v v := by
    intro u v huv z ⟨hz_nonneg, hz_sum, hz_supp⟩
    have hsum_uv : ∑ j ∈ ({u, v} : Finset (Fin N)), z j = 1 := by
      rw [Finset.sum_subset (Finset.subset_univ ({u, v} : Finset (Fin N)))
        (fun j _ hj => hz_supp j hj)]
      exact hz_sum
    rw [Finset.sum_pair huv] at hsum_uv
    have hzu : z u = 1 - z v := by linarith
    refine ⟨⟨hz_nonneg v, by linarith [hz_nonneg u]⟩, ?_⟩
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, he_v]
    by_cases hju : j = u
    · subst hju
      simp only [↓reduceIte, huv, mul_one, mul_zero, add_zero, hzu]
    · by_cases hjv : j = v
      · subst hjv
        simp only [↓reduceIte, huv.symm, mul_one, mul_zero, zero_add]
      · have hj_not : j ∉ ({u, v} : Finset (Fin N)) := by simp [hju, hjv]
        simp only [hju, hjv, ↓reduceIte, mul_zero, add_zero, hz_supp j hj_not]

  have hCrossInj : ∀ x₁ ∈ C, ∀ y₂ ∈ triHull2D T_new,
      Φ (F_pert x₁) = Φ y₂ → F_pert x₁ = y₂ := by
    intro x₁ hx₁ y₂ hy₂ hEq
    rw [hPhiF x₁ hx₁, hPhiNew hy₂] at hEq
    let z : Fin N → ℝ := Φ' x₁
    have hz_car : z ∈ surf2Carrier N tris' := by
      rw [← hImg']
      exact ⟨x₁, hx₁, rfl⟩
    have hz_f0 : z ∈ simplexCarrier N f₀ := by
      rw [← hImgA]
      exact ⟨y₂, hy₂, hEq.symm⟩
    have hz_inter : z ∈ surf2Carrier N tris' ∩ simplexCarrier N f₀ := ⟨hz_car, hz_f0⟩
    rw [hCarrierInter] at hz_inter
    rcases hz_inter with hz_b0w | hz_wb1
    · obtain ⟨hα, hz_eq⟩ := hCarrierPair hb₀w hz_b0w
      let α : ℝ := z w
      let x_α : ℝ × ℝ := (1 - α) • q_i + α • m_i
      have hx_α_C : x_α ∈ C := hSegC hq_i_C hmi_C hα
      have hPhi'_eq : Φ' x_α = Φ' x₁ := (hPhi'_spoke1 α hα).trans hz_eq.symm
      have hx_eq : x₁ = x_α := hInj' hx₁ hx_α_C hPhi'_eq.symm
      have hA_eq : A_new ((1 - α) • q_i + α • q_w) = A_new y₂ :=
        (hA_spoke1 α).trans (hz_eq.symm.trans hEq)
      have hy_eq : (1 - α) • q_i + α • q_w = y₂ := hInjA hA_eq
      rw [hx_eq, (hSpokesF α hα).1, hy_eq]
    · obtain ⟨hα, hz_eq⟩ := hCarrierPair hb₁w.symm hz_wb1
      let α : ℝ := z b₁
      let x_α : ℝ × ℝ := (1 - α) • m_i + α • q_next
      have hx_α_C : x_α ∈ C := hSegC hmi_C hq_next_C hα
      have hPhi'_eq : Φ' x_α = Φ' x₁ := (hPhi'_spoke2 α hα).trans hz_eq.symm
      have hx_eq : x₁ = x_α := hInj' hx₁ hx_α_C hPhi'_eq.symm
      have hA_eq : A_new ((1 - α) • q_w + α • q_next) = A_new y₂ :=
        (hA_spoke2 α).trans (hz_eq.symm.trans hEq)
      have hy_eq : (1 - α) • q_w + α • q_next = y₂ := hInjA hA_eq
      rw [hx_eq, (hSpokesF α hα).2, hy_eq]

  have hClause10 : Set.InjOn Φ C := by
    intro y₁ hy₁ y₂ hy₂ hEq
    rw [hC_union] at hy₁ hy₂
    rcases hy₁ with ⟨x₁, hx₁, rfl⟩ | hy₁_new <;>
      rcases hy₂ with ⟨x₂, hx₂, rfl⟩ | hy₂_new
    · rw [hPhiF x₁ hx₁, hPhiF x₂ hx₂] at hEq
      rw [hInj' hx₁ hx₂ hEq]
    · exact hCrossInj x₁ hx₁ y₂ hy₂_new hEq
    · exact (hCrossInj x₂ hx₂ y₁ hy₁_new hEq.symm).symm
    · rw [hPhiNew hy₁_new, hPhiNew hy₂_new] at hEq
      exact hInjA hEq

  
  have hSeg_in_EdgeQ : segment ℝ q_i q_next ⊆ polyEdgeSet2D Q := by
    intro p hp
    refine Set.mem_iUnion.mpr ⟨⟨i.val, hiQ⟩, ?_⟩
    dsimp only
    rwa [hNextEq]

  have hq_i_EdgeQ : q_i ∈ polyEdgeSet2D Q := hSeg_in_EdgeQ (left_mem_segment ℝ q_i q_next)
  have hq_next_EdgeQ : q_next ∈ polyEdgeSet2D Q := hSeg_in_EdgeQ (right_mem_segment ℝ q_i q_next)

  have hClause13 : ∀ p ∈ C, Φ p ∈ surf2BdryCarrier N tris ↔ p ∈ polyEdgeSet2D Q := by
    intro p hp_C
    constructor
    · rintro ⟨e, he_bdry, hz_e⟩
      let z : Fin N → ℝ := Φ p
      have hw_not_e : w ∉ e := fun hw_e =>
        hw_not_cyc ((hWalk.2.2.1 w).mpr ⟨e, he_bdry, hw_e⟩)
      have hzw0 : z w = 0 := hz_e.2.2 w hw_not_e
      have hp_split : p ∈ (F_pert '' C) ∪ triHull2D T_new := hC_union ▸ hp_C
      rcases hp_split with ⟨x, hx_C, rfl⟩ | hp_new
      · have hz_Phi' : Φ' x = z := (hPhiF x hx_C).symm
        by_cases he_b01 : e = ({b₀, b₁} : Finset (Fin N))
        · have hz_f0 : z ∈ simplexCarrier N f₀ := by
            refine ⟨hz_e.1, hz_e.2.1, ?_⟩
            intro j hj_not_f0
            apply hz_e.2.2 j
            intro hj_e
            rw [he_b01] at hj_e
            apply hj_not_f0
            rw [hf₀_b01w]
            rcases Finset.mem_insert.mp hj_e with rfl | hj_b1
            · simp
            · rw [Finset.mem_singleton.mp hj_b1]; simp
          have hz_car' : z ∈ surf2Carrier N tris' := by
            rw [← hImg']
            exact ⟨x, hx_C, hz_Phi'⟩
          have hz_inter : z ∈ surf2Carrier N tris' ∩ simplexCarrier N f₀ := ⟨hz_car', hz_f0⟩
          rw [hCarrierInter] at hz_inter
          rcases hz_inter with hz_b0w | hz_wb1
          · obtain ⟨_, hz_eq⟩ := hCarrierPair hb₀w hz_b0w
            rw [hzw0, sub_zero, one_smul, zero_smul, add_zero] at hz_eq
            have hqi_Phi' : Φ' q_i = e_v b₀ := by
              have h0 := hPhi'_spoke1 0 ⟨le_rfl, zero_le_one⟩
              simpa only [sub_zero, one_smul, zero_smul, add_zero] using h0
            have hx_eq : x = q_i := hInj' hx_C hq_i_C (hz_Phi'.trans (hz_eq.trans hqi_Phi'.symm))
            have hFqi : F_pert q_i = q_i := by
              have h0 := (hSpokesF 0 ⟨le_rfl, zero_le_one⟩).1
              simpa only [sub_zero, one_smul, zero_smul, add_zero] using h0
            rw [hx_eq, hFqi]
            exact hq_i_EdgeQ
          · rw [Finset.pair_comm w b₁] at hz_wb1
            obtain ⟨_, hz_eq⟩ := hCarrierPair hb₁w hz_wb1
            rw [hzw0, sub_zero, one_smul, zero_smul, add_zero] at hz_eq
            have hqn_Phi' : Φ' q_next = e_v b₁ := by
              have h1 := hPhi'_spoke2 1 ⟨zero_le_one, le_rfl⟩
              simpa only [sub_self, zero_smul, one_smul, zero_add] using h1
            have hx_eq : x = q_next :=
              hInj' hx_C hq_next_C (hz_Phi'.trans (hz_eq.trans hqn_Phi'.symm))
            have hFqn : F_pert q_next = q_next := by
              have h1 := (hSpokesF 1 ⟨zero_le_one, le_rfl⟩).2
              simpa only [sub_self, zero_smul, one_smul, zero_add] using h1
            rw [hx_eq, hFqn]
            exact hq_next_EdgeQ
        · have he_bdry' : e ∈ surf2BdryEdges N tris' := by
            rw [hBdryEdges']
            exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨he_b01, he_bdry⟩)
          have hPhi'_bdry : Φ' x ∈ surf2BdryCarrier N tris' := ⟨e, he_bdry', hz_Phi'.symm ▸ hz_e⟩
          have hx_edgeQ' : x ∈ polyEdgeSet2D Q' := (hProp' x hx_C).mp hPhi'_bdry
          rcases hEdgeSetQ' x hx_edgeQ' with hSeg1 | hSeg2 | ⟨rQ, hr_ne, hSegSurv⟩
          · rw [segment_eq_image] at hSeg1
            rcases hSeg1 with ⟨α, hα, rfl⟩
            have hEval := congrFun (hPhi'_spoke1 α hα) w
            rw [hz_Phi', hzw0] at hEval
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, he_v, hb₀w.symm, ↓reduceIte,
              mul_zero, mul_one, zero_add] at hEval
            have hα0 : α = 0 := hEval.symm
            dsimp only
            rw [hα0, (hSpokesF 0 ⟨le_rfl, zero_le_one⟩).1]
            simp only [sub_zero, one_smul, zero_smul, add_zero]
            exact hq_i_EdgeQ
          · rw [segment_eq_image] at hSeg2
            rcases hSeg2 with ⟨α, hα, rfl⟩
            have hEval := congrFun (hPhi'_spoke2 α hα) w
            rw [hz_Phi', hzw0] at hEval
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, he_v, hb₁w.symm, ↓reduceIte,
              mul_one, mul_zero, add_zero] at hEval
            have hα1 : α = 1 := by linarith
            dsimp only
            rw [hα1, (hSpokesF 1 ⟨zero_le_one, le_rfl⟩).2]
            simp only [sub_self, zero_smul, one_smul, zero_add]
            exact hq_next_EdgeQ
          · rw [segment_eq_image] at hSegSurv
            rcases hSegSurv with ⟨α, hα, rfl⟩
            have hOther := hOtherEdgesF rQ hr_ne α hα
            dsimp only
            rw [hOther]
            refine Set.mem_iUnion.mpr ⟨rQ, ?_⟩
            rw [segment_eq_image]
            exact ⟨α, hα, rfl⟩
      · have hz_A : A_new p = z := (hPhiNew hp_new).symm
        obtain ⟨h0, h1, _⟩ := (hMemTnew p).mp hp_new
        have hl2_0 : lam2 p = 0 := by
          rw [← (hA_coord p).2.2, hz_A, hzw0]
        have hl0_eq : lam0 p = 1 - lam1 p := by
          dsimp only [lam0]; linarith
        have h1_le1 : lam1 p ≤ 1 := by linarith
        have hp_seg : p ∈ segment ℝ q_i q_next := by
          rw [segment_eq_image]
          refine ⟨lam1 p, ⟨h1, h1_le1⟩, ?_⟩
          calc (1 - lam1 p) • q_i + lam1 p • q_next
              = lam0 p • q_i + lam1 p • q_next + lam2 p • q_w := by
                  rw [hl0_eq, hl2_0, zero_smul, add_zero]
            _ = p := hCramerRecon p
        exact hSeg_in_EdgeQ hp_seg
    · intro hp_edge
      rcases Set.mem_iUnion.mp hp_edge with ⟨rQ, hp_seg⟩
      rw [segment_eq_image] at hp_seg
      rcases hp_seg with ⟨α, hα, rfl⟩
      dsimp only
      let r : Fin M := ⟨rQ.val, by omega⟩
      have hrjQ : (r.val + 1) % M < Q.length := by
        rw [hQLen]
        exact Nat.mod_lt _ hM_pos
      have hq1_eq :
          Q[(rQ.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt rQ.isLt)) =
          Q[(r.val + 1) % M]'hrjQ :=
        hIdxCongr Q ((rQ.val + 1) % Q.length) ((r.val + 1) % M) _ hrjQ
          (congrArg ((r.val + 1) % ·) hQLen)
      rw [hq1_eq, hClause14 r rQ.isLt hrjQ α hα]
      let u : Fin N := cyc[r.val]'r.isLt
      let v : Fin N := cyc[(r.val + 1) % M]'(Nat.mod_lt _ hM_pos)
      refine ⟨{u, v}, hWalk.2.2.2 r, ?_, ?_, ?_⟩
      · intro j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hstd_v]
        refine add_nonneg ?_ ?_
        · split_ifs <;> linarith [hα.2]
        · split_ifs <;> linarith [hα.1]
      · have hEach : ∀ (c : ℝ) (x : Fin N),
            (∑ j : Fin N, (c • stdSimplexVert N x) j) = c := by
          intro c x
          have hite : (fun j : Fin N => (c • stdSimplexVert N x) j) =
              (fun j : Fin N => if j = x then c else 0) := by
            ext j
            simp only [Pi.smul_apply, smul_eq_mul, hstd_v]
            split_ifs <;> ring
          rw [hite, Finset.sum_ite_eq']
          simp only [Finset.mem_univ, ↓reduceIte]
        simp only [Pi.add_apply, Finset.sum_add_distrib, hEach]
        ring
      · intro j hj
        have hju : j ≠ u := fun h => hj (by simp [h])
        have hjv : j ≠ v := fun h => hj (by simp [h])
        dsimp only [u, v] at hju hjv
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hstd_v, hju, hjv, ↓reduceIte,
          mul_zero, add_zero]

  
  exact ⟨Φ, hQLen, hConfDet, hConfDist, hConfInter, hConfDisj, hConfCov, hClause7, hConfPerm,
    hClause9, hClause10, hClause11, hClause12, hClause13, hClause14⟩


theorem convex_poly_interior_apex_perturb_step : WindingEngineSpec →
    ∀ (N : ℕ) (tris : List (Finset (Fin N))) (cyc : List (Fin N))
      (Q : List (ℝ × ℝ)) (i : Fin cyc.length) (f₀ : Finset (Fin N)) (w : Fin N),
      IsCombDisk2 N tris →
      IsBdryCycleWalk2 N tris cyc →
      IsWeakConvexCCW Q →
      Q.length = cyc.length →
      IsInteriorApexPeel N tris cyc i f₀ w →
      ∀ hiQ : i.val < Q.length, ∀ hjQ : (i.val + 1) % cyc.length < Q.length,
        let m_i : ℝ × ℝ :=
          ((1 / 2 : ℝ) • (Q[i.val]'hiQ) + (1 / 2 : ℝ) • (Q[(i.val + 1) % cyc.length]'hjQ))
        let Q' : List (ℝ × ℝ) := Q.take (i.val + 1) ++ [m_i] ++ Q.drop (i.val + 1)
        IsWeakConvexCCW Q' ∧
        ∀ (pTris' : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (Φ' : ℝ × ℝ → (Fin N → ℝ)),
          ConvexDiskParamData N (tris.erase f₀)
            (cyc.take (i.val + 1) ++ [w] ++ cyc.drop (i.val + 1)) Q' pTris' Φ' →
          ∃ (pTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (Φ : ℝ × ℝ → (Fin N → ℝ)),
            ConvexDiskParamData N tris cyc Q pTris Φ :=
by
  intro hWind N tris cyc Q i f₀ w hDisk hWalk hWeak hQLen hPeel hiQ hjQ
  have hIdxCongr : ∀ (L : List (ℝ × ℝ)) (k₁ k₂ : ℕ) (h₁ : k₁ < L.length) (h₂ : k₂ < L.length),
      k₁ = k₂ → L[k₁]'h₁ = L[k₂]'h₂ := by
    rintro L k₁ _ h₁ _ rfl
    rfl
  let iQ : Fin Q.length := ⟨i.val, hiQ⟩
  let q_i : ℝ × ℝ := Q[i.val]'hiQ
  let q_next : ℝ × ℝ := Q[(i.val + 1) % cyc.length]'hjQ
  let q_next_Q : ℝ × ℝ :=
    Q[(iQ.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt iQ.isLt))
  have hNextEq : q_next_Q = q_next := by
    refine hIdxCongr Q _ _ _ _ ?_
    dsimp only [iQ]
    rw [hQLen]
  let m_i : ℝ × ℝ := (1 / 2 : ℝ) • q_i + (1 / 2 : ℝ) • q_next
  let m_i_Q : ℝ × ℝ := (1 / 2 : ℝ) • q_i + (1 / 2 : ℝ) • q_next_Q
  have hmiEq : m_i_Q = m_i := by
    dsimp only [m_i_Q, m_i]
    rw [hNextEq]
  let Q' : List (ℝ × ℝ) := Q.take (i.val + 1) ++ [m_i] ++ Q.drop (i.val + 1)
  let Q'_Q : List (ℝ × ℝ) := Q.take (iQ.val + 1) ++ [m_i_Q] ++ Q.drop (iQ.val + 1)
  have hQ'Eq : Q'_Q = Q' := by
    dsimp only [Q'_Q, Q', iQ]
    rw [hmiEq]
  obtain ⟨hWeak'_Q, _, hmi_not_mem_Q, hHullEq_Q, hDirEdges_Q, hIntC1, hIntC2, hIntC3⟩ :=
    weak_convex_ccw_midpoint_subdiv hWind Q hWeak iQ
  have hWeak' : IsWeakConvexCCW Q' := by
    rwa [← hQ'Eq]
  refine ⟨hWeak', ?_⟩
  intro pTris' Φ' hData'
  have hTri' : IsConformingPolyTri2D Q' pTris' := by
    rcases hData' with ⟨hQ'LenM', hDet', hDistVerts', hInter', hDisjInt', hCov', hBdryWit', hPerm', _⟩
    refine ⟨hDet', hDistVerts', hInter', hDisjInt', hCov', ?_, hPerm'⟩
    intro r
    let rC : Fin (cyc.take (i.val + 1) ++ [w] ++ cyc.drop (i.val + 1)).length :=
      ⟨r.val, hQ'LenM' ▸ r.isLt⟩
    have hrj : (rC.val + 1) % (cyc.take (i.val + 1) ++ [w] ++ cyc.drop (i.val + 1)).length < Q'.length := by
      dsimp only [rC]
      rw [← hQ'LenM']
      exact Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)
    obtain ⟨T, hT_mem, h1, h2⟩ := hBdryWit' rC r.isLt hrj
    refine ⟨T, hT_mem, h1, ?_⟩
    have hModR : (r.val + 1) % Q'.length =
        (rC.val + 1) % (cyc.take (i.val + 1) ++ [w] ++ cyc.drop (i.val + 1)).length :=
      congrArg ((r.val + 1) % ·) hQ'LenM'
    rwa [hIdxCongr Q' _ _ _ _ hModR]
  have hTri'_Q : IsConformingPolyTri2D Q'_Q pTris' := by
    rwa [hQ'Eq]
  obtain ⟨q_w, F_pert, hPert⟩ :=
    convex_tri2d_midpoint_star_perturb hWind Q iQ pTris' hWeak
      hmi_not_mem_Q hHullEq_Q hDirEdges_Q ⟨hIntC1, hIntC2, hIntC3⟩ hTri'_Q
  have hHullEq : convexHull ℝ {q : ℝ × ℝ | q ∈ Q'} = convexHull ℝ {q : ℝ × ℝ | q ∈ Q} := by
    rwa [← hQ'Eq]
  have hDirEdges : polyDirEdges Q' =
      (polyDirEdges Q).take i.val ++ [(q_i, m_i), (m_i, q_next)] ++
        (polyDirEdges Q).drop (i.val + 1) := by
    have h := hDirEdges_Q
    change polyDirEdges Q'_Q =
      (polyDirEdges Q).take i.val ++ [(q_i, m_i_Q), (m_i_Q, q_next_Q)] ++
        (polyDirEdges Q).drop (i.val + 1) at h
    rwa [hQ'Eq, hmiEq, hNextEq] at h
  obtain ⟨Φ, hOut⟩ :=
    simplicial_apex_peel_carrier_paste N tris cyc Q i f₀ w hiQ hjQ pTris' Φ' q_w F_pert
      hDisk hWalk hQLen hPeel hHullEq hDirEdges hData' hPert
  exact ⟨pTris'.map (iapPertTri m_i q_w) ++ [(q_i, q_next, q_w)], Φ, hOut⟩


theorem weak_convex_two_ears_select_and_chop_geom : WindingEngineSpec →
    ∀ (Q : List (ℝ × ℝ)) (i₁ i₂ : Fin Q.length),
      4 ≤ Q.length →
      IsWeakConvexCCW Q →
      i₁ ≠ i₂ →
      ∃ i : Fin Q.length,
        (i = i₁ ∨ i = i₂) ∧
        let M : ℕ := Q.length
        let Q_sub : List (ℝ × ℝ) := Q.take i.val ++ Q.drop (i.val + 1)
        let q_prev : ℝ × ℝ := Q[(i.val + M - 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
        let q_cur : ℝ × ℝ := Q[i.val]'i.isLt
        let q_next : ℝ × ℝ := Q[(i.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
        let C : Set (ℝ × ℝ) := convexHull ℝ {q : ℝ × ℝ | q ∈ Q}
        let C_sub : Set (ℝ × ℝ) := convexHull ℝ {q : ℝ × ℝ | q ∈ Q_sub}
        IsWeakConvexCCW Q_sub ∧
        ((0 < det2D (q_cur - q_prev) (q_next - q_prev) ∧
          (∀ p ∈ C_sub, 0 ≤ det2D (q_next - q_prev) (p - q_prev)) ∧
          C = C_sub ∪ triHull2D (q_prev, q_cur, q_next) ∧
          C_sub ∩ triHull2D (q_prev, q_cur, q_next) = segment ℝ q_prev q_next ∧
          Disjoint (openSegment ℝ q_prev q_next) (polyEdgeSet2D Q)) ∨
         (det2D (q_cur - q_prev) (q_next - q_prev) = 0 ∧
          (∃ lam ∈ Set.Ioo (0 : ℝ) 1, q_cur = (1 - lam) • q_prev + lam • q_next) ∧
          C_sub = C ∧
          polyEdgeSet2D Q_sub = polyEdgeSet2D Q)) :=
by
  have hConvPos : ∀ {a b x y : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 → 0 < x → 0 < y →
      0 < a * x + b * y := by
    intro a b x y ha hb hab hx hy
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1]; linarith
    · have h1 : 0 < a * x := mul_pos ha_pos hx
      have h2 : 0 ≤ b * y := mul_nonneg hb (le_of_lt hy)
      linarith
  have hDetAff2 : ∀ (a b x y : ℝ × ℝ) (t₁ t₂ : ℝ), t₁ + t₂ = 1 →
      det2D (b - a) ((t₁ • x + t₂ • y) - a) =
        t₁ * det2D (b - a) (x - a) + t₂ * det2D (b - a) (y - a) := by
    intro a b x y t₁ t₂ ht
    have ht₂ : t₂ = 1 - t₁ := by linarith
    rw [ht₂]
    simp only [det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hDetAff3 : ∀ (a b x y z : ℝ × ℝ) (t₁ t₂ t₃ : ℝ), t₁ + t₂ + t₃ = 1 →
      det2D (b - a) ((t₁ • x + t₂ • y + t₃ • z) - a) =
        t₁ * det2D (b - a) (x - a) + t₂ * det2D (b - a) (y - a) +
          t₃ * det2D (b - a) (z - a) := by
    intro a b x y z t₁ t₂ t₃ ht
    have ht₃ : t₃ = 1 - t₁ - t₂ := by linarith
    rw [ht₃]
    simp only [det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hColVec : ∀ (v w : ℝ × ℝ), w ≠ 0 → det2D v w = 0 →
      ∃ c : ℝ, (v ≠ 0 → c ≠ 0) ∧ v = c • w := by
    intro v w hw hdet
    let Nw : ℝ := w.1 ^ 2 + w.2 ^ 2
    have hNw_pos : 0 < Nw := by
      by_contra hle
      have h1 : w.1 = 0 := by dsimp [Nw] at hle; nlinarith [sq_nonneg w.1, sq_nonneg w.2]
      have h2 : w.2 = 0 := by dsimp [Nw] at hle; nlinarith [sq_nonneg w.1, sq_nonneg w.2]
      exact hw (Prod.ext h1 h2)
    have hNw_ne : Nw ≠ 0 := ne_of_gt hNw_pos
    let c : ℝ := (v.1 * w.1 + v.2 * w.2) / Nw
    have hv_eq : v = c • w := by
      dsimp [det2D] at hdet
      ext
      · simp only [Prod.smul_fst, smul_eq_mul, c]
        refine mul_right_cancel₀ hNw_ne ?_
        rw [mul_right_comm _ w.1 Nw, div_mul_cancel₀ _ hNw_ne]
        dsimp [Nw]; linear_combination w.2 * hdet
      · simp only [Prod.smul_snd, smul_eq_mul, c]
        refine mul_right_cancel₀ hNw_ne ?_
        rw [mul_right_comm _ w.2 Nw, div_mul_cancel₀ _ hNw_ne]
        dsimp [Nw]; linear_combination -w.1 * hdet
    refine ⟨c, ?_, hv_eq⟩
    intro hv hc0
    apply hv
    rw [hv_eq, hc0, zero_smul]
  have hStepMod1 : ∀ {n x : ℕ}, 1 ≤ n → x < n →
      (x + 1) % n = if x + 1 = n then 0 else x + 1 := by
    intro n x _ hx
    split_ifs with h
    · rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  have hStepMod2 : ∀ {n x : ℕ}, 2 ≤ n → x < n →
      (x + 2) % n = if x + 2 < n then x + 2 else x + 2 - n := by
    intro n x _ hx
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · have hEq : x + 2 = (x + 2 - n) + n := by omega
      conv_lhs => rw [hEq, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
  have hPrevMod1 : ∀ {n x : ℕ}, 1 ≤ n → x < n →
      (x + n - 1) % n = if x = 0 then n - 1 else x - 1 := by
    intro n x _ hx
    split_ifs with h
    · rw [h, Nat.zero_add]
      exact Nat.mod_eq_of_lt (by omega)
    · have hEq : x + n - 1 = (x - 1) + n := by omega
      conv_lhs => rw [hEq, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
  have hGetCongr : ∀ (L : List (ℝ × ℝ)) {a b : ℕ} (ha : a < L.length) (hb : b < L.length),
      a = b → L[a]'ha = L[b]'hb := by
    rintro L a _ ha _ rfl
    rfl
  intro hWind Q i₁ i₂ hQ4 hWeak hne
  rcases hWeak with ⟨hSimple, hNonnegQ, hHullEqQ, ⟨p_int, hp_int_pos, hp_int_w⟩⟩
  let M : ℕ := Q.length
  have hM0 : 0 < M := by omega
  have hNodup : ∀ u v : Fin M, u ≠ v → Q[u.val]'u.isLt ≠ Q[v.val]'v.isLt := by
    intro u v huv hEq
    have huv_val : u.val ≠ v.val := fun h => huv (Fin.ext h)
    by_cases h1 : (u.val + 1) % M = v.val
    · have hvEq : Q[(u.val + 1) % M]'(Nat.mod_lt _ hM0) = Q[v.val]'v.isLt :=
        hGetCongr Q _ _ h1
      exact hSimple.2.1 u (hEq.trans hvEq.symm)
    · by_cases h2 : (v.val + 1) % M = u.val
      · have huEq : Q[(v.val + 1) % M]'(Nat.mod_lt _ hM0) = Q[u.val]'u.isLt :=
          hGetCongr Q _ _ h2
        exact hSimple.2.1 v (hEq.symm.trans huEq.symm)
      · have hDisj := hSimple.2.2.2 u v huv_val h1 h2
        exact Set.disjoint_left.mp hDisj (left_mem_segment ℝ _ _)
          (hEq ▸ left_mem_segment ℝ _ _)
  have hMemDel : ∀ (idx r : Fin M), r ≠ idx →
      Q[r.val]'r.isLt ∈ Q.take idx.val ++ Q.drop (idx.val + 1) := by
    intro idx r hr
    have hr_ne : r.val ≠ idx.val := fun h => hr (Fin.ext h)
    by_cases hlt : r.val < idx.val
    · refine List.mem_append_left _ (List.mem_iff_getElem.mpr ⟨r.val, ?_, ?_⟩)
      · simp [List.length_take]; omega
      · simp [List.getElem_take]
    · refine List.mem_append_right _ (List.mem_iff_getElem.mpr ⟨r.val - (idx.val + 1), ?_, ?_⟩)
      · simp [List.length_drop]; omega
      · rw [List.getElem_drop]
        exact hGetCongr Q _ _ (by omega)
  have hSelect : ∃ i : Fin M, (i = i₁ ∨ i = i₂) ∧
      ∃ a ∈ Q.take i.val ++ Q.drop (i.val + 1),
      ∃ b ∈ Q.take i.val ++ Q.drop (i.val + 1),
      ∃ c ∈ Q.take i.val ++ Q.drop (i.val + 1),
      det2D (b - a) (c - a) ≠ 0 := by
    by_cases hNC₁ : ∃ a ∈ Q.take i₁.val ++ Q.drop (i₁.val + 1),
        ∃ b ∈ Q.take i₁.val ++ Q.drop (i₁.val + 1),
        ∃ c ∈ Q.take i₁.val ++ Q.drop (i₁.val + 1),
        det2D (b - a) (c - a) ≠ 0
    · exact ⟨i₁, Or.inl rfl, hNC₁⟩
    · refine ⟨i₂, Or.inr rfl, ?_⟩
      by_contra hNC₂
      let u_val : ℕ :=
        if 0 ≠ i₁.val ∧ 0 ≠ i₂.val then 0
        else if 1 ≠ i₁.val ∧ 1 ≠ i₂.val then 1
        else 2
      have hu_props : u_val < 4 ∧ u_val ≠ i₁.val ∧ u_val ≠ i₂.val := by
        dsimp [u_val]; split_ifs <;> omega
      let v_val : ℕ :=
        if 0 ≠ i₁.val ∧ 0 ≠ i₂.val ∧ 0 ≠ u_val then 0
        else if 1 ≠ i₁.val ∧ 1 ≠ i₂.val ∧ 1 ≠ u_val then 1
        else if 2 ≠ i₁.val ∧ 2 ≠ i₂.val ∧ 2 ≠ u_val then 2
        else 3
      have hv_props : v_val < 4 ∧ v_val ≠ i₁.val ∧ v_val ≠ i₂.val ∧ v_val ≠ u_val := by
        dsimp [v_val]; split_ifs <;> omega
      let u : Fin M := ⟨u_val, by omega⟩
      let v : Fin M := ⟨v_val, by omega⟩
      have huv_ne : u ≠ v := fun h => hv_props.2.2.2 (Fin.mk.inj h).symm
      let a₀ : ℝ × ℝ := Q[u.val]'u.isLt
      let b₀ : ℝ × ℝ := Q[v.val]'v.isLt
      have hab_ne : a₀ ≠ b₀ := hNodup u v huv_ne
      let d : ℝ × ℝ := b₀ - a₀
      have hd_ne : d ≠ 0 := sub_ne_zero.mpr hab_ne.symm
      let δ₂ : ℝ := d.1 ^ 2 + d.2 ^ 2
      have hδ₂_pos : 0 < δ₂ := by
        by_contra hle
        have h1 : d.1 = 0 := by dsimp [δ₂] at hle; nlinarith [sq_nonneg d.1, sq_nonneg d.2]
        have h2 : d.2 = 0 := by dsimp [δ₂] at hle; nlinarith [sq_nonneg d.1, sq_nonneg d.2]
        exact hd_ne (Prod.ext h1 h2)
      have hδ₂_ne : δ₂ ≠ 0 := ne_of_gt hδ₂_pos
      have ha₀_1 : a₀ ∈ Q.take i₁.val ++ Q.drop (i₁.val + 1) :=
        hMemDel i₁ u (fun h => hu_props.2.1 (congrArg Fin.val h))
      have hb₀_1 : b₀ ∈ Q.take i₁.val ++ Q.drop (i₁.val + 1) :=
        hMemDel i₁ v (fun h => hv_props.2.1 (congrArg Fin.val h))
      have ha₀_2 : a₀ ∈ Q.take i₂.val ++ Q.drop (i₂.val + 1) :=
        hMemDel i₂ u (fun h => hu_props.2.2 (congrArg Fin.val h))
      have hb₀_2 : b₀ ∈ Q.take i₂.val ++ Q.drop (i₂.val + 1) :=
        hMemDel i₂ v (fun h => hv_props.2.2.1 (congrArg Fin.val h))
      have hAllCol : ∀ k : Fin M, det2D d (Q[k.val]'k.isLt - a₀) = 0 := by
        intro k
        by_cases hk1 : k = i₁
        · have hk2 : k ≠ i₂ := fun h => hne (hk1.symm.trans h)
          have hmem : Q[k.val]'k.isLt ∈ Q.take i₂.val ++ Q.drop (i₂.val + 1) := hMemDel i₂ k hk2
          by_contra hnz
          exact hNC₂ ⟨a₀, ha₀_2, b₀, hb₀_2, Q[k.val]'k.isLt, hmem, hnz⟩
        · have hmem : Q[k.val]'k.isLt ∈ Q.take i₁.val ++ Q.drop (i₁.val + 1) := hMemDel i₁ k hk1
          by_contra hnz
          exact hNC₁ ⟨a₀, ha₀_1, b₀, hb₀_1, Q[k.val]'k.isLt, hmem, hnz⟩
      let t_fn : (ℝ × ℝ) → ℝ := fun q => (d.1 * (q.1 - a₀.1) + d.2 * (q.2 - a₀.2)) / δ₂
      have hParam : ∀ k : Fin M, Q[k.val]'k.isLt = a₀ + (t_fn (Q[k.val]'k.isLt)) • d := by
        intro k
        have hdet := hAllCol k
        dsimp [det2D] at hdet
        ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, t_fn]
          refine mul_right_cancel₀ hδ₂_ne ?_
          rw [add_mul, mul_right_comm _ d.1 δ₂, div_mul_cancel₀ _ hδ₂_ne]
          dsimp [δ₂]; linear_combination -d.2 * hdet
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, t_fn]
          refine mul_right_cancel₀ hδ₂_ne ?_
          rw [add_mul, mul_right_comm _ d.2 δ₂, div_mul_cancel₀ _ hδ₂_ne]
          dsimp [δ₂]; linear_combination d.1 * hdet
      let s_fn : ℕ → ℝ := fun k =>
        t_fn (Q[k % M]'(Nat.mod_lt _ hM0)) * det2D d (p_int - a₀)
      have hs_step : ∀ k : ℕ, k < M → s_fn k < s_fn (k + 1) := by
        intro k hk
        have hpos := hp_int_pos ⟨k, hk⟩
        have hqk_eq : Q[k % M]'(Nat.mod_lt _ hM0) = Q[k]'hk :=
          hGetCongr Q _ _ (Nat.mod_eq_of_lt hk)
        have hp0 := hParam ⟨k, hk⟩
        have hp1 := hParam ⟨(k + 1) % M, Nat.mod_lt _ hM0⟩
        have hId : det2D (Q[(k + 1) % M]'(Nat.mod_lt _ hM0) - Q[k]'hk) (p_int - Q[k]'hk) =
            s_fn (k + 1) - s_fn k := by
          dsimp only [s_fn]
          rw [hqk_eq]
          conv_lhs => rw [hp0, hp1]
          simp only [det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
        linarith
      have hs_mono : ∀ r : ℕ, r ≤ M - 1 → s_fn 0 ≤ s_fn r := by
        intro r
        induction r with
        | zero => intro _; exact le_rfl
        | succ r ih =>
          intro hr
          exact le_of_lt (lt_of_le_of_lt (ih (by omega)) (hs_step r (by omega)))
      have h0_le : s_fn 0 ≤ s_fn (M - 1) := hs_mono (M - 1) le_rfl
      have hlast_lt : s_fn (M - 1) < s_fn M := by
        simpa [show M - 1 + 1 = M by omega] using hs_step (M - 1) (by omega)
      have hsM_eq : s_fn M = s_fn 0 := by
        dsimp only [s_fn]
        rw [hGetCongr Q (Nat.mod_lt M hM0) (Nat.mod_lt 0 hM0)
          ((Nat.mod_self M).trans (Nat.zero_mod M).symm)]
      linarith
  obtain ⟨i, hi_or, hNC⟩ := hSelect
  refine ⟨i, hi_or, ?_⟩
  dsimp only
  let Q_sub : List (ℝ × ℝ) := Q.take i.val ++ Q.drop (i.val + 1)
  let i_prev : ℕ := (i.val + M - 1) % M
  let i_next : ℕ := (i.val + 1) % M
  let i_next2 : ℕ := (i_next + 1) % M
  let i_prev2 : ℕ := (i_prev + M - 1) % M
  have hi_prev_lt : i_prev < M := Nat.mod_lt _ hM0
  have hi_next_lt : i_next < M := Nat.mod_lt _ hM0
  have hi_next2_lt : i_next2 < M := Nat.mod_lt _ hM0
  have hi_prev2_lt : i_prev2 < M := Nat.mod_lt _ hM0
  let q_prev : ℝ × ℝ := Q[i_prev]'hi_prev_lt
  let q_cur : ℝ × ℝ := Q[i.val]'i.isLt
  let q_next : ℝ × ℝ := Q[i_next]'hi_next_lt
  let q_next2 : ℝ × ℝ := Q[i_next2]'hi_next2_lt
  let q_prev2 : ℝ × ℝ := Q[i_prev2]'hi_prev2_lt
  let C : Set (ℝ × ℝ) := convexHull ℝ {q : ℝ × ℝ | q ∈ Q}
  let C_sub : Set (ℝ × ℝ) := convexHull ℝ {q : ℝ × ℝ | q ∈ Q_sub}
  have hi_prev_eq : i_prev = if i.val = 0 then M - 1 else i.val - 1 :=
    hPrevMod1 (by omega) i.isLt
  have hi_next_eq : i_next = if i.val + 1 = M then 0 else i.val + 1 :=
    hStepMod1 (by omega) i.isLt
  have hi_next2_eq : i_next2 = if i_next + 1 = M then 0 else i_next + 1 :=
    hStepMod1 (by omega) hi_next_lt
  have hi_prev2_eq : i_prev2 = if i_prev = 0 then M - 1 else i_prev - 1 :=
    hPrevMod1 (by omega) hi_prev_lt
  have hIdx :
      (i_prev + 1) % M = i.val ∧
      (i_prev + 2) % M = i_next ∧
      (i_prev2 + 1) % M = i_prev ∧
      (i_prev2 + 2) % M = i.val ∧
      (i.val + 2) % M = i_next2 ∧
      i_prev ≠ i.val ∧ i.val ≠ i_next ∧ i_prev ≠ i_next ∧
      i_next2 ≠ i_prev ∧ i_next2 ≠ i.val ∧ i_next2 ≠ i_next ∧
      i_prev2 ≠ i_prev ∧ i_prev2 ≠ i.val ∧ i_prev2 ≠ i_next := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hStepMod1 (by omega) hi_prev_lt, hi_prev_eq]; split_ifs <;> omega
    · rw [hStepMod2 (by omega) hi_prev_lt, hi_prev_eq, hi_next_eq]
      split_ifs <;> omega
    · rw [hStepMod1 (by omega) hi_prev2_lt, hi_prev2_eq, hi_prev_eq]
      split_ifs <;> omega
    · rw [hStepMod2 (by omega) hi_prev2_lt, hi_prev2_eq, hi_prev_eq]
      split_ifs <;> omega
    · rw [hStepMod2 (by omega) i.isLt, hi_next2_eq, hi_next_eq]; split_ifs <;> omega
    · rw [hi_prev_eq]; split_ifs <;> omega
    · rw [hi_next_eq]; split_ifs <;> omega
    · rw [hi_prev_eq, hi_next_eq]; split_ifs <;> omega
    · rw [hi_next2_eq, hi_next_eq, hi_prev_eq]; split_ifs <;> omega
    · rw [hi_next2_eq, hi_next_eq]; split_ifs <;> omega
    · rw [hi_next2_eq, hi_next_eq]; split_ifs <;> omega
    · rw [hi_prev2_eq, hi_prev_eq]; split_ifs <;> omega
    · rw [hi_prev2_eq, hi_prev_eq]; split_ifs <;> omega
    · rw [hi_prev2_eq, hi_prev_eq, hi_next_eq]; split_ifs <;> omega
  have hDelBridge :
      (q_prev ∈ Q_sub ∧ q_next ∈ Q_sub ∧
        (∀ q ∈ Q_sub, ∃ r : Fin M, r ≠ i ∧ q = Q[r.val]'r.isLt) ∧
        {q : ℝ × ℝ | q ∈ Q} = insert q_cur {q : ℝ × ℝ | q ∈ Q_sub}) ∧
      (segment ℝ q_prev q_next = segment ℝ q_prev q_cur ∪ segment ℝ q_cur q_next →
        polyEdgeSet2D Q_sub = polyEdgeSet2D Q) ∧
      (segment ℝ q_prev q_next ∩ segment ℝ q_next q_next2 ⊆ {q_next} →
        segment ℝ q_prev2 q_prev ∩ segment ℝ q_prev q_next ⊆ {q_prev} →
        (∀ j : Fin M,
          j.val ≠ i_prev2 → j.val ≠ i_prev → j.val ≠ i.val → j.val ≠ i_next →
          Disjoint (segment ℝ q_prev q_next)
            (segment ℝ (Q[j.val]'j.isLt) (Q[(j.val + 1) % M]'(Nat.mod_lt _ hM0)))) →
        IsSimplePoly2D Q_sub) ∧
      (∀ p : ℝ × ℝ,
        (∀ k : Fin Q_sub.length,
          0 ≤ det2D
            (Q_sub[(k.val + 1) % Q_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) -
              Q_sub[k.val]'k.isLt)
            (p - Q_sub[k.val]'k.isLt)) ↔
        (0 ≤ det2D (q_next - q_prev) (p - q_prev) ∧
         ∀ j : Fin M, j.val ≠ i_prev → j.val ≠ i.val →
           0 ≤ det2D (Q[(j.val + 1) % M]'(Nat.mod_lt _ hM0) - Q[j.val]'j.isLt)
                     (p - Q[j.val]'j.isLt))) ∧
      (∀ p : ℝ × ℝ,
        (∀ k : Fin Q_sub.length,
          0 < det2D
            (Q_sub[(k.val + 1) % Q_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) -
              Q_sub[k.val]'k.isLt)
            (p - Q_sub[k.val]'k.isLt)) ↔
        (0 < det2D (q_next - q_prev) (p - q_prev) ∧
         ∀ j : Fin M, j.val ≠ i_prev → j.val ≠ i.val →
           0 < det2D (Q[(j.val + 1) % M]'(Nat.mod_lt _ hM0) - Q[j.val]'j.isLt)
                     (p - Q[j.val]'j.isLt))) ∧
      (∀ x : ℝ × ℝ,
        wRay Q x = wRay Q_sub x + edgeCrossInt q_prev q_cur x +
          edgeCrossInt q_cur q_next x - edgeCrossInt q_prev q_next x) := by
    let M' : ℕ := M - 1
    have hLenSub : Q_sub.length = M' := by
      simp [Q_sub, M', M, List.length_take, List.length_drop]; omega
    have hSubPos : 0 < Q_sub.length := by omega
    let skipIdx : ℕ → ℕ := fun k => if k < i.val then k else k + 1
    let invIdx : ℕ → ℕ := fun r => if r < i.val then r else r - 1
    have hSkipLt : ∀ k < Q_sub.length, skipIdx k < M := by
      intro k hk; dsimp [skipIdx]; split_ifs <;> omega
    have hSkipNeI : ∀ k : ℕ, skipIdx k ≠ i.val := by
      intro k; dsimp [skipIdx]; split_ifs <;> omega
    have hSkipInj : ∀ a b : ℕ, skipIdx a = skipIdx b → a = b := by
      intro a b hab; dsimp [skipIdx] at hab; split_ifs at hab <;> omega
    have hSubGet : ∀ (k : ℕ) (hk : k < Q_sub.length),
        Q_sub[k]'hk = Q[skipIdx k]'(hSkipLt k hk) := by
      intro k hk
      have htake_len : (Q.take i.val).length = i.val := by
        simp [List.length_take, M]
      by_cases hki : k < i.val
      · have hk_take : k < (Q.take i.val).length := by omega
        dsimp [Q_sub]
        rw [List.getElem_append_left hk_take, List.getElem_take]
        exact hGetCongr Q _ _ (by dsimp [skipIdx]; simp [hki])
      · have hk_ge : (Q.take i.val).length ≤ k := by omega
        dsimp [Q_sub]
        rw [List.getElem_append_right hk_ge, List.getElem_drop]
        exact hGetCongr Q _ _ (by dsimp [skipIdx]; simp [hki]; omega)
    let k_new_val : ℕ := if i.val = 0 then M - 2 else i.val - 1
    have hk_new_lt : k_new_val < Q_sub.length := by
      dsimp [k_new_val]; split_ifs <;> omega
    have hSkipKnew0 : skipIdx k_new_val = i_prev := by
      rw [hi_prev_eq]; dsimp [skipIdx, k_new_val]; split_ifs <;> omega
    have hSkipKnew1 : skipIdx ((k_new_val + 1) % Q_sub.length) = i_next := by
      rw [hStepMod1 (by omega) hk_new_lt, hi_next_eq]
      dsimp [skipIdx, k_new_val]; split_ifs <;> omega
    have hOtherSkip : ∀ (kv : ℕ) (hkv : kv < Q_sub.length), kv ≠ k_new_val →
        skipIdx kv ≠ i_prev ∧ skipIdx kv ≠ i.val ∧
        skipIdx ((kv + 1) % Q_sub.length) = (skipIdx kv + 1) % M := by
      intro kv hkv hne_k
      refine ⟨?_, hSkipNeI kv, ?_⟩
      · rw [hi_prev_eq]; dsimp [skipIdx, k_new_val] at hne_k ⊢; split_ifs at hne_k ⊢ <;> omega
      · rw [hStepMod1 (by omega) hkv, hStepMod1 (by omega) (hSkipLt kv hkv)]
        dsimp [skipIdx, k_new_val] at hne_k ⊢; split_ifs at hne_k ⊢ <;> omega
    have hInvProps : ∀ (jv : ℕ), jv < M → jv ≠ i_prev → jv ≠ i.val →
        invIdx jv < Q_sub.length ∧ invIdx jv ≠ k_new_val ∧ skipIdx (invIdx jv) = jv := by
      intro jv hjv h1 h2
      rw [hi_prev_eq] at h1
      refine ⟨?_, ?_, ?_⟩
      · dsimp [invIdx]; split_ifs <;> omega
      · dsimp [invIdx, k_new_val] at h1 ⊢; split_ifs at h1 ⊢ <;> omega
      · dsimp [skipIdx, invIdx]; split_ifs <;> omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · exact hMemDel i ⟨i_prev, hi_prev_lt⟩ (fun h => hIdx.2.2.2.2.2.1 (congrArg Fin.val h))
      · exact hMemDel i ⟨i_next, hi_next_lt⟩ (fun h => hIdx.2.2.2.2.2.2.1.symm (congrArg Fin.val h))
      · intro q hq
        rcases List.mem_iff_getElem.mp hq with ⟨kv, hkv, rfl⟩
        exact ⟨⟨skipIdx kv, hSkipLt kv hkv⟩,
          fun h => hSkipNeI kv (congrArg Fin.val h), hSubGet kv hkv⟩
      · ext q
        simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
        constructor
        · intro hq
          rcases List.mem_iff_getElem.mp hq with ⟨rv, hrv, rfl⟩
          by_cases hri : rv = i.val
          · exact Or.inl (hGetCongr Q hrv i.isLt hri)
          · exact Or.inr (hMemDel i ⟨rv, hrv⟩ (fun h => hri (congrArg Fin.val h)))
        · rintro (rfl | hq)
          · exact List.getElem_mem _
          · rcases List.mem_iff_getElem.mp hq with ⟨kv, hkv, rfl⟩
            rw [hSubGet kv hkv]
            exact List.getElem_mem _
    · intro hSegUnion
      ext p
      simp only [polyEdgeSet2D, Set.mem_iUnion]
      constructor
      · rintro ⟨k, hp⟩
        by_cases hk : k.val = k_new_val
        · have h0 : Q_sub[k.val]'k.isLt = q_prev :=
            (hSubGet k.val k.isLt).trans (hGetCongr Q _ _ (hk ▸ hSkipKnew0))
          have h1 : Q_sub[(k.val + 1) % Q_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
              q_next :=
            (hSubGet _ (Nat.mod_lt _ hSubPos)).trans
              (hGetCongr Q _ _ (by rw [hk]; exact hSkipKnew1))
          rw [h0, h1, hSegUnion] at hp
          rcases hp with hp1 | hp2
          · refine ⟨⟨i_prev, hi_prev_lt⟩, ?_⟩
            rwa [hGetCongr Q _ i.isLt hIdx.1]
          · exact ⟨i, hp2⟩
        · obtain ⟨_, _, hNext⟩ := hOtherSkip k.val k.isLt hk
          refine ⟨⟨skipIdx k.val, hSkipLt k.val k.isLt⟩, ?_⟩
          rwa [hSubGet k.val k.isLt, hSubGet _ (Nat.mod_lt _ hSubPos), hGetCongr Q _ _ hNext] at hp
      · rintro ⟨j, hp⟩
        by_cases hj1 : j.val = i_prev
        · refine ⟨⟨k_new_val, hk_new_lt⟩, ?_⟩
          have hp' : p ∈ segment ℝ q_prev q_cur := by
            rwa [hGetCongr Q j.isLt hi_prev_lt hj1,
              hGetCongr Q (Nat.mod_lt (j.val + 1) hM0) i.isLt (by rw [hj1]; exact hIdx.1)] at hp
          have h0 : Q_sub[k_new_val]'hk_new_lt = q_prev :=
            (hSubGet k_new_val hk_new_lt).trans (hGetCongr Q _ _ hSkipKnew0)
          have h1 : Q_sub[(k_new_val + 1) % Q_sub.length]'(Nat.mod_lt _ hSubPos) = q_next :=
            (hSubGet _ (Nat.mod_lt _ hSubPos)).trans (hGetCongr Q _ _ hSkipKnew1)
          rw [h0, h1, hSegUnion]
          exact Or.inl hp'
        · by_cases hj2 : j.val = i.val
          · refine ⟨⟨k_new_val, hk_new_lt⟩, ?_⟩
            have hp' : p ∈ segment ℝ q_cur q_next := by
              rwa [hGetCongr Q j.isLt i.isLt hj2,
                hGetCongr Q (Nat.mod_lt (j.val + 1) hM0) hi_next_lt (by rw [hj2])] at hp
            have h0 : Q_sub[k_new_val]'hk_new_lt = q_prev :=
              (hSubGet k_new_val hk_new_lt).trans (hGetCongr Q _ _ hSkipKnew0)
            have h1 : Q_sub[(k_new_val + 1) % Q_sub.length]'(Nat.mod_lt _ hSubPos) = q_next :=
              (hSubGet _ (Nat.mod_lt _ hSubPos)).trans (hGetCongr Q _ _ hSkipKnew1)
            rw [h0, h1, hSegUnion]
            exact Or.inr hp'
          · obtain ⟨hinv_lt, hinv_ne, hskip_inv⟩ := hInvProps j.val j.isLt hj1 hj2
            obtain ⟨_, _, hNext⟩ := hOtherSkip (invIdx j.val) hinv_lt hinv_ne
            refine ⟨⟨invIdx j.val, hinv_lt⟩, ?_⟩
            rw [hSubGet (invIdx j.val) hinv_lt, hSubGet _ (Nat.mod_lt _ hSubPos),
              hGetCongr Q _ j.isLt hskip_inv,
              hGetCongr Q _ (Nat.mod_lt (j.val + 1) hM0) (hNext.trans (by rw [hskip_inv]))]
            exact hp
    · intro hIntNext hIntPrev hDisjOther
      have hSubEdgeEq : ∀ (kv : ℕ) (hkv : kv < Q_sub.length),
          (kv = k_new_val →
            Q_sub[kv]'hkv = q_prev ∧
            Q_sub[(kv + 1) % Q_sub.length]'(Nat.mod_lt _ hSubPos) = q_next) ∧
          (kv ≠ k_new_val →
            Q_sub[kv]'hkv = Q[skipIdx kv]'(hSkipLt kv hkv) ∧
            Q_sub[(kv + 1) % Q_sub.length]'(Nat.mod_lt _ hSubPos) =
              Q[(skipIdx kv + 1) % M]'(Nat.mod_lt _ hM0)) := by
        intro kv hkv
        refine ⟨fun heq => ?_, fun hne_k => ?_⟩
        · exact ⟨(hSubGet kv hkv).trans (hGetCongr Q _ _ (heq ▸ hSkipKnew0)),
            (hSubGet _ (Nat.mod_lt _ hSubPos)).trans
              (hGetCongr Q _ _ (by rw [heq]; exact hSkipKnew1))⟩
        · obtain ⟨_, _, hNext⟩ := hOtherSkip kv hkv hne_k
          exact ⟨hSubGet kv hkv,
            (hSubGet _ (Nat.mod_lt _ hSubPos)).trans (hGetCongr Q _ _ hNext)⟩
      refine ⟨by omega, ?_, ?_, ?_⟩
      · intro k
        by_cases hk : k.val = k_new_val
        · obtain ⟨h0, h1⟩ := (hSubEdgeEq k.val k.isLt).1 hk
          rw [h0, h1]
          exact hNodup ⟨i_prev, hi_prev_lt⟩ ⟨i_next, hi_next_lt⟩
            (fun h => hIdx.2.2.2.2.2.2.2.1 (congrArg Fin.val h))
        · obtain ⟨h0, h1⟩ := (hSubEdgeEq k.val k.isLt).2 hk
          rw [h0, h1]
          exact hSimple.2.1 ⟨skipIdx k.val, hSkipLt k.val k.isLt⟩
      · intro k
        let kv : ℕ := k.val
        let kv1 : ℕ := (kv + 1) % Q_sub.length
        have hkv1_lt : kv1 < Q_sub.length := Nat.mod_lt _ hSubPos
        have hkv2_eq : (kv + 2) % Q_sub.length = (kv1 + 1) % Q_sub.length := by
          dsimp [kv1]
          rw [hStepMod2 (by omega) k.isLt,
            hStepMod1 (by omega) (Nat.mod_lt (kv + 1) hSubPos),
            hStepMod1 (by omega) k.isLt]
          split_ifs <;> omega
        rw [hGetCongr Q_sub (Nat.mod_lt (k.val + 2) hSubPos) (Nat.mod_lt (kv1 + 1) hSubPos) hkv2_eq]
        by_cases hk0 : kv = k_new_val
        · have hk1_ne : kv1 ≠ k_new_val := by
            dsimp [kv1]; rw [hStepMod1 (by omega) k.isLt]; split_ifs <;> omega
          obtain ⟨ha0, ha1⟩ := (hSubEdgeEq kv k.isLt).1 hk0
          obtain ⟨_, hb1⟩ := (hSubEdgeEq kv1 hkv1_lt).2 hk1_ne
          have hjb : skipIdx kv1 = i_next := by
            dsimp [kv1]; rw [hk0]; exact hSkipKnew1
          have hb1' : Q_sub[(kv1 + 1) % Q_sub.length]'(Nat.mod_lt _ hSubPos) = q_next2 :=
            hb1.trans (hGetCongr Q _ hi_next2_lt (by rw [hjb]))
          change segment ℝ (Q_sub[kv]'k.isLt) (Q_sub[kv1]'hkv1_lt) ∩
            segment ℝ (Q_sub[kv1]'hkv1_lt)
              (Q_sub[(kv1 + 1) % Q_sub.length]'(Nat.mod_lt _ hSubPos)) ⊆ {Q_sub[kv1]'hkv1_lt}
          rw [ha0, ha1, hb1']
          exact hIntNext
        · by_cases hk1 : kv1 = k_new_val
          · obtain ⟨ha0, _⟩ := (hSubEdgeEq kv k.isLt).2 hk0
            obtain ⟨hb0, hb1⟩ := (hSubEdgeEq kv1 hkv1_lt).1 hk1
            have hja : skipIdx kv = i_prev2 := by
              dsimp [kv1] at hk1
              rw [hStepMod1 (by omega) k.isLt] at hk1
              rw [hi_prev2_eq, hi_prev_eq]
              dsimp [skipIdx, k_new_val] at hk1 ⊢
              split_ifs at hk1 ⊢ <;> omega
            have ha0' : Q_sub[kv]'k.isLt = q_prev2 :=
              ha0.trans (hGetCongr Q _ hi_prev2_lt hja)
            change segment ℝ (Q_sub[kv]'k.isLt) (Q_sub[kv1]'hkv1_lt) ∩
              segment ℝ (Q_sub[kv1]'hkv1_lt)
                (Q_sub[(kv1 + 1) % Q_sub.length]'(Nat.mod_lt _ hSubPos)) ⊆ {Q_sub[kv1]'hkv1_lt}
            rw [ha0', hb0, hb1]
            exact hIntPrev
          · obtain ⟨ha0, ha1⟩ := (hSubEdgeEq kv k.isLt).2 hk0
            obtain ⟨_, hb1⟩ := (hSubEdgeEq kv1 hkv1_lt).2 hk1
            obtain ⟨_, _, hNext0⟩ := hOtherSkip kv k.isLt hk0
            have hsk_lt : skipIdx kv < M := hSkipLt kv k.isLt
            have hjb2 : (skipIdx kv1 + 1) % M = (skipIdx kv + 2) % M := by
              change (skipIdx ((kv + 1) % Q_sub.length) + 1) % M = (skipIdx kv + 2) % M
              rw [hNext0, hStepMod1 (by omega) (Nat.mod_lt _ hM0),
                hStepMod1 (by omega) hsk_lt,
                hStepMod2 (by omega) hsk_lt]
              split_ifs <;> omega
            have hb1' : Q_sub[(kv1 + 1) % Q_sub.length]'(Nat.mod_lt _ hSubPos) =
                Q[(skipIdx kv + 2) % M]'(Nat.mod_lt _ hM0) :=
              hb1.trans (hGetCongr Q _ _ hjb2)
            change segment ℝ (Q_sub[kv]'k.isLt) (Q_sub[kv1]'hkv1_lt) ∩
              segment ℝ (Q_sub[kv1]'hkv1_lt)
                (Q_sub[(kv1 + 1) % Q_sub.length]'(Nat.mod_lt _ hSubPos)) ⊆ {Q_sub[kv1]'hkv1_lt}
            rw [ha0, ha1, hb1']
            exact hSimple.2.2.1 ⟨skipIdx kv, hsk_lt⟩
      · intro a b hab hab1 hba1
        by_cases ha : a.val = k_new_val
        · have hb_ne : b.val ≠ k_new_val := fun h => hab (ha.trans h.symm)
          obtain ⟨ha0, ha1⟩ := (hSubEdgeEq a.val a.isLt).1 ha
          obtain ⟨hb0, hb1⟩ := (hSubEdgeEq b.val b.isLt).2 hb_ne
          obtain ⟨hjb_ip, hjb_i, _⟩ := hOtherSkip b.val b.isLt hb_ne
          have hjb_ip2 : skipIdx b.val ≠ i_prev2 := by
            rw [ha, hStepMod1 (by omega) b.isLt] at hba1
            rw [hi_prev2_eq, hi_prev_eq]
            dsimp [skipIdx, k_new_val] at hb_ne hba1 ⊢
            split_ifs at hb_ne hba1 ⊢ <;> omega
          have hjb_in : skipIdx b.val ≠ i_next := by
            rw [ha, hStepMod1 (by omega) hk_new_lt] at hab1
            rw [hi_next_eq]
            dsimp [skipIdx, k_new_val] at hb_ne hab1 ⊢
            split_ifs at hb_ne hab1 ⊢ <;> omega
          rw [ha0, ha1, hb0, hb1]
          exact hDisjOther ⟨skipIdx b.val, hSkipLt b.val b.isLt⟩ hjb_ip2 hjb_ip hjb_i hjb_in
        · by_cases hb : b.val = k_new_val
          · obtain ⟨ha0, ha1⟩ := (hSubEdgeEq a.val a.isLt).2 ha
            obtain ⟨hb0, hb1⟩ := (hSubEdgeEq b.val b.isLt).1 hb
            obtain ⟨hja_ip, hja_i, _⟩ := hOtherSkip a.val a.isLt ha
            have hja_ip2 : skipIdx a.val ≠ i_prev2 := by
              rw [hb, hStepMod1 (by omega) a.isLt] at hab1
              rw [hi_prev2_eq, hi_prev_eq]
              dsimp [skipIdx, k_new_val] at ha hab1 ⊢
              split_ifs at ha hab1 ⊢ <;> omega
            have hja_in : skipIdx a.val ≠ i_next := by
              rw [hb, hStepMod1 (by omega) hk_new_lt] at hba1
              rw [hi_next_eq]
              dsimp [skipIdx, k_new_val] at ha hba1 ⊢
              split_ifs at ha hba1 ⊢ <;> omega
            rw [ha0, ha1, hb0, hb1]
            exact (hDisjOther ⟨skipIdx a.val, hSkipLt a.val a.isLt⟩
              hja_ip2 hja_ip hja_i hja_in).symm
          · obtain ⟨ha0, ha1⟩ := (hSubEdgeEq a.val a.isLt).2 ha
            obtain ⟨hb0, hb1⟩ := (hSubEdgeEq b.val b.isLt).2 hb
            obtain ⟨_, _, hNextA⟩ := hOtherSkip a.val a.isLt ha
            obtain ⟨_, _, hNextB⟩ := hOtherSkip b.val b.isLt hb
            rw [ha0, ha1, hb0, hb1]
            exact hSimple.2.2.2 ⟨skipIdx a.val, hSkipLt a.val a.isLt⟩
              ⟨skipIdx b.val, hSkipLt b.val b.isLt⟩
              (fun h => hab (hSkipInj _ _ h))
              (fun h => hab1 (hSkipInj _ _ (hNextA.trans h)))
              (fun h => hba1 (hSkipInj _ _ (hNextB.trans h)))
    · intro p
      constructor
      · intro hAll
        refine ⟨?_, ?_⟩
        · have h := hAll ⟨k_new_val, hk_new_lt⟩
          have h0 : Q_sub[k_new_val]'hk_new_lt = q_prev :=
            (hSubGet k_new_val hk_new_lt).trans (hGetCongr Q _ _ hSkipKnew0)
          have h1 : Q_sub[(k_new_val + 1) % Q_sub.length]'(Nat.mod_lt _ hSubPos) = q_next :=
            (hSubGet _ (Nat.mod_lt _ hSubPos)).trans (hGetCongr Q _ _ hSkipKnew1)
          dsimp at h
          rwa [h0, h1] at h
        · intro j hj1 hj2
          obtain ⟨hinv_lt, hinv_ne, hskip_inv⟩ := hInvProps j.val j.isLt hj1 hj2
          obtain ⟨_, _, hNext⟩ := hOtherSkip (invIdx j.val) hinv_lt hinv_ne
          have h := hAll ⟨invIdx j.val, hinv_lt⟩
          dsimp at h
          rwa [hSubGet (invIdx j.val) hinv_lt, hSubGet _ (Nat.mod_lt _ hSubPos),
            hGetCongr Q _ j.isLt hskip_inv,
            hGetCongr Q _ (Nat.mod_lt (j.val + 1) hM0) (hNext.trans (by rw [hskip_inv]))] at h
      · rintro ⟨hNew, hRest⟩ k
        by_cases hk : k.val = k_new_val
        · have h0 : Q_sub[k.val]'k.isLt = q_prev :=
            (hSubGet k.val k.isLt).trans (hGetCongr Q _ _ (hk ▸ hSkipKnew0))
          have h1 : Q_sub[(k.val + 1) % Q_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
              q_next :=
            (hSubGet _ (Nat.mod_lt _ hSubPos)).trans (hGetCongr Q _ _ (by rw [hk]; exact hSkipKnew1))
          rwa [h0, h1]
        · obtain ⟨h1, h2, hNext⟩ := hOtherSkip k.val k.isLt hk
          rw [hSubGet k.val k.isLt, hSubGet _ (Nat.mod_lt _ hSubPos), hGetCongr Q _ _ hNext]
          exact hRest ⟨skipIdx k.val, hSkipLt k.val k.isLt⟩ h1 h2
    · intro p
      constructor
      · intro hAll
        refine ⟨?_, ?_⟩
        · have h := hAll ⟨k_new_val, hk_new_lt⟩
          have h0 : Q_sub[k_new_val]'hk_new_lt = q_prev :=
            (hSubGet k_new_val hk_new_lt).trans (hGetCongr Q _ _ hSkipKnew0)
          have h1 : Q_sub[(k_new_val + 1) % Q_sub.length]'(Nat.mod_lt _ hSubPos) = q_next :=
            (hSubGet _ (Nat.mod_lt _ hSubPos)).trans (hGetCongr Q _ _ hSkipKnew1)
          dsimp at h
          rwa [h0, h1] at h
        · intro j hj1 hj2
          obtain ⟨hinv_lt, hinv_ne, hskip_inv⟩ := hInvProps j.val j.isLt hj1 hj2
          obtain ⟨_, _, hNext⟩ := hOtherSkip (invIdx j.val) hinv_lt hinv_ne
          have h := hAll ⟨invIdx j.val, hinv_lt⟩
          dsimp at h
          rwa [hSubGet (invIdx j.val) hinv_lt, hSubGet _ (Nat.mod_lt _ hSubPos),
            hGetCongr Q _ j.isLt hskip_inv,
            hGetCongr Q _ (Nat.mod_lt (j.val + 1) hM0) (hNext.trans (by rw [hskip_inv]))] at h
      · rintro ⟨hNew, hRest⟩ k
        by_cases hk : k.val = k_new_val
        · have h0 : Q_sub[k.val]'k.isLt = q_prev :=
            (hSubGet k.val k.isLt).trans (hGetCongr Q _ _ (hk ▸ hSkipKnew0))
          have h1 : Q_sub[(k.val + 1) % Q_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
              q_next :=
            (hSubGet _ (Nat.mod_lt _ hSubPos)).trans (hGetCongr Q _ _ (by rw [hk]; exact hSkipKnew1))
          rwa [h0, h1]
        · obtain ⟨h1, h2, hNext⟩ := hOtherSkip k.val k.isLt hk
          rw [hSubGet k.val k.isLt, hSubGet _ (Nat.mod_lt _ hSubPos), hGetCongr Q _ _ hNext]
          exact hRest ⟨skipIdx k.val, hSkipLt k.val k.isLt⟩ h1 h2
    · intro x
      let k_new : Fin Q_sub.length := ⟨k_new_val, hk_new_lt⟩
      let ipFin : Fin M := ⟨i_prev, hi_prev_lt⟩
      have hip_ne_i : ipFin ≠ i := fun h => hIdx.2.2.2.2.2.1 (congrArg Fin.val h)
      let fQ : Fin M → ℤ := fun j =>
        edgeCrossInt (Q[j.val]'j.isLt) (Q[(j.val + 1) % M]'(Nat.mod_lt _ hM0)) x
      let fSub : Fin Q_sub.length → ℤ := fun k =>
        edgeCrossInt (Q_sub[k.val]'k.isLt)
          (Q_sub[(k.val + 1) % Q_sub.length]'(Nat.mod_lt _ hSubPos)) x
      have hwQ : wRay Q x = ∑ j : Fin M, fQ j := by
        dsimp [wRay, fQ, M]; rw [← Fin.sum_univ_def]
      have hwSub : wRay Q_sub x = ∑ k : Fin Q_sub.length, fSub k := by
        dsimp [wRay, fSub]; rw [← Fin.sum_univ_def]
      have hPeelQ1 : (∑ j : Fin M, fQ j) =
          fQ ipFin + ∑ j ∈ (Finset.univ : Finset (Fin M)).erase ipFin, fQ j :=
        (Finset.add_sum_erase Finset.univ fQ (Finset.mem_univ ipFin)).symm
      have hPeelQ2 : (∑ j ∈ (Finset.univ : Finset (Fin M)).erase ipFin, fQ j) =
          fQ i + ∑ j ∈ ((Finset.univ : Finset (Fin M)).erase ipFin).erase i, fQ j :=
        (Finset.add_sum_erase _ fQ (Finset.mem_erase.mpr ⟨hip_ne_i.symm, Finset.mem_univ i⟩)).symm
      have hPeelSub : (∑ k : Fin Q_sub.length, fSub k) =
          fSub k_new + ∑ k ∈ (Finset.univ : Finset (Fin Q_sub.length)).erase k_new, fSub k :=
        (Finset.add_sum_erase Finset.univ fSub (Finset.mem_univ k_new)).symm
      have hfQ_ip : fQ ipFin = edgeCrossInt q_prev q_cur x := by
        dsimp [fQ, ipFin, q_prev, q_cur]
        rw [hGetCongr Q _ i.isLt hIdx.1]
      have hfQ_i : fQ i = edgeCrossInt q_cur q_next x := rfl
      have hfSub_new : fSub k_new = edgeCrossInt q_prev q_next x := by
        dsimp [fSub, k_new, q_prev, q_next]
        rw [hSubGet k_new_val hk_new_lt,
          hSubGet ((k_new_val + 1) % Q_sub.length) (Nat.mod_lt _ hSubPos),
          hGetCongr Q _ _ hSkipKnew0, hGetCongr Q _ _ hSkipKnew1]
      have hRestEq : (∑ k ∈ (Finset.univ : Finset (Fin Q_sub.length)).erase k_new, fSub k) =
          ∑ j ∈ ((Finset.univ : Finset (Fin M)).erase ipFin).erase i, fQ j := by
        refine Finset.sum_bij (fun k _ => ⟨skipIdx k.val, hSkipLt k.val k.isLt⟩) ?_ ?_ ?_ ?_
        · intro k hk
          have hk_ne : k.val ≠ k_new_val := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
          obtain ⟨h1, h2, _⟩ := hOtherSkip k.val k.isLt hk_ne
          rw [Finset.mem_erase, Finset.mem_erase]
          exact ⟨fun h => h2 (congrArg Fin.val h),
            fun h => h1 (congrArg Fin.val h), Finset.mem_univ _⟩
        · intro k₁ _ k₂ _ hEq
          exact Fin.ext (hSkipInj _ _ (congrArg Fin.val hEq))
        · intro j hj
          have hj_ne_i : j.val ≠ i.val := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
          have hj_ne_ip : j.val ≠ i_prev :=
            fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Fin.ext h)
          obtain ⟨hinv_lt, hinv_ne, hskip_inv⟩ := hInvProps j.val j.isLt hj_ne_ip hj_ne_i
          exact ⟨⟨invIdx j.val, hinv_lt⟩,
            Finset.mem_erase.mpr ⟨fun h => hinv_ne (congrArg Fin.val h), Finset.mem_univ _⟩,
            Fin.ext hskip_inv⟩
        · intro k hk
          have hk_ne : k.val ≠ k_new_val := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
          obtain ⟨_, _, hNext⟩ := hOtherSkip k.val k.isLt hk_ne
          dsimp [fSub, fQ]
          rw [hSubGet k.val k.isLt,
            hSubGet ((k.val + 1) % Q_sub.length) (Nat.mod_lt _ hSubPos),
            hGetCongr Q _ _ hNext]
      rw [hwQ, hwSub, hPeelQ1, hPeelQ2, hPeelSub, hfQ_ip, hfQ_i, hfSub_new, hRestEq]
      omega
  rcases hDelBridge with ⟨⟨hq_prev_sub, hq_next_sub, hSubVerts, hInsertEq⟩,
    hEdgeSetEq, hSimpleSub, hHalfNonnegIff, hHalfPosIff, hwRayDiff⟩
  have hPrevNeNext : q_prev ≠ q_next :=
    hNodup ⟨i_prev, hi_prev_lt⟩ ⟨i_next, hi_next_lt⟩
      (fun h => hIdx.2.2.2.2.2.2.2.1 (congrArg Fin.val h))
  have hPrevNeCur : q_prev ≠ q_cur :=
    hNodup ⟨i_prev, hi_prev_lt⟩ i (fun h => hIdx.2.2.2.2.2.1 (congrArg Fin.val h))
  have hCurNeNext : q_cur ≠ q_next :=
    hNodup i ⟨i_next, hi_next_lt⟩ (fun h => hIdx.2.2.2.2.2.2.1 (congrArg Fin.val h))
  have hq_prev_C : q_prev ∈ C := subset_convexHull ℝ {q : ℝ × ℝ | q ∈ Q} (List.getElem_mem _)
  have hq_cur_C : q_cur ∈ C := subset_convexHull ℝ {q : ℝ × ℝ | q ∈ Q} (List.getElem_mem _)
  have hq_next_C : q_next ∈ C := subset_convexHull ℝ {q : ℝ × ℝ | q ∈ Q} (List.getElem_mem _)
  have hq_next2_C : q_next2 ∈ C := subset_convexHull ℝ {q : ℝ × ℝ | q ∈ Q} (List.getElem_mem _)
  have hq_prev2_C : q_prev2 ∈ C := subset_convexHull ℝ {q : ℝ × ℝ | q ∈ Q} (List.getElem_mem _)
  have hDetNonneg : 0 ≤ det2D (q_cur - q_prev) (q_next - q_prev) := by
    have h := hNonnegQ ⟨i_prev, hi_prev_lt⟩ q_next hq_next_C
    rwa [hGetCongr Q _ i.isLt hIdx.1] at h
  rcases lt_or_eq_of_le hDetNonneg with hDetPos | hDetZero_rev
  · let Δ_ear : ℝ := det2D (q_cur - q_prev) (q_next - q_prev)
    have hΔ_pos : 0 < Δ_ear := hDetPos
    have hΔ_ne : Δ_ear ≠ 0 := ne_of_gt hΔ_pos
    let ell_cur : (ℝ × ℝ) → ℝ := fun p => det2D (q_next - q_cur) (p - q_cur)
    let ell_prev : (ℝ × ℝ) → ℝ := fun p => det2D (q_cur - q_prev) (p - q_prev)
    let ell_new : (ℝ × ℝ) → ℝ := fun p => det2D (q_next - q_prev) (p - q_prev)
    let α_fn : (ℝ × ℝ) → ℝ := fun p => ell_cur p / Δ_ear
    let β_fn : (ℝ × ℝ) → ℝ := fun p => -ell_new p / Δ_ear
    let γ_fn : (ℝ × ℝ) → ℝ := fun p => ell_prev p / Δ_ear
    have hBarySum : ∀ p : ℝ × ℝ, α_fn p + β_fn p + γ_fn p = 1 := by
      intro p
      dsimp only [α_fn, β_fn, γ_fn]
      refine mul_right_cancel₀ hΔ_ne ?_
      rw [add_mul, add_mul, div_mul_cancel₀ _ hΔ_ne, div_mul_cancel₀ _ hΔ_ne,
        div_mul_cancel₀ _ hΔ_ne, one_mul]
      dsimp [ell_cur, ell_new, ell_prev, Δ_ear, det2D]
      ring
    have hBaryComb : ∀ p : ℝ × ℝ,
        α_fn p • q_prev + β_fn p • q_cur + γ_fn p • q_next = p := by
      intro p
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, α_fn, β_fn, γ_fn]
      · refine mul_right_cancel₀ hΔ_ne ?_
        rw [add_mul, add_mul, mul_right_comm _ _ Δ_ear, div_mul_cancel₀ _ hΔ_ne,
          mul_right_comm _ _ Δ_ear, div_mul_cancel₀ _ hΔ_ne,
          mul_right_comm _ _ Δ_ear, div_mul_cancel₀ _ hΔ_ne]
        dsimp [ell_cur, ell_new, ell_prev, Δ_ear, det2D]; ring
      · refine mul_right_cancel₀ hΔ_ne ?_
        rw [add_mul, add_mul, mul_right_comm _ _ Δ_ear, div_mul_cancel₀ _ hΔ_ne,
          mul_right_comm _ _ Δ_ear, div_mul_cancel₀ _ hΔ_ne,
          mul_right_comm _ _ Δ_ear, div_mul_cancel₀ _ hΔ_ne]
        dsimp [ell_cur, ell_new, ell_prev, Δ_ear, det2D]; ring
    have hTriChar : ∀ p : ℝ × ℝ,
        p ∈ triHull2D (q_prev, q_cur, q_next) ↔
          (0 ≤ α_fn p ∧ 0 ≤ β_fn p ∧ 0 ≤ γ_fn p) := by
      intro p
      constructor
      · intro hp
        have hSub : triHull2D (q_prev, q_cur, q_next) ⊆
            {x : ℝ × ℝ | 0 ≤ α_fn x ∧ 0 ≤ β_fn x ∧ 0 ≤ γ_fn x} := by
          refine convexHull_min ?_ ?_
          · rintro x (rfl | rfl | rfl)
            · refine ⟨?_, ?_, ?_⟩
              · have : ell_cur q_prev = Δ_ear := by dsimp [ell_cur, Δ_ear, det2D]; ring
                dsimp [α_fn]; rw [this, div_self hΔ_ne]; norm_num
              · have : ell_new q_prev = 0 := by dsimp [ell_new, det2D]; ring
                dsimp [β_fn]; rw [this]; simp
              · have : ell_prev q_prev = 0 := by dsimp [ell_prev, det2D]; ring
                dsimp [γ_fn]; rw [this]; simp
            · refine ⟨?_, ?_, ?_⟩
              · have : ell_cur q_cur = 0 := by dsimp [ell_cur, det2D]; ring
                dsimp [α_fn]; rw [this]; simp
              · have : -ell_new q_cur = Δ_ear := by dsimp [ell_new, Δ_ear, det2D]; ring
                dsimp [β_fn]; rw [this, div_self hΔ_ne]; norm_num
              · have : ell_prev q_cur = 0 := by dsimp [ell_prev, det2D]; ring
                dsimp [γ_fn]; rw [this]; simp
            · refine ⟨?_, ?_, ?_⟩
              · have : ell_cur q_next = 0 := by dsimp [ell_cur, det2D]; ring
                dsimp [α_fn]; rw [this]; simp
              · have : ell_new q_next = 0 := by dsimp [ell_new, det2D]; ring
                dsimp [β_fn]; rw [this]; simp
              · have : ell_prev q_next = Δ_ear := rfl
                dsimp [γ_fn]; rw [this, div_self hΔ_ne]; norm_num
          · intro x hx y hy a b ha hb hab
            have hα : α_fn (a • x + b • y) = a * α_fn x + b * α_fn y := by
              dsimp [α_fn, ell_cur]
              rw [hDetAff2 q_cur q_next x y a b hab, add_div, mul_div_assoc, mul_div_assoc]
            have hβ : β_fn (a • x + b • y) = a * β_fn x + b * β_fn y := by
              dsimp [β_fn, ell_new]
              rw [hDetAff2 q_prev q_next x y a b hab]
              ring
            have hγ : γ_fn (a • x + b • y) = a * γ_fn x + b * γ_fn y := by
              dsimp [γ_fn, ell_prev]
              rw [hDetAff2 q_prev q_cur x y a b hab, add_div, mul_div_assoc, mul_div_assoc]
            rw [Set.mem_ofPred_eq, hα, hβ, hγ]
            exact ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
              add_nonneg (mul_nonneg ha hx.2.1) (mul_nonneg hb hy.2.1),
              add_nonneg (mul_nonneg ha hx.2.2) (mul_nonneg hb hy.2.2)⟩
        exact hSub hp
      · rintro ⟨hα, hβ, hγ⟩
        let T_set : Set (ℝ × ℝ) := {q_prev, q_cur, q_next}
        have hConvT : Convex ℝ (convexHull ℝ T_set) := convex_convexHull ℝ T_set
        have hq1 : q_prev ∈ convexHull ℝ T_set := subset_convexHull ℝ T_set (by simp [T_set])
        have hq2 : q_cur ∈ convexHull ℝ T_set := subset_convexHull ℝ T_set (by simp [T_set])
        have hq3 : q_next ∈ convexHull ℝ T_set := subset_convexHull ℝ T_set (by simp [T_set])
        have hsum := hBarySum p
        rw [← hBaryComb p]
        change α_fn p • q_prev + β_fn p • q_cur + γ_fn p • q_next ∈ convexHull ℝ T_set
        by_cases hbg : β_fn p + γ_fn p = 0
        · have hb0 : β_fn p = 0 := by linarith
          have hg0 : γ_fn p = 0 := by linarith
          have ha1 : α_fn p = 1 := by linarith
          rw [ha1, hb0, hg0]
          simpa using hq1
        · have hs_pos : 0 < β_fn p + γ_fn p :=
            lt_of_le_of_ne (add_nonneg hβ hγ) (Ne.symm hbg)
          have hs_ne : β_fn p + γ_fn p ≠ 0 := ne_of_gt hs_pos
          let s : ℝ := β_fn p + γ_fn p
          let z : ℝ × ℝ := (β_fn p / s) • q_cur + (γ_fn p / s) • q_next
          have hz : z ∈ convexHull ℝ T_set :=
            hConvT hq2 hq3 (div_nonneg hβ (le_of_lt hs_pos))
              (div_nonneg hγ (le_of_lt hs_pos))
              (by dsimp [s]; rw [← add_div, div_self hs_ne])
          have hEqComb : α_fn p • q_prev + β_fn p • q_cur + γ_fn p • q_next =
              α_fn p • q_prev + s • z := by
            dsimp [z, s]
            ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
              smul_eq_mul]
            · refine mul_right_cancel₀ hs_ne ?_; field_simp; ring
            · refine mul_right_cancel₀ hs_ne ?_; field_simp; ring
          rw [hEqComb]
          exact hConvT hq1 hz hα (le_of_lt hs_pos) (by dsimp [s]; linarith)
    have hTriSubC : triHull2D (q_prev, q_cur, q_next) ⊆ C := by
      refine convexHull_mono ?_
      rintro x (rfl | rfl | rfl) <;> exact List.getElem_mem _
    have hTriEqC : ∀ p : ℝ × ℝ,
        p ∈ triHull2D (q_prev, q_cur, q_next) ↔ (p ∈ C ∧ ell_new p ≤ 0) := by
      intro p
      constructor
      · intro hp
        have hβ := ((hTriChar p).mp hp).2.1
        have hneg : 0 ≤ -ell_new p := by
          have := mul_nonneg hβ (le_of_lt hΔ_pos)
          dsimp [β_fn] at this
          rwa [div_mul_cancel₀ _ hΔ_ne] at this
        exact ⟨hTriSubC hp, by linarith⟩
      · rintro ⟨hpC, hle⟩
        have hcur : 0 ≤ ell_cur p := hNonnegQ i p hpC
        have hprev : 0 ≤ ell_prev p := by
          have h := hNonnegQ ⟨i_prev, hi_prev_lt⟩ p hpC
          dsimp at h
          rwa [hGetCongr Q _ i.isLt hIdx.1] at h
        exact (hTriChar p).mpr ⟨div_nonneg hcur (le_of_lt hΔ_pos),
          div_nonneg (by linarith) (le_of_lt hΔ_pos),
          div_nonneg hprev (le_of_lt hΔ_pos)⟩
    have hSegEqC : ∀ p : ℝ × ℝ,
        p ∈ segment ℝ q_prev q_next ↔ (p ∈ C ∧ ell_new p = 0) := by
      intro p
      constructor
      · rintro ⟨a, b, ha, hb, hab, rfl⟩
        refine ⟨(convex_convexHull ℝ {q : ℝ × ℝ | q ∈ Q}) hq_prev_C hq_next_C ha hb hab, ?_⟩
        dsimp [ell_new]
        rw [hDetAff2 q_prev q_next q_prev q_next a b hab]
        dsimp [det2D]; ring
      · rintro ⟨hpC, hzero⟩
        have hpT : p ∈ triHull2D (q_prev, q_cur, q_next) :=
          (hTriEqC p).mpr ⟨hpC, le_of_eq hzero⟩
        obtain ⟨hα, _, hγ⟩ := (hTriChar p).mp hpT
        have hβ0 : β_fn p = 0 := by dsimp [β_fn]; rw [hzero]; simp
        have hsum := hBarySum p
        refine ⟨α_fn p, γ_fn p, hα, hγ, by linarith, ?_⟩
        have hcomb := hBaryComb p
        rw [hβ0, zero_smul, add_zero] at hcomb
        exact hcomb
    have hHelperNonpos : ∀ s : Fin M,
        s.val ≠ i_prev → s.val ≠ i.val → s.val ≠ i_next →
        ell_new (Q[s.val]'s.isLt) ≤ 0 →
        ell_new (Q[s.val]'s.isLt) = 0 ∧
        ∃ κ : ℝ, 0 < κ ∧ ∀ p : ℝ × ℝ,
          det2D (Q[(s.val + 1) % M]'(Nat.mod_lt _ hM0) - Q[s.val]'s.isLt)
            (p - Q[s.val]'s.isLt) = -κ * ell_new p := by
      intro s hs_ip hs_i hs_in hle_s
      let qs : ℝ × ℝ := Q[s.val]'s.isLt
      let qs1 : ℝ × ℝ := Q[(s.val + 1) % M]'(Nat.mod_lt _ hM0)
      have hqs_C : qs ∈ C := subset_convexHull ℝ {q : ℝ × ℝ | q ∈ Q} (List.getElem_mem _)
      have hqs_T : qs ∈ triHull2D (q_prev, q_cur, q_next) :=
        (hTriEqC qs).mpr ⟨hqs_C, hle_s⟩
      obtain ⟨hαs, hβs, hγs⟩ := (hTriChar qs).mp hqs_T
      have hsum_s := hBarySum qs
      have hcomb_s := hBaryComb qs
      have hγs_pos : 0 < γ_fn qs := by
        rcases eq_or_lt_of_le hγs with hγ0 | hpos
        · exfalso
          have hqs_seg : qs ∈ segment ℝ q_prev q_cur := by
            refine ⟨α_fn qs, β_fn qs, hαs, hβs, by linarith, ?_⟩
            rw [← hγ0, zero_smul, add_zero] at hcomb_s
            exact hcomb_s
          by_cases hs1 : (s.val + 1) % M = i_prev
          · have hs2 : (s.val + 2) % M = i.val := by
              rw [← hIdx.1, hStepMod1 (by omega) hi_prev_lt, ← hs1,
                hStepMod2 (by omega) s.isLt, hStepMod1 (by omega) s.isLt]
              split_ifs <;> omega
            have h := hSimple.2.2.1 s
            rw [hGetCongr Q _ hi_prev_lt hs1, hGetCongr Q _ i.isLt hs2] at h
            have hEq : qs = q_prev :=
              Set.mem_singleton_iff.mp (h ⟨left_mem_segment ℝ _ _, hqs_seg⟩)
            exact hNodup s ⟨i_prev, hi_prev_lt⟩ (fun h' => hs_ip (congrArg Fin.val h')) hEq
          · have hDisj := hSimple.2.2.2 s ⟨i_prev, hi_prev_lt⟩ hs_ip hs1
              (by rw [hIdx.1]; exact hs_i.symm)
            rw [hGetCongr Q _ i.isLt hIdx.1] at hDisj
            exact Set.disjoint_left.mp hDisj (left_mem_segment ℝ _ _) hqs_seg
        · exact hpos
      have hαs_pos : 0 < α_fn qs := by
        rcases eq_or_lt_of_le hαs with hα0 | hpos
        · exfalso
          have hqs_seg : qs ∈ segment ℝ q_cur q_next := by
            refine ⟨β_fn qs, γ_fn qs, hβs, hγs, by linarith, ?_⟩
            rw [← hα0, zero_smul, zero_add] at hcomb_s
            exact hcomb_s
          by_cases hs1 : (s.val + 1) % M = i.val
          · have hs2 : (s.val + 2) % M = i_next := by
              rw [hi_next_eq, hStepMod2 (by omega) s.isLt]
              rw [hStepMod1 (by omega) s.isLt] at hs1
              split_ifs at hs1 ⊢ <;> omega
            have h := hSimple.2.2.1 s
            rw [hGetCongr Q _ i.isLt hs1, hGetCongr Q _ hi_next_lt hs2] at h
            have hEq : qs = q_cur :=
              Set.mem_singleton_iff.mp (h ⟨left_mem_segment ℝ _ _, hqs_seg⟩)
            exact hNodup s i (fun h' => hs_i (congrArg Fin.val h')) hEq
          · have hDisj := hSimple.2.2.2 s i hs_i hs1 hs_in.symm
            exact Set.disjoint_left.mp hDisj (left_mem_segment ℝ _ _) hqs_seg
        · exact hpos
      let ell_s : (ℝ × ℝ) → ℝ := fun p => det2D (qs1 - qs) (p - qs)
      have hells_prev_nonneg : 0 ≤ ell_s q_prev := hNonnegQ s q_prev hq_prev_C
      have hells_cur_nonneg : 0 ≤ ell_s q_cur := hNonnegQ s q_cur hq_cur_C
      have hells_next_nonneg : 0 ≤ ell_s q_next := hNonnegQ s q_next hq_next_C
      have hells_qs : ell_s qs = 0 := by dsimp [ell_s, det2D]; ring
      have hells_comb : ell_s qs =
          α_fn qs * ell_s q_prev + β_fn qs * ell_s q_cur + γ_fn qs * ell_s q_next := by
        conv_lhs => rw [← hcomb_s]
        exact hDetAff3 qs qs1 q_prev q_cur q_next (α_fn qs) (β_fn qs) (γ_fn qs) hsum_s
      have hprod1 : 0 ≤ α_fn qs * ell_s q_prev := mul_nonneg hαs hells_prev_nonneg
      have hprod2 : 0 ≤ β_fn qs * ell_s q_cur := mul_nonneg hβs hells_cur_nonneg
      have hprod3 : 0 ≤ γ_fn qs * ell_s q_next := mul_nonneg hγs hells_next_nonneg
      have hells_prev_zero : ell_s q_prev = 0 := by
        have h0 : α_fn qs * ell_s q_prev = 0 := by linarith
        rcases mul_eq_zero.mp h0 with ha | hb
        · linarith
        · exact hb
      have hells_next_zero : ell_s q_next = 0 := by
        have h0 : γ_fn qs * ell_s q_next = 0 := by linarith
        rcases mul_eq_zero.mp h0 with ha | hb
        · linarith
        · exact hb
      have hβ_prod_zero : β_fn qs * ell_s q_cur = 0 := by linarith
      let vs : ℝ × ℝ := qs1 - qs
      let u : ℝ × ℝ := q_next - q_prev
      have hvs_ne : vs ≠ 0 := sub_ne_zero.mpr (hSimple.2.1 s).symm
      have hu_ne : u ≠ 0 := sub_ne_zero.mpr hPrevNeNext.symm
      have hdet_vsu : det2D vs u = 0 := by
        have : det2D vs u = ell_s q_next - ell_s q_prev := by
          dsimp [vs, u, ell_s, det2D]; ring
        rw [this, hells_next_zero, hells_prev_zero, sub_self]
      obtain ⟨c_s, hcs_nz_imp, hvs_eq⟩ := hColVec vs u hu_ne hdet_vsu
      have hcs_ne : c_s ≠ 0 := hcs_nz_imp hvs_ne
      let κ : ℝ := -c_s
      have hκ_ne : κ ≠ 0 := neg_ne_zero.mpr hcs_ne
      have hells_eq : ∀ p : ℝ × ℝ, ell_s p = -κ * ell_new p := by
        intro p
        calc ell_s p = ell_s p - ell_s q_prev := by rw [hells_prev_zero, sub_zero]
          _ = det2D vs (p - q_prev) := by dsimp [ell_s, vs, det2D]; ring
          _ = -κ * ell_new p := by
            rw [hvs_eq]
            dsimp [κ, ell_new, u, det2D]
            ring
      have hκ_pos : 0 < κ := by
        have hcur_eq := hells_eq q_cur
        have hnew_cur : ell_new q_cur = -Δ_ear := by dsimp [ell_new, Δ_ear, det2D]; ring
        rw [hnew_cur] at hcur_eq
        have hprod_nonneg : 0 ≤ κ * Δ_ear := by linarith [hells_cur_nonneg]
        have hκ_nonneg : 0 ≤ κ := nonneg_of_mul_nonneg_left hprod_nonneg hΔ_pos
        exact lt_of_le_of_ne hκ_nonneg hκ_ne.symm
      have hells_cur_pos : 0 < ell_s q_cur := by
        have hcur_eq := hells_eq q_cur
        have hnew_cur : ell_new q_cur = -Δ_ear := by dsimp [ell_new, Δ_ear, det2D]; ring
        rw [hnew_cur] at hcur_eq
        have : 0 < κ * Δ_ear := mul_pos hκ_pos hΔ_pos
        linarith
      have hβ0 : β_fn qs = 0 := by
        rcases mul_eq_zero.mp hβ_prod_zero with h1 | h2
        · exact h1
        · linarith
      have hell_new_qs_zero : ell_new qs = 0 := by
        have := congrArg (· * Δ_ear) hβ0
        dsimp [β_fn] at this
        rw [div_mul_cancel₀ _ hΔ_ne, zero_mul] at this
        linarith
      exact ⟨hell_new_qs_zero, κ, hκ_pos, hells_eq⟩
    have hEllNewPos : ∀ r : Fin M,
        r.val ≠ i_prev → r.val ≠ i.val → r.val ≠ i_next →
        0 < ell_new (Q[r.val]'r.isLt) := by
      intro r hr_ip hr_i hr_in
      by_contra hnot_pos
      obtain ⟨_, κ, hκ_pos, hellr_eq⟩ :=
        hHelperNonpos r hr_ip hr_i hr_in (not_lt.mp hnot_pos)
      have hAllSubZero : ∀ q ∈ Q_sub, ell_new q = 0 := by
        intro q hq
        obtain ⟨m, hm_ne_i, rfl⟩ := hSubVerts q hq
        have hqm_C : Q[m.val]'m.isLt ∈ C :=
          subset_convexHull ℝ {x : ℝ × ℝ | x ∈ Q} (List.getElem_mem _)
        have hnonneg_r := hNonnegQ r (Q[m.val]'m.isLt) hqm_C
        change 0 ≤ det2D (Q[(r.val + 1) % M]'(Nat.mod_lt _ hM0) - Q[r.val]'r.isLt)
          (Q[m.val]'m.isLt - Q[r.val]'r.isLt) at hnonneg_r
        rw [hellr_eq] at hnonneg_r
        have hle_m : ell_new (Q[m.val]'m.isLt) ≤ 0 := by
          by_contra hgt
          have : 0 < κ * ell_new (Q[m.val]'m.isLt) := mul_pos hκ_pos (not_le.mp hgt)
          linarith
        by_cases hm_ip : m.val = i_prev
        · rw [hGetCongr Q m.isLt hi_prev_lt hm_ip]
          dsimp [ell_new, det2D]; ring
        · by_cases hm_in : m.val = i_next
          · rw [hGetCongr Q m.isLt hi_next_lt hm_in]
            dsimp [ell_new, det2D]; ring
          · exact (hHelperNonpos m hm_ip (fun h => hm_ne_i (Fin.ext h)) hm_in hle_m).1
      obtain ⟨a, ha, b, hb, c, hc, hdet_abc⟩ := hNC
      let u : ℝ × ℝ := q_next - q_prev
      have hu_ne : u ≠ 0 := sub_ne_zero.mpr hPrevNeNext.symm
      have hdet_u : ∀ q ∈ Q_sub, det2D (q - q_prev) u = 0 := by
        intro q hq
        have hz := hAllSubZero q hq
        dsimp [ell_new, u, det2D] at hz ⊢
        linarith
      obtain ⟨ta, _, hta⟩ := hColVec (a - q_prev) u hu_ne (hdet_u a ha)
      obtain ⟨tb, _, htb⟩ := hColVec (b - q_prev) u hu_ne (hdet_u b hb)
      obtain ⟨tc, _, htc⟩ := hColVec (c - q_prev) u hu_ne (hdet_u c hc)
      apply hdet_abc
      have hba : b - a = (tb - ta) • u := by
        calc b - a = (b - q_prev) - (a - q_prev) := by abel
          _ = tb • u - ta • u := by rw [htb, hta]
          _ = (tb - ta) • u := (sub_smul tb ta u).symm
      have hca : c - a = (tc - ta) • u := by
        calc c - a = (c - q_prev) - (a - q_prev) := by abel
          _ = tc • u - ta • u := by rw [htc, hta]
          _ = (tc - ta) • u := (sub_smul tc ta u).symm
      rw [hba, hca]
      simp only [det2D, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have hDplus_pos : 0 < ell_new q_next2 :=
      hEllNewPos ⟨i_next2, hi_next2_lt⟩
        hIdx.2.2.2.2.2.2.2.2.1 hIdx.2.2.2.2.2.2.2.2.2.1 hIdx.2.2.2.2.2.2.2.2.2.2.1
    have hDminus_pos : 0 < ell_new q_prev2 :=
      hEllNewPos ⟨i_prev2, hi_prev2_lt⟩
        hIdx.2.2.2.2.2.2.2.2.2.2.2.1 hIdx.2.2.2.2.2.2.2.2.2.2.2.2.1
        hIdx.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hIntNext : segment ℝ q_prev q_next ∩ segment ℝ q_next q_next2 ⊆ {q_next} := by
      rintro p ⟨hp1, a, b, ha, hb, hab, rfl⟩
      have hz := ((hSegEqC _).mp hp1).2
      dsimp [ell_new] at hz
      rw [hDetAff2 q_prev q_next q_next q_next2 a b hab] at hz
      have hnext0 : det2D (q_next - q_prev) (q_next - q_prev) = 0 := by dsimp [det2D]; ring
      rw [hnext0, mul_zero, zero_add] at hz
      change b * ell_new q_next2 = 0 at hz
      have hb0 : b = 0 := by
        rcases mul_eq_zero.mp hz with h0 | h0
        · exact h0
        · linarith
      have ha1 : a = 1 := by linarith
      rw [ha1, hb0]
      simp
    have hIntPrev : segment ℝ q_prev2 q_prev ∩ segment ℝ q_prev q_next ⊆ {q_prev} := by
      rintro p ⟨⟨a, b, ha, hb, hab, rfl⟩, hp2⟩
      have hz := ((hSegEqC _).mp hp2).2
      dsimp [ell_new] at hz
      rw [hDetAff2 q_prev q_next q_prev2 q_prev a b hab] at hz
      have hprev0 : det2D (q_next - q_prev) (q_prev - q_prev) = 0 := by dsimp [det2D]; ring
      rw [hprev0, mul_zero, add_zero] at hz
      change a * ell_new q_prev2 = 0 at hz
      have ha0 : a = 0 := by
        rcases mul_eq_zero.mp hz with h0 | h0
        · exact h0
        · linarith
      have hb1 : b = 1 := by linarith
      rw [ha0, hb1]
      simp
    have hDisjOther : ∀ j : Fin M,
        j.val ≠ i_prev2 → j.val ≠ i_prev → j.val ≠ i.val → j.val ≠ i_next →
        Disjoint (segment ℝ q_prev q_next)
          (segment ℝ (Q[j.val]'j.isLt) (Q[(j.val + 1) % M]'(Nat.mod_lt _ hM0))) := by
      intro j hj_ip2 hj_ip hj_i hj_in
      rw [Set.disjoint_left]
      rintro p hp1 ⟨a, b, ha, hb, hab, rfl⟩
      have hz := ((hSegEqC _).mp hp1).2
      have hj0_pos : 0 < ell_new (Q[j.val]'j.isLt) := hEllNewPos j hj_ip hj_i hj_in
      have hj1_ip : (j.val + 1) % M ≠ i_prev := by
        intro hEq; apply hj_ip2
        rw [hStepMod1 (by omega) j.isLt, hi_prev_eq] at hEq
        rw [hi_prev2_eq, hi_prev_eq]; split_ifs at hEq ⊢ <;> omega
      have hj1_i : (j.val + 1) % M ≠ i.val := by
        intro hEq; apply hj_ip
        rw [hStepMod1 (by omega) j.isLt] at hEq
        rw [hi_prev_eq]; split_ifs at hEq ⊢ <;> omega
      have hj1_in : (j.val + 1) % M ≠ i_next := by
        intro hEq; apply hj_i
        rw [hStepMod1 (by omega) j.isLt, hi_next_eq] at hEq
        split_ifs at hEq <;> omega
      have hj1_pos : 0 < ell_new (Q[(j.val + 1) % M]'(Nat.mod_lt _ hM0)) :=
        hEllNewPos ⟨(j.val + 1) % M, Nat.mod_lt _ hM0⟩ hj1_ip hj1_i hj1_in
      dsimp [ell_new] at hz
      rw [hDetAff2 q_prev q_next _ _ a b hab] at hz
      change a * ell_new (Q[j.val]'j.isLt) +
        b * ell_new (Q[(j.val + 1) % M]'(Nat.mod_lt _ hM0)) = 0 at hz
      have hpos_ab := hConvPos ha hb hab hj0_pos hj1_pos
      linarith
    have hSubSimple : IsSimplePoly2D Q_sub := hSimpleSub hIntNext hIntPrev hDisjOther
    have hDisjOpen : Disjoint (openSegment ℝ q_prev q_next) (polyEdgeSet2D Q) := by
      rw [Set.disjoint_left]
      intro p hp_open hp_edge
      have hp_seg : p ∈ segment ℝ q_prev q_next := openSegment_subset_segment ℝ _ _ hp_open
      have hz : ell_new p = 0 := ((hSegEqC p).mp hp_seg).2
      rcases hp_open with ⟨a_o, b_o, ha_o, hb_o, hab_o, hpo_eq⟩
      have hp_ne_prev : p ≠ q_prev := by
        intro hEq
        apply hPrevNeNext
        have hb_ne : b_o ≠ 0 := ne_of_gt hb_o
        have h1 : a_o • q_prev + b_o • q_next = (a_o + b_o) • q_prev := by
          rw [hab_o, one_smul, hpo_eq, hEq]
        have h11 : a_o * q_prev.1 + b_o * q_next.1 = (a_o + b_o) * q_prev.1 :=
          congrArg Prod.fst h1
        have h12 : a_o * q_prev.2 + b_o * q_next.2 = (a_o + b_o) * q_prev.2 :=
          congrArg Prod.snd h1
        exact Prod.ext
          (mul_left_cancel₀ hb_ne (by linear_combination -h11))
          (mul_left_cancel₀ hb_ne (by linear_combination -h12))
      have hp_ne_next : p ≠ q_next := by
        intro hEq
        apply hPrevNeNext
        have ha_ne : a_o ≠ 0 := ne_of_gt ha_o
        have h1 : a_o • q_prev + b_o • q_next = (a_o + b_o) • q_next := by
          rw [hab_o, one_smul, hpo_eq, hEq]
        have h11 : a_o * q_prev.1 + b_o * q_next.1 = (a_o + b_o) * q_next.1 :=
          congrArg Prod.fst h1
        have h12 : a_o * q_prev.2 + b_o * q_next.2 = (a_o + b_o) * q_next.2 :=
          congrArg Prod.snd h1
        exact Prod.ext
          (mul_left_cancel₀ ha_ne (by linear_combination h11))
          (mul_left_cancel₀ ha_ne (by linear_combination h12))
      simp only [polyEdgeSet2D, Set.mem_iUnion] at hp_edge
      rcases hp_edge with ⟨j, hp_j⟩
      by_cases hj_ip : j.val = i_prev
      · have hp_j' : p ∈ segment ℝ q_prev q_cur := by
          rwa [hGetCongr Q j.isLt hi_prev_lt hj_ip,
            hGetCongr Q (Nat.mod_lt (j.val + 1) hM0) i.isLt (by rw [hj_ip]; exact hIdx.1)] at hp_j
        rcases hp_j' with ⟨c, d, hc, hd, hcd, rfl⟩
        dsimp [ell_new] at hz
        rw [hDetAff2 q_prev q_next q_prev q_cur c d hcd] at hz
        have hprev0 : det2D (q_next - q_prev) (q_prev - q_prev) = 0 := by dsimp [det2D]; ring
        have hcur_eq : det2D (q_next - q_prev) (q_cur - q_prev) = -Δ_ear := by
          dsimp [Δ_ear, det2D]; ring
        rw [hprev0, hcur_eq] at hz
        have hd0 : d = 0 := by nlinarith
        have hc1 : c = 1 := by linarith
        apply hp_ne_prev
        rw [hc1, hd0]; simp
      · by_cases hj_i : j.val = i.val
        · have hp_j' : p ∈ segment ℝ q_cur q_next := by
            rwa [hGetCongr Q j.isLt i.isLt hj_i,
              hGetCongr Q (Nat.mod_lt (j.val + 1) hM0) hi_next_lt (by rw [hj_i])] at hp_j
          rcases hp_j' with ⟨c, d, hc, hd, hcd, rfl⟩
          dsimp [ell_new] at hz
          rw [hDetAff2 q_prev q_next q_cur q_next c d hcd] at hz
          have hnext0 : det2D (q_next - q_prev) (q_next - q_prev) = 0 := by dsimp [det2D]; ring
          have hcur_eq : det2D (q_next - q_prev) (q_cur - q_prev) = -Δ_ear := by
            dsimp [Δ_ear, det2D]; ring
          rw [hnext0, hcur_eq] at hz
          have hc0 : c = 0 := by nlinarith
          have hd1 : d = 1 := by linarith
          apply hp_ne_next
          rw [hc0, hd1]; simp
        · by_cases hj_in : j.val = i_next
          · have hp_j' : p ∈ segment ℝ q_next q_next2 := by
              rwa [hGetCongr Q j.isLt hi_next_lt hj_in,
                hGetCongr Q (Nat.mod_lt (j.val + 1) hM0) hi_next2_lt (by rw [hj_in])] at hp_j
            exact hp_ne_next (Set.mem_singleton_iff.mp (hIntNext ⟨hp_seg, hp_j'⟩))
          · by_cases hj_ip2 : j.val = i_prev2
            · have hp_j' : p ∈ segment ℝ q_prev2 q_prev := by
                rwa [hGetCongr Q j.isLt hi_prev2_lt hj_ip2,
                  hGetCongr Q (Nat.mod_lt (j.val + 1) hM0) hi_prev_lt
                    (by rw [hj_ip2]; exact hIdx.2.2.1)] at hp_j
              exact hp_ne_prev (Set.mem_singleton_iff.mp (hIntPrev ⟨hp_j', hp_seg⟩))
            · exact Set.disjoint_left.mp (hDisjOther j hj_ip2 hj_ip hj_i hj_in) hp_seg hp_j
    have hCsubSubC : C_sub ⊆ C := by
      refine convexHull_mono ?_
      intro q hq
      rw [hInsertEq]
      exact Set.mem_insert_of_mem _ hq
    have hCsubNonneg : ∀ p ∈ C_sub, 0 ≤ ell_new p := by
      have hSub : C_sub ⊆ {p : ℝ × ℝ | 0 ≤ ell_new p} := by
        refine convexHull_min ?_ ?_
        · intro q hq
          obtain ⟨r, hr_ne_i, rfl⟩ := hSubVerts q hq
          by_cases hr_ip : r.val = i_prev
          · rw [Set.mem_ofPred_eq, hGetCongr Q r.isLt hi_prev_lt hr_ip]
            dsimp [ell_new, det2D]; linarith
          · by_cases hr_in : r.val = i_next
            · rw [Set.mem_ofPred_eq, hGetCongr Q r.isLt hi_next_lt hr_in]
              dsimp [ell_new, det2D]; linarith
            · exact le_of_lt (hEllNewPos r hr_ip (fun h => hr_ne_i (Fin.ext h)) hr_in)
        · intro x hx y hy a b ha hb hab
          rw [Set.mem_ofPred_eq] at hx hy ⊢
          dsimp [ell_new] at hx hy ⊢
          rw [hDetAff2 q_prev q_next x y a b hab]
          exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
      exact fun p hp => hSub hp
    have hCramerPlus : ∀ p : ℝ × ℝ,
        ell_new q_next2 * ell_cur p =
          ell_cur q_next2 * ell_new p + Δ_ear * det2D (q_next2 - q_next) (p - q_next) := by
      intro p
      dsimp [ell_new, ell_cur, Δ_ear, det2D]
      ring
    have hCramerMinus : ∀ p : ℝ × ℝ,
        ell_new q_prev2 * ell_prev p =
          Δ_ear * det2D (q_prev - q_prev2) (p - q_prev2) + ell_prev q_prev2 * ell_new p := by
      intro p
      dsimp [ell_new, ell_prev, Δ_ear, det2D]
      ring
    have hHsubToC : ∀ p : ℝ × ℝ,
        (∀ k : Fin Q_sub.length,
          0 ≤ det2D
            (Q_sub[(k.val + 1) % Q_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) -
              Q_sub[k.val]'k.isLt)
            (p - Q_sub[k.val]'k.isLt)) →
        p ∈ C ∧ 0 ≤ ell_new p := by
      intro p hAll
      obtain ⟨hNew, hRest⟩ := (hHalfNonnegIff p).mp hAll
      refine ⟨?_, hNew⟩
      dsimp only [C]
      rw [hHullEqQ, Set.mem_ofPred_eq]
      intro j
      by_cases hj_ip : j.val = i_prev
      · rw [hGetCongr Q j.isLt hi_prev_lt hj_ip,
          hGetCongr Q (Nat.mod_lt (j.val + 1) hM0) i.isLt (by rw [hj_ip]; exact hIdx.1)]
        change 0 ≤ ell_prev p
        have h_ip2 : 0 ≤ det2D (q_prev - q_prev2) (p - q_prev2) := by
          have h := hRest ⟨i_prev2, hi_prev2_lt⟩
            hIdx.2.2.2.2.2.2.2.2.2.2.2.1 hIdx.2.2.2.2.2.2.2.2.2.2.2.2.1
          dsimp at h
          rwa [hGetCongr Q _ hi_prev_lt hIdx.2.2.1] at h
        have h_prev_prev2 : 0 ≤ ell_prev q_prev2 := by
          have h := hNonnegQ ⟨i_prev, hi_prev_lt⟩ q_prev2 hq_prev2_C
          dsimp at h
          rwa [hGetCongr Q _ i.isLt hIdx.1] at h
        have hprod : 0 ≤ ell_new q_prev2 * ell_prev p := by
          rw [hCramerMinus p]
          exact add_nonneg (mul_nonneg (le_of_lt hΔ_pos) h_ip2) (mul_nonneg h_prev_prev2 hNew)
        exact nonneg_of_mul_nonneg_right hprod hDminus_pos
      · by_cases hj_i : j.val = i.val
        · rw [hGetCongr Q j.isLt i.isLt hj_i,
            hGetCongr Q (Nat.mod_lt (j.val + 1) hM0) hi_next_lt (by rw [hj_i])]
          change 0 ≤ ell_cur p
          have h_in : 0 ≤ det2D (q_next2 - q_next) (p - q_next) :=
            hRest ⟨i_next, hi_next_lt⟩ hIdx.2.2.2.2.2.2.2.1.symm hIdx.2.2.2.2.2.2.1.symm
          have h_cur_next2 : 0 ≤ ell_cur q_next2 := hNonnegQ i q_next2 hq_next2_C
          have hprod : 0 ≤ ell_new q_next2 * ell_cur p := by
            rw [hCramerPlus p]
            exact add_nonneg (mul_nonneg h_cur_next2 hNew) (mul_nonneg (le_of_lt hΔ_pos) h_in)
          exact nonneg_of_mul_nonneg_right hprod hDplus_pos
        · exact hRest j hj_ip hj_i
    have hRayProj : ∀ p ∈ C, 0 ≤ ell_new p → p ∈ C_sub := by
      intro p hpC hNew
      have hSubNE : ({q : ℝ × ℝ | q ∈ Q_sub}).Nonempty := ⟨q_prev, hq_prev_sub⟩
      have hJoin : C = convexJoin ℝ {q_cur} C_sub := by
        dsimp only [C, C_sub]
        rw [hInsertEq, convexHull_insert hSubNE]
      have hp_join : p ∈ convexJoin ℝ {q_cur} C_sub := hJoin ▸ hpC
      rcases mem_convexJoin.mp hp_join with ⟨a_pt, ha_pt, z_sub, hz_sub, hp_seg⟩
      rw [Set.mem_singleton_iff.mp ha_pt] at hp_seg
      rcases hp_seg with ⟨w₀, w₁, hw₀, hw₁, hw_sum, hp_comb⟩
      by_cases hw₀_zero : w₀ = 0
      · have hw₁_one : w₁ = 1 := by linarith
        rw [← hp_comb, hw₀_zero, hw₁_one]
        simpa using hz_sub
      · have hw₀_pos : 0 < w₀ := lt_of_le_of_ne hw₀ (Ne.symm hw₀_zero)
        let Lz : ℝ := ell_new z_sub
        have hLz_nonneg : 0 ≤ Lz := hCsubNonneg z_sub hz_sub
        have hell_p : ell_new p = w₀ * (-Δ_ear) + w₁ * Lz := by
          rw [← hp_comb]
          dsimp [ell_new, Lz]
          rw [hDetAff2 q_prev q_next q_cur z_sub w₀ w₁ hw_sum]
          have : det2D (q_next - q_prev) (q_cur - q_prev) = -Δ_ear := by
            dsimp [Δ_ear, det2D]; ring
          rw [this]
        have hLz_pos : 0 < Lz := by
          rcases eq_or_lt_of_le hLz_nonneg with h0 | hpos
          · exfalso
            rw [← h0, mul_zero, add_zero] at hell_p
            have : w₀ * Δ_ear > 0 := mul_pos hw₀_pos hΔ_pos
            linarith
          · exact hpos
        have hDen_pos : 0 < Lz + Δ_ear := by linarith
        have hDen_ne : Lz + Δ_ear ≠ 0 := ne_of_gt hDen_pos
        let t_star : ℝ := Lz / (Lz + Δ_ear)
        have ht_pos : 0 < t_star := div_pos hLz_pos hDen_pos
        have ht_ne : t_star ≠ 0 := ne_of_gt ht_pos
        have ht_lt1 : t_star < 1 := (div_lt_one hDen_pos).mpr (by linarith)
        have hw₀_le_t : w₀ ≤ t_star := by
          have hw₁_eq : w₁ = 1 - w₀ := by linarith
          rw [hw₁_eq] at hell_p
          exact (le_div_iff₀ hDen_pos).mpr (by linarith)
        let m_star : ℝ × ℝ := t_star • q_cur + (1 - t_star) • z_sub
        have hm_C : m_star ∈ C :=
          (convex_convexHull ℝ {q : ℝ × ℝ | q ∈ Q}) hq_cur_C (hCsubSubC hz_sub)
            (le_of_lt ht_pos) (by linarith) (by ring)
        have hm_zero : ell_new m_star = 0 := by
          dsimp [m_star, ell_new]
          rw [hDetAff2 q_prev q_next q_cur z_sub t_star (1 - t_star) (by ring)]
          have hcur_eq : det2D (q_next - q_prev) (q_cur - q_prev) = -Δ_ear := by
            dsimp [Δ_ear, det2D]; ring
          rw [hcur_eq]
          change t_star * (-Δ_ear) + (1 - t_star) * Lz = 0
          dsimp [t_star]
          refine mul_right_cancel₀ hDen_ne ?_
          field_simp
          ring
        have hm_seg : m_star ∈ segment ℝ q_prev q_next :=
          (hSegEqC m_star).mpr ⟨hm_C, hm_zero⟩
        have hm_sub : m_star ∈ C_sub :=
          ((convex_convexHull ℝ {q : ℝ × ℝ | q ∈ Q_sub}).segment_subset
            (subset_convexHull ℝ {q : ℝ × ℝ | q ∈ Q_sub} hq_prev_sub)
            (subset_convexHull ℝ {q : ℝ × ℝ | q ∈ Q_sub} hq_next_sub)) hm_seg
        let μ : ℝ := w₀ / t_star
        have hμ0 : 0 ≤ μ := div_nonneg hw₀ (le_of_lt ht_pos)
        have hμ1 : μ ≤ 1 := (div_le_one ht_pos).mpr hw₀_le_t
        have hp_eq_m : p = μ • m_star + (1 - μ) • z_sub := by
          have hw₁_eq : w₁ = 1 - w₀ := by linarith
          rw [← hp_comb, hw₁_eq]
          dsimp [m_star, μ]
          ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
            smul_eq_mul]
          · refine mul_right_cancel₀ ht_ne ?_; field_simp; ring
          · refine mul_right_cancel₀ ht_ne ?_; field_simp; ring
        rw [hp_eq_m]
        exact (convex_convexHull ℝ {q : ℝ × ℝ | q ∈ Q_sub}) hm_sub hz_sub
          hμ0 (by linarith) (by ring)
    have hCsubEqC : ∀ p : ℝ × ℝ, p ∈ C_sub ↔ (p ∈ C ∧ 0 ≤ ell_new p) :=
      fun p => ⟨fun hp => ⟨hCsubSubC hp, hCsubNonneg p hp⟩, fun ⟨hpC, hNew⟩ => hRayProj p hpC hNew⟩
    have hUnionEq : C = C_sub ∪ triHull2D (q_prev, q_cur, q_next) := by
      ext p
      rw [Set.mem_union, hCsubEqC p, hTriEqC p]
      constructor
      · intro hpC
        rcases le_total 0 (ell_new p) with hge | hle
        · exact Or.inl ⟨hpC, hge⟩
        · exact Or.inr ⟨hpC, hle⟩
      · rintro (⟨hpC, _⟩ | ⟨hpC, _⟩) <;> exact hpC
    have hInterEq : C_sub ∩ triHull2D (q_prev, q_cur, q_next) = segment ℝ q_prev q_next := by
      ext p
      rw [Set.mem_inter_iff, hCsubEqC p, hTriEqC p, hSegEqC p]
      exact ⟨fun ⟨⟨hpC, hge⟩, ⟨_, hle⟩⟩ => ⟨hpC, le_antisymm hle hge⟩,
        fun ⟨hpC, heq⟩ => ⟨⟨hpC, le_of_eq heq.symm⟩, ⟨hpC, le_of_eq heq⟩⟩⟩
    let m_mid : ℝ × ℝ := (1 / 2 : ℝ) • q_prev + (1 / 2 : ℝ) • q_next
    let p'_int : ℝ × ℝ := (1 / 2 : ℝ) • m_mid + (1 / 2 : ℝ) • q_next2
    have hm_pos_Q : ∀ k : Fin M,
        0 < det2D (Q[(k.val + 1) % M]'(Nat.mod_lt _ hM0) - Q[k.val]'k.isLt)
              (m_mid - Q[k.val]'k.isLt) := by
      intro k
      let qk : ℝ × ℝ := Q[k.val]'k.isLt
      let qk1 : ℝ × ℝ := Q[(k.val + 1) % M]'(Nat.mod_lt _ hM0)
      have hcomb_m : det2D (qk1 - qk) (m_mid - qk) =
          (1 / 2 : ℝ) * det2D (qk1 - qk) (q_prev - qk) +
          (1 / 2 : ℝ) * det2D (qk1 - qk) (q_next - qk) :=
        hDetAff2 qk qk1 q_prev q_next (1 / 2) (1 / 2) (by norm_num)
      by_cases hk_ip : k.val = i_prev
      · have h0 : qk = q_prev := hGetCongr Q k.isLt hi_prev_lt hk_ip
        have h1 : qk1 = q_cur :=
          hGetCongr Q (Nat.mod_lt (k.val + 1) hM0) i.isLt (by rw [hk_ip]; exact hIdx.1)
        change 0 < det2D (qk1 - qk) (m_mid - qk)
        rw [hcomb_m, h0, h1]
        have hp0 : det2D (q_cur - q_prev) (q_prev - q_prev) = 0 := by dsimp [det2D]; ring
        rw [hp0]
        change 0 < (1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * Δ_ear
        linarith
      · by_cases hk_i : k.val = i.val
        · have h0 : qk = q_cur := hGetCongr Q k.isLt i.isLt hk_i
          have h1 : qk1 = q_next :=
            hGetCongr Q (Nat.mod_lt (k.val + 1) hM0) hi_next_lt (by rw [hk_i])
          change 0 < det2D (qk1 - qk) (m_mid - qk)
          rw [hcomb_m, h0, h1]
          have hp0 : det2D (q_next - q_cur) (q_prev - q_cur) = Δ_ear := by
            dsimp [Δ_ear, det2D]; ring
          have hp1 : det2D (q_next - q_cur) (q_next - q_cur) = 0 := by dsimp [det2D]; ring
          rw [hp0, hp1]
          linarith
        · have h1_nonneg : 0 ≤ det2D (qk1 - qk) (q_prev - qk) := hNonnegQ k q_prev hq_prev_C
          have h2_nonneg : 0 ≤ det2D (qk1 - qk) (q_next - qk) := hNonnegQ k q_next hq_next_C
          change 0 < det2D (qk1 - qk) (m_mid - qk)
          by_contra hnot_pos
          have hz_prev : det2D (qk1 - qk) (q_prev - qk) = 0 := by linarith
          have hz_next : det2D (qk1 - qk) (q_next - qk) = 0 := by linarith
          let vk : ℝ × ℝ := qk1 - qk
          let u : ℝ × ℝ := q_next - q_prev
          have hvk_ne : vk ≠ 0 := sub_ne_zero.mpr (hSimple.2.1 k).symm
          have hu_ne : u ≠ 0 := sub_ne_zero.mpr hPrevNeNext.symm
          have hdet_vku : det2D vk u = 0 := by
            have : det2D vk u = det2D (qk1 - qk) (q_next - qk) -
                det2D (qk1 - qk) (q_prev - qk) := by dsimp [vk, u, det2D]; ring
            rw [this, hz_next, hz_prev, sub_self]
          obtain ⟨ck, hck_nz_imp, hvk_eq⟩ := hColVec vk u hu_ne hdet_vku
          have hck_ne : ck ≠ 0 := hck_nz_imp hvk_ne
          have hnew_qk : ell_new qk = 0 := by
            have hrel : det2D vk (q_prev - qk) = -ck * ell_new qk := by
              rw [hvk_eq]
              dsimp [ell_new, u, det2D]
              ring
            rw [hz_prev] at hrel
            rcases mul_eq_zero.mp hrel.symm with h0 | h0
            · exact absurd (neg_eq_zero.mp h0) hck_ne
            · exact h0
          have hnew_qk1 : ell_new qk1 = 0 := by
            have hqk1_eq : qk1 - q_prev = (qk - q_prev) + vk := by dsimp [vk]; abel
            dsimp [ell_new]
            rw [hqk1_eq, hvk_eq]
            change det2D u ((qk - q_prev) + ck • u) = 0
            have : det2D u ((qk - q_prev) + ck • u) = ell_new qk := by
              dsimp [ell_new, u, det2D]
              ring
            rw [this, hnew_qk]
          by_cases hk_in : k.val = i_next
          · have hk1_eq : qk1 = q_next2 :=
              hGetCongr Q (Nat.mod_lt (k.val + 1) hM0) hi_next2_lt (by rw [hk_in])
            rw [hk1_eq] at hnew_qk1
            linarith
          · have hpos := hEllNewPos k hk_ip hk_i hk_in
            change 0 < ell_new qk at hpos
            linarith
    have hp'_pos_Q : ∀ k : Fin M,
        0 < det2D (Q[(k.val + 1) % M]'(Nat.mod_lt _ hM0) - Q[k.val]'k.isLt)
              (p'_int - Q[k.val]'k.isLt) := by
      intro k
      have hm_k := hm_pos_Q k
      have hq2_k := hNonnegQ k q_next2 hq_next2_C
      dsimp only [p'_int]
      rw [hDetAff2 (Q[k.val]'k.isLt) (Q[(k.val + 1) % M]'(Nat.mod_lt _ hM0))
        m_mid q_next2 (1 / 2) (1 / 2) (by norm_num)]
      linarith
    have hp'_pos_new : 0 < ell_new p'_int := by
      have hm_new : ell_new m_mid = 0 := by
        dsimp [m_mid, ell_new]
        rw [hDetAff2 q_prev q_next q_prev q_next (1 / 2) (1 / 2) (by norm_num)]
        dsimp [det2D]; ring
      have hp'_eq : ell_new p'_int = (1 / 2 : ℝ) * ell_new m_mid + (1 / 2 : ℝ) * ell_new q_next2 := by
        dsimp [p'_int, ell_new]
        exact hDetAff2 q_prev q_next m_mid q_next2 (1 / 2) (1 / 2) (by norm_num)
      rw [hp'_eq, hm_new]
      linarith
    have hSegDisjInt : Disjoint (segment ℝ p_int p'_int) (polyEdgeSet2D Q) := by
      rw [Set.disjoint_left]
      rintro x ⟨a, b, ha, hb, hab, rfl⟩ hx_edge
      simp only [polyEdgeSet2D, Set.mem_iUnion] at hx_edge
      rcases hx_edge with ⟨k, c, d, hc, hd, hcd, hEq⟩
      let qk := Q[k.val]'k.isLt
      let qk1 := Q[(k.val + 1) % M]'(Nat.mod_lt _ hM0)
      have hpos1 : 0 < det2D (qk1 - qk) ((a • p_int + b • p'_int) - qk) := by
        rw [hDetAff2 qk qk1 p_int p'_int a b hab]
        have h1 := hp_int_pos k
        have h2 := hp'_pos_Q k
        change 0 < det2D (qk1 - qk) (p_int - qk) at h1
        change 0 < det2D (qk1 - qk) (p'_int - qk) at h2
        exact hConvPos ha hb hab h1 h2
      have hzero2 : det2D (qk1 - qk) ((c • qk + d • qk1) - qk) = 0 := by
        rw [hDetAff2 qk qk1 qk qk1 c d hcd]
        dsimp [det2D]; ring
      rw [← hEq] at hpos1
      linarith
    have hwQ_p' : wRay Q p'_int = 1 := by
      have hEqW := hWind.2.2.1 Q (by omega) (segment ℝ p_int p'_int)
        (convex_segment p_int p'_int).isPreconnected hSegDisjInt
        p_int (left_mem_segment ℝ _ _) p'_int (right_mem_segment ℝ _ _)
      linarith
    have hp'_not_tri : p'_int ∉ triHull2D (q_prev, q_cur, q_next) := by
      intro hp_in
      have hle := ((hTriEqC p'_int).mp hp_in).2
      linarith
    have hwTri_zero : wRay [q_prev, q_cur, q_next] p'_int = 0 :=
      (hWind.2.2.2.2.1 q_prev q_cur q_next 1 (Or.inl rfl) (by simpa using hΔ_pos)).1
        p'_int hp'_not_tri
    have hwTri_expand : wRay [q_prev, q_cur, q_next] p'_int =
        edgeCrossInt q_prev q_cur p'_int + edgeCrossInt q_cur q_next p'_int +
          edgeCrossInt q_next q_prev p'_int := by
      simp [wRay, List.finRange_succ, List.finRange_zero]
      omega
    have hwSub_p' : wRay Q_sub p'_int = 1 := by
      have hAntisym := hWind.1 q_prev q_next p'_int
      have hwDiff := hwRayDiff p'_int
      omega
    have hWeakSub : IsWeakConvexCCW Q_sub := by
      refine ⟨hSubSimple, ?_, ?_, ?_⟩
      · intro k p hp
        obtain ⟨hpC, hNew⟩ := (hCsubEqC p).mp hp
        exact (hHalfNonnegIff p).mpr ⟨hNew, fun j _ _ => hNonnegQ j p hpC⟩ k
      · ext p
        rw [Set.mem_ofPred_eq, hCsubEqC p]
        exact ⟨fun ⟨hpC, hNew⟩ => (hHalfNonnegIff p).mpr ⟨hNew, fun j _ _ => hNonnegQ j p hpC⟩,
          hHsubToC p⟩
      · exact ⟨p'_int,
          (hHalfPosIff p'_int).mpr ⟨hp'_pos_new, fun j _ _ => hp'_pos_Q j⟩,
          hwSub_p'⟩
    exact ⟨hWeakSub, Or.inl ⟨hDetPos, hCsubNonneg, hUnionEq, hInterEq, hDisjOpen⟩⟩
  · have hDetZero : det2D (q_cur - q_prev) (q_next - q_prev) = 0 := hDetZero_rev.symm
    let u : ℝ × ℝ := q_next - q_prev
    have hu_ne : u ≠ 0 := sub_ne_zero.mpr hPrevNeNext.symm
    obtain ⟨lam, _, hCurSubEq⟩ := hColVec (q_cur - q_prev) u hu_ne hDetZero
    have hQcurEq : q_cur = (1 - lam) • q_prev + lam • q_next := by
      have h1 : q_cur.1 - q_prev.1 = lam * (q_next.1 - q_prev.1) := congrArg Prod.fst hCurSubEq
      have h2 : q_cur.2 - q_prev.2 = lam * (q_next.2 - q_prev.2) := congrArg Prod.snd hCurSubEq
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      · linear_combination h1
      · linear_combination h2
    have hAdjInter : segment ℝ q_prev q_cur ∩ segment ℝ q_cur q_next ⊆ {q_cur} := by
      have h := hSimple.2.2.1 ⟨i_prev, hi_prev_lt⟩
      rwa [hGetCongr Q _ i.isLt hIdx.1, hGetCongr Q _ hi_next_lt hIdx.2.1] at h
    have hLamIoo : lam ∈ Set.Ioo (0 : ℝ) 1 := by
      refine ⟨?_, ?_⟩
      · by_contra hle
        rcases eq_or_lt_of_le (not_lt.mp hle) with hzero | hneg
        · apply hPrevNeCur
          rw [hQcurEq, hzero]; simp
        · let θ : ℝ := -lam / (1 - lam)
          have h1lam_pos : 0 < 1 - lam := by linarith
          have h1lam_ne : 1 - lam ≠ 0 := ne_of_gt h1lam_pos
          have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (le_of_lt h1lam_pos)
          have hθ1 : 0 ≤ 1 - θ := by
            have : 1 - θ = 1 / (1 - lam) := by
              dsimp [θ]; rw [sub_div' h1lam_ne]; ring_nf
            rw [this]; exact div_nonneg zero_le_one (le_of_lt h1lam_pos)
          have hprev_in : q_prev ∈ segment ℝ q_cur q_next := by
            refine ⟨1 - θ, θ, hθ1, hθ0, by ring, ?_⟩
            rw [hQcurEq]
            ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
              smul_eq_mul, θ]
            · refine mul_right_cancel₀ h1lam_ne ?_; field_simp; ring
            · refine mul_right_cancel₀ h1lam_ne ?_; field_simp; ring
          exact hPrevNeCur
            (Set.mem_singleton_iff.mp (hAdjInter ⟨left_mem_segment ℝ _ _, hprev_in⟩))
      · by_contra hge
        rcases eq_or_lt_of_le (not_lt.mp hge) with hone | hgt
        · apply hCurNeNext
          rw [hQcurEq, ← hone]; simp
        · let θ : ℝ := 1 / lam
          have hlam_pos : 0 < lam := by linarith
          have hlam_ne : lam ≠ 0 := ne_of_gt hlam_pos
          have hθ0 : 0 ≤ θ := div_nonneg zero_le_one (le_of_lt hlam_pos)
          have hθ1 : 0 ≤ 1 - θ :=
            sub_nonneg.mpr ((div_le_one hlam_pos).mpr (le_of_lt hgt))
          have hnext_in : q_next ∈ segment ℝ q_prev q_cur := by
            refine ⟨1 - θ, θ, hθ1, hθ0, by ring, ?_⟩
            rw [hQcurEq]
            ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
              smul_eq_mul, θ]
            · refine mul_right_cancel₀ hlam_ne ?_; field_simp; ring
            · refine mul_right_cancel₀ hlam_ne ?_; field_simp; ring
          exact hCurNeNext
            (Set.mem_singleton_iff.mp (hAdjInter ⟨hnext_in, right_mem_segment ℝ _ _⟩)).symm
    have hq_cur_seg : q_cur ∈ segment ℝ q_prev q_next :=
      ⟨1 - lam, lam, by linarith [hLamIoo.2], le_of_lt hLamIoo.1, by ring, hQcurEq.symm⟩
    have hSegUnion : segment ℝ q_prev q_next =
        segment ℝ q_prev q_cur ∪ segment ℝ q_cur q_next := by
      refine Set.Subset.antisymm ?_ ?_
      · rintro p ⟨a, b, ha, hb, hab, rfl⟩
        have ha_eq : a = 1 - b := by linarith
        rw [ha_eq]
        by_cases hblam : b ≤ lam
        · left
          let s : ℝ := b / lam
          have hlam_pos : 0 < lam := hLamIoo.1
          have hlam_ne : lam ≠ 0 := ne_of_gt hlam_pos
          have hs0 : 0 ≤ s := div_nonneg hb (le_of_lt hlam_pos)
          have hs1 : 0 ≤ 1 - s := sub_nonneg.mpr ((div_le_one hlam_pos).mpr hblam)
          refine ⟨1 - s, s, hs1, hs0, by ring, ?_⟩
          rw [hQcurEq]
          ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
            smul_eq_mul, s]
          · refine mul_right_cancel₀ hlam_ne ?_; field_simp; ring
          · refine mul_right_cancel₀ hlam_ne ?_; field_simp; ring
        · right
          let s : ℝ := (b - lam) / (1 - lam)
          have h1lam_pos : 0 < 1 - lam := by linarith [hLamIoo.2]
          have h1lam_ne : 1 - lam ≠ 0 := ne_of_gt h1lam_pos
          have hs0 : 0 ≤ s := div_nonneg (by linarith) (le_of_lt h1lam_pos)
          have hs1 : 0 ≤ 1 - s := sub_nonneg.mpr ((div_le_one h1lam_pos).mpr (by linarith))
          refine ⟨1 - s, s, hs1, hs0, by ring, ?_⟩
          rw [hQcurEq]
          ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
            smul_eq_mul, s]
          · refine mul_right_cancel₀ h1lam_ne ?_; field_simp; ring
          · refine mul_right_cancel₀ h1lam_ne ?_; field_simp; ring
      · exact Set.union_subset
          ((convex_segment q_prev q_next).segment_subset (left_mem_segment ℝ _ _) hq_cur_seg)
          ((convex_segment q_prev q_next).segment_subset hq_cur_seg (right_mem_segment ℝ _ _))
    have hPolyEdgeEq : polyEdgeSet2D Q_sub = polyEdgeSet2D Q := hEdgeSetEq hSegUnion
    have hCEq : C_sub = C := by
      refine Set.Subset.antisymm ?_ ?_
      · refine convexHull_mono ?_
        intro q hq
        rw [hInsertEq]
        exact Set.mem_insert_of_mem _ hq
      · refine convexHull_min ?_ (convex_convexHull ℝ {q : ℝ × ℝ | q ∈ Q_sub})
        intro q hq
        rw [hInsertEq] at hq
        rcases hq with rfl | hq_sub
        · exact ((convex_convexHull ℝ {q : ℝ × ℝ | q ∈ Q_sub}).segment_subset
            (subset_convexHull ℝ {q : ℝ × ℝ | q ∈ Q_sub} hq_prev_sub)
            (subset_convexHull ℝ {q : ℝ × ℝ | q ∈ Q_sub} hq_next_sub)) hq_cur_seg
        · exact subset_convexHull ℝ {q : ℝ × ℝ | q ∈ Q_sub} hq_sub
    have hSubSimple : IsSimplePoly2D Q_sub := by
      refine hSimpleSub ?_ ?_ ?_
      · rw [hSegUnion]
        rintro p ⟨hp1 | hp2, hp_next⟩
        · exfalso
          have hDisj := hSimple.2.2.2 ⟨i_prev, hi_prev_lt⟩ ⟨i_next, hi_next_lt⟩
            hIdx.2.2.2.2.2.2.2.1 (by rw [hIdx.1]; exact hIdx.2.2.2.2.2.2.1)
            hIdx.2.2.2.2.2.2.2.2.1
          rw [hGetCongr Q _ i.isLt hIdx.1] at hDisj
          exact Set.disjoint_left.mp hDisj hp1 hp_next
        · have h := hSimple.2.2.1 i
          rw [hGetCongr Q _ hi_next2_lt hIdx.2.2.2.2.1] at h
          exact h ⟨hp2, hp_next⟩
      · rw [hSegUnion]
        rintro p ⟨hp0, hp1 | hp2⟩
        · have h := hSimple.2.2.1 ⟨i_prev2, hi_prev2_lt⟩
          rw [hGetCongr Q _ hi_prev_lt hIdx.2.2.1, hGetCongr Q _ i.isLt hIdx.2.2.2.1] at h
          exact h ⟨hp0, hp1⟩
        · exfalso
          have hDisj := hSimple.2.2.2 ⟨i_prev2, hi_prev2_lt⟩ i
            hIdx.2.2.2.2.2.2.2.2.2.2.2.2.1
            (by rw [hIdx.2.2.1]; exact hIdx.2.2.2.2.2.1)
            hIdx.2.2.2.2.2.2.2.2.2.2.2.2.2.symm
          rw [hGetCongr Q _ hi_prev_lt hIdx.2.2.1] at hDisj
          exact Set.disjoint_left.mp hDisj hp0 hp2
      · intro j hj_ip2 hj_ip hj_i hj_in
        rw [hSegUnion]
        have hj1_ne_ip : (j.val + 1) % M ≠ i_prev := by
          intro hEq; apply hj_ip2
          rw [hStepMod1 (by omega) j.isLt, hi_prev_eq] at hEq
          rw [hi_prev2_eq, hi_prev_eq]; split_ifs at hEq ⊢ <;> omega
        have hj1_ne_i : (j.val + 1) % M ≠ i.val := by
          intro hEq; apply hj_ip
          rw [hStepMod1 (by omega) j.isLt] at hEq
          rw [hi_prev_eq]; split_ifs at hEq ⊢ <;> omega
        have hD1 : Disjoint (segment ℝ q_prev q_cur)
            (segment ℝ (Q[j.val]'j.isLt) (Q[(j.val + 1) % M]'(Nat.mod_lt _ hM0))) := by
          have h := hSimple.2.2.2 ⟨i_prev, hi_prev_lt⟩ j
            (Ne.symm hj_ip) (by rw [hIdx.1]; exact Ne.symm hj_i) hj1_ne_ip
          rwa [hGetCongr Q _ i.isLt hIdx.1] at h
        have hD2 : Disjoint (segment ℝ q_cur q_next)
            (segment ℝ (Q[j.val]'j.isLt) (Q[(j.val + 1) % M]'(Nat.mod_lt _ hM0))) :=
          hSimple.2.2.2 i j (Ne.symm hj_i) (Ne.symm hj_in) hj1_ne_i
        exact Disjoint.union_left hD1 hD2
    have hEllPrevScale : ∀ p : ℝ × ℝ,
        det2D (q_cur - q_prev) (p - q_prev) = lam * det2D (q_next - q_prev) (p - q_prev) := by
      intro p
      rw [hQcurEq]
      simp only [det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have hEllCurScale : ∀ p : ℝ × ℝ,
        det2D (q_next - q_cur) (p - q_cur) = (1 - lam) * det2D (q_next - q_prev) (p - q_prev) := by
      intro p
      rw [hQcurEq]
      simp only [det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have hWeakSub : IsWeakConvexCCW Q_sub := by
      refine ⟨hSubSimple, ?_, ?_, ?_⟩
      · intro k p hp
        have hpC : p ∈ C := hCEq ▸ hp
        refine (hHalfNonnegIff p).mpr ⟨?_, ?_⟩ k
        · have hprev := hNonnegQ ⟨i_prev, hi_prev_lt⟩ p hpC
          rw [hGetCongr Q _ i.isLt hIdx.1] at hprev
          change 0 ≤ det2D (q_cur - q_prev) (p - q_prev) at hprev
          rw [hEllPrevScale p] at hprev
          exact nonneg_of_mul_nonneg_right hprev hLamIoo.1
        · intro j _ _
          exact hNonnegQ j p hpC
      · change C_sub = _
        rw [hCEq]
        dsimp only [C]
        rw [hHullEqQ]
        ext p
        simp only [Set.mem_ofPred_eq, hHalfNonnegIff p]
        constructor
        · intro hAll
          refine ⟨?_, fun j _ _ => hAll j⟩
          have hprev := hAll ⟨i_prev, hi_prev_lt⟩
          rw [hGetCongr Q _ i.isLt hIdx.1] at hprev
          change 0 ≤ det2D (q_cur - q_prev) (p - q_prev) at hprev
          rw [hEllPrevScale p] at hprev
          exact nonneg_of_mul_nonneg_right hprev hLamIoo.1
        · rintro ⟨hNew, hRest⟩ j
          by_cases hj1 : j.val = i_prev
          · rw [hGetCongr Q j.isLt hi_prev_lt hj1,
              hGetCongr Q (Nat.mod_lt (j.val + 1) hM0) i.isLt (by rw [hj1]; exact hIdx.1)]
            change 0 ≤ det2D (q_cur - q_prev) (p - q_prev)
            rw [hEllPrevScale p]
            exact mul_nonneg (le_of_lt hLamIoo.1) hNew
          · by_cases hj2 : j.val = i.val
            · rw [hGetCongr Q j.isLt i.isLt hj2,
                hGetCongr Q (Nat.mod_lt (j.val + 1) hM0) hi_next_lt (by rw [hj2])]
              change 0 ≤ det2D (q_next - q_cur) (p - q_cur)
              rw [hEllCurScale p]
              exact mul_nonneg (by linarith [hLamIoo.2]) hNew
            · exact hRest j hj1 hj2
      · refine ⟨p_int, ?_, ?_⟩
        · refine (hHalfPosIff p_int).mpr ⟨?_, fun j _ _ => hp_int_pos j⟩
          have hprev := hp_int_pos ⟨i_prev, hi_prev_lt⟩
          rw [hGetCongr Q _ i.isLt hIdx.1] at hprev
          change 0 < det2D (q_cur - q_prev) (p_int - q_prev) at hprev
          rw [hEllPrevScale p_int] at hprev
          exact pos_of_mul_pos_right hprev (le_of_lt hLamIoo.1)
        · have hEdgeSum := hWind.2.1 q_prev q_next q_cur p_int hq_cur_seg
          have hwDiff := hwRayDiff p_int
          omega
    exact ⟨hWeakSub, Or.inr ⟨hDetZero, ⟨lam, hLamIoo, hQcurEq⟩, hCEq, hPolyEdgeEq⟩⟩


theorem convex_disk_param_strict_ear_paste : ∀ (N : ℕ) (tris : List (Finset (Fin N))) (cyc : List (Fin N))
      (Q : List (ℝ × ℝ)) (i : Fin cyc.length) (f₀ : Finset (Fin N))
      (hQLen : Q.length = cyc.length),
      let M : ℕ := cyc.length
      let Q_sub : List (ℝ × ℝ) := Q.take i.val ++ Q.drop (i.val + 1)
      let cyc_sub : List (Fin N) := cyc.take i.val ++ cyc.drop (i.val + 1)
      let q_prev : ℝ × ℝ := Q[(i.val + M - 1) % M]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hQLen.symm)
      let q_cur : ℝ × ℝ := Q[i.val]'(Nat.lt_of_lt_of_eq i.isLt hQLen.symm)
      let q_next : ℝ × ℝ := Q[(i.val + 1) % M]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hQLen.symm)
      let C : Set (ℝ × ℝ) := convexHull ℝ {q : ℝ × ℝ | q ∈ Q}
      let C_sub : Set (ℝ × ℝ) := convexHull ℝ {q : ℝ × ℝ | q ∈ Q_sub}
      IsCombDisk2 N tris →
      IsBdryCycleWalk2 N tris cyc →
      IsWeakConvexCCW Q →
      IsEarPeel N tris cyc i f₀ →
      0 < det2D (q_cur - q_prev) (q_next - q_prev) →
      (∀ p ∈ C_sub, 0 ≤ det2D (q_next - q_prev) (p - q_prev)) →
      C = C_sub ∪ triHull2D (q_prev, q_cur, q_next) →
      C_sub ∩ triHull2D (q_prev, q_cur, q_next) = segment ℝ q_prev q_next →
      Disjoint (openSegment ℝ q_prev q_next) (polyEdgeSet2D Q) →
      ∀ (pTris' : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (Φ' : ℝ × ℝ → (Fin N → ℝ)),
        ConvexDiskParamData N (tris.erase f₀) cyc_sub Q_sub pTris' Φ' →
        ∃ (pTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (Φ : ℝ × ℝ → (Fin N → ℝ)),
          ConvexDiskParamData N tris cyc Q pTris Φ :=
by
  classical
  intro N tris cyc Q i f₀ hQLen M Q_sub cyc_sub q_prev q_cur q_next C C_sub
    _hDisk hWalk hWeak hEar hDetPos hNonneg hUnion hInter _hDisj pTris' Φ' hData'
  have hM_eq : cyc.length = M := rfl
  have hQLenM : Q.length = M := hQLen
  have hM_pos : 0 < M := Nat.zero_lt_of_lt i.isLt
  have hPrevLtQ : (i.val + M - 1) % M < Q.length :=
    Nat.lt_of_lt_of_eq (Nat.mod_lt _ hM_pos) hQLen.symm
  have hCurLtQ : i.val < Q.length :=
    Nat.lt_of_lt_of_eq i.isLt hQLen.symm
  have hNextLtQ : (i.val + 1) % M < Q.length :=
    Nat.lt_of_lt_of_eq (Nat.mod_lt _ hM_pos) hQLen.symm
  set T_ear : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := (q_prev, q_cur, q_next)
  let b_prev : Fin N := cyc[(i.val + M - 1) % M]'(Nat.mod_lt _ hM_pos)
  let b_cur : Fin N := cyc[i.val]'i.isLt
  let b_next : Fin N := cyc[(i.val + 1) % M]'(Nat.mod_lt _ hM_pos)

  rcases hEar with ⟨hM4, hf₀_mem, hf₀_eq, hb_cur_not_verts, hChord_not_bdry,
    _hEraseLen, _hDisk', _hWalk', hCarrUnion, hCarrInter, hBdryEdgesEq⟩
  rcases hData' with ⟨hQLen_sub, hDet', hVertsNe', hConf', hDisjInt', hCov',
    hBdryTri', hPerm', hCont', hInj', hImg', hAff', hProp', hSeg'⟩

  have hf₀_b : f₀ = ({b_prev, b_cur, b_next} : Finset (Fin N)) := hf₀_eq
  have hCov_sub : C_sub = {p : ℝ × ℝ | ∃ T ∈ pTris', p ∈ triHull2D T} := hCov'

  
  
  
  have hIdxCongr : ∀ {α : Type} (L : List α) (a b : ℕ) (ha : a < L.length) (hb : b < L.length),
      a = b → L[a]'ha = L[b]'hb := by
    rintro α L a _ ha _ rfl
    rfl

  have hModSucc : ∀ {m a : ℕ}, a < m → (a + 1) % m = if a + 1 = m then 0 else a + 1 := by
    intro m a ha
    split_ifs with h
    · rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)

  let i_prev : ℕ := (i.val + M - 1) % M
  let i_next : ℕ := (i.val + 1) % M
  have hi_prev_eq : i_prev = if i.val = 0 then M - 1 else i.val - 1 := by
    dsimp only [i_prev]
    split_ifs with h0
    · rw [h0, zero_add]
      exact Nat.mod_eq_of_lt (by omega)
    · have hRew : i.val + M - 1 = (i.val - 1) + M := by omega
      rw [hRew, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
  have hi_next_eq : i_next = if i.val + 1 = M then 0 else i.val + 1 :=
    hModSucc i.isLt
  have hi_prev_lt : i_prev < M := Nat.mod_lt _ hM_pos
  have hi_next_lt : i_next < M := Nat.mod_lt _ hM_pos
  have hi_prev_succ : (i_prev + 1) % M = i.val := by
    rw [hModSucc hi_prev_lt, hi_prev_eq]
    split_ifs <;> omega
  have hi_prev_ne_cur : i_prev ≠ i.val := by
    rw [hi_prev_eq]; split_ifs <;> omega
  have hi_cur_ne_next : i.val ≠ i_next := by
    rw [hi_next_eq]; split_ifs <;> omega
  have hi_prev_ne_next : i_prev ≠ i_next := by
    rw [hi_prev_eq, hi_next_eq]; split_ifs <;> omega

  have hb_prev_ne_cur : b_prev ≠ b_cur := by
    intro h
    exact hi_prev_ne_cur ((hWalk.2.1.getElem_inj_iff).mp h)
  have hb_cur_ne_next : b_cur ≠ b_next := by
    intro h
    exact hi_cur_ne_next ((hWalk.2.1.getElem_inj_iff).mp h)
  have hb_prev_ne_next : b_prev ≠ b_next := by
    intro h
    exact hi_prev_ne_next ((hWalk.2.1.getElem_inj_iff).mp h)

  have hCycSubLen : cyc_sub.length = M - 1 := by
    have hi_lt : i.val < cyc.length := i.isLt
    simp only [cyc_sub, M, List.length_append, List.length_take, List.length_drop]
    omega
  have hQSubLen : Q_sub.length = M - 1 := hQLen_sub.trans hCycSubLen

  let skipIdx : ℕ → ℕ := fun k => if k < i.val then k else k + 1
  let k_new : ℕ := if i.val = 0 then M - 2 else i.val - 1
  let invIdx : ℕ → ℕ := fun j => if j < i.val then j else j - 1

  have hSkipLt : ∀ {k : ℕ}, k < M - 1 → skipIdx k < M := by
    intro k hk; dsimp only [skipIdx]; split_ifs <;> omega
  have hSkipNeCur : ∀ {k : ℕ}, k < M - 1 → skipIdx k ≠ i.val := by
    intro k hk; dsimp only [skipIdx]; split_ifs <;> omega
  have hSkipInj : ∀ {k₁ k₂ : ℕ}, skipIdx k₁ = skipIdx k₂ → k₁ = k₂ := by
    intro k₁ k₂ h; dsimp only [skipIdx] at h; split_ifs at h <;> omega

  have hGetSub : ∀ {α : Type} (L : List α) (hLen : L.length = M) (k : ℕ)
      (hk_sub : k < (L.take i.val ++ L.drop (i.val + 1)).length)
      (hk_full : skipIdx k < L.length),
      (L.take i.val ++ L.drop (i.val + 1))[k]'hk_sub = L[skipIdx k]'hk_full := by
    intro α L hLen k hk_sub hk_full
    have hTakeLen : (L.take i.val).length = i.val := by
      rw [List.length_take, hLen]
      exact Nat.min_eq_left (Nat.le_of_lt i.isLt)
    by_cases hki : k < i.val
    · have hk_take : k < (L.take i.val).length := hTakeLen.symm ▸ hki
      rw [List.getElem_append_left hk_take, List.getElem_take]
      refine hIdxCongr L k (skipIdx k) _ hk_full ?_
      dsimp only [skipIdx]
      simp [hki]
    · have hk_ge : (L.take i.val).length ≤ k := hTakeLen.symm ▸ Nat.le_of_not_lt hki
      rw [List.getElem_append_right hk_ge, List.getElem_drop]
      refine hIdxCongr L (i.val + 1 + (k - (L.take i.val).length)) (skipIdx k) _ hk_full ?_
      rw [hTakeLen]
      dsimp only [skipIdx]
      simp [hki]
      omega

  have hGetQsub : ∀ (k : ℕ) (hk : k < Q_sub.length) (hs : skipIdx k < Q.length),
      Q_sub[k]'hk = Q[skipIdx k]'hs :=
    fun k hk hs => hGetSub Q hQLenM k hk hs

  have hGetCycSub : ∀ (k : ℕ) (hk : k < cyc_sub.length) (hs : skipIdx k < cyc.length),
      cyc_sub[k]'hk = cyc[skipIdx k]'hs :=
    fun k hk hs => hGetSub cyc hM_eq k hk hs

  have hk_new_lt : k_new < M - 1 := by
    dsimp only [k_new]; split_ifs <;> omega
  have hSkip_knew : skipIdx k_new = i_prev := by
    dsimp only [skipIdx, k_new]; rw [hi_prev_eq]; split_ifs <;> omega
  have hSkip_knew_succ : skipIdx ((k_new + 1) % (M - 1)) = i_next := by
    rw [hModSucc hk_new_lt, hi_next_eq]
    dsimp only [skipIdx, k_new]
    split_ifs <;> omega
  have hSkipOther_ne_prev : ∀ {k : ℕ}, k < M - 1 → k ≠ k_new → skipIdx k ≠ i_prev := by
    intro k hk hne
    dsimp only [skipIdx, k_new] at *
    rw [hi_prev_eq]
    split_ifs at * <;> omega
  have hSkipOther_succ : ∀ {k : ℕ}, k < M - 1 → k ≠ k_new →
      skipIdx ((k + 1) % (M - 1)) = (skipIdx k + 1) % M := by
    intro k hk hne
    rw [hModSucc hk, hModSucc (hSkipLt hk)]
    dsimp only [skipIdx, k_new] at *
    split_ifs at * <;> omega
  have hInvLt : ∀ {j : ℕ}, j < M → j ≠ i.val → invIdx j < M - 1 := by
    intro j hj hne; dsimp only [invIdx]; split_ifs <;> omega
  have hInvNe : ∀ {j : ℕ}, j < M → j ≠ i.val → j ≠ i_prev → invIdx j ≠ k_new := by
    intro j hj hne1 hne2
    dsimp only [invIdx, k_new]
    rw [hi_prev_eq] at hne2
    split_ifs at * <;> omega
  have hSkipInv : ∀ {j : ℕ}, j ≠ i.val → skipIdx (invIdx j) = j := by
    intro j hne; dsimp only [skipIdx, invIdx]; split_ifs <;> omega

  
  have hk_new_cyc : k_new < cyc_sub.length := by omega
  have hk_new_Q : k_new < Q_sub.length := by omega
  have hk_new_succ_cyc : (k_new + 1) % cyc_sub.length < cyc_sub.length :=
    Nat.mod_lt _ (by omega)
  have hk_new_succ_Q : (k_new + 1) % cyc_sub.length < Q_sub.length := by omega

  have hQsub_knew : Q_sub[k_new]'hk_new_Q = q_prev := by
    have hs : skipIdx k_new < Q.length := by have := hSkipLt hk_new_lt; omega
    exact (hGetQsub k_new hk_new_Q hs).trans (hIdxCongr Q _ _ hs hPrevLtQ hSkip_knew)

  have hQsub_knew_succ : Q_sub[(k_new + 1) % cyc_sub.length]'hk_new_succ_Q = q_next := by
    have hModEq : (k_new + 1) % cyc_sub.length = (k_new + 1) % (M - 1) := by rw [hCycSubLen]
    have hk1_lt : (k_new + 1) % (M - 1) < M - 1 := Nat.mod_lt _ (by omega)
    have hk1_Q : (k_new + 1) % (M - 1) < Q_sub.length := by omega
    have hs : skipIdx ((k_new + 1) % (M - 1)) < Q.length := by have := hSkipLt hk1_lt; omega
    exact (hIdxCongr Q_sub _ _ hk_new_succ_Q hk1_Q hModEq).trans
      ((hGetQsub _ hk1_Q hs).trans (hIdxCongr Q _ _ hs hNextLtQ hSkip_knew_succ))

  have hCycSub_knew : cyc_sub[k_new]'hk_new_cyc = b_prev := by
    have hs : skipIdx k_new < cyc.length := hSkipLt hk_new_lt
    exact (hGetCycSub k_new hk_new_cyc hs).trans (hIdxCongr cyc _ _ hs _ hSkip_knew)

  have hCycSub_knew_succ : cyc_sub[(k_new + 1) % cyc_sub.length]'hk_new_succ_cyc = b_next := by
    have hModEq : (k_new + 1) % cyc_sub.length = (k_new + 1) % (M - 1) := by rw [hCycSubLen]
    have hk1_lt : (k_new + 1) % (M - 1) < M - 1 := Nat.mod_lt _ (by omega)
    have hk1_c : (k_new + 1) % (M - 1) < cyc_sub.length := by omega
    have hs : skipIdx ((k_new + 1) % (M - 1)) < cyc.length := hSkipLt hk1_lt
    exact (hIdxCongr cyc_sub _ _ hk_new_succ_cyc hk1_c hModEq).trans
      ((hGetCycSub _ hk1_c hs).trans (hIdxCongr cyc _ _ hs _ hSkip_knew_succ))

  
  
  
  let Δ_ear : ℝ := det2D (q_cur - q_prev) (q_next - q_prev)
  have hΔ_pos : 0 < Δ_ear := hDetPos
  have hΔ_ne : Δ_ear ≠ 0 := ne_of_gt hΔ_pos
  let ℓ_new : ℝ × ℝ → ℝ := fun p => det2D (q_next - q_prev) (p - q_prev)
  let β_ear : ℝ × ℝ → ℝ := fun p => -ℓ_new p / Δ_ear
  let γ_ear : ℝ × ℝ → ℝ := fun p => det2D (q_cur - q_prev) (p - q_prev) / Δ_ear
  let α_ear : ℝ × ℝ → ℝ := fun p => 1 - β_ear p - γ_ear p

  have hPrevNeNext : q_prev ≠ q_next := by
    intro hEq
    have hZero : det2D (q_cur - q_prev) (q_next - q_prev) = 0 := by
      rw [hEq]; simp [det2D]
    linarith [hDetPos]

  have hBarySum : ∀ p : ℝ × ℝ, α_ear p + β_ear p + γ_ear p = 1 := fun p => by
    dsimp only [α_ear]; ring

  have hAlphaEdge : ∀ p : ℝ × ℝ,
      α_ear p = det2D (q_next - q_cur) (p - q_cur) / Δ_ear := by
    intro p
    dsimp only [α_ear, β_ear, γ_ear]
    field_simp [hΔ_ne]
    dsimp only [ℓ_new, Δ_ear, det2D]
    simp only [Prod.fst_sub, Prod.snd_sub]
    ring

  have hBaryRecon : ∀ p : ℝ × ℝ,
      α_ear p • q_prev + β_ear p • q_cur + γ_ear p • q_next = p := by
    intro p
    ext <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      dsimp only [α_ear, β_ear, γ_ear] <;>
      field_simp [hΔ_ne] <;>
      dsimp only [ℓ_new, Δ_ear, det2D] <;>
      simp only [Prod.fst_sub, Prod.snd_sub] <;>
      ring

  have hBaryEval : ∀ (a b c : ℝ), a + b + c = 1 →
      let p := a • q_prev + b • q_cur + c • q_next
      α_ear p = a ∧ β_ear p = b ∧ γ_ear p = c := by
    intro a b c habc p
    have ha : a = 1 - b - c := by linarith
    have hβ : β_ear p = b := by
      dsimp only [β_ear]
      field_simp [hΔ_ne]
      dsimp only [p, ℓ_new, Δ_ear, det2D]
      rw [ha]
      simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have hγ : γ_ear p = c := by
      dsimp only [γ_ear]
      field_simp [hΔ_ne]
      dsimp only [p, Δ_ear, det2D]
      rw [ha]
      simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    refine ⟨?_, hβ, hγ⟩
    dsimp only [α_ear]
    rw [hβ, hγ, ha]

  have hMemTri3 : ∀ {a b c : ℝ}, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c = 1 →
      a • q_prev + b • q_cur + c • q_next ∈ triHull2D T_ear := by
    intro a b c ha hb hc habc
    have hConvEar : Convex ℝ (triHull2D T_ear) := convex_convexHull ℝ _
    have hq1 : q_prev ∈ triHull2D T_ear := subset_convexHull ℝ _ (Or.inl rfl)
    have hq2 : q_cur ∈ triHull2D T_ear := subset_convexHull ℝ _ (Or.inr (Or.inl rfl))
    have hq3 : q_next ∈ triHull2D T_ear := subset_convexHull ℝ _ (Or.inr (Or.inr rfl))
    rcases lt_or_eq_of_le (add_nonneg hb hc) with hs_pos | hs_zero
    · let s : ℝ := b + c
      have hs_ne : s ≠ 0 := ne_of_gt hs_pos
      let z : ℝ × ℝ := (b / s) • q_cur + (c / s) • q_next
      have hz : z ∈ triHull2D T_ear := by
        refine hConvEar hq2 hq3 (div_nonneg hb (le_of_lt hs_pos))
          (div_nonneg hc (le_of_lt hs_pos)) ?_
        dsimp only [s]
        field_simp [hs_ne]
      have hComb : a • q_prev + s • z ∈ triHull2D T_ear :=
        hConvEar hq1 hz ha (le_of_lt hs_pos) (by dsimp only [s]; linarith)
      have hEqPt : a • q_prev + s • z = a • q_prev + b • q_cur + c • q_next := by
        ext <;>
          simp only [z, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
          field_simp [hs_ne] <;>
          ring
      rwa [← hEqPt]
    · have hb0 : b = 0 := by linarith
      have hc0 : c = 0 := by linarith
      have ha1 : a = 1 := by linarith
      rw [ha1, hb0, hc0]
      simpa using hq1

  have hTriEarBary : ∀ p ∈ triHull2D T_ear,
      0 ≤ α_ear p ∧ 0 ≤ β_ear p ∧ 0 ≤ γ_ear p := by
    let H_bary : Set (ℝ × ℝ) := {p | 0 ≤ α_ear p ∧ 0 ≤ β_ear p ∧ 0 ≤ γ_ear p}
    suffices hSub : triHull2D T_ear ⊆ H_bary from fun p hp => hSub hp
    refine convexHull_min ?_ ?_
    · intro p hp
      rcases hp with rfl | rfl | rfl
      · have h := hBaryEval 1 0 0 (by ring)
        dsimp only at h
        simp only [one_smul, zero_smul, add_zero] at h
        exact ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2]⟩
      · have h := hBaryEval 0 1 0 (by ring)
        dsimp only at h
        simp only [one_smul, zero_smul, zero_add, add_zero] at h
        exact ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2]⟩
      · have h := hBaryEval 0 0 1 (by ring)
        dsimp only at h
        simp only [one_smul, zero_smul, zero_add] at h
        exact ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2]⟩
    · intro x hx y hy u v hu hv huv
      have hCombEq : u • x + v • y =
          (u * α_ear x + v * α_ear y) • q_prev +
          (u * β_ear x + v * β_ear y) • q_cur +
          (u * γ_ear x + v * γ_ear y) • q_next := by
        conv_lhs => rw [← hBaryRecon x, ← hBaryRecon y]
        ext <;>
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
          ring
      have hSumUV : (u * α_ear x + v * α_ear y) + (u * β_ear x + v * β_ear y) +
          (u * γ_ear x + v * γ_ear y) = 1 := by
        calc (u * α_ear x + v * α_ear y) + (u * β_ear x + v * β_ear y) +
              (u * γ_ear x + v * γ_ear y)
            = u * (α_ear x + β_ear x + γ_ear x) + v * (α_ear y + β_ear y + γ_ear y) := by ring
          _ = u * 1 + v * 1 := by rw [hBarySum x, hBarySum y]
          _ = 1 := by linarith
      have hEv := hBaryEval _ _ _ hSumUV
      dsimp only at hEv
      rw [← hCombEq] at hEv
      refine ⟨?_, ?_, ?_⟩
      · rw [hEv.1]; exact add_nonneg (mul_nonneg hu hx.1) (mul_nonneg hv hy.1)
      · rw [hEv.2.1]; exact add_nonneg (mul_nonneg hu hx.2.1) (mul_nonneg hv hy.2.1)
      · rw [hEv.2.2]; exact add_nonneg (mul_nonneg hu hx.2.2) (mul_nonneg hv hy.2.2)

  have hSeam_ear : ∀ p ∈ triHull2D T_ear, ℓ_new p ≤ 0 := by
    intro p hp
    have hβ_nonneg : 0 ≤ -ℓ_new p / Δ_ear := (hTriEarBary p hp).2.1
    have hMul : 0 ≤ (-ℓ_new p / Δ_ear) * Δ_ear := mul_nonneg hβ_nonneg (le_of_lt hΔ_pos)
    rw [div_mul_cancel₀ _ hΔ_ne] at hMul
    linarith

  have hSeam_sub : ∀ p ∈ C_sub, ℓ_new p ≤ 0 → p ∈ segment ℝ q_prev q_next := by
    intro p hp_sub hℓ
    have hp_C : p ∈ C := by
      rw [hUnion]
      exact Or.inl hp_sub
    let r_prev : Fin Q.length := ⟨i_prev, hPrevLtQ⟩
    let r_cur : Fin Q.length := ⟨i.val, hCurLtQ⟩
    have hW_prev := hWeak.2.1 r_prev p hp_C
    have hW_cur := hWeak.2.1 r_cur p hp_C
    have hQ_rprev : Q[r_prev.val]'r_prev.isLt = q_prev := rfl
    have hQ_rprev_next :
        Q[(r_prev.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r_prev.isLt)) = q_cur := by
      refine hIdxCongr Q _ _ _ hCurLtQ ?_
      dsimp only [r_prev]
      rw [hQLenM]
      exact hi_prev_succ
    have hQ_rcur : Q[r_cur.val]'r_cur.isLt = q_cur := rfl
    have hQ_rcur_next :
        Q[(r_cur.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r_cur.isLt)) = q_next := by
      refine hIdxCongr Q _ _ _ hNextLtQ ?_
      dsimp only [r_cur]
      rw [hQLenM]
    rw [hQ_rprev, hQ_rprev_next] at hW_prev
    rw [hQ_rcur, hQ_rcur_next] at hW_cur
    have hγ0 : 0 ≤ γ_ear p := div_nonneg hW_prev (le_of_lt hΔ_pos)
    have hα0 : 0 ≤ α_ear p := by
      rw [hAlphaEdge p]
      exact div_nonneg hW_cur (le_of_lt hΔ_pos)
    have hβ0 : 0 ≤ β_ear p := div_nonneg (by linarith) (le_of_lt hΔ_pos)
    have hp_ear : p ∈ triHull2D T_ear := by
      rw [← hBaryRecon p]
      exact hMemTri3 hα0 hβ0 hγ0 (hBarySum p)
    have hp_inter : p ∈ C_sub ∩ triHull2D T_ear := ⟨hp_sub, hp_ear⟩
    rwa [hInter] at hp_inter

  
  
  
  let pTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) := pTris' ++ [T_ear]

  have hSubCov : ∀ T ∈ pTris', triHull2D T ⊆ C_sub := by
    intro T hT p hp
    rw [hCov_sub]
    exact ⟨T, hT, hp⟩

  have hVertsSubSub : ∀ T ∈ pTris', tri2Verts T ⊆ C_sub :=
    fun T hT => (subset_convexHull ℝ (tri2Verts T)).trans (hSubCov T hT)

  have hQcurNotSub : q_cur ∉ C_sub := by
    intro hq
    have h1 : 0 ≤ det2D (q_next - q_prev) (q_cur - q_prev) := hNonneg q_cur hq
    have h2 : det2D (q_next - q_prev) (q_cur - q_prev) = -Δ_ear := by
      dsimp only [Δ_ear, det2D]
      simp only [Prod.fst_sub, Prod.snd_sub]
      ring
    linarith

  
  have hDet_all : ∀ T ∈ pTris, 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) := by
    intro T hT
    rcases List.mem_append.mp hT with hT' | hTear
    · exact hDet' T hT'
    · rw [List.mem_singleton.mp hTear]
      exact hDetPos

  
  have hVertsNe_ear : ∀ T ∈ pTris', tri2Verts T ≠ tri2Verts T_ear := by
    intro T hT hEq
    have hq_in_ear : q_cur ∈ tri2Verts T_ear := Or.inr (Or.inl rfl)
    rw [← hEq] at hq_in_ear
    exact hQcurNotSub (hVertsSubSub T hT hq_in_ear)

  have hVertsNe_all : ∀ r s : Fin pTris.length, r ≠ s →
      tri2Verts (pTris[r.val]'r.isLt) ≠ tri2Verts (pTris[s.val]'s.isLt) := by
    intro r s hrs
    have hr_len : r.val < pTris'.length + 1 := by
      simpa only [pTris, List.length_append, List.length_singleton] using r.isLt
    have hs_len : s.val < pTris'.length + 1 := by
      simpa only [pTris, List.length_append, List.length_singleton] using s.isLt
    by_cases hr : r.val < pTris'.length <;> by_cases hs : s.val < pTris'.length
    · simp only [pTris, List.getElem_append_left hr, List.getElem_append_left hs]
      refine hVertsNe' ⟨r.val, hr⟩ ⟨s.val, hs⟩ ?_
      intro hEq
      exact hrs (Fin.ext (Fin.mk.inj hEq))
    · have hs_eq : s.val - pTris'.length = 0 := by omega
      simp only [pTris, List.getElem_append_left hr,
        List.getElem_append_right (Nat.le_of_not_lt hs), hs_eq, List.getElem_cons_zero]
      exact hVertsNe_ear _ (List.getElem_mem _)
    · have hr_eq : r.val - pTris'.length = 0 := by omega
      simp only [pTris, List.getElem_append_right (Nat.le_of_not_lt hr), hr_eq,
        List.getElem_cons_zero, List.getElem_append_left hs]
      exact (hVertsNe_ear _ (List.getElem_mem _)).symm
    · exfalso
      exact hrs (Fin.ext (by omega))

  
  have hEllSegZero : ∀ y ∈ segment ℝ q_prev q_next, ℓ_new y = 0 := by
    intro y hy
    rw [segment_eq_image] at hy
    rcases hy with ⟨t, _, rfl⟩
    dsimp only [ℓ_new, det2D]
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring

  have hConf_ear : ∀ T ∈ pTris',
      triHull2D T ∩ triHull2D T_ear = convexHull ℝ (tri2Verts T ∩ tri2Verts T_ear) := by
    obtain ⟨T₀, hT₀_mem, hT₀_prev, hT₀_next⟩ :=
      hBdryTri' ⟨k_new, hk_new_cyc⟩ hk_new_Q hk_new_succ_Q
    rw [hQsub_knew] at hT₀_prev
    rw [hQsub_knew_succ] at hT₀_next
    have hExistU₀ : ∃ u₀ ∈ tri2Verts T₀,
        tri2Verts T₀ ⊆ ({q_prev, q_next, u₀} : Set (ℝ × ℝ)) ∧
        (det2D (T₀.2.1 - T₀.1) (T₀.2.2 - T₀.1) = ℓ_new u₀ ∨
         det2D (T₀.2.1 - T₀.1) (T₀.2.2 - T₀.1) = -ℓ_new u₀) := by
      rcases T₀ with ⟨a₀, b₀, c₀⟩
      have hPrev3 : q_prev = a₀ ∨ q_prev = b₀ ∨ q_prev = c₀ := by
        simpa [tri2Verts] using hT₀_prev
      have hNext3 : q_next = a₀ ∨ q_next = b₀ ∨ q_next = c₀ := by
        simpa [tri2Verts] using hT₀_next
      rcases hPrev3 with hp | hp | hp <;> rcases hNext3 with hn | hn | hn
      · exact absurd (hp.trans hn.symm) hPrevNeNext
      · refine ⟨c₀, Or.inr (Or.inr rfl), ?_, Or.inl ?_⟩
        · intro x hx; rw [hp, hn]; exact hx
        · dsimp only [ℓ_new, det2D]; rw [hp, hn]
      · refine ⟨b₀, Or.inr (Or.inl rfl), ?_, Or.inr ?_⟩
        · intro x hx; rw [hp, hn]; rcases hx with rfl | rfl | rfl <;> simp
        · dsimp only [ℓ_new, det2D]; rw [hp, hn]; simp only [Prod.fst_sub, Prod.snd_sub]; ring
      · refine ⟨c₀, Or.inr (Or.inr rfl), ?_, Or.inr ?_⟩
        · intro x hx; rw [hp, hn]; rcases hx with rfl | rfl | rfl <;> simp
        · dsimp only [ℓ_new, det2D]; rw [hp, hn]; simp only [Prod.fst_sub, Prod.snd_sub]; ring
      · exact absurd (hp.trans hn.symm) hPrevNeNext
      · refine ⟨a₀, Or.inl rfl, ?_, Or.inl ?_⟩
        · intro x hx; rw [hp, hn]; rcases hx with rfl | rfl | rfl <;> simp
        · dsimp only [ℓ_new, det2D]; rw [hp, hn]; simp only [Prod.fst_sub, Prod.snd_sub]; ring
      · refine ⟨b₀, Or.inr (Or.inl rfl), ?_, Or.inl ?_⟩
        · intro x hx; rw [hp, hn]; rcases hx with rfl | rfl | rfl <;> simp
        · dsimp only [ℓ_new, det2D]; rw [hp, hn]; simp only [Prod.fst_sub, Prod.snd_sub]; ring
      · refine ⟨a₀, Or.inl rfl, ?_, Or.inr ?_⟩
        · intro x hx; rw [hp, hn]; rcases hx with rfl | rfl | rfl <;> simp
        · dsimp only [ℓ_new, det2D]; rw [hp, hn]; simp only [Prod.fst_sub, Prod.snd_sub]; ring
      · exact absurd (hp.trans hn.symm) hPrevNeNext
    obtain ⟨u₀, hu₀_in_T₀, hT₀_sub, hT₀_det_sign⟩ := hExistU₀
    have hDetT₀ : 0 < det2D (T₀.2.1 - T₀.1) (T₀.2.2 - T₀.1) := hDet' T₀ hT₀_mem
    have hu₀_nonneg : 0 ≤ ℓ_new u₀ :=
      hNonneg u₀ (hVertsSubSub T₀ hT₀_mem hu₀_in_T₀)
    have hu₀_pos : 0 < ℓ_new u₀ := by
      rcases hT₀_det_sign with hPos | hNeg <;> linarith
    have hSegSubT₀ : segment ℝ q_prev q_next ⊆ triHull2D T₀ :=
      (convex_convexHull ℝ (tri2Verts T₀)).segment_subset
        (subset_convexHull ℝ _ hT₀_prev) (subset_convexHull ℝ _ hT₀_next)
    intro T hT
    refine Set.Subset.antisymm ?_ ?_
    · intro p ⟨hp_T, hp_ear⟩
      have hp_seg : p ∈ segment ℝ q_prev q_next := by
        rw [← hInter]
        exact ⟨hSubCov T hT hp_T, hp_ear⟩
      have hp_zero : ℓ_new p = 0 := hEllSegZero p hp_seg
      have hp_T₀ : p ∈ triHull2D T₀ := hSegSubT₀ hp_seg
      have hp_S : p ∈ convexHull ℝ (tri2Verts T ∩ tri2Verts T₀) := by
        rw [← hConf' T hT T₀ hT₀_mem]
        exact ⟨hp_T, hp_T₀⟩
      let S : Set (ℝ × ℝ) := tri2Verts T ∩ tri2Verts T₀
      let S' : Set (ℝ × ℝ) := S \ {u₀}
      have hS'_sub_pair : S' ⊆ ({q_prev, q_next} : Set (ℝ × ℝ)) := by
        intro x ⟨hxS, hx_ne⟩
        rcases hT₀_sub hxS.2 with rfl | rfl | hxu
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd hxu hx_ne
      have hS'_sub_target : S' ⊆ tri2Verts T ∩ tri2Verts T_ear := by
        intro x hx
        refine ⟨hx.1.1, ?_⟩
        rcases hS'_sub_pair hx with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr rfl)
      by_cases hu₀_S : u₀ ∈ S
      · by_cases hS'_ne : S'.Nonempty
        · have hS_eq : S = insert u₀ S' := by
            ext x
            simp only [S', Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
            by_cases hx : x = u₀
            · subst hx; simp [hu₀_S]
            · simp [hx]
          change p ∈ convexHull ℝ S at hp_S
          rw [hS_eq, convexHull_insert hS'_ne] at hp_S
          rcases mem_convexJoin.mp hp_S with ⟨x_u, hx_u, z, hz, hp_uz⟩
          rw [Set.mem_singleton_iff.mp hx_u] at hp_uz
          have hz_seg : z ∈ segment ℝ q_prev q_next := by
            simpa only [convexHull_pair] using convexHull_mono hS'_sub_pair hz
          have hz_zero : ℓ_new z = 0 := hEllSegZero z hz_seg
          rw [segment_eq_image] at hp_uz
          rcases hp_uz with ⟨θ, hθ, hp_comb⟩
          have hEllComb : ℓ_new p = (1 - θ) * ℓ_new u₀ + θ * ℓ_new z := by
            rw [← hp_comb]
            dsimp only [ℓ_new, det2D]
            simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
              Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
            ring
          rw [hp_zero, hz_zero, mul_zero, add_zero] at hEllComb
          have hθ1 : θ = 1 := by nlinarith
          have hp_eq_z : p = z := by
            rw [← hp_comb, hθ1]
            simp
          rw [hp_eq_z]
          exact convexHull_mono hS'_sub_target hz
        · rw [Set.not_nonempty_iff_eq_empty] at hS'_ne
          have hS_sing : S = {u₀} := by
            ext x
            constructor
            · intro hx
              by_contra hx_ne
              have hx_in : x ∈ S' := ⟨hx, hx_ne⟩
              rw [hS'_ne] at hx_in
              exact hx_in
            · intro hx
              rw [Set.mem_singleton_iff.mp hx]
              exact hu₀_S
          change p ∈ convexHull ℝ S at hp_S
          rw [hS_sing, convexHull_singleton] at hp_S
          rw [Set.mem_singleton_iff.mp hp_S] at hp_zero
          linarith
      · have hS_eq_S' : S = S' := by
          ext x
          simp only [S', Set.mem_sdiff, Set.mem_singleton_iff]
          exact ⟨fun hx => ⟨hx, fun h => hu₀_S (h ▸ hx)⟩, fun hx => hx.1⟩
        change p ∈ convexHull ℝ S at hp_S
        rw [hS_eq_S'] at hp_S
        exact convexHull_mono hS'_sub_target hp_S
    · exact Set.subset_inter (convexHull_mono Set.inter_subset_left)
        (convexHull_mono Set.inter_subset_right)

  have hConf_all : ∀ T₁ ∈ pTris, ∀ T₂ ∈ pTris,
      triHull2D T₁ ∩ triHull2D T₂ = convexHull ℝ (tri2Verts T₁ ∩ tri2Verts T₂) := by
    intro T₁ h1 T₂ h2
    rcases List.mem_append.mp h1 with h1' | h1e <;>
      rcases List.mem_append.mp h2 with h2' | h2e
    · exact hConf' T₁ h1' T₂ h2'
    · rw [List.mem_singleton.mp h2e]
      exact hConf_ear T₁ h1'
    · rw [List.mem_singleton.mp h1e, Set.inter_comm, hConf_ear T₂ h2',
        Set.inter_comm (tri2Verts T₂)]
    · rw [List.mem_singleton.mp h1e, List.mem_singleton.mp h2e, Set.inter_self, Set.inter_self]
      rfl

  
  have hDisjInt_ear : ∀ T ∈ pTris',
      Disjoint (interior (triHull2D T)) (interior (triHull2D T_ear)) := by
    intro T hT
    rw [Set.disjoint_left]
    intro x hx_T hx_ear
    have hx_nonneg : 0 ≤ ℓ_new x :=
      hNonneg x (hSubCov T hT (interior_subset hx_T))
    obtain ⟨ε, hε_pos, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x hx_ear
    let d : ℝ × ℝ := q_next - q_prev
    let v_perp : ℝ × ℝ := (-d.2, d.1)
    have hd_sq_pos : 0 < d.1 ^ 2 + d.2 ^ 2 := by
      by_cases hd1 : d.1 = 0
      · have hd2 : d.2 ≠ 0 := by
          intro hd2
          apply hPrevNeNext
          simp only [d, Prod.fst_sub, Prod.snd_sub] at hd1 hd2
          ext <;> linarith
        nlinarith [sq_pos_of_ne_zero hd2, sq_nonneg d.1]
      · nlinarith [sq_pos_of_ne_zero hd1, sq_nonneg d.2]
    let δ : ℝ := ε / (2 * (‖v_perp‖ + 1))
    have hDenom_pos : 0 < 2 * (‖v_perp‖ + 1) := by linarith [norm_nonneg v_perp]
    have hδ_pos : 0 < δ := div_pos hε_pos hDenom_pos
    let y : ℝ × ℝ := x + δ • v_perp
    have hy_ball : y ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_eq_norm, show y - x = δ • v_perp by dsimp only [y]; abel,
        norm_smul, Real.norm_of_nonneg (le_of_lt hδ_pos)]
      have hle : δ * ‖v_perp‖ ≤ δ * (‖v_perp‖ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hδ_pos)
      have hEqHalf : δ * (‖v_perp‖ + 1) = ε / 2 := by
        dsimp only [δ]
        have h1 : ‖v_perp‖ + 1 ≠ 0 := by linarith [norm_nonneg v_perp]
        field_simp [h1]
      linarith
    have hy_ear : y ∈ triHull2D T_ear := interior_subset (hBall hy_ball)
    have hy_le : ℓ_new y ≤ 0 := hSeam_ear y hy_ear
    have hy_ell : ℓ_new y = ℓ_new x + δ * (d.1 ^ 2 + d.2 ^ 2) := by
      dsimp only [y, ℓ_new, v_perp, d, det2D]
      simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    nlinarith

  have hDisjInt_all : ∀ r s : Fin pTris.length, r ≠ s →
      Disjoint (interior (triHull2D (pTris[r.val]'r.isLt)))
               (interior (triHull2D (pTris[s.val]'s.isLt))) := by
    intro r s hrs
    have hr_len : r.val < pTris'.length + 1 := by
      simpa only [pTris, List.length_append, List.length_singleton] using r.isLt
    have hs_len : s.val < pTris'.length + 1 := by
      simpa only [pTris, List.length_append, List.length_singleton] using s.isLt
    by_cases hr : r.val < pTris'.length <;> by_cases hs : s.val < pTris'.length
    · simp only [pTris, List.getElem_append_left hr, List.getElem_append_left hs]
      refine hDisjInt' ⟨r.val, hr⟩ ⟨s.val, hs⟩ ?_
      intro hEq
      exact hrs (Fin.ext (Fin.mk.inj hEq))
    · have hs_eq : s.val - pTris'.length = 0 := by omega
      simp only [pTris, List.getElem_append_left hr,
        List.getElem_append_right (Nat.le_of_not_lt hs), hs_eq, List.getElem_cons_zero]
      exact hDisjInt_ear _ (List.getElem_mem _)
    · have hr_eq : r.val - pTris'.length = 0 := by omega
      simp only [pTris, List.getElem_append_right (Nat.le_of_not_lt hr), hr_eq,
        List.getElem_cons_zero, List.getElem_append_left hs]
      exact (hDisjInt_ear _ (List.getElem_mem _)).symm
    · exfalso
      exact hrs (Fin.ext (by omega))

  
  have hCov_all : C = {p : ℝ × ℝ | ∃ T ∈ pTris, p ∈ triHull2D T} := by
    rw [hUnion, hCov_sub]
    ext p
    simp only [pTris, Set.mem_union, Set.mem_ofPred_eq, List.mem_append, List.mem_singleton]
    constructor
    · rintro (⟨T, hT, hp⟩ | hp_ear)
      · exact ⟨T, Or.inl hT, hp⟩
      · exact ⟨T_ear, Or.inr rfl, hp_ear⟩
    · rintro ⟨T, hT | rfl, hp⟩
      · exact Or.inl ⟨T, hT, hp⟩
      · exact Or.inr hp

  
  have hBdryTri_all : ∀ j : Fin M, ∀ hjQ : j.val < Q.length, ∀ hj1Q : (j.val + 1) % M < Q.length,
      ∃ T ∈ pTris, Q[j.val]'hjQ ∈ tri2Verts T ∧ Q[(j.val + 1) % M]'hj1Q ∈ tri2Verts T := by
    intro j hjQ hj1Q
    have hMemEar : T_ear ∈ pTris := List.mem_append_right _ (List.mem_singleton_self _)
    by_cases hj_prev : j.val = i_prev
    · refine ⟨T_ear, hMemEar, ?_, ?_⟩
      · have hEq : Q[j.val]'hjQ = q_prev := hIdxCongr Q _ _ hjQ hPrevLtQ hj_prev
        rw [hEq]; exact Or.inl rfl
      · have hj1_eq : (j.val + 1) % M = i.val := by rw [hj_prev, hi_prev_succ]
        have hEq : Q[(j.val + 1) % M]'hj1Q = q_cur := hIdxCongr Q _ _ hj1Q hCurLtQ hj1_eq
        rw [hEq]; exact Or.inr (Or.inl rfl)
    · by_cases hj_cur : j.val = i.val
      · refine ⟨T_ear, hMemEar, ?_, ?_⟩
        · have hEq : Q[j.val]'hjQ = q_cur := hIdxCongr Q _ _ hjQ hCurLtQ hj_cur
          rw [hEq]; exact Or.inr (Or.inl rfl)
        · have hj1_eq : (j.val + 1) % M = i_next := by rw [hj_cur]
          have hEq : Q[(j.val + 1) % M]'hj1Q = q_next := hIdxCongr Q _ _ hj1Q hNextLtQ hj1_eq
          rw [hEq]; exact Or.inr (Or.inr rfl)
      · let k : ℕ := invIdx j.val
        have hk_lt : k < M - 1 := hInvLt j.isLt hj_cur
        have hk_ne : k ≠ k_new := hInvNe j.isLt hj_cur hj_prev
        have hk_cyc : k < cyc_sub.length := by omega
        have hk_Q : k < Q_sub.length := by omega
        have hk1_cyc : (k + 1) % cyc_sub.length < cyc_sub.length := Nat.mod_lt _ (by omega)
        have hk1_Q : (k + 1) % cyc_sub.length < Q_sub.length := by omega
        obtain ⟨T, hT_mem, hT_1, hT_2⟩ := hBdryTri' ⟨k, hk_cyc⟩ hk_Q hk1_Q
        have hs0 : skipIdx k < Q.length := by have := hSkipLt hk_lt; omega
        have hEq1 : Q_sub[k]'hk_Q = Q[j.val]'hjQ :=
          (hGetQsub k hk_Q hs0).trans (hIdxCongr Q _ _ hs0 hjQ (hSkipInv hj_cur))
        have hEq2 : Q_sub[(k + 1) % cyc_sub.length]'hk1_Q = Q[(j.val + 1) % M]'hj1Q := by
          have hModEq : (k + 1) % cyc_sub.length = (k + 1) % (M - 1) := by rw [hCycSubLen]
          have hk1_m : (k + 1) % (M - 1) < M - 1 := Nat.mod_lt _ (by omega)
          have hk1_Qm : (k + 1) % (M - 1) < Q_sub.length := by omega
          have hs1 : skipIdx ((k + 1) % (M - 1)) < Q.length := by have := hSkipLt hk1_m; omega
          have hSkipSucc : skipIdx ((k + 1) % (M - 1)) = (j.val + 1) % M := by
            rw [hSkipOther_succ hk_lt hk_ne, hSkipInv hj_cur]
          exact (hIdxCongr Q_sub _ _ hk1_Q hk1_Qm hModEq).trans
            ((hGetQsub _ hk1_Qm hs1).trans (hIdxCongr Q _ _ hs1 hj1Q hSkipSucc))
        rw [hEq1] at hT_1
        rw [hEq2] at hT_2
        exact ⟨T, List.mem_append_left _ hT_mem, hT_1, hT_2⟩

  
  have hPerm_all : ∃ intEdges : List ((ℝ × ℝ) × (ℝ × ℝ)),
      (triDirEdges pTris).Perm
        (polyDirEdges Q ++ intEdges ++ intEdges.map Prod.swap) := by
    obtain ⟨intEdges', hPerm_sub⟩ := hPerm'
    let f_sub : Fin Q_sub.length → (ℝ × ℝ) × (ℝ × ℝ) := fun k =>
      (Q_sub[k.val]'k.isLt,
       Q_sub[(k.val + 1) % Q_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))
    let f_Q : Fin Q.length → (ℝ × ℝ) × (ℝ × ℝ) := fun r =>
      (Q[r.val]'r.isLt,
       Q[(r.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)))
    let k_new_fin : Fin Q_sub.length := ⟨k_new, hk_new_Q⟩
    let survFin : List (Fin Q_sub.length) := (List.finRange Q_sub.length).erase k_new_fin
    let survEdges : List ((ℝ × ℝ) × (ℝ × ℝ)) := survFin.map f_sub
    have hf_sub_knew : f_sub k_new_fin = (q_prev, q_next) := by
      have hModEq : (k_new + 1) % Q_sub.length = (k_new + 1) % cyc_sub.length := by
        rw [hQLen_sub]
      have hEqPt : Q_sub[(k_new + 1) % Q_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk_new_Q)) =
          q_next :=
        (hIdxCongr Q_sub _ _ _ hk_new_succ_Q hModEq).trans hQsub_knew_succ
      dsimp only [f_sub, k_new_fin]
      rw [hQsub_knew, hEqPt]
    have hPolySubPerm : (polyDirEdges Q_sub).Perm ((q_prev, q_next) :: survEdges) := by
      have hp0 : (List.finRange Q_sub.length).Perm (k_new_fin :: survFin) :=
        List.perm_cons_erase (List.mem_finRange k_new_fin)
      have hp1 := hp0.map f_sub
      simpa only [polyDirEdges, List.map_cons, hf_sub_knew] using hp1
    let r_prev : Fin Q.length := ⟨i_prev, hPrevLtQ⟩
    let r_cur : Fin Q.length := ⟨i.val, hCurLtQ⟩
    have hr_ne : r_cur ≠ r_prev := by
      intro hEq
      exact hi_prev_ne_cur.symm (Fin.mk.inj hEq)
    let L₂ : List (Fin Q.length) := ((List.finRange Q.length).erase r_prev).erase r_cur
    have hFinQPerm : (List.finRange Q.length).Perm (r_prev :: r_cur :: L₂) := by
      have hp1 : (List.finRange Q.length).Perm (r_prev :: (List.finRange Q.length).erase r_prev) :=
        List.perm_cons_erase (List.mem_finRange r_prev)
      have hr_mem : r_cur ∈ (List.finRange Q.length).erase r_prev :=
        List.mem_erase_of_ne hr_ne |>.mpr (List.mem_finRange r_cur)
      have hp2 : ((List.finRange Q.length).erase r_prev).Perm (r_cur :: L₂) :=
        List.perm_cons_erase hr_mem
      exact hp1.trans (hp2.cons r_prev)
    have hf_Q_prev : f_Q r_prev = (q_prev, q_cur) := by
      have hEqNext : Q[(r_prev.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r_prev.isLt)) =
          q_cur := by
        refine hIdxCongr Q _ _ _ hCurLtQ ?_
        dsimp only [r_prev]
        rw [hQLenM]
        exact hi_prev_succ
      dsimp only [f_Q, r_prev]
      rw [hEqNext]
    have hf_Q_cur : f_Q r_cur = (q_cur, q_next) := by
      have hEqNext : Q[(r_cur.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r_cur.isLt)) =
          q_next := by
        refine hIdxCongr Q _ _ _ hNextLtQ ?_
        dsimp only [r_cur]
        rw [hQLenM]
      dsimp only [f_Q, r_cur]
      rw [hEqNext]
    let emb : Fin Q_sub.length → Fin Q.length := fun k =>
      ⟨skipIdx k.val, by have := hSkipLt (show k.val < M - 1 by omega); omega⟩
    have hEmbInj : Function.Injective emb := by
      intro a b h
      exact Fin.ext (hSkipInj (Fin.mk.inj h))
    let L₁ : List (Fin Q.length) := survFin.map emb
    have hNodup₁ : L₁.Nodup :=
      ((List.nodup_finRange Q_sub.length).erase k_new_fin).map hEmbInj
    have hNodup₂ : L₂.Nodup :=
      ((List.nodup_finRange Q.length).erase r_prev).erase r_cur
    have hMemEraseNodup : ∀ {α : Type} [DecidableEq α] {l : List α} (hl : l.Nodup) (a x : α),
        x ∈ l.erase a ↔ x ≠ a ∧ x ∈ l := by
      intro α _ l hl a x
      by_cases hxa : x = a
      · subst hxa
        simp [hl.not_mem_erase]
      · simp [List.mem_erase_of_ne hxa, hxa]
    have hToFinsetEq : L₁.toFinset = L₂.toFinset := by
      ext x
      simp only [List.mem_toFinset]
      have hxL₂ : x ∈ L₂ ↔ x ≠ r_cur ∧ x ≠ r_prev := by
        dsimp only [L₂]
        rw [hMemEraseNodup ((List.nodup_finRange Q.length).erase r_prev),
          hMemEraseNodup (List.nodup_finRange Q.length)]
        simp [List.mem_finRange]
      rw [hxL₂]
      constructor
      · intro hxL₁
        rcases List.mem_map.mp hxL₁ with ⟨k, hk_surv, rfl⟩
        have hk_ne_fin : k ≠ k_new_fin :=
          ((hMemEraseNodup (List.nodup_finRange Q_sub.length) k_new_fin k).mp hk_surv).1
        have hk_ne_val : k.val ≠ k_new := fun h => hk_ne_fin (Fin.ext h)
        have hk_lt : k.val < M - 1 := by omega
        refine ⟨?_, ?_⟩
        · intro hEq; exact hSkipNeCur hk_lt (Fin.mk.inj hEq)
        · intro hEq; exact hSkipOther_ne_prev hk_lt hk_ne_val (Fin.mk.inj hEq)
      · rintro ⟨hne_cur, hne_prev⟩
        have hx_lt_M : x.val < M := by omega
        have hx_ne_cur : x.val ≠ i.val := fun h => hne_cur (Fin.ext h)
        have hx_ne_prev : x.val ≠ i_prev := fun h => hne_prev (Fin.ext h)
        let k0 : Fin Q_sub.length :=
          ⟨invIdx x.val, by have := hInvLt hx_lt_M hx_ne_cur; omega⟩
        have hk0_ne : k0 ≠ k_new_fin := by
          intro hEq
          exact hInvNe hx_lt_M hx_ne_cur hx_ne_prev (Fin.mk.inj hEq)
        have hk0_surv : k0 ∈ survFin :=
          (hMemEraseNodup (List.nodup_finRange Q_sub.length) k_new_fin k0).mpr
            ⟨hk0_ne, List.mem_finRange k0⟩
        exact List.mem_map.mpr ⟨k0, hk0_surv, Fin.ext (hSkipInv hx_ne_cur)⟩
    have hL1PermL2 : L₁.Perm L₂ :=
      List.perm_of_nodup_nodup_toFinset_eq hNodup₁ hNodup₂ hToFinsetEq
    have hMapEq : L₁.map f_Q = survEdges := by
      dsimp only [L₁, survEdges]
      rw [List.map_map]
      refine List.map_congr_left ?_
      intro k hk_surv
      have hk_ne_fin : k ≠ k_new_fin :=
        ((hMemEraseNodup (List.nodup_finRange Q_sub.length) k_new_fin k).mp hk_surv).1
      have hk_ne_val : k.val ≠ k_new := fun h => hk_ne_fin (Fin.ext h)
      have hk_lt : k.val < M - 1 := by omega
      have h1 : Q_sub[k.val]'k.isLt = Q[(emb k).val]'(emb k).isLt :=
        hGetQsub k.val k.isLt (emb k).isLt
      have h2 : Q_sub[(k.val + 1) % Q_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
          Q[((emb k).val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt (emb k).isLt)) := by
        have hModEq : (k.val + 1) % Q_sub.length = (k.val + 1) % (M - 1) :=
          congrArg ((k.val + 1) % ·) hQSubLen
        have hk1_m : (k.val + 1) % (M - 1) < M - 1 := Nat.mod_lt _ (by omega)
        have hk1_Q : (k.val + 1) % (M - 1) < Q_sub.length := by omega
        have hs1 : skipIdx ((k.val + 1) % (M - 1)) < Q.length := by have := hSkipLt hk1_m; omega
        have ha := hIdxCongr Q_sub _ _ (Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) hk1_Q hModEq
        have hb := hGetQsub _ hk1_Q hs1
        have hc : skipIdx ((k.val + 1) % (M - 1)) = ((emb k).val + 1) % Q.length := by
          dsimp only [emb]
          rw [hQLenM]
          exact hSkipOther_succ hk_lt hk_ne_val
        exact ha.trans (hb.trans (hIdxCongr Q _ _ hs1 _ hc))
      dsimp only [Function.comp_apply, f_Q, f_sub]
      rw [h1, h2]
    have hSurvPerm : survEdges.Perm (L₂.map f_Q) := by
      rw [← hMapEq]
      exact hL1PermL2.map f_Q
    have hPolyQPerm : (polyDirEdges Q).Perm
        ((q_prev, q_cur) :: (q_cur, q_next) :: survEdges) := by
      have hp1 := hFinQPerm.map f_Q
      simp only [List.map_cons, hf_Q_prev, hf_Q_cur] at hp1
      exact hp1.trans ((hSurvPerm.symm.cons (q_cur, q_next)).cons (q_prev, q_cur))
    refine ⟨(q_prev, q_next) :: intEdges', ?_⟩
    have hTriAppend : triDirEdges pTris =
        triDirEdges pTris' ++ [(q_prev, q_cur), (q_cur, q_next), (q_next, q_prev)] := by
      simp [pTris, triDirEdges, T_ear]
    rw [hTriAppend]
    let e₁ : (ℝ × ℝ) × (ℝ × ℝ) := (q_prev, q_cur)
    let e₂ : (ℝ × ℝ) × (ℝ × ℝ) := (q_cur, q_next)
    let d_ch : (ℝ × ℝ) × (ℝ × ℝ) := (q_prev, q_next)
    let d_rev : (ℝ × ℝ) × (ℝ × ℝ) := (q_next, q_prev)
    let A_l := survEdges
    let B_l := intEdges'
    let C_l := intEdges'.map Prod.swap
    have hStep1 : (triDirEdges pTris' ++ [e₁, e₂, d_rev]).Perm
        (((d_ch :: A_l) ++ B_l ++ C_l) ++ [e₁, e₂, d_rev]) := by
      refine List.Perm.append_right [e₁, e₂, d_rev] ?_
      exact hPerm_sub.trans ((hPolySubPerm.append_right B_l).append_right C_l)
    have hStep2 : (polyDirEdges Q ++ (d_ch :: B_l) ++ (d_ch :: B_l).map Prod.swap).Perm
        ((e₁ :: e₂ :: A_l) ++ (d_ch :: B_l) ++ (d_rev :: C_l)) :=
      (hPolyQPerm.append_right (d_ch :: B_l)).append_right (d_rev :: C_l)
    have hRearrange : (((d_ch :: A_l) ++ B_l ++ C_l) ++ [e₁, e₂, d_rev]).Perm
        ((e₁ :: e₂ :: A_l) ++ (d_ch :: B_l) ++ (d_rev :: C_l)) := by
      simp only [List.cons_append, List.append_assoc]
      have h1 : (A_l ++ (B_l ++ (C_l ++ [e₁, e₂, d_rev]))).Perm
          (e₁ :: e₂ :: d_rev :: (A_l ++ (B_l ++ C_l))) := by
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using
          (List.perm_append_comm (l₁ := A_l ++ B_l ++ C_l) (l₂ := [e₁, e₂, d_rev]))
      have hLHS : (d_ch :: (A_l ++ (B_l ++ (C_l ++ [e₁, e₂, d_rev])))).Perm
          (e₁ :: e₂ :: d_ch :: d_rev :: (A_l ++ (B_l ++ C_l))) :=
        (h1.cons d_ch).trans
          ((List.Perm.swap e₁ d_ch _).trans ((List.Perm.swap e₂ d_ch _).cons e₁))
      have hMid1 : (A_l ++ d_ch :: (B_l ++ d_rev :: C_l)).Perm
          (d_ch :: (A_l ++ (B_l ++ d_rev :: C_l))) :=
        List.perm_middle
      have hMid2 : (A_l ++ (B_l ++ d_rev :: C_l)).Perm
          (d_rev :: (A_l ++ (B_l ++ C_l))) := by
        simpa only [List.append_assoc] using
          (List.perm_middle (l₁ := A_l ++ B_l) (a := d_rev) (l₂ := C_l))
      have hRHS : (e₁ :: e₂ :: (A_l ++ d_ch :: (B_l ++ d_rev :: C_l))).Perm
          (e₁ :: e₂ :: d_ch :: d_rev :: (A_l ++ (B_l ++ C_l))) :=
        ((hMid1.trans (hMid2.cons d_ch)).cons e₂).cons e₁
      exact hLHS.trans hRHS.symm
    exact (hStep1.trans hRearrange).trans hStep2.symm

  
  
  
  let e_prev : Fin N → ℝ := stdSimplexVert N b_prev
  let e_cur : Fin N → ℝ := stdSimplexVert N b_cur
  let e_next : Fin N → ℝ := stdSimplexVert N b_next

  let L_ear : (ℝ × ℝ) →ₗ[ℝ] (Fin N → ℝ) := {
    toFun := fun z =>
      (-det2D (q_next - q_prev) z / Δ_ear) • (e_cur - e_prev) +
      (det2D (q_cur - q_prev) z / Δ_ear) • (e_next - e_prev)
    map_add' := fun x y => by
      ext j
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, det2D,
        Prod.fst_add, Prod.snd_add]
      ring
    map_smul' := fun r x => by
      ext j
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, RingHom.id_apply,
        det2D, Prod.smul_fst, Prod.smul_snd]
      ring
  }

  let A_ear : (ℝ × ℝ) →ᵃ[ℝ] (Fin N → ℝ) := {
    toFun := fun p => α_ear p • e_prev + β_ear p • e_cur + γ_ear p • e_next
    linear := L_ear
    map_vadd' := fun p v => by
      change (α_ear (v + p) • e_prev + β_ear (v + p) • e_cur + γ_ear (v + p) • e_next) =
        L_ear v + (α_ear p • e_prev + β_ear p • e_cur + γ_ear p • e_next)
      ext j
      simp only [L_ear, LinearMap.coe_mk, AddHom.coe_mk,
        α_ear, β_ear, γ_ear, ℓ_new, det2D,
        Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
      ring
  }

  have hAear_apply : ∀ p : ℝ × ℝ,
      A_ear p = α_ear p • e_prev + β_ear p • e_cur + γ_ear p • e_next :=
    fun _ => rfl

  have hAear_prev : ∀ p : ℝ × ℝ, A_ear p b_prev = α_ear p := by
    intro p
    simp [hAear_apply, e_prev, e_cur, e_next, stdSimplexVert,
      hb_prev_ne_cur, hb_prev_ne_next]

  have hAear_cur : ∀ p : ℝ × ℝ, A_ear p b_cur = β_ear p := by
    intro p
    simp [hAear_apply, e_prev, e_cur, e_next, stdSimplexVert,
      hb_prev_ne_cur.symm, hb_cur_ne_next]

  have hAear_next : ∀ p : ℝ × ℝ, A_ear p b_next = γ_ear p := by
    intro p
    simp [hAear_apply, e_prev, e_cur, e_next, stdSimplexVert,
      hb_prev_ne_next.symm, hb_cur_ne_next.symm]

  have hInj_Aear : Function.Injective A_ear := by
    intro p₁ p₂ hEq
    have hα : α_ear p₁ = α_ear p₂ := by
      rw [← hAear_prev p₁, ← hAear_prev p₂, hEq]
    have hβ : β_ear p₁ = β_ear p₂ := by
      rw [← hAear_cur p₁, ← hAear_cur p₂, hEq]
    have hγ : γ_ear p₁ = γ_ear p₂ := by
      rw [← hAear_next p₁, ← hAear_next p₂, hEq]
    calc p₁ = α_ear p₁ • q_prev + β_ear p₁ • q_cur + γ_ear p₁ • q_next := (hBaryRecon p₁).symm
      _ = α_ear p₂ • q_prev + β_ear p₂ • q_cur + γ_ear p₂ • q_next := by rw [hα, hβ, hγ]
      _ = p₂ := hBaryRecon p₂

  have hSum3Basis : ∀ a b c : ℝ,
      (∑ j : Fin N, (a • e_prev + b • e_cur + c • e_next) j) = a + b + c := by
    intro a b c
    simp only [e_prev, e_cur, e_next, stdSimplexVert, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

  have hImg_Aear : A_ear '' (triHull2D T_ear) = simplexCarrier N f₀ := by
    ext w
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨hα0, hβ0, hγ0⟩ := hTriEarBary p hp
      refine ⟨?_, ?_, ?_⟩
      · intro j
        simp only [hAear_apply, e_prev, e_cur, e_next, stdSimplexVert,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        refine add_nonneg (add_nonneg ?_ ?_) ?_
        · split_ifs <;> linarith
        · split_ifs <;> linarith
        · split_ifs <;> linarith
      · rw [hAear_apply, hSum3Basis, hBarySum p]
      · intro j hj_not
        rw [hf₀_b] at hj_not
        have hj1 : j ≠ b_prev := fun h => hj_not (by simp [h])
        have hj2 : j ≠ b_cur := fun h => hj_not (by simp [h])
        have hj3 : j ≠ b_next := fun h => hj_not (by simp [h])
        simp [hAear_apply, e_prev, e_cur, e_next, stdSimplexVert, hj1, hj2, hj3]
    · intro ⟨hw_nonneg, hw_sum, hw_supp⟩
      have hw_decomp : w = w b_prev • e_prev + w b_cur • e_cur + w b_next • e_next := by
        ext j
        by_cases hj1 : j = b_prev
        · subst hj1
          simp [e_prev, e_cur, e_next, stdSimplexVert, hb_prev_ne_cur, hb_prev_ne_next]
        · by_cases hj2 : j = b_cur
          · subst hj2
            simp [e_prev, e_cur, e_next, stdSimplexVert, hb_prev_ne_cur.symm, hb_cur_ne_next]
          · by_cases hj3 : j = b_next
            · subst hj3
              simp [e_prev, e_cur, e_next, stdSimplexVert,
                hb_prev_ne_next.symm, hb_cur_ne_next.symm]
            · have hj_not : j ∉ f₀ := by
                rw [hf₀_b]
                intro hm
                rcases Finset.mem_insert.mp hm with rfl | hm'
                · exact hj1 rfl
                · rcases Finset.mem_insert.mp hm' with rfl | hm''
                  · exact hj2 rfl
                  · exact hj3 (Finset.mem_singleton.mp hm'')
              rw [hw_supp j hj_not]
              simp [e_prev, e_cur, e_next, stdSimplexVert, hj1, hj2, hj3]
      have hw_sum3 : w b_prev + w b_cur + w b_next = 1 := by
        have h1 : (∑ j : Fin N, w j) = w b_prev + w b_cur + w b_next := by
          conv_lhs => rw [hw_decomp]
          exact hSum3Basis (w b_prev) (w b_cur) (w b_next)
        linarith
      let p : ℝ × ℝ := w b_prev • q_prev + w b_cur • q_cur + w b_next • q_next
      have hp_mem : p ∈ triHull2D T_ear :=
        hMemTri3 (hw_nonneg b_prev) (hw_nonneg b_cur) (hw_nonneg b_next) hw_sum3
      have hEv := hBaryEval (w b_prev) (w b_cur) (w b_next) hw_sum3
      dsimp only at hEv
      refine ⟨p, hp_mem, ?_⟩
      rw [hAear_apply, hEv.1, hEv.2.1, hEv.2.2, ← hw_decomp]

  
  let Φ : ℝ × ℝ → (Fin N → ℝ) := fun p =>
    if ℓ_new p ≤ 0 then A_ear p else Φ' p

  have hEqOn_ear : Set.EqOn Φ A_ear (triHull2D T_ear) := by
    intro p hp
    dsimp only [Φ]
    simp only [hSeam_ear p hp, ↓reduceIte]

  have hEqOn_sub : Set.EqOn Φ Φ' C_sub := by
    intro p hp
    dsimp only [Φ]
    by_cases hℓ : ℓ_new p ≤ 0
    · simp only [hℓ, ↓reduceIte]
      have hp_seg : p ∈ segment ℝ q_prev q_next := hSeam_sub p hp hℓ
      rw [segment_eq_image] at hp_seg
      rcases hp_seg with ⟨α, hα, rfl⟩
      have hSegEval := hSeg' ⟨k_new, hk_new_cyc⟩ hk_new_Q hk_new_succ_Q α hα
      dsimp only at hSegEval
      rw [hQsub_knew, hQsub_knew_succ, hCycSub_knew, hCycSub_knew_succ] at hSegEval
      have hEv := hBaryEval (1 - α) 0 α (by ring)
      dsimp only at hEv
      simp only [zero_smul, add_zero] at hEv
      rw [hSegEval, hAear_apply, hEv.1, hEv.2.1, hEv.2.2, zero_smul, add_zero]
    · simp only [hℓ, ↓reduceIte]

  
  have hClosed_sub : IsClosed C_sub :=
    (Set.Finite.isCompact_convexHull ℝ (List.finite_toSet Q_sub)).isClosed
  have hClosed_ear : IsClosed (triHull2D T_ear) := by
    have hFinEar : ({q_prev, q_cur, q_next} : Set (ℝ × ℝ)).Finite := by simp
    exact (Set.Finite.isCompact_convexHull ℝ hFinEar).isClosed
  have hCont_Φ : ContinuousOn Φ C := by
    rw [hUnion]
    exact (hCont'.congr hEqOn_sub).union_of_isClosed
      (A_ear.continuous_of_finiteDimensional.continuousOn.congr hEqOn_ear)
      hClosed_sub hClosed_ear

  
  have hCrossSub : ∀ x ∈ C_sub, ∀ y ∈ triHull2D T_ear, Φ x = Φ y → y ∈ C_sub := by
    intro x hx y hy hEq
    have hx_img : Φ x ∈ surf2Carrier N (tris.erase f₀) := by
      rw [hEqOn_sub hx, ← hImg']
      exact Set.mem_image_of_mem Φ' hx
    have hy_img : Φ y ∈ simplexCarrier N f₀ := by
      rw [hEqOn_ear hy, ← hImg_Aear]
      exact Set.mem_image_of_mem A_ear hy
    have hy_inter : Φ y ∈ surf2Carrier N (tris.erase f₀) ∩ simplexCarrier N f₀ :=
      ⟨hEq ▸ hx_img, hy_img⟩
    rw [hCarrInter] at hy_inter
    have hnot_cur : b_cur ∉ ({b_prev, b_next} : Finset (Fin N)) := by
      simp [hb_prev_ne_cur.symm, hb_cur_ne_next]
    have hβ_zero : β_ear y = 0 := by
      rw [← hAear_cur y, ← hEqOn_ear hy]
      exact hy_inter.2.2 b_cur hnot_cur
    obtain ⟨hα0, _, hγ0⟩ := hTriEarBary y hy
    have hSumY := hBarySum y
    have hα_eq : α_ear y = 1 - γ_ear y := by linarith
    have hγ_Icc : γ_ear y ∈ Set.Icc (0 : ℝ) 1 := ⟨hγ0, by linarith⟩
    have hy_seg : y ∈ segment ℝ q_prev q_next := by
      rw [segment_eq_image]
      refine ⟨γ_ear y, hγ_Icc, ?_⟩
      conv_rhs => rw [← hBaryRecon y]
      rw [hα_eq, hβ_zero, zero_smul, add_zero]
    rw [← hInter] at hy_seg
    exact hy_seg.1

  have hInj_Φ : Set.InjOn Φ C := by
    intro p₁ hp₁ p₂ hp₂ hEq
    rw [hUnion] at hp₁ hp₂
    rcases hp₁ with hp₁_sub | hp₁_ear <;> rcases hp₂ with hp₂_sub | hp₂_ear
    · rw [hEqOn_sub hp₁_sub, hEqOn_sub hp₂_sub] at hEq
      exact hInj' hp₁_sub hp₂_sub hEq
    · have hp₂_sub : p₂ ∈ C_sub := hCrossSub p₁ hp₁_sub p₂ hp₂_ear hEq
      rw [hEqOn_sub hp₁_sub, hEqOn_sub hp₂_sub] at hEq
      exact hInj' hp₁_sub hp₂_sub hEq
    · have hp₁_sub : p₁ ∈ C_sub := hCrossSub p₂ hp₂_sub p₁ hp₁_ear hEq.symm
      rw [hEqOn_sub hp₁_sub, hEqOn_sub hp₂_sub] at hEq
      exact hInj' hp₁_sub hp₂_sub hEq
    · rw [hEqOn_ear hp₁_ear, hEqOn_ear hp₂_ear] at hEq
      exact hInj_Aear hEq

  
  have hImg_Φ : Φ '' C = surf2Carrier N tris := by
    rw [hUnion, Set.image_union, hEqOn_sub.image_eq, hEqOn_ear.image_eq,
      hImg', hImg_Aear, hCarrUnion]

  
  have hAff_Φ : ∀ T ∈ pTris,
      (∃ A : (ℝ × ℝ) →ᵃ[ℝ] (Fin N → ℝ), Set.EqOn Φ A (triHull2D T)) ∧
      (∃ f ∈ tris, Φ '' (triHull2D T) ⊆ simplexCarrier N f) := by
    intro T hT
    rcases List.mem_append.mp hT with hT' | hTear
    · have hEqT : Set.EqOn Φ Φ' (triHull2D T) := hEqOn_sub.mono (hSubCov T hT')
      obtain ⟨⟨A_T, hA_T⟩, ⟨f_T, hf_erase, hSimp_T⟩⟩ := hAff' T hT'
      refine ⟨⟨A_T, hEqT.trans hA_T⟩, ⟨f_T, List.mem_of_mem_erase hf_erase, ?_⟩⟩
      rw [hEqT.image_eq]
      exact hSimp_T
    · rw [List.mem_singleton.mp hTear]
      refine ⟨⟨A_ear, hEqOn_ear⟩, ⟨f₀, hf₀_mem, ?_⟩⟩
      rw [hEqOn_ear.image_eq, hImg_Aear]

  
  have hSeg_Φ : ∀ j : Fin M, ∀ hjQ : j.val < Q.length, ∀ hj1Q : (j.val + 1) % M < Q.length,
      ∀ α ∈ Set.Icc (0 : ℝ) 1,
        Φ ((1 - α) • (Q[j.val]'hjQ) + α • (Q[(j.val + 1) % M]'hj1Q)) =
          (1 - α) • stdSimplexVert N (cyc[j.val]'j.isLt) +
          α • stdSimplexVert N (cyc[(j.val + 1) % M]'(Nat.mod_lt _ hM_pos)) := by
    intro j hjQ hj1Q α hα
    rcases hα with ⟨hα0, hα1⟩
    by_cases hj_prev : j.val = i_prev
    · have hj1_eq : (j.val + 1) % M = i.val := by rw [hj_prev, hi_prev_succ]
      have hQ0 : Q[j.val]'hjQ = q_prev := hIdxCongr Q _ _ hjQ hPrevLtQ hj_prev
      have hQ1 : Q[(j.val + 1) % M]'hj1Q = q_cur := hIdxCongr Q _ _ hj1Q hCurLtQ hj1_eq
      have hC0 : cyc[j.val]'j.isLt = b_prev := hIdxCongr cyc _ _ j.isLt _ hj_prev
      have hC1 : cyc[(j.val + 1) % M]'(Nat.mod_lt _ hM_pos) = b_cur :=
        hIdxCongr cyc _ _ _ _ hj1_eq
      rw [hQ0, hQ1, hC0, hC1]
      have hp_ear : (1 - α) • q_prev + α • q_cur ∈ triHull2D T_ear := by
        simpa only [zero_smul, add_zero] using
          (hMemTri3 (a := 1 - α) (b := α) (c := 0) (by linarith) hα0 le_rfl (by ring))
      have hEv := hBaryEval (1 - α) α 0 (by ring)
      dsimp only at hEv
      simp only [zero_smul, add_zero] at hEv
      rw [hEqOn_ear hp_ear, hAear_apply, hEv.1, hEv.2.1, hEv.2.2, zero_smul, add_zero]
    · by_cases hj_cur : j.val = i.val
      · have hj1_eq : (j.val + 1) % M = i_next := by rw [hj_cur]
        have hQ0 : Q[j.val]'hjQ = q_cur := hIdxCongr Q _ _ hjQ hCurLtQ hj_cur
        have hQ1 : Q[(j.val + 1) % M]'hj1Q = q_next := hIdxCongr Q _ _ hj1Q hNextLtQ hj1_eq
        have hC0 : cyc[j.val]'j.isLt = b_cur := hIdxCongr cyc _ _ j.isLt _ hj_cur
        have hC1 : cyc[(j.val + 1) % M]'(Nat.mod_lt _ hM_pos) = b_next :=
          hIdxCongr cyc _ _ _ _ hj1_eq
        rw [hQ0, hQ1, hC0, hC1]
        have hp_ear : (1 - α) • q_cur + α • q_next ∈ triHull2D T_ear := by
          simpa only [zero_smul, zero_add] using
            (hMemTri3 (a := 0) (b := 1 - α) (c := α) le_rfl (by linarith) hα0 (by ring))
        have hEv := hBaryEval 0 (1 - α) α (by ring)
        dsimp only at hEv
        simp only [zero_smul, zero_add] at hEv
        rw [hEqOn_ear hp_ear, hAear_apply, hEv.1, hEv.2.1, hEv.2.2, zero_smul, zero_add]
      · let k : ℕ := invIdx j.val
        have hk_lt : k < M - 1 := hInvLt j.isLt hj_cur
        have hk_ne : k ≠ k_new := hInvNe j.isLt hj_cur hj_prev
        have hk_cyc : k < cyc_sub.length := by omega
        have hk_Q : k < Q_sub.length := by omega
        have hk1_cyc : (k + 1) % cyc_sub.length < cyc_sub.length := Nat.mod_lt _ (by omega)
        have hk1_Q : (k + 1) % cyc_sub.length < Q_sub.length := by omega
        have hSkipSucc : skipIdx ((k + 1) % (M - 1)) = (j.val + 1) % M := by
          rw [hSkipOther_succ hk_lt hk_ne, hSkipInv hj_cur]
        have hs0_Q : skipIdx k < Q.length := by have := hSkipLt hk_lt; omega
        have hQ0 : Q_sub[k]'hk_Q = Q[j.val]'hjQ :=
          (hGetQsub k hk_Q hs0_Q).trans (hIdxCongr Q _ _ hs0_Q hjQ (hSkipInv hj_cur))
        have hModEq : (k + 1) % cyc_sub.length = (k + 1) % (M - 1) := by rw [hCycSubLen]
        have hk1_m : (k + 1) % (M - 1) < M - 1 := Nat.mod_lt _ (by omega)
        have hk1_Qm : (k + 1) % (M - 1) < Q_sub.length := by omega
        have hs1_Q : skipIdx ((k + 1) % (M - 1)) < Q.length := by have := hSkipLt hk1_m; omega
        have hQ1 : Q_sub[(k + 1) % cyc_sub.length]'hk1_Q = Q[(j.val + 1) % M]'hj1Q :=
          (hIdxCongr Q_sub _ _ hk1_Q hk1_Qm hModEq).trans
            ((hGetQsub _ hk1_Qm hs1_Q).trans (hIdxCongr Q _ _ hs1_Q hj1Q hSkipSucc))
        have hs0_c : skipIdx k < cyc.length := hSkipLt hk_lt
        have hC0 : cyc_sub[k]'hk_cyc = cyc[j.val]'j.isLt :=
          (hGetCycSub k hk_cyc hs0_c).trans (hIdxCongr cyc _ _ hs0_c j.isLt (hSkipInv hj_cur))
        have hk1_cm : (k + 1) % (M - 1) < cyc_sub.length := by omega
        have hs1_c : skipIdx ((k + 1) % (M - 1)) < cyc.length := hSkipLt hk1_m
        have hC1 : cyc_sub[(k + 1) % cyc_sub.length]'hk1_cyc =
            cyc[(j.val + 1) % M]'(Nat.mod_lt _ hM_pos) :=
          (hIdxCongr cyc_sub _ _ hk1_cyc hk1_cm hModEq).trans
            ((hGetCycSub _ hk1_cm hs1_c).trans (hIdxCongr cyc _ _ hs1_c _ hSkipSucc))
        have hp_sub : (1 - α) • (Q_sub[k]'hk_Q) + α • (Q_sub[(k + 1) % cyc_sub.length]'hk1_Q) ∈
            C_sub :=
          (convex_convexHull ℝ {q : ℝ × ℝ | q ∈ Q_sub})
            (subset_convexHull ℝ {q : ℝ × ℝ | q ∈ Q_sub} (List.getElem_mem hk_Q))
            (subset_convexHull ℝ {q : ℝ × ℝ | q ∈ Q_sub} (List.getElem_mem hk1_Q))
            (by linarith) hα0 (by ring)
        rw [← hQ0, ← hQ1, ← hC0, ← hC1, hEqOn_sub hp_sub]
        exact hSeg' ⟨k, hk_cyc⟩ hk_Q hk1_Q α ⟨hα0, hα1⟩

  
  have hSegPrevCur_sub : segment ℝ q_prev q_cur ⊆ polyEdgeSet2D Q := by
    intro x hx
    rw [polyEdgeSet2D, Set.mem_iUnion]
    refine ⟨⟨i_prev, hPrevLtQ⟩, ?_⟩
    have hEqNext : Q[(i_prev + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hPrevLtQ)) =
        q_cur := by
      refine hIdxCongr Q _ _ _ hCurLtQ ?_
      rw [hQLenM]
      exact hi_prev_succ
    dsimp only
    rwa [hEqNext]

  have hSegCurNext_sub : segment ℝ q_cur q_next ⊆ polyEdgeSet2D Q := by
    intro x hx
    rw [polyEdgeSet2D, Set.mem_iUnion]
    refine ⟨⟨i.val, hCurLtQ⟩, ?_⟩
    have hEqNext : Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hCurLtQ)) =
        q_next := by
      refine hIdxCongr Q _ _ _ hNextLtQ ?_
      rw [hQLenM]
    dsimp only
    rwa [hEqNext]

  have hProp_Φ : ∀ p ∈ C, Φ p ∈ surf2BdryCarrier N tris ↔ p ∈ polyEdgeSet2D Q := by
    intro p hp_C
    constructor
    · intro ⟨e, he_bdry, hw_e⟩
      let w := Φ p
      have he_edge : e ∈ surf2Edges N tris := (Finset.mem_filter.mp he_bdry).1
      have he_card : e.card = 2 := (Finset.mem_filter.mp he_edge).2.1
      have hNoChord : ¬ (0 < w b_prev ∧ 0 < w b_next) := by
        rintro ⟨hpos_prev, hpos_next⟩
        have h_prev_in : b_prev ∈ e := by
          by_contra hnot
          linarith [hw_e.2.2 b_prev hnot]
        have h_next_in : b_next ∈ e := by
          by_contra hnot
          linarith [hw_e.2.2 b_next hnot]
        have hSubE : ({b_prev, b_next} : Finset (Fin N)) ⊆ e := by
          intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · exact h_prev_in
          · rw [Finset.mem_singleton.mp hu']
            exact h_next_in
        have hCardPair : ({b_prev, b_next} : Finset (Fin N)).card = 2 :=
          Finset.card_pair hb_prev_ne_next
        have hEqE : ({b_prev, b_next} : Finset (Fin N)) = e :=
          Finset.eq_of_subset_of_card_le hSubE (by omega)
        exact hChord_not_bdry (hEqE ▸ he_bdry)
      rw [hUnion] at hp_C
      rcases hp_C with hp_sub | hp_ear
      · have hw_sub_eq : w = Φ' p := hEqOn_sub hp_sub
        have hw_car_sub : w ∈ surf2Carrier N (tris.erase f₀) := by
          rw [hw_sub_eq, ← hImg']
          exact Set.mem_image_of_mem Φ' hp_sub
        obtain ⟨f', hf'_mem, hw_f'⟩ := hw_car_sub
        have hw_cur_zero : w b_cur = 0 := by
          refine hw_f'.2.2 b_cur ?_
          intro hb_in_f'
          exact hb_cur_not_verts
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, f', hf'_mem, hb_in_f'⟩)
        have hw_bdry_sub : Φ' p ∈ surf2BdryCarrier N (tris.erase f₀) := by
          rw [← hw_sub_eq]
          by_cases he_side : e = ({b_prev, b_cur} : Finset (Fin N)) ∨
              e = ({b_cur, b_next} : Finset (Fin N))
          · refine ⟨{b_prev, b_next}, ?_, hw_e.1, hw_e.2.1, ?_⟩
            · rw [hBdryEdgesEq]
              exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
            · intro m hm_not
              by_cases hm_cur : m = b_cur
              · rwa [hm_cur]
              · refine hw_e.2.2 m ?_
                rcases he_side with rfl | rfl <;> intro hm_e
                · rcases Finset.mem_insert.mp hm_e with rfl | hm_s
                  · exact hm_not (by simp)
                  · exact hm_cur (Finset.mem_singleton.mp hm_s)
                · rcases Finset.mem_insert.mp hm_e with rfl | hm_s
                  · exact hm_cur rfl
                  · exact hm_not (by simp [Finset.mem_singleton.mp hm_s])
          · rw [not_or] at he_side
            refine ⟨e, ?_, hw_e⟩
            rw [hBdryEdgesEq]
            exact Finset.mem_union_left _
              (Finset.mem_erase.mpr ⟨he_side.2, Finset.mem_erase.mpr ⟨he_side.1, he_bdry⟩⟩)
        have hp_edge_sub : p ∈ polyEdgeSet2D Q_sub := (hProp' p hp_sub).mp hw_bdry_sub
        rw [polyEdgeSet2D, Set.mem_iUnion] at hp_edge_sub
        rcases hp_edge_sub with ⟨k, hp_seg_k⟩
        by_cases hk_eq : k.val = k_new
        · rw [segment_eq_image] at hp_seg_k
          rcases hp_seg_k with ⟨α, hα, hp_comb⟩
          dsimp only at hp_comb
          have hQk0 : Q_sub[k.val]'k.isLt = q_prev :=
            (hIdxCongr Q_sub _ _ k.isLt hk_new_Q hk_eq).trans hQsub_knew
          have hQk1 : Q_sub[(k.val + 1) % Q_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
              q_next := by
            have hModEq : (k.val + 1) % Q_sub.length = (k_new + 1) % cyc_sub.length := by
              calc (k.val + 1) % Q_sub.length
                  = (k.val + 1) % cyc_sub.length := congrArg ((k.val + 1) % ·) hQLen_sub
                _ = (k_new + 1) % cyc_sub.length := by rw [hk_eq]
            exact (hIdxCongr Q_sub _ _ _ hk_new_succ_Q hModEq).trans hQsub_knew_succ
          rw [hQk0, hQk1] at hp_comb
          have hw_seg := hSeg' ⟨k_new, hk_new_cyc⟩ hk_new_Q hk_new_succ_Q α hα
          dsimp only at hw_seg
          rw [hQsub_knew, hQsub_knew_succ, hCycSub_knew, hCycSub_knew_succ, hp_comb,
            ← hw_sub_eq] at hw_seg
          have hw_prev_val : w b_prev = 1 - α := by
            rw [hw_seg]
            simp [stdSimplexVert, hb_prev_ne_next]
          have hw_next_val : w b_next = α := by
            rw [hw_seg]
            simp [stdSimplexVert, hb_prev_ne_next.symm]
          rcases lt_or_eq_of_le hα.1 with hα_pos | hα_zero
          · rcases lt_or_eq_of_le hα.2 with hα_lt1 | hα_one
            · exfalso
              exact hNoChord ⟨by linarith, by linarith⟩
            · have hp_eq : p = q_next := by
                rw [← hp_comb, hα_one]
                simp
              rw [hp_eq]
              exact hSegCurNext_sub (right_mem_segment ℝ q_cur q_next)
          · have hp_eq : p = q_prev := by
              rw [← hp_comb, ← hα_zero]
              simp
            rw [hp_eq]
            exact hSegPrevCur_sub (left_mem_segment ℝ q_prev q_cur)
        · have hk_lt : k.val < M - 1 := by omega
          let r_Q : Fin Q.length := ⟨skipIdx k.val, by have := hSkipLt hk_lt; omega⟩
          have hQk0 : Q_sub[k.val]'k.isLt = Q[r_Q.val]'r_Q.isLt :=
            hGetQsub k.val k.isLt r_Q.isLt
          have hQk1 : Q_sub[(k.val + 1) % Q_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
              Q[(r_Q.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r_Q.isLt)) := by
            have hModEq : (k.val + 1) % Q_sub.length = (k.val + 1) % (M - 1) :=
              congrArg ((k.val + 1) % ·) hQSubLen
            have hk1_m : (k.val + 1) % (M - 1) < M - 1 := Nat.mod_lt _ (by omega)
            have hk1_Qm : (k.val + 1) % (M - 1) < Q_sub.length := by omega
            have hs1 : skipIdx ((k.val + 1) % (M - 1)) < Q.length := by have := hSkipLt hk1_m; omega
            have ha := hIdxCongr Q_sub _ _ (Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) hk1_Qm hModEq
            have hb := hGetQsub _ hk1_Qm hs1
            have hc : skipIdx ((k.val + 1) % (M - 1)) = (r_Q.val + 1) % Q.length := by
              dsimp only [r_Q]
              rw [hQLenM]
              exact hSkipOther_succ hk_lt hk_eq
            exact ha.trans (hb.trans (hIdxCongr Q _ _ hs1 _ hc))
          rw [hQk0, hQk1] at hp_seg_k
          rw [polyEdgeSet2D, Set.mem_iUnion]
          exact ⟨r_Q, hp_seg_k⟩
      · have hw_ear_eq : w = A_ear p := hEqOn_ear hp_ear
        obtain ⟨hα0, hβ0, hγ0⟩ := hTriEarBary p hp_ear
        have hSumP := hBarySum p
        have hw_prev_val : w b_prev = α_ear p := by rw [hw_ear_eq, hAear_prev]
        have hw_next_val : w b_next = γ_ear p := by rw [hw_ear_eq, hAear_next]
        rcases lt_or_eq_of_le hα0 with hα_pos | hα_zero
        · rcases lt_or_eq_of_le hγ0 with hγ_pos | hγ_zero
          · exfalso
            exact hNoChord ⟨hw_prev_val ▸ hα_pos, hw_next_val ▸ hγ_pos⟩
          · have hγ0' : γ_ear p = 0 := hγ_zero.symm
            have hα_eq : α_ear p = 1 - β_ear p := by linarith
            have hp_seg : p ∈ segment ℝ q_prev q_cur := by
              rw [segment_eq_image]
              refine ⟨β_ear p, ⟨hβ0, by linarith⟩, ?_⟩
              conv_rhs => rw [← hBaryRecon p]
              rw [hα_eq, hγ0', zero_smul, add_zero]
            exact hSegPrevCur_sub hp_seg
        · have hα0' : α_ear p = 0 := hα_zero.symm
          have hβ_eq : β_ear p = 1 - γ_ear p := by linarith
          have hp_seg : p ∈ segment ℝ q_cur q_next := by
            rw [segment_eq_image]
            refine ⟨γ_ear p, ⟨hγ0, by linarith⟩, ?_⟩
            conv_rhs => rw [← hBaryRecon p]
            rw [hα0', hβ_eq, zero_smul, zero_add]
          exact hSegCurNext_sub hp_seg
    · intro hp_edge
      rw [polyEdgeSet2D, Set.mem_iUnion] at hp_edge
      rcases hp_edge with ⟨r, hp_seg⟩
      rw [segment_eq_image] at hp_seg
      rcases hp_seg with ⟨α, hα, rfl⟩
      let j : Fin M := ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hQLenM⟩
      have hjQ : j.val < Q.length := r.isLt
      have hj1Q : (j.val + 1) % M < Q.length := by
        rw [hQLenM]
        exact Nat.mod_lt _ hM_pos
      have hQ1Eq : Q[(r.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)) =
          Q[(j.val + 1) % M]'hj1Q :=
        hIdxCongr Q _ _ _ hj1Q (congrArg ((r.val + 1) % ·) hQLenM)
      rw [hQ1Eq, hSeg_Φ j hjQ hj1Q α hα]
      let u_v : Fin N := cyc[j.val]'j.isLt
      let v_v : Fin N := cyc[(j.val + 1) % M]'(Nat.mod_lt _ hM_pos)
      have he_bdry : ({u_v, v_v} : Finset (Fin N)) ∈ surf2BdryEdges N tris := hWalk.2.2.2 j
      refine ⟨{u_v, v_v}, he_bdry, ?_, ?_, ?_⟩
      · intro m
        simp only [stdSimplexVert, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        refine add_nonneg ?_ ?_
        · split_ifs <;> linarith [hα.2]
        · split_ifs <;> linarith [hα.1]
      · simp only [stdSimplexVert, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
        ring
      · intro m hm_not
        have hm1 : m ≠ cyc[j.val]'j.isLt := fun h => hm_not (by simp [u_v, h])
        have hm2 : m ≠ cyc[(j.val + 1) % M]'(Nat.mod_lt _ hM_pos) :=
          fun h => hm_not (by simp [v_v, h])
        simp [stdSimplexVert, hm1, hm2]

  
  exact ⟨pTris, Φ, hQLen, hDet_all, hVertsNe_all, hConf_all, hDisjInt_all,
    hCov_all, hBdryTri_all, hPerm_all, hCont_Φ, hInj_Φ, hImg_Φ, hAff_Φ, hProp_Φ, hSeg_Φ⟩

