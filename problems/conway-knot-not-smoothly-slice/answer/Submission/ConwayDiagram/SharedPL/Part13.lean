import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part12

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem chs_edge_covector_trap_and_alternating_params : ∀ (hWind : WindingEngineSpec)
      (planes : List (R3 × ℝ))
      (C₂ C₂_rim C₂_pos : List (ℝ × ℝ)),
      IsSimplePoly2D C₂ →
      IsSimplePoly2D C₂_rim →
      IsSimplePoly2D C₂_pos →
      polyEdgeSet2D C₂_pos = polyEdgeSet2D C₂ →
      (∀ i : Fin C₂_pos.length, ∃ k : Fin C₂.length,
        ({C₂_pos[i.val]'i.isLt,
          C₂_pos[(i.val + 1) % C₂_pos.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))} : Set (ℝ × ℝ)) =
        {C₂[k.val]'k.isLt,
         C₂[(k.val + 1) % C₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))}) →
      jordanDisk2D C₂_rim ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} →
      jordanDisk2D C₂ ⊆ jordanInt2D C₂_rim →
      (∀ i : Fin C₂_pos.length,
        let a := C₂_pos[i.val]'i.isLt
        let b := C₂_pos[(i.val + 1) % C₂_pos.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
        let nL : ℝ × ℝ := (-(b.2 - a.2), b.1 - a.1)
        ∀ q ∈ openSegment ℝ a b, ∃ δ_q > 0, ∀ δ ∈ Set.Ioo (0 : ℝ) δ_q,
          q + δ • nL ∈ jordanInt2D C₂ ∧ q - δ • nL ∈ jordanInt2D C₂_rim \ jordanDisk2D C₂) →
      HasCubeGridPlanes planes 1 1 →
      ArrPosetDiamondAndCarrierSpec planes 1 1 →
      (∀ p ∈ chsPolyEdgePlanes C₂, p ∈ planes) →
      (∀ p ∈ chsPolyEdgePlanes C₂_rim, p ∈ planes) →
      (let ts := chsEdgeSubdivParams planes C₂_pos
       (∀ Q ∈ ([C₂, C₂_rim] : List (List (ℝ × ℝ))),
         ∀ τ ∈ arrRealizable planes 1,
           (∃ x ∈ arrRelInt planes 1 τ, (x 0, x 1) ∈ polyEdgeSet2D Q) →
           (∀ y ∈ arrClosedFace planes 1 τ, (y 0, y 1) ∈ polyEdgeSet2D Q) ∧
           ((arrBary planes 1 τ) 2 = 0 → arrRank planes τ ≤ 1)) ∧
       (∀ i : Fin C₂_pos.length,
         1 ≤ (ts i).length ∧
         (∀ h0 : 0 < (ts i).length, (ts i)[0]'h0 = 0) ∧
         (∀ (m : ℕ) (hm : m + 1 < (ts i).length),
           (ts i)[m]'(Nat.lt_of_succ_lt hm) < (ts i)[m + 1]'hm) ∧
         (∀ t ∈ ts i, 0 ≤ t ∧ t < 1)) ∧
       (∀ σ ∈ arrRealizable planes 1,
         arrRank planes σ ≤ 1 → (arrBary planes 1 σ) 2 = 0 →
           (((arrBary planes 1 σ) 0, (arrBary planes 1 σ) 1) ∈ polyEdgeSet2D C₂ ↔
             ∃ i : Fin C₂_pos.length, ∃ t ∈ ts i,
               ((arrBary planes 1 σ) 0, (arrBary planes 1 σ) 1) =
                 (1 - t) • (C₂_pos[i.val]'i.isLt) +
                 t • (C₂_pos[(i.val + 1) % C₂_pos.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))))) ∧
       (∀ (i : Fin C₂_pos.length) (m : Fin (ts i).length),
         let a := C₂_pos[i.val]'i.isLt
         let b := C₂_pos[(i.val + 1) % C₂_pos.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
         let t_lo := (ts i)[m.val]'m.isLt
         let t_hi := if hm : m.val + 1 < (ts i).length then (ts i)[m.val + 1]'hm else 1
         let u₀ := (1 - t_lo) • a + t_lo • b
         let u₁ := (1 - t_hi) • a + t_hi • b
         ∃ τ₀ ∈ arrRealizable planes 1, ∃ τ₁ ∈ arrRealizable planes 1,
           arrRank planes τ₀ = 0 ∧
           arrRank planes τ₁ = 1 ∧
           arrSignLe τ₀ τ₁ ∧
           (arrBary planes 1 τ₀) 2 = 0 ∧
           (arrBary planes 1 τ₁) 2 = 0 ∧
           ({mkCubePt u₀ 0, mkCubePt u₁ 0} : Set R3) =
             {arrBary planes 1 τ₀, arrBary planes 1 τ₁} ∧
           ∃! τ₂ : ArrSign planes.length,
             τ₂ ∈ chsBaseFaces2 planes C₂ C₂_rim ∧ arrSignLe τ₁ τ₂)) :=
by
  classical
  intro hWind planes C₂ C₂_rim C₂_pos
    hSimp_C2 hSimp_rim hSimp_pos hEdge_pos hUndir_pos
    hRim_sub hC2_sub_rim hJump_pos hGrid hArr hEdge_C2 hEdge_rim
  dsimp only
  let ts : Fin C₂_pos.length → List ℝ := chsEdgeSubdivParams planes C₂_pos
  rcases hArr with ⟨_, _, _, hC4, _, _, hC7, hC8, hC9, hC10, hC11, hC12, _, _, _, _, hC17, _⟩
  have hMemFilter : ∀ {α : Type} (P : α → Prop) (s : Finset α) (x : α),
      x ∈ @Finset.filter α P (Classical.decPred P) s ↔ x ∈ s ∧ P x :=
    fun P s x => @Finset.mem_filter _ P (Classical.decPred P) s x
  have hMemFilter_mpr : ∀ {α : Type} {P : α → Prop} {s : Finset α} {x : α},
      x ∈ s → P x → x ∈ @Finset.filter α P (Classical.decPred P) s :=
    fun hx hP => (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hx, hP⟩
  
  have hInner_mkR3 : ∀ (u₀ u₁ u₂ : ℝ) (x : R3),
      inner ℝ (BraidClosure.mkR3 u₀ u₁ u₂) x = u₀ * x 0 + u₁ * x 1 + u₂ * x 2 := by
    intro u₀ u₁ u₂ x
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [BraidClosure.mkR3]
    ring
  have hMkR3_ne : ∀ (u₀ u₁ u₂ : ℝ), 0 < u₀ ^ 2 + u₁ ^ 2 → BraidClosure.mkR3 u₀ u₁ u₂ ≠ 0 := by
    intro u₀ u₁ u₂ hpos h0
    have h1 : (BraidClosure.mkR3 u₀ u₁ u₂) 0 = (0 : R3) 0 := congrArg (fun v : R3 => v 0) h0
    have h2 : (BraidClosure.mkR3 u₀ u₁ u₂) 1 = (0 : R3) 1 := congrArg (fun v : R3 => v 1) h0
    simp [BraidClosure.mkR3] at h1 h2
    nlinarith
  have hPtSign_eq1 : ∀ (x : R3) (idx : Fin planes.length),
      arrPtSign planes x idx = 1 ↔
        inner ℝ (planes[idx.val]'idx.isLt).1 x = (planes[idx.val]'idx.isLt).2 := by
    intro x idx
    dsimp only [arrPtSign]
    split_ifs with hlt heq
    · constructor
      · intro h; exfalso; revert h; decide
      · intro h; linarith
    · exact ⟨fun _ => heq, fun _ => rfl⟩
    · constructor
      · intro h; exfalso; revert h; decide
      · intro h; exact absurd h heq
  have hPtSign_ne0 : ∀ (x : R3) (idx : Fin planes.length),
      arrPtSign planes x idx ≠ 0 ↔
        (planes[idx.val]'idx.isLt).2 ≤ inner ℝ (planes[idx.val]'idx.isLt).1 x := by
    intro x idx
    dsimp only [arrPtSign]
    split_ifs with hlt heq
    · constructor
      · intro h; exact absurd rfl h
      · intro h; linarith
    · exact ⟨fun _ => le_of_eq heq.symm, fun _ => by decide⟩
    · exact ⟨fun _ => le_of_not_gt hlt, fun _ => by decide⟩
  have hPtSign_ne2 : ∀ (x : R3) (idx : Fin planes.length),
      arrPtSign planes x idx ≠ 2 ↔
        inner ℝ (planes[idx.val]'idx.isLt).1 x ≤ (planes[idx.val]'idx.isLt).2 := by
    intro x idx
    dsimp only [arrPtSign]
    split_ifs with hlt heq
    · exact ⟨fun _ => le_of_lt hlt, fun _ => by decide⟩
    · exact ⟨fun _ => le_of_eq heq, fun _ => by decide⟩
    · constructor
      · intro h; exact absurd rfl h
      · intro h; exfalso; exact heq (le_antisymm h (le_of_not_gt hlt))
  have hPtSign_pos_scale : ∀ (x y : R3) (idx : Fin planes.length) (μ : ℝ),
      0 < μ →
      inner ℝ (planes[idx.val]'idx.isLt).1 x - (planes[idx.val]'idx.isLt).2 =
        μ * (inner ℝ (planes[idx.val]'idx.isLt).1 y - (planes[idx.val]'idx.isLt).2) →
      arrPtSign planes x idx = arrPtSign planes y idx := by
    intro x y idx μ hμ hrel
    have hlt_iff : inner ℝ (planes[idx.val]'idx.isLt).1 x < (planes[idx.val]'idx.isLt).2 ↔
        inner ℝ (planes[idx.val]'idx.isLt).1 y < (planes[idx.val]'idx.isLt).2 := by
      constructor <;> intro h <;> nlinarith
    have heq_iff : inner ℝ (planes[idx.val]'idx.isLt).1 x = (planes[idx.val]'idx.isLt).2 ↔
        inner ℝ (planes[idx.val]'idx.isLt).1 y = (planes[idx.val]'idx.isLt).2 := by
      constructor
      · intro h
        have h0 : μ * (inner ℝ (planes[idx.val]'idx.isLt).1 y - (planes[idx.val]'idx.isLt).2) = 0 := by
          linarith
        have h1 := (mul_eq_zero.mp h0).resolve_left (ne_of_gt hμ)
        linarith
      · intro h; nlinarith
    simp only [arrPtSign, hlt_iff, heq_iff]
  have hz0_in_planes : (BraidClosure.mkR3 0 0 1, (0 : ℝ)) ∈ planes := by
    apply hGrid.2.2.2
    dsimp only [arrGridPlanes]
    rw [List.mem_flatMap]
    refine ⟨⟨2, by decide⟩, List.mem_finRange _, ?_⟩
    refine List.mem_map.mpr ⟨(1 : ℕ), List.Mem.tail _ (List.Mem.head _), ?_⟩
    ext1
    · dsimp [arrAxisVec]
    · norm_num
  obtain ⟨idx_z0_val, hidx_z0_lt, hz0_plane_eq⟩ := List.mem_iff_getElem.mp hz0_in_planes
  let i_z0 : Fin planes.length := ⟨idx_z0_val, hidx_z0_lt⟩
  have hz0_inner : ∀ x : R3, inner ℝ (planes[i_z0.val]'i_z0.isLt).1 x = x 2 := by
    intro x
    rw [show planes[i_z0.val]'i_z0.isLt = (BraidClosure.mkR3 0 0 1, (0 : ℝ)) from hz0_plane_eq]
    rw [hInner_mkR3]
    ring
  have hz0_rhs : (planes[i_z0.val]'i_z0.isLt).2 = 0 := by
    rw [show planes[i_z0.val]'i_z0.isLt = (BraidClosure.mkR3 0 0 1, (0 : ℝ)) from hz0_plane_eq]
  have hz0_sign : ∀ x : R3, arrPtSign planes x i_z0 = 1 ↔ x 2 = 0 := by
    intro x
    rw [hPtSign_eq1, hz0_inner, hz0_rhs]
  have hz0_bary : ∀ τ ∈ arrRealizable planes 1,
      (arrBary planes 1 τ) 2 = 0 ↔ τ i_z0 = 1 := by
    intro τ hτ
    have hb_rel : arrBary planes 1 τ ∈ arrRelInt planes 1 τ := (hC10 τ hτ).2.2.1
    rw [← hz0_sign (arrBary planes 1 τ), hb_rel.2]
  have hSubmod_le_span : ∀ (τ : ArrSign planes.length) (d : ℝ × ℝ),
      0 < d.1 ^ 2 + d.2 ^ 2 →
      τ i_z0 = 1 →
      (∀ v ∈ arrDirSubmod planes τ, -d.2 * v 0 + d.1 * v 1 = 0) →
      arrDirSubmod planes τ ≤ ℝ ∙ BraidClosure.mkR3 d.1 d.2 0 ∧
      arrRank planes τ ≤ 1 := by
    intro τ d hL2 hτ_z0 hperp
    let w_d : R3 := BraidClosure.mkR3 d.1 d.2 0
    have hw_d_ne : w_d ≠ 0 := hMkR3_ne d.1 d.2 0 hL2
    have hL2_ne : d.1 ^ 2 + d.2 ^ 2 ≠ 0 := ne_of_gt hL2
    have hle : arrDirSubmod planes τ ≤ ℝ ∙ w_d := by
      intro v hv
      have hv_z0 : v 2 = 0 := by
        have h := hv i_z0 hτ_z0
        rwa [hz0_inner] at h
      have hv_perp : -d.2 * v 0 + d.1 * v 1 = 0 := hperp v hv
      rw [Submodule.mem_span_singleton]
      refine ⟨(d.1 * v 0 + d.2 * v 1) / (d.1 ^ 2 + d.2 ^ 2), ?_⟩
      ext j
      fin_cases j
      · simp only [w_d, BraidClosure.mkR3, PiLp.smul_apply, smul_eq_mul]
        dsimp
        rw [div_mul_eq_mul_div, div_eq_iff hL2_ne]
        calc (d.1 * v 0 + d.2 * v 1) * d.1
            = v 0 * (d.1 ^ 2 + d.2 ^ 2) + d.2 * (-d.2 * v 0 + d.1 * v 1) := by ring
          _ = v 0 * (d.1 ^ 2 + d.2 ^ 2) := by rw [hv_perp, mul_zero, add_zero]
      · simp only [w_d, BraidClosure.mkR3, PiLp.smul_apply, smul_eq_mul]
        dsimp
        rw [div_mul_eq_mul_div, div_eq_iff hL2_ne]
        calc (d.1 * v 0 + d.2 * v 1) * d.2
            = v 1 * (d.1 ^ 2 + d.2 ^ 2) - d.1 * (-d.2 * v 0 + d.1 * v 1) := by ring
          _ = v 1 * (d.1 ^ 2 + d.2 ^ 2) := by rw [hv_perp, mul_zero, sub_zero]
      · simp only [w_d, BraidClosure.mkR3, PiLp.smul_apply, smul_eq_mul]
        dsimp
        rw [mul_zero, ← hv_z0]
    refine ⟨hle, ?_⟩
    dsimp only [arrRank]
    calc Module.finrank ℝ (arrDirSubmod planes τ)
        ≤ Module.finrank ℝ ↥(ℝ ∙ w_d) := Submodule.finrank_mono hle
      _ = 1 := finrank_span_singleton hw_d_ne
  have hThreePlanes : ∀ (Q : List (ℝ × ℝ)),
      IsSimplePoly2D Q →
      (∀ p ∈ chsPolyEdgePlanes Q, p ∈ planes) →
      ∀ k : Fin Q.length,
        let a := Q[k.val]'k.isLt
        let b := Q[(k.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
        let d : ℝ × ℝ := (b.1 - a.1, b.2 - a.2)
        let n : ℝ × ℝ := (-d.2, d.1)
        0 < d.1 ^ 2 + d.2 ^ 2 ∧
        (∃ idx : Fin planes.length,
          planes[idx.val]'idx.isLt = (BraidClosure.mkR3 n.1 n.2 0, n.1 * a.1 + n.2 * a.2)) ∧
        (∃ idx : Fin planes.length,
          planes[idx.val]'idx.isLt = (BraidClosure.mkR3 d.1 d.2 0, d.1 * a.1 + d.2 * a.2)) ∧
        (∃ idx : Fin planes.length,
          planes[idx.val]'idx.isLt = (BraidClosure.mkR3 d.1 d.2 0, d.1 * b.1 + d.2 * b.2)) := by
    intro Q hSimp_Q hEdge_Q k
    dsimp only
    let a := Q[k.val]'k.isLt
    let b := Q[(k.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
    let d : ℝ × ℝ := (b.1 - a.1, b.2 - a.2)
    let n : ℝ × ℝ := (-d.2, d.1)
    have hab : a ≠ b := hSimp_Q.2.1 k
    have hL2 : 0 < d.1 ^ 2 + d.2 ^ 2 := by
      by_contra hnot
      have hle_zero : d.1 ^ 2 + d.2 ^ 2 ≤ 0 := le_of_not_gt hnot
      have hd1 : d.1 = 0 := by nlinarith [sq_nonneg d.1, sq_nonneg d.2]
      have hd2 : d.2 = 0 := by nlinarith [sq_nonneg d.1, sq_nonneg d.2]
      apply hab
      ext
      · dsimp [d] at hd1; linarith
      · dsimp [d] at hd2; linarith
    have hn2 : 0 < n.1 ^ 2 + n.2 ^ 2 := by
      dsimp [n]; linarith
    have hwn_ne : BraidClosure.mkR3 n.1 n.2 0 ≠ 0 := hMkR3_ne n.1 n.2 0 hn2
    have hwd_ne : BraidClosure.mkR3 d.1 d.2 0 ≠ 0 := hMkR3_ne d.1 d.2 0 hL2
    have hmem_line : (BraidClosure.mkR3 n.1 n.2 0, n.1 * a.1 + n.2 * a.2) ∈ planes := by
      apply hEdge_Q
      dsimp only [chsPolyEdgePlanes]
      refine List.mem_filter_of_mem ?_ (@decide_eq_true _ (Classical.propDecidable _) hwn_ne)
      exact List.mem_flatMap.mpr ⟨k, List.mem_finRange k, List.mem_cons_self⟩
    have hmem_a : (BraidClosure.mkR3 d.1 d.2 0, d.1 * a.1 + d.2 * a.2) ∈ planes := by
      apply hEdge_Q
      dsimp only [chsPolyEdgePlanes]
      refine List.mem_filter_of_mem ?_ (@decide_eq_true _ (Classical.propDecidable _) hwd_ne)
      exact List.mem_flatMap.mpr ⟨k, List.mem_finRange k,
        List.mem_cons_of_mem _ List.mem_cons_self⟩
    have hmem_b : (BraidClosure.mkR3 d.1 d.2 0, d.1 * b.1 + d.2 * b.2) ∈ planes := by
      apply hEdge_Q
      dsimp only [chsPolyEdgePlanes]
      refine List.mem_filter_of_mem ?_ (@decide_eq_true _ (Classical.propDecidable _) hwd_ne)
      exact List.mem_flatMap.mpr ⟨k, List.mem_finRange k,
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
    obtain ⟨i1, hi1_lt, hi1_eq⟩ := List.mem_iff_getElem.mp hmem_line
    obtain ⟨i2, hi2_lt, hi2_eq⟩ := List.mem_iff_getElem.mp hmem_a
    obtain ⟨i3, hi3_lt, hi3_eq⟩ := List.mem_iff_getElem.mp hmem_b
    exact ⟨hL2, ⟨⟨i1, hi1_lt⟩, hi1_eq⟩, ⟨⟨i2, hi2_lt⟩, hi2_eq⟩, ⟨⟨i3, hi3_lt⟩, hi3_eq⟩⟩
  
  have hT7_single : ∀ (Q : List (ℝ × ℝ)),
      IsSimplePoly2D Q →
      (∀ p ∈ chsPolyEdgePlanes Q, p ∈ planes) →
      ∀ τ ∈ arrRealizable planes 1,
        (∃ x ∈ arrRelInt planes 1 τ, (x 0, x 1) ∈ polyEdgeSet2D Q) →
        (∀ y ∈ arrClosedFace planes 1 τ, (y 0, y 1) ∈ polyEdgeSet2D Q) ∧
        ((arrBary planes 1 τ) 2 = 0 → arrRank planes τ ≤ 1) := by
    intro Q hSimp_Q hEdge_Q τ hτ ⟨x, hx_rel, hx_edge⟩
    dsimp only [polyEdgeSet2D] at hx_edge
    rw [Set.mem_iUnion] at hx_edge
    obtain ⟨k, hx_seg⟩ := hx_edge
    let a := Q[k.val]'k.isLt
    let b := Q[(k.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
    let d : ℝ × ℝ := (b.1 - a.1, b.2 - a.2)
    let n : ℝ × ℝ := (-d.2, d.1)
    obtain ⟨hL2, ⟨i_line, hi_line⟩, ⟨i_a, hi_a⟩, ⟨i_b, hi_b⟩⟩ :=
      hThreePlanes Q hSimp_Q hEdge_Q k
    rcases hx_seg with ⟨u, t, hu0, ht0, hut1, hut_eq⟩
    have hu_eq_1t : u = 1 - t := by linarith
    rw [hu_eq_1t] at hut_eq
    have hx0 : x 0 = (1 - t) * a.1 + t * b.1 := (congrArg Prod.fst hut_eq).symm
    have hx1 : x 1 = (1 - t) * a.2 + t * b.2 := (congrArg Prod.snd hut_eq).symm
    have hτ_eq : arrPtSign planes x = τ := hx_rel.2
    have hτ_line : τ i_line = 1 := by
      rw [← hτ_eq, hPtSign_eq1, hi_line, hInner_mkR3, hx0, hx1]
      dsimp [n, d]
      ring
    have hτ_a : τ i_a ≠ 0 := by
      rw [← hτ_eq, hPtSign_ne0, hi_a, hInner_mkR3, hx0, hx1]
      have hdiff : d.1 * ((1 - t) * a.1 + t * b.1) + d.2 * ((1 - t) * a.2 + t * b.2) -
          (d.1 * a.1 + d.2 * a.2) = t * (d.1 ^ 2 + d.2 ^ 2) := by
        dsimp [d]; ring
      linarith [mul_nonneg ht0 (le_of_lt hL2)]
    have hτ_b : τ i_b ≠ 2 := by
      rw [← hτ_eq, hPtSign_ne2, hi_b, hInner_mkR3, hx0, hx1]
      have hdiff : d.1 * ((1 - t) * a.1 + t * b.1) + d.2 * ((1 - t) * a.2 + t * b.2) -
          (d.1 * b.1 + d.2 * b.2) = (t - 1) * (d.1 ^ 2 + d.2 ^ 2) := by
        dsimp [d]; ring
      have ht1 : t - 1 ≤ 0 := by linarith
      linarith [mul_nonpos_of_nonpos_of_nonneg ht1 (le_of_lt hL2)]
    constructor
    · intro y hy
      have hy_line := hy.2 i_line
      have hy_a := (hy.2 i_a).2 hτ_a
      have hy_b := (hy.2 i_b).1 hτ_b
      have h1_ne2 : τ i_line ≠ 2 := by rw [hτ_line]; decide
      have h1_ne0 : τ i_line ≠ 0 := by rw [hτ_line]; decide
      have hy_line_eq : inner ℝ (planes[i_line.val]'i_line.isLt).1 y =
          (planes[i_line.val]'i_line.isLt).2 :=
        le_antisymm (hy_line.1 h1_ne2) (hy_line.2 h1_ne0)
      rw [hi_line, hInner_mkR3] at hy_line_eq
      rw [hi_a, hInner_mkR3] at hy_a
      rw [hi_b, hInner_mkR3] at hy_b
      have hy_perp : -d.2 * (y 0 - a.1) + d.1 * (y 1 - a.2) = 0 := by
        dsimp [n, d] at hy_line_eq ⊢; linarith
      have hy_lo : 0 ≤ d.1 * (y 0 - a.1) + d.2 * (y 1 - a.2) := by
        dsimp at hy_a; linarith
      have hy_hi : d.1 * (y 0 - a.1) + d.2 * (y 1 - a.2) ≤ d.1 ^ 2 + d.2 ^ 2 := by
        dsimp [d] at hy_b ⊢; linarith
      let s : ℝ := (d.1 * (y 0 - a.1) + d.2 * (y 1 - a.2)) / (d.1 ^ 2 + d.2 ^ 2)
      have hs0 : 0 ≤ s := div_nonneg hy_lo (le_of_lt hL2)
      have hs1 : s ≤ 1 := (div_le_one hL2).mpr hy_hi
      have hL2_ne : d.1 ^ 2 + d.2 ^ 2 ≠ 0 := ne_of_gt hL2
      dsimp only [polyEdgeSet2D]
      rw [Set.mem_iUnion]
      refine ⟨k, 1 - s, s, by linarith, hs0, by ring, ?_⟩
      ext
      · dsimp
        have hmul : ((1 - s) * a.1 + s * b.1) * (d.1 ^ 2 + d.2 ^ 2) =
            y 0 * (d.1 ^ 2 + d.2 ^ 2) := by
          dsimp only [s]
          calc ((1 - (d.1 * (y 0 - a.1) + d.2 * (y 1 - a.2)) / (d.1 ^ 2 + d.2 ^ 2)) * a.1 +
                ((d.1 * (y 0 - a.1) + d.2 * (y 1 - a.2)) / (d.1 ^ 2 + d.2 ^ 2)) * b.1) *
                (d.1 ^ 2 + d.2 ^ 2)
              = a.1 * (d.1 ^ 2 + d.2 ^ 2) +
                (d.1 * (y 0 - a.1) + d.2 * (y 1 - a.2)) * (b.1 - a.1) := by
                  field_simp; ring
            _ = y 0 * (d.1 ^ 2 + d.2 ^ 2) +
                d.2 * (-d.2 * (y 0 - a.1) + d.1 * (y 1 - a.2)) := by
                  dsimp [d]; ring
            _ = y 0 * (d.1 ^ 2 + d.2 ^ 2) := by rw [hy_perp, mul_zero, add_zero]
        exact mul_right_cancel₀ hL2_ne hmul
      · dsimp
        have hmul : ((1 - s) * a.2 + s * b.2) * (d.1 ^ 2 + d.2 ^ 2) =
            y 1 * (d.1 ^ 2 + d.2 ^ 2) := by
          dsimp only [s]
          calc ((1 - (d.1 * (y 0 - a.1) + d.2 * (y 1 - a.2)) / (d.1 ^ 2 + d.2 ^ 2)) * a.2 +
                ((d.1 * (y 0 - a.1) + d.2 * (y 1 - a.2)) / (d.1 ^ 2 + d.2 ^ 2)) * b.2) *
                (d.1 ^ 2 + d.2 ^ 2)
              = a.2 * (d.1 ^ 2 + d.2 ^ 2) +
                (d.1 * (y 0 - a.1) + d.2 * (y 1 - a.2)) * (b.2 - a.2) := by
                  field_simp; ring
            _ = y 1 * (d.1 ^ 2 + d.2 ^ 2) -
                d.1 * (-d.2 * (y 0 - a.1) + d.1 * (y 1 - a.2)) := by
                  dsimp [d]; ring
            _ = y 1 * (d.1 ^ 2 + d.2 ^ 2) := by rw [hy_perp, mul_zero, sub_zero]
        exact mul_right_cancel₀ hL2_ne hmul
    · intro hb_z0
      have hτ_z0 : τ i_z0 = 1 := (hz0_bary τ hτ).mp hb_z0
      refine (hSubmod_le_span τ d hL2 hτ_z0 ?_).2
      intro v hv
      have hv_line := hv i_line hτ_line
      rw [hi_line, hInner_mkR3] at hv_line
      dsimp [n] at hv_line
      linarith
  have hT7 : ∀ Q ∈ ([C₂, C₂_rim] : List (List (ℝ × ℝ))),
      ∀ τ ∈ arrRealizable planes 1,
        (∃ x ∈ arrRelInt planes 1 τ, (x 0, x 1) ∈ polyEdgeSet2D Q) →
        (∀ y ∈ arrClosedFace planes 1 τ, (y 0, y 1) ∈ polyEdgeSet2D Q) ∧
        ((arrBary planes 1 τ) 2 = 0 → arrRank planes τ ≤ 1) := by
    intro Q hQ
    rcases List.mem_cons.mp hQ with hQC2 | hQ2
    · rw [hQC2]; exact hT7_single C₂ hSimp_C2 hEdge_C2
    · rcases List.mem_cons.mp hQ2 with hQrim | hQ3
      · rw [hQrim]; exact hT7_single C₂_rim hSimp_rim hEdge_rim
      · cases hQ3
  have hC2_in_sq : ∀ q ∈ polyEdgeSet2D C₂, |q.1| < 1 ∧ |q.2| < 1 := by
    intro q hq
    have hq_disk : q ∈ jordanDisk2D C₂ := Set.mem_union_left _ hq
    have hq_int_rim : q ∈ jordanInt2D C₂_rim := hC2_sub_rim hq_disk
    have hq_disk_rim : q ∈ jordanDisk2D C₂_rim := Set.mem_union_right _ hq_int_rim
    exact hRim_sub hq_disk_rim
  
  have hCont_πXY : Continuous (fun x : R3 => (x 0, x 1)) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).prodMk
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1)
  have hWing_uniq : ∀ (i : Fin C₂_pos.length) (τ₁ : ArrSign planes.length),
      let a := C₂_pos[i.val]'i.isLt
      let b := C₂_pos[(i.val + 1) % C₂_pos.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
      τ₁ ∈ arrRealizable planes 1 →
      arrRank planes τ₁ = 1 →
      (arrBary planes 1 τ₁) 2 = 0 →
      ((arrBary planes 1 τ₁) 0, (arrBary planes 1 τ₁) 1) ∈ openSegment ℝ a b →
      ∃! τ₂ : ArrSign planes.length,
        τ₂ ∈ chsBaseFaces2 planes C₂ C₂_rim ∧ arrSignLe τ₁ τ₂ := by
    intro i τ₁
    dsimp only
    intro hτ₁ hrk₁ hz0_1 hq₁_open
    let a := C₂_pos[i.val]'i.isLt
    let b := C₂_pos[(i.val + 1) % C₂_pos.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
    let d : ℝ × ℝ := (b.1 - a.1, b.2 - a.2)
    let nL : ℝ × ℝ := (-d.2, d.1)
    let L2 : ℝ := d.1 ^ 2 + d.2 ^ 2
    let w_d : R3 := BraidClosure.mkR3 d.1 d.2 0
    let w_n : R3 := BraidClosure.mkR3 nL.1 nL.2 0
    let p₁ : R3 := arrBary planes 1 τ₁
    let q₁ : ℝ × ℝ := (p₁ 0, p₁ 1)
    have hab : a ≠ b := hSimp_pos.2.1 i
    obtain ⟨k, hk_pair⟩ := hUndir_pos i
    let a' := C₂[k.val]'k.isLt
    let b' := C₂[(k.val + 1) % C₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
    let d' : ℝ × ℝ := (b'.1 - a'.1, b'.2 - a'.2)
    let n' : ℝ × ℝ := (-d'.2, d'.1)
    obtain ⟨hL2', ⟨i_line', hi_line'⟩, _, _⟩ := hThreePlanes C₂ hSimp_C2 hEdge_C2 k
    have hori : (a = a' ∧ b = b') ∨ (a = b' ∧ b = a') := by
      have ha_mem : a ∈ ({a', b'} : Set (ℝ × ℝ)) := by
        rw [← hk_pair]; exact Set.mem_insert a {b}
      have hb_mem : b ∈ ({a', b'} : Set (ℝ × ℝ)) := by
        rw [← hk_pair]; exact Set.mem_insert_of_mem a rfl
      rcases ha_mem with ha | ha <;> rcases hb_mem with hb | hb
      · exact absurd (ha.trans hb.symm) hab
      · exact Or.inl ⟨ha, hb⟩
      · exact Or.inr ⟨ha, hb⟩
      · exact absurd (ha.trans hb.symm) hab
    have hL2 : 0 < L2 := by
      rcases hori with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
        (dsimp [L2, d]; rw [ha, hb]; dsimp [d'] at hL2'; linarith)
    have hw_d_ne : w_d ≠ 0 := hMkR3_ne d.1 d.2 0 hL2
    have hp₁_rel : p₁ ∈ arrRelInt planes 1 τ₁ := (hC10 τ₁ hτ₁).2.2.1
    have hτ₁_z0 : τ₁ i_z0 = 1 := (hz0_bary τ₁ hτ₁).mp hz0_1
    have hq₁_seg : q₁ ∈ segment ℝ a b := openSegment_subset_segment ℝ a b hq₁_open
    have hτ₁_line' : τ₁ i_line' = 1 := by
      rcases hq₁_seg with ⟨u, t, _, _, hut1, hut_eq⟩
      have hu_eq_1t : u = 1 - t := by linarith
      rw [hu_eq_1t] at hut_eq
      have hq1_0 : p₁ 0 = (1 - t) * a.1 + t * b.1 := (congrArg Prod.fst hut_eq).symm
      have hq1_1 : p₁ 1 = (1 - t) * a.2 + t * b.2 := (congrArg Prod.snd hut_eq).symm
      rw [← hp₁_rel.2, hPtSign_eq1, hi_line', hInner_mkR3, hq1_0, hq1_1]
      rcases hori with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
        (rw [ha, hb]; dsimp [n', d']; ring)
    have hSub_τ₁ : arrDirSubmod planes τ₁ ≤ ℝ ∙ w_d := by
      refine (hSubmod_le_span τ₁ d hL2 hτ₁_z0 ?_).1
      intro v hv
      have hv_l := hv i_line' hτ₁_line'
      rw [hi_line', hInner_mkR3] at hv_l
      rcases hori with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
        (dsimp [d, n', d'] at hv_l ⊢; rw [ha, hb]; linarith)
    have hw_d_mem : w_d ∈ arrDirSubmod planes τ₁ := by
      have hspan_rk : Module.finrank ℝ ↥(ℝ ∙ w_d) = 1 := finrank_span_singleton hw_d_ne
      have hEq_sub : arrDirSubmod planes τ₁ = (ℝ ∙ w_d) :=
        Submodule.eq_of_le_of_finrank_eq hSub_τ₁ (hrk₁.trans hspan_rk.symm)
      rw [hEq_sub]
      exact Submodule.mem_span_singleton_self w_d
    have hq₁_edge : q₁ ∈ polyEdgeSet2D C₂ := by
      rw [← hEdge_pos]
      dsimp only [polyEdgeSet2D]
      exact Set.mem_iUnion.mpr ⟨i, hq₁_seg⟩
    obtain ⟨hq₁_abs0, hq₁_abs1⟩ := hC2_in_sq q₁ hq₁_edge
    let ε_box : ℝ := min (1 - |q₁.1|) (1 - |q₁.2|)
    have hε_box_pos : 0 < ε_box := lt_min (by linarith) (by linarith)
    obtain ⟨ε₁, hε₁_pos, hε₁_ball, _⟩ := hC9 τ₁ hτ₁ p₁ hp₁_rel
    obtain ⟨δ_q, hδ_q_pos, hδ_q_jump⟩ := hJump_pos i q₁ hq₁_open
    let D_wn : ℝ := 2 * (‖w_n‖ + 1)
    let D_nL : ℝ := 2 * (|nL.1| + |nL.2| + 1)
    have hD_wn_pos : 0 < D_wn := by dsimp [D_wn]; linarith [norm_nonneg w_n]
    have hD_nL_pos : 0 < D_nL := by dsimp [D_nL]; linarith [abs_nonneg nL.1, abs_nonneg nL.2]
    let δ_star : ℝ := min (δ_q / 2) (min (ε₁ / D_wn) (ε_box / D_nL))
    have hδ_pos : 0 < δ_star :=
      lt_min (by linarith) (lt_min (div_pos hε₁_pos hD_wn_pos) (div_pos hε_box_pos hD_nL_pos))
    have hδ_lt_q : δ_star < δ_q :=
      lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hδ_wn_lt : δ_star * ‖w_n‖ < ε₁ := by
      have hle : δ_star ≤ ε₁ / D_wn := le_trans (min_le_right _ _) (min_le_left _ _)
      have hmul : δ_star * D_wn ≤ (ε₁ / D_wn) * D_wn :=
        mul_le_mul_of_nonneg_right hle (le_of_lt hD_wn_pos)
      rw [div_mul_cancel₀ _ (ne_of_gt hD_wn_pos)] at hmul
      dsimp [D_wn] at hmul
      linarith [mul_nonneg (le_of_lt hδ_pos) (norm_nonneg w_n)]
    have hδ_nL_lt : δ_star * (|nL.1| + |nL.2|) < ε_box := by
      have hle : δ_star ≤ ε_box / D_nL := le_trans (min_le_right _ _) (min_le_right _ _)
      have hmul : δ_star * D_nL ≤ (ε_box / D_nL) * D_nL :=
        mul_le_mul_of_nonneg_right hle (le_of_lt hD_nL_pos)
      rw [div_mul_cancel₀ _ (ne_of_gt hD_nL_pos)] at hmul
      dsimp [D_nL] at hmul
      have hnn : 0 ≤ δ_star * (|nL.1| + |nL.2|) :=
        mul_nonneg (le_of_lt hδ_pos) (by linarith [abs_nonneg nL.1, abs_nonneg nL.2])
      linarith
    let y_of : ℝ → R3 := fun s => p₁ + (s * δ_star) • w_n
    let τ₂_of : ℝ → ArrSign planes.length := fun s => arrPtSign planes (y_of s)
    have hWing_props : ∀ s : ℝ, (s = 1 ∨ s = -1) →
        y_of s ∈ closedCube3 1 ∧
        τ₂_of s ∈ arrRealizable planes 1 ∧
        arrSignLe τ₁ (τ₂_of s) ∧
        arrRank planes (τ₂_of s) = 2 ∧
        (arrBary planes 1 (τ₂_of s)) 2 = 0 ∧
        wRay C₂ ((arrBary planes 1 (τ₂_of s)) 0, (arrBary planes 1 (τ₂_of s)) 1) =
          wRay C₂ (q₁ + (s * δ_star) • nL) ∧
        wRay C₂_rim ((arrBary planes 1 (τ₂_of s)) 0, (arrBary planes 1 (τ₂_of s)) 1) =
          wRay C₂_rim (q₁ + (s * δ_star) • nL) ∧
        ((arrBary planes 1 (τ₂_of s)) 0, (arrBary planes 1 (τ₂_of s)) 1) ∉ polyEdgeSet2D C₂ ∧
        ((arrBary planes 1 (τ₂_of s)) 0, (arrBary planes 1 (τ₂_of s)) 1) ∉
          polyEdgeSet2D C₂_rim := by
      intro s hs
      have habs_s : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
      have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
      have hy_0 : (y_of s) 0 = q₁.1 + (s * δ_star) * nL.1 := by
        simp [y_of, q₁, w_n, BraidClosure.mkR3]
      have hy_1 : (y_of s) 1 = q₁.2 + (s * δ_star) * nL.2 := by
        simp [y_of, q₁, w_n, BraidClosure.mkR3]
      have hy_2 : (y_of s) 2 = 0 := by
        simp only [y_of, w_n, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        dsimp
        change p₁ 2 + s * δ_star * 0 = 0
        rw [hz0_1, mul_zero, add_zero]
      have hy_cube : y_of s ∈ closedCube3 1 := by
        intro j
        fin_cases j
        · change |(y_of s) 0| ≤ 1
          rw [hy_0]
          have h1 : |q₁.1 + s * δ_star * nL.1| ≤ |q₁.1| + |s * δ_star * nL.1| := abs_add_le _ _
          have h2 : |s * δ_star * nL.1| = δ_star * |nL.1| := by
            rw [abs_mul, abs_mul, habs_s, one_mul, abs_of_pos hδ_pos]
          have h3 : ε_box ≤ 1 - |q₁.1| := min_le_left _ _
          have h4 : 0 ≤ δ_star * |nL.2| := mul_nonneg (le_of_lt hδ_pos) (abs_nonneg _)
          linarith
        · change |(y_of s) 1| ≤ 1
          rw [hy_1]
          have h1 : |q₁.2 + s * δ_star * nL.2| ≤ |q₁.2| + |s * δ_star * nL.2| := abs_add_le _ _
          have h2 : |s * δ_star * nL.2| = δ_star * |nL.2| := by
            rw [abs_mul, abs_mul, habs_s, one_mul, abs_of_pos hδ_pos]
          have h3 : ε_box ≤ 1 - |q₁.2| := min_le_right _ _
          have h4 : 0 ≤ δ_star * |nL.1| := mul_nonneg (le_of_lt hδ_pos) (abs_nonneg _)
          linarith
        · change |(y_of s) 2| ≤ 1
          rw [hy_2]; norm_num
      have hy_ball : y_of s ∈ Metric.ball p₁ ε₁ := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hdiff : y_of s - p₁ = (s * δ_star) • w_n := by simp [y_of]
        rw [hdiff, norm_smul, Real.norm_eq_abs, abs_mul, habs_s, one_mul, abs_of_pos hδ_pos]
        exact hδ_wn_lt
      obtain ⟨hτ₂_real, hy_rel⟩ := hC4 (y_of s) hy_cube
      have hle : arrSignLe τ₁ (τ₂_of s) := hε₁_ball (y_of s) ⟨hy_ball, hy_cube⟩
      have hne_τ : τ₁ ≠ τ₂_of s := by
        intro hEq
        have h1 : (τ₂_of s) i_line' = 1 := hEq ▸ hτ₁_line'
        dsimp only [τ₂_of] at h1
        rw [hPtSign_eq1, hi_line', hInner_mkR3, hy_0, hy_1] at h1
        have hp₁_line : n'.1 * q₁.1 + n'.2 * q₁.2 = n'.1 * a'.1 + n'.2 * a'.2 := by
          have hp := (hPtSign_eq1 p₁ i_line').mp (by rw [hp₁_rel.2]; exact hτ₁_line')
          rw [hi_line', hInner_mkR3] at hp
          dsimp [q₁]; linarith
        have hprod_ne : s * δ_star * L2 ≠ 0 :=
          mul_ne_zero (mul_ne_zero hs_ne (ne_of_gt hδ_pos)) (ne_of_gt hL2)
        rcases hori with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · have hcalc : n'.1 * (q₁.1 + s * δ_star * nL.1) + n'.2 * (q₁.2 + s * δ_star * nL.2) -
              (n'.1 * q₁.1 + n'.2 * q₁.2) = s * δ_star * L2 := by
            dsimp [n', d', nL, L2, d]; rw [ha, hb]; ring
          exact hprod_ne (by linarith)
        · have hcalc : n'.1 * (q₁.1 + s * δ_star * nL.1) + n'.2 * (q₁.2 + s * δ_star * nL.2) -
              (n'.1 * q₁.1 + n'.2 * q₁.2) = -(s * δ_star * L2) := by
            dsimp [n', d', nL, L2, d]; rw [ha, hb]; ring
          exact hprod_ne (by linarith)
      have hrk_gt1 : 1 < arrRank planes (τ₂_of s) := by
        rw [← hrk₁]
        exact hC8 τ₁ hτ₁ (τ₂_of s) hτ₂_real ⟨hle, hne_τ⟩
      have hτ₂_z0 : (τ₂_of s) i_z0 = 1 := (hz0_sign (y_of s)).mpr hy_2
      have hb_z0 : (arrBary planes 1 (τ₂_of s)) 2 = 0 :=
        (hz0_bary (τ₂_of s) hτ₂_real).mpr hτ₂_z0
      have hrk_le3 : arrRank planes (τ₂_of s) ≤ 3 := (hC7 (τ₂_of s) hτ₂_real).1
      have hrk_ne3 : arrRank planes (τ₂_of s) ≠ 3 := by
        intro hrk3
        exact (hC12 (τ₂_of s) hτ₂_real hrk3).1 i_z0 hτ₂_z0
      have hrk2 : arrRank planes (τ₂_of s) = 2 := by omega
      let S_s : Set (ℝ × ℝ) := (fun x : R3 => (x 0, x 1)) '' arrRelInt planes 1 (τ₂_of s)
      have hPre_S : IsPreconnected S_s :=
        ((hC7 (τ₂_of s) hτ₂_real).2.2.2.isPreconnected).image _ hCont_πXY.continuousOn
      have hDisj_C2 : Disjoint S_s (polyEdgeSet2D C₂) := by
        rw [Set.disjoint_left]
        rintro _ ⟨x, hx_rel, rfl⟩ hx_edge
        have hle1 := (hT7_single C₂ hSimp_C2 hEdge_C2 (τ₂_of s) hτ₂_real
          ⟨x, hx_rel, hx_edge⟩).2 hb_z0
        omega
      have hDisj_rim : Disjoint S_s (polyEdgeSet2D C₂_rim) := by
        rw [Set.disjoint_left]
        rintro _ ⟨x, hx_rel, rfl⟩ hx_edge
        have hle1 := (hT7_single C₂_rim hSimp_rim hEdge_rim (τ₂_of s) hτ₂_real
          ⟨x, hx_rel, hx_edge⟩).2 hb_z0
        omega
      have hb_in_S : ((arrBary planes 1 (τ₂_of s)) 0, (arrBary planes 1 (τ₂_of s)) 1) ∈ S_s :=
        ⟨arrBary planes 1 (τ₂_of s), (hC10 (τ₂_of s) hτ₂_real).2.2.1, rfl⟩
      have hq_in_S : q₁ + (s * δ_star) • nL ∈ S_s := by
        refine ⟨y_of s, hy_rel, ?_⟩
        ext
        · dsimp; exact hy_0
        · dsimp; exact hy_1
      have hw_C2 := hWind.2.2.1 C₂ hSimp_C2.1 S_s hPre_S hDisj_C2
        ((arrBary planes 1 (τ₂_of s)) 0, (arrBary planes 1 (τ₂_of s)) 1) hb_in_S
        (q₁ + (s * δ_star) • nL) hq_in_S
      have hw_rim := hWind.2.2.1 C₂_rim hSimp_rim.1 S_s hPre_S hDisj_rim
        ((arrBary planes 1 (τ₂_of s)) 0, (arrBary planes 1 (τ₂_of s)) 1) hb_in_S
        (q₁ + (s * δ_star) • nL) hq_in_S
      exact ⟨hy_cube, hτ₂_real, hle, hrk2, hb_z0, hw_C2, hw_rim,
        Set.disjoint_left.mp hDisj_C2 hb_in_S, Set.disjoint_left.mp hDisj_rim hb_in_S⟩
    obtain ⟨_, hτ₂_neg_real, hle_neg, hrk2_neg, hbz0_neg, hwC2_neg, hwrim_neg,
        hnot_edgeC2_neg, hnot_edgerim_neg⟩ := hWing_props (-1) (Or.inr rfl)
    obtain ⟨_, _, _, _, _, hwC2_pos, _, hnot_edgeC2_pos, _⟩ := hWing_props 1 (Or.inl rfl)
    obtain ⟨hq_pos_int, hq_neg_ann⟩ := hδ_q_jump δ_star ⟨hδ_pos, hδ_lt_q⟩
    have hq_neg_eq : q₁ + ((-1 : ℝ) * δ_star) • nL = q₁ - δ_star • nL := by
      ext <;> simp <;> ring
    have hq_pos_eq : q₁ + ((1 : ℝ) * δ_star) • nL = q₁ + δ_star • nL := by
      rw [one_mul]
    have hτ₂_neg_base : τ₂_of (-1) ∈ chsBaseFaces2 planes C₂ C₂_rim := by
      dsimp only [chsBaseFaces2]
      rw [hMemFilter]
      refine ⟨hτ₂_neg_real, hrk2_neg, hbz0_neg, ?_⟩
      rw [hq_neg_eq] at hwC2_neg hwrim_neg
      refine ⟨⟨hnot_edgerim_neg, ?_⟩, ?_⟩
      · rw [hwrim_neg]; exact hq_neg_ann.1.2
      · rintro (h_edge | h_int)
        · exact hnot_edgeC2_neg h_edge
        · have hw0 : wRay C₂ (q₁ - δ_star • nL) = 0 := by
            by_contra hne0
            have hq_not_edge : q₁ - δ_star • nL ∉ polyEdgeSet2D C₂ :=
              fun he => hq_neg_ann.2 (Set.mem_union_left _ he)
            exact hq_neg_ann.2 (Set.mem_union_right _ ⟨hq_not_edge, hne0⟩)
          exact h_int.2 (hwC2_neg.trans hw0)
    have hτ₂_pos_not_base : τ₂_of 1 ∉ chsBaseFaces2 planes C₂ C₂_rim := by
      intro hmem
      dsimp only [chsBaseFaces2] at hmem
      rw [hMemFilter] at hmem
      rw [hq_pos_eq] at hwC2_pos
      have hb_in_int : ((arrBary planes 1 (τ₂_of 1)) 0, (arrBary planes 1 (τ₂_of 1)) 1) ∈
          jordanInt2D C₂ := ⟨hnot_edgeC2_pos, by rw [hwC2_pos]; exact hq_pos_int.2⟩
      exact hmem.2.2.2.2 (Set.mem_union_right _ hb_in_int)
    refine ⟨τ₂_of (-1), ⟨hτ₂_neg_base, hle_neg⟩, ?_⟩
    rintro τ₂ ⟨hτ₂_base, hle₂⟩
    dsimp only [chsBaseFaces2] at hτ₂_base
    rw [hMemFilter] at hτ₂_base
    obtain ⟨hτ₂_real, hrk2, hbz0_2, hτ₂_ann⟩ := hτ₂_base
    let b₂ : R3 := arrBary planes 1 τ₂
    have hb₂_rel : b₂ ∈ arrRelInt planes 1 τ₂ := (hC10 τ₂ hτ₂_real).2.2.1
    have hL2_ne : L2 ≠ 0 := ne_of_gt hL2
    let α : ℝ := (d.1 * (b₂ 0 - p₁ 0) + d.2 * (b₂ 1 - p₁ 1)) / L2
    let β : ℝ := (nL.1 * (b₂ 0 - p₁ 0) + nL.2 * (b₂ 1 - p₁ 1)) / L2
    have hb₂_decomp : b₂ = p₁ + α • w_d + β • w_n := by
      ext j
      fin_cases j
      · simp only [w_d, w_n, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        dsimp
        change b₂ 0 = p₁ 0 + α * d.1 + β * nL.1
        apply mul_right_cancel₀ hL2_ne
        dsimp only [α, β, nL]
        have h1 : (d.1 * (b₂ 0 - p₁ 0) + d.2 * (b₂ 1 - p₁ 1)) / L2 * d.1 * L2 =
            (d.1 * (b₂ 0 - p₁ 0) + d.2 * (b₂ 1 - p₁ 1)) * d.1 := by
          rw [mul_comm _ d.1, mul_assoc, div_mul_cancel₀ _ hL2_ne, mul_comm]
        have h2 : (-d.2 * (b₂ 0 - p₁ 0) + d.1 * (b₂ 1 - p₁ 1)) / L2 * (-d.2) * L2 =
            (-d.2 * (b₂ 0 - p₁ 0) + d.1 * (b₂ 1 - p₁ 1)) * (-d.2) := by
          rw [mul_comm _ (-d.2), mul_assoc, div_mul_cancel₀ _ hL2_ne, mul_comm]
        have h3 : b₂ 0 * L2 - p₁ 0 * L2 =
            (d.1 * (b₂ 0 - p₁ 0) + d.2 * (b₂ 1 - p₁ 1)) * d.1 +
            (-d.2 * (b₂ 0 - p₁ 0) + d.1 * (b₂ 1 - p₁ 1)) * (-d.2) := by
          dsimp [L2]; ring
        linarith
      · simp only [w_d, w_n, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        dsimp
        change b₂ 1 = p₁ 1 + α * d.2 + β * nL.2
        apply mul_right_cancel₀ hL2_ne
        dsimp only [α, β, nL]
        have h1 : (d.1 * (b₂ 0 - p₁ 0) + d.2 * (b₂ 1 - p₁ 1)) / L2 * d.2 * L2 =
            (d.1 * (b₂ 0 - p₁ 0) + d.2 * (b₂ 1 - p₁ 1)) * d.2 := by
          rw [mul_comm _ d.2, mul_assoc, div_mul_cancel₀ _ hL2_ne, mul_comm]
        have h2 : (-d.2 * (b₂ 0 - p₁ 0) + d.1 * (b₂ 1 - p₁ 1)) / L2 * d.1 * L2 =
            (-d.2 * (b₂ 0 - p₁ 0) + d.1 * (b₂ 1 - p₁ 1)) * d.1 := by
          rw [mul_comm _ d.1, mul_assoc, div_mul_cancel₀ _ hL2_ne, mul_comm]
        have h3 : b₂ 1 * L2 - p₁ 1 * L2 =
            (d.1 * (b₂ 0 - p₁ 0) + d.2 * (b₂ 1 - p₁ 1)) * d.2 +
            (-d.2 * (b₂ 0 - p₁ 0) + d.1 * (b₂ 1 - p₁ 1)) * d.1 := by
          dsimp [L2]; ring
        linarith
      · simp only [w_d, w_n, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        dsimp
        change b₂ 2 = p₁ 2 + α * 0 + β * 0
        rw [hbz0_2, hz0_1]; ring
    have hβ_ne : β ≠ 0 := by
      intro hβ0
      have hb₂_wd : b₂ = p₁ + α • w_d := by rw [hb₂_decomp, hβ0, zero_smul, add_zero]
      have hτ₂_z0 : τ₂ i_z0 = 1 := (hz0_bary τ₂ hτ₂_real).mp hbz0_2
      have hτ₂_line' : τ₂ i_line' = 1 := by
        rw [← hb₂_rel.2, hPtSign_eq1, hb₂_wd, inner_add_right, inner_smul_right,
          hw_d_mem i_line' hτ₁_line', mul_zero, add_zero]
        exact (hPtSign_eq1 p₁ i_line').mp (by rw [hp₁_rel.2]; exact hτ₁_line')
      have hle1 : arrRank planes τ₂ ≤ 1 := by
        refine (hSubmod_le_span τ₂ d hL2 hτ₂_z0 ?_).2
        intro v hv
        have hv_l := hv i_line' hτ₂_line'
        rw [hi_line', hInner_mkR3] at hv_l
        rcases hori with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
          (dsimp [d, n', d'] at hv_l ⊢; rw [ha, hb]; linarith)
      omega
    let s : ℝ := if 0 < β then 1 else -1
    have hs_cases : s = 1 ∨ s = -1 := by
      dsimp [s]; split_ifs with hpos
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hsβ_pos : 0 < s * β := by
      dsimp [s]; split_ifs with hpos
      · linarith
      · have hneg : β < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hβ_ne
        linarith
    let μ : ℝ := (s * β) / δ_star
    have hμ_pos : 0 < μ := div_pos hsβ_pos hδ_pos
    have hβ_eq : β = μ * (s * δ_star) := by
      dsimp only [μ]
      have hs_sq : s * s = 1 := by
        rcases hs_cases with hs1 | hsm1
        · rw [hs1]; norm_num
        · rw [hsm1]; norm_num
      calc β = (s * s) * β := by rw [hs_sq, one_mul]
        _ = (s * β) * s := by ring
        _ = ((s * β) / δ_star * δ_star) * s := by rw [div_mul_cancel₀ _ (ne_of_gt hδ_pos)]
        _ = (s * β) / δ_star * (s * δ_star) := by ring
    have hle_s : arrSignLe τ₁ (τ₂_of s) := (hWing_props s hs_cases).2.2.1
    have hEq_s : τ₂ = τ₂_of s := by
      funext idx
      by_cases hτ₁_idx : τ₁ idx = 1
      · rw [← hb₂_rel.2]
        dsimp only [τ₂_of]
        apply hPtSign_pos_scale b₂ (y_of s) idx μ hμ_pos
        have hp₁_eq : inner ℝ (planes[idx.val]'idx.isLt).1 p₁ =
            (planes[idx.val]'idx.isLt).2 :=
          (hPtSign_eq1 p₁ idx).mp (by rw [hp₁_rel.2]; exact hτ₁_idx)
        have hwd_eq : inner ℝ (planes[idx.val]'idx.isLt).1 w_d = 0 :=
          hw_d_mem idx hτ₁_idx
        rw [hb₂_decomp]
        dsimp only [y_of]
        rw [inner_add_right, inner_add_right, inner_add_right,
          inner_smul_right, inner_smul_right, inner_smul_right,
          hp₁_eq, hwd_eq, hβ_eq]
        ring
      · have h1 : τ₁ idx = τ₂ idx :=
          (hle₂ idx).resolve_right hτ₁_idx
        have h2 : τ₁ idx = (τ₂_of s) idx :=
          (hle_s idx).resolve_right hτ₁_idx
        exact h1.symm.trans h2
    rcases hs_cases with hs1 | hsm1
    · exfalso
      rw [hs1] at hEq_s
      have hτ₂_in_base : τ₂ ∈ chsBaseFaces2 planes C₂ C₂_rim := by
        dsimp only [chsBaseFaces2]
        exact (hMemFilter _ _ _).mpr ⟨hτ₂_real, hrk2, hbz0_2, hτ₂_ann⟩
      exact hτ₂_pos_not_base (hEq_s ▸ hτ₂_in_base)
    · rw [hsm1] at hEq_s
      exact hEq_s
  
  have hOfFn_iso : ∀ (T : Finset ℝ) (n : ℕ) (hn : T.card = n),
      List.ofFn (fun m : Fin T.card => ((T.orderIsoOfFin rfl) m).val) =
      List.ofFn (fun m : Fin n => ((T.orderIsoOfFin hn) m).val) := by
    intro T n hn; subst hn; rfl
  have hRepPt_eq_bary : ∀ ν ∈ arrRealizable planes 1,
      arrRank planes ν = 0 → arrRepPt planes 1 ν = arrBary planes 1 ν := by
    intro ν hν hrk0
    have hne : (arrRelInt planes 1 ν).Nonempty := (Finset.mem_filter.mp hν).2
    have hmem : arrRepPt planes 1 ν ∈ arrRelInt planes 1 ν := by
      dsimp only [arrRepPt]
      simp only [hne, ↓reduceDIte]
      exact Classical.choose_spec hne
    rw [(hC11 ν hν hrk0).1] at hmem
    exact hmem
  have hEdge_alt : ∀ (i : Fin C₂_pos.length),
      let a := C₂_pos[i.val]'i.isLt
      let b := C₂_pos[(i.val + 1) % C₂_pos.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
      (1 ≤ (ts i).length ∧
       (∀ h0 : 0 < (ts i).length, (ts i)[0]'h0 = 0) ∧
       (∀ (m : ℕ) (hm : m + 1 < (ts i).length),
         (ts i)[m]'(Nat.lt_of_succ_lt hm) < (ts i)[m + 1]'hm) ∧
       (∀ t ∈ ts i, 0 ≤ t ∧ t < 1)) ∧
      (∀ σ ∈ arrRealizable planes 1,
        arrRank planes σ ≤ 1 → (arrBary planes 1 σ) 2 = 0 →
        let q : ℝ × ℝ := ((arrBary planes 1 σ) 0, (arrBary planes 1 σ) 1)
        q ∈ segment ℝ a b → q ≠ b →
        ∃ t ∈ ts i, q = (1 - t) • a + t • b) ∧
      (∀ (m : Fin (ts i).length),
        let t_lo := (ts i)[m.val]'m.isLt
        let t_hi := if hm : m.val + 1 < (ts i).length then (ts i)[m.val + 1]'hm else 1
        let u₀ := (1 - t_lo) • a + t_lo • b
        let u₁ := (1 - t_hi) • a + t_hi • b
        ∃ τ₀ ∈ arrRealizable planes 1, ∃ τ₁ ∈ arrRealizable planes 1,
          arrRank planes τ₀ = 0 ∧
          arrRank planes τ₁ = 1 ∧
          arrSignLe τ₀ τ₁ ∧
          (arrBary planes 1 τ₀) 2 = 0 ∧
          (arrBary planes 1 τ₁) 2 = 0 ∧
          ({mkCubePt u₀ 0, mkCubePt u₁ 0} : Set R3) =
            {arrBary planes 1 τ₀, arrBary planes 1 τ₁} ∧
          ∃! τ₂ : ArrSign planes.length,
            τ₂ ∈ chsBaseFaces2 planes C₂ C₂_rim ∧ arrSignLe τ₁ τ₂) := by
    intro i
    let a := C₂_pos[i.val]'i.isLt
    let b := C₂_pos[(i.val + 1) % C₂_pos.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
    let d : ℝ × ℝ := (b.1 - a.1, b.2 - a.2)
    let L2 : ℝ := d.1 ^ 2 + d.2 ^ 2
    let w_d : R3 := BraidClosure.mkR3 d.1 d.2 0
    let γ : ℝ → R3 := fun t => mkCubePt ((1 - t) • a + t • b) 0
    let t_seg : ℝ × ℝ → ℝ := fun q => ((q.1 - a.1) * d.1 + (q.2 - a.2) * d.2) / L2
    have hab : a ≠ b := hSimp_pos.2.1 i
    obtain ⟨k, hk_pair⟩ := hUndir_pos i
    let a' := C₂[k.val]'k.isLt
    let b' := C₂[(k.val + 1) % C₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
    let d' : ℝ × ℝ := (b'.1 - a'.1, b'.2 - a'.2)
    let n' : ℝ × ℝ := (-d'.2, d'.1)
    obtain ⟨hL2', ⟨i_line', hi_line'⟩, ⟨i_a', hi_a'⟩, ⟨i_b', hi_b'⟩⟩ :=
      hThreePlanes C₂ hSimp_C2 hEdge_C2 k
    have hori : (a = a' ∧ b = b') ∨ (a = b' ∧ b = a') := by
      have ha_mem : a ∈ ({a', b'} : Set (ℝ × ℝ)) := by
        rw [← hk_pair]; exact Set.mem_insert a {b}
      have hb_mem : b ∈ ({a', b'} : Set (ℝ × ℝ)) := by
        rw [← hk_pair]; exact Set.mem_insert_of_mem a rfl
      rcases ha_mem with ha | ha <;> rcases hb_mem with hb | hb
      · exact absurd (ha.trans hb.symm) hab
      · exact Or.inl ⟨ha, hb⟩
      · exact Or.inr ⟨ha, hb⟩
      · exact absurd (ha.trans hb.symm) hab
    have hL2 : 0 < L2 := by
      rcases hori with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
        (dsimp [L2, d]; rw [ha, hb]; dsimp [d'] at hL2'; linarith)
    have hL2_ne : L2 ≠ 0 := ne_of_gt hL2
    have ha_in_C2 : a ∈ polyEdgeSet2D C₂ := by
      rw [← hEdge_pos]
      exact Set.mem_iUnion.mpr ⟨i, left_mem_segment ℝ a b⟩
    have hb_in_C2 : b ∈ polyEdgeSet2D C₂ := by
      rw [← hEdge_pos]
      exact Set.mem_iUnion.mpr ⟨i, right_mem_segment ℝ a b⟩
    obtain ⟨ha_x, ha_y⟩ := hC2_in_sq a ha_in_C2
    obtain ⟨hb_x, hb_y⟩ := hC2_in_sq b hb_in_C2
    have hγ_cube : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → γ t ∈ closedCube3 1 := by
      intro t ht0 ht1 j
      have h1t0 : 0 ≤ 1 - t := by linarith
      fin_cases j
      · change |(1 - t) * a.1 + t * b.1| ≤ 1
        have htri : |(1 - t) * a.1 + t * b.1| ≤ |(1 - t) * a.1| + |t * b.1| := abs_add_le _ _
        rw [abs_mul, abs_mul, abs_of_nonneg h1t0, abs_of_nonneg ht0] at htri
        nlinarith
      · change |(1 - t) * a.2 + t * b.2| ≤ 1
        have htri : |(1 - t) * a.2 + t * b.2| ≤ |(1 - t) * a.2| + |t * b.2| := abs_add_le _ _
        rw [abs_mul, abs_mul, abs_of_nonneg h1t0, abs_of_nonneg ht0] at htri
        nlinarith
      · change |(0 : ℝ)| ≤ 1
        norm_num
    have hγ_aff : ∀ t : ℝ, γ t = mkCubePt a 0 + t • w_d := by
      intro t
      ext j
      fin_cases j <;> simp [γ, w_d, d, mkCubePt, BraidClosure.mkR3] <;> ring
    have ht_seg_eval : ∀ t : ℝ, t_seg ((1 - t) • a + t • b) = t := by
      intro t
      dsimp only [t_seg]
      rw [div_eq_iff hL2_ne]
      dsimp [d, L2]
      ring
    have ht_seg_mem : ∀ q ∈ segment ℝ a b,
        0 ≤ t_seg q ∧ t_seg q ≤ 1 ∧ q = (1 - t_seg q) • a + t_seg q • b := by
      rintro q ⟨u, t, hu0, ht0, hut1, rfl⟩
      have hu_eq : u = 1 - t := by linarith
      rw [hu_eq, ht_seg_eval]
      exact ⟨ht0, by linarith, rfl⟩
    have ht_seg_eq_one : ∀ q ∈ segment ℝ a b, t_seg q = 1 ↔ q = b := by
      intro q hq
      constructor
      · intro ht1
        have hq_eq := (ht_seg_mem q hq).2.2
        rw [ht1] at hq_eq
        simpa using hq_eq
      · rintro rfl
        have hb_eq : b = (1 - (1 : ℝ)) • a + (1 : ℝ) • b := by simp
        conv_lhs => rw [hb_eq]
        exact ht_seg_eval 1
    have hγ_submod : ∀ t : ℝ,
        arrDirSubmod planes (arrPtSign planes (γ t)) ≤ ℝ ∙ w_d ∧
        arrRank planes (arrPtSign planes (γ t)) ≤ 1 := by
      intro t
      have hz0_t : arrPtSign planes (γ t) i_z0 = 1 := (hz0_sign (γ t)).mpr rfl
      have hline_t : arrPtSign planes (γ t) i_line' = 1 := by
        rw [hPtSign_eq1, hi_line', hInner_mkR3]
        change n'.1 * ((1 - t) * a.1 + t * b.1) + n'.2 * ((1 - t) * a.2 + t * b.2) + 0 * 0 =
          n'.1 * a'.1 + n'.2 * a'.2
        rcases hori with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
          (rw [ha, hb]; dsimp [n', d']; ring)
      refine hSubmod_le_span (arrPtSign planes (γ t)) d hL2 hz0_t ?_
      intro v hv
      have hv_l := hv i_line' hline_t
      rw [hi_line', hInner_mkR3] at hv_l
      rcases hori with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
        (dsimp [d, n', d'] at hv_l ⊢; rw [ha, hb]; linarith)
    have hγ0_rk : arrRank planes (arrPtSign planes (γ 0)) = 0 := by
      have hbot : arrDirSubmod planes (arrPtSign planes (γ 0)) = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro v hv
        have hv_span := (hγ_submod 0).1 hv
        rw [Submodule.mem_span_singleton] at hv_span
        obtain ⟨c, rfl⟩ := hv_span
        have hc0 : c = 0 := by
          rcases hori with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · have hpt : arrPtSign planes (γ 0) i_a' = 1 := by
              rw [hPtSign_eq1, hi_a', hInner_mkR3]
              change d'.1 * ((1 - 0) * a.1 + 0 * b.1) + d'.2 * ((1 - 0) * a.2 + 0 * b.2) + 0 * 0 =
                d'.1 * a'.1 + d'.2 * a'.2
              rw [ha]; ring
            have hv_a := hv i_a' hpt
            rw [hi_a', inner_smul_right, hInner_mkR3] at hv_a
            change c * (d'.1 * d.1 + d'.2 * d.2 + 0 * 0) = 0 at hv_a
            have heq_d : d' = d := by dsimp [d', d]; rw [ha, hb]
            rw [heq_d] at hv_a
            exact (mul_eq_zero.mp hv_a).resolve_right (by dsimp [L2] at hL2; linarith)
          · have hpt : arrPtSign planes (γ 0) i_b' = 1 := by
              rw [hPtSign_eq1, hi_b', hInner_mkR3]
              change d'.1 * ((1 - 0) * a.1 + 0 * b.1) + d'.2 * ((1 - 0) * a.2 + 0 * b.2) + 0 * 0 =
                d'.1 * b'.1 + d'.2 * b'.2
              rw [ha]; ring
            have hv_b := hv i_b' hpt
            rw [hi_b', inner_smul_right, hInner_mkR3] at hv_b
            change c * (d'.1 * d.1 + d'.2 * d.2 + 0 * 0) = 0 at hv_b
            have hdot : d'.1 * d.1 + d'.2 * d.2 + 0 * 0 = -L2 := by
              dsimp [d', d, L2]; rw [ha, hb]; ring
            rw [hdot] at hv_b
            exact (mul_eq_zero.mp hv_b).resolve_right (by linarith)
        rw [hc0, zero_smul]
      dsimp only [arrRank]
      rw [hbot]
      exact finrank_bot ℝ R3
    have hγ1_rk : arrRank planes (arrPtSign planes (γ 1)) = 0 := by
      have hbot : arrDirSubmod planes (arrPtSign planes (γ 1)) = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro v hv
        have hv_span := (hγ_submod 1).1 hv
        rw [Submodule.mem_span_singleton] at hv_span
        obtain ⟨c, rfl⟩ := hv_span
        have hc0 : c = 0 := by
          rcases hori with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · have hpt : arrPtSign planes (γ 1) i_b' = 1 := by
              rw [hPtSign_eq1, hi_b', hInner_mkR3]
              change d'.1 * ((1 - 1) * a.1 + 1 * b.1) + d'.2 * ((1 - 1) * a.2 + 1 * b.2) + 0 * 0 =
                d'.1 * b'.1 + d'.2 * b'.2
              rw [hb]; ring
            have hv_b := hv i_b' hpt
            rw [hi_b', inner_smul_right, hInner_mkR3] at hv_b
            change c * (d'.1 * d.1 + d'.2 * d.2 + 0 * 0) = 0 at hv_b
            have heq_d : d' = d := by dsimp [d', d]; rw [ha, hb]
            rw [heq_d] at hv_b
            exact (mul_eq_zero.mp hv_b).resolve_right (by dsimp [L2] at hL2; linarith)
          · have hpt : arrPtSign planes (γ 1) i_a' = 1 := by
              rw [hPtSign_eq1, hi_a', hInner_mkR3]
              change d'.1 * ((1 - 1) * a.1 + 1 * b.1) + d'.2 * ((1 - 1) * a.2 + 1 * b.2) + 0 * 0 =
                d'.1 * a'.1 + d'.2 * a'.2
              rw [hb]; ring
            have hv_a := hv i_a' hpt
            rw [hi_a', inner_smul_right, hInner_mkR3] at hv_a
            change c * (d'.1 * d.1 + d'.2 * d.2 + 0 * 0) = 0 at hv_a
            have hdot : d'.1 * d.1 + d'.2 * d.2 + 0 * 0 = -L2 := by
              dsimp [d', d, L2]; rw [ha, hb]; ring
            rw [hdot] at hv_a
            exact (mul_eq_zero.mp hv_a).resolve_right (by linarith)
        rw [hc0, zero_smul]
      dsimp only [arrRank]
      rw [hbot]
      exact finrank_bot ℝ R3
    
    let cand₀ : Finset (ArrSign planes.length) :=
      @Finset.filter _ (fun ν : ArrSign planes.length =>
        arrRank planes ν = 0 ∧
        (arrBary planes 1 ν) 2 = 0 ∧
        ((arrBary planes 1 ν) 0, (arrBary planes 1 ν) 1) ∈ segment ℝ a b)
        (Classical.decPred _) (arrRealizable planes 1)
    let V_i : Finset ℝ :=
      @Finset.image _ _ (Classical.decEq ℝ)
        (fun ν : ArrSign planes.length => t_seg ((arrBary planes 1 ν) 0, (arrBary planes 1 ν) 1))
        cand₀
    have hVi_iff : ∀ t : ℝ, t ∈ V_i ↔
        (0 ≤ t ∧ t ≤ 1 ∧ arrRank planes (arrPtSign planes (γ t)) = 0) := by
      intro t
      dsimp only [V_i, cand₀]
      rw [Finset.mem_image]
      constructor
      · rintro ⟨ν, hν_cand, rfl⟩
        rw [hMemFilter] at hν_cand
        obtain ⟨hν_real, hrk0, hbz0, hq_seg⟩ := hν_cand
        obtain ⟨ht0, ht1, hq_eq⟩ := ht_seg_mem _ hq_seg
        have hb_eq_γ : arrBary planes 1 ν = γ (t_seg ((arrBary planes 1 ν) 0, (arrBary planes 1 ν) 1)) := by
          ext j
          fin_cases j
          · exact congrArg Prod.fst hq_eq
          · exact congrArg Prod.snd hq_eq
          · exact hbz0
        have hb_rel := (hC10 ν hν_real).2.2.1
        rw [← hb_eq_γ, hb_rel.2]
        exact ⟨ht0, ht1, hrk0⟩
      · rintro ⟨ht0, ht1, hrk0⟩
        obtain ⟨hν_real, hγ_rel⟩ := hC4 (γ t) (hγ_cube t ht0 ht1)
        let ν := arrPtSign planes (γ t)
        have hγ_eq_b : γ t = arrBary planes 1 ν := by
          have hmem : γ t ∈ arrRelInt planes 1 ν := hγ_rel
          rwa [(hC11 ν hν_real hrk0).1] at hmem
        have hbz0 : (arrBary planes 1 ν) 2 = 0 := by
          rw [← hγ_eq_b]; rfl
        have hq_eq : ((arrBary planes 1 ν) 0, (arrBary planes 1 ν) 1) = (1 - t) • a + t • b := by
          rw [← hγ_eq_b]; rfl
        have hq_seg : ((arrBary planes 1 ν) 0, (arrBary planes 1 ν) 1) ∈ segment ℝ a b := by
          rw [hq_eq]
          exact ⟨1 - t, t, by linarith, ht0, by ring, rfl⟩
        refine ⟨ν, hMemFilter_mpr hν_real ⟨hrk0, hbz0, hq_seg⟩, ?_⟩
        rw [hq_eq, ht_seg_eval]
    have h0_mem_V : (0 : ℝ) ∈ V_i := (hVi_iff 0).mpr ⟨le_rfl, by norm_num, hγ0_rk⟩
    have h1_mem_V : (1 : ℝ) ∈ V_i := (hVi_iff 1).mpr ⟨by norm_num, le_rfl, hγ1_rk⟩
    have hCardV_ge2 : 2 ≤ V_i.card := by
      have hsub : ({(0 : ℝ), 1} : Finset ℝ) ⊆ V_i := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx1
        · exact h0_mem_V
        · rw [Finset.mem_singleton.mp hx1]; exact h1_mem_V
      calc 2 = ({(0 : ℝ), 1} : Finset ℝ).card := (Finset.card_pair (by norm_num)).symm
        _ ≤ V_i.card := Finset.card_le_card hsub
    let K : ℕ := V_i.card - 1
    have hK_ge1 : 1 ≤ K := by omega
    have hCardV : V_i.card = K + 1 := by omega
    let isoV := V_i.orderIsoOfFin hCardV
    let s : Fin (K + 1) → ℝ := fun r => (isoV r).val
    have hs_mono : StrictMono s := (Subtype.strictMono_coe _).comp isoV.strictMono
    have hs_mem : ∀ r : Fin (K + 1), s r ∈ V_i := fun r => (isoV r).prop
    have hs_surj : ∀ t ∈ V_i, ∃ r : Fin (K + 1), s r = t := fun t ht =>
      ⟨isoV.symm ⟨t, ht⟩, by simp [s]⟩
    have hs0 : s ⟨0, Nat.zero_lt_succ K⟩ = 0 := by
      obtain ⟨q, hq⟩ := hs_surj 0 h0_mem_V
      have h0_nonneg : 0 ≤ s ⟨0, Nat.zero_lt_succ K⟩ := ((hVi_iff _).mp (hs_mem _)).1
      by_cases hq0 : q.val = 0
      · have hq_eq : q = ⟨0, Nat.zero_lt_succ K⟩ := Fin.ext hq0
        rwa [← hq_eq]
      · exfalso
        have hlt : (⟨0, Nat.zero_lt_succ K⟩ : Fin (K + 1)) < q :=
          Fin.mk_lt_of_lt_val (Nat.pos_of_ne_zero hq0)
        linarith [hs_mono hlt]
    have hsK : s ⟨K, Nat.lt_succ_self K⟩ = 1 := by
      obtain ⟨q, hq⟩ := hs_surj 1 h1_mem_V
      have hK_le1 : s ⟨K, Nat.lt_succ_self K⟩ ≤ 1 := ((hVi_iff _).mp (hs_mem _)).2.1
      by_cases hqK : q.val = K
      · have hq_eq : q = ⟨K, Nat.lt_succ_self K⟩ := Fin.ext hqK
        rwa [← hq_eq]
      · exfalso
        have hlt : q < (⟨K, Nat.lt_succ_self K⟩ : Fin (K + 1)) :=
          show q.val < K by omega
        linarith [hs_mono hlt]
    have hs_bary : ∀ r : Fin (K + 1),
        arrPtSign planes (γ (s r)) ∈ arrRealizable planes 1 ∧
        arrRank planes (arrPtSign planes (γ (s r))) = 0 ∧
        arrBary planes 1 (arrPtSign planes (γ (s r))) = γ (s r) := by
      intro r
      obtain ⟨ht0, ht1, hrk0⟩ := (hVi_iff (s r)).mp (hs_mem r)
      obtain ⟨hν_real, hγ_rel⟩ := hC4 (γ (s r)) (hγ_cube (s r) ht0 ht1)
      have hmem : γ (s r) ∈ arrRelInt planes 1 (arrPtSign planes (γ (s r))) := hγ_rel
      rw [(hC11 _ hν_real hrk0).1] at hmem
      exact ⟨hν_real, hrk0, hmem.symm⟩
    
    have hInterval_props : ∀ (r : ℕ) (hr : r < K),
        let r0 : Fin (K + 1) := ⟨r, by omega⟩
        let r1 : Fin (K + 1) := ⟨r + 1, by omega⟩
        let m_r : ℝ := (s r0 + s r1) / 2
        let τ₁_r : ArrSign planes.length := arrPtSign planes (γ m_r)
        let ν₀ : ArrSign planes.length := arrPtSign planes (γ (s r0))
        let ν₁ : ArrSign planes.length := arrPtSign planes (γ (s r1))
        (∀ t ∈ Set.Ioo (s r0) (s r1), arrPtSign planes (γ t) = τ₁_r) ∧
        τ₁_r ∈ arrRealizable planes 1 ∧
        arrRank planes τ₁_r = 1 ∧
        arrSignLe ν₀ τ₁_r ∧
        arrSignLe ν₁ τ₁_r ∧
        arrBary planes 1 τ₁_r = γ m_r := by
      intro r hr
      let r0 : Fin (K + 1) := ⟨r, by omega⟩
      let r1 : Fin (K + 1) := ⟨r + 1, by omega⟩
      have hsr_lt : s r0 < s r1 := hs_mono (show r < r + 1 by omega)
      have hsr0_lo : 0 ≤ s r0 := ((hVi_iff _).mp (hs_mem r0)).1
      have hsr1_hi : s r1 ≤ 1 := ((hVi_iff _).mp (hs_mem r1)).2.1
      have hrk1_Ioo : ∀ t ∈ Set.Ioo (s r0) (s r1),
          arrRank planes (arrPtSign planes (γ t)) = 1 := by
        intro t ht
        have hrk_le1 : arrRank planes (arrPtSign planes (γ t)) ≤ 1 := (hγ_submod t).2
        have hrk_ne0 : arrRank planes (arrPtSign planes (γ t)) ≠ 0 := by
          intro hrk0
          have ht_in_V : t ∈ V_i := (hVi_iff t).mpr ⟨by linarith [ht.1], by linarith [ht.2], hrk0⟩
          obtain ⟨q, hq⟩ := hs_surj t ht_in_V
          rw [← hq] at ht
          have h1 : r0 < q := hs_mono.lt_iff_lt.mp ht.1
          have h2 : q < r1 := hs_mono.lt_iff_lt.mp ht.2
          change r < q.val at h1
          change q.val < r + 1 at h2
          omega
        omega
      have hConst_lt : ∀ t₁ ∈ Set.Ioo (s r0) (s r1), ∀ t₂ ∈ Set.Ioo (s r0) (s r1),
          t₁ < t₂ → arrPtSign planes (γ t₁) = arrPtSign planes (γ t₂) := by
        intro t₁ ht₁ t₂ ht₂ ht12
        by_contra hne_sign
        have hex_idx : ∃ idx : Fin planes.length,
            arrPtSign planes (γ t₁) idx ≠ arrPtSign planes (γ t₂) idx := by
          by_contra hall
          exact hne_sign (funext fun idx => Classical.not_not.mp fun hne => hall ⟨idx, hne⟩)
        obtain ⟨idx, hidx_ne⟩ := hex_idx
        let n_p : R3 := (planes[idx.val]'idx.isLt).1
        let c_p : ℝ := (planes[idx.val]'idx.isLt).2
        let α₀ : ℝ := inner ℝ n_p (mkCubePt a 0) - c_p
        let α₁ : ℝ := inner ℝ n_p w_d
        let g : ℝ → ℝ := fun t => inner ℝ n_p (γ t) - c_p
        have hg_aff : ∀ t : ℝ, g t = α₀ + t * α₁ := by
          intro t
          dsimp only [g, α₀, α₁]
          rw [hγ_aff t, inner_add_right, inner_smul_right]
          ring
        have hα₁_ne : α₁ ≠ 0 := by
          intro hα0
          have hg_eq : inner ℝ n_p (γ t₁) = inner ℝ n_p (γ t₂) := by
            have h1 := hg_aff t₁
            have h2 := hg_aff t₂
            rw [hα0] at h1 h2
            dsimp only [g] at h1 h2
            linarith
          apply hidx_ne
          dsimp only [arrPtSign]
          change (if inner ℝ n_p (γ t₁) < c_p then (0 : Fin 3)
                  else if inner ℝ n_p (γ t₁) = c_p then 1 else 2) =
                 (if inner ℝ n_p (γ t₂) < c_p then 0
                  else if inner ℝ n_p (γ t₂) = c_p then 1 else 2)
          rw [hg_eq]
        have hex_root : ∃ t_star ∈ Set.Ioo (s r0) (s r1), g t_star = 0 := by
          by_cases hg1 : g t₁ = 0
          · exact ⟨t₁, ht₁, hg1⟩
          · by_cases hg2 : g t₂ = 0
            · exact ⟨t₂, ht₂, hg2⟩
            · have hopp : (g t₁ < 0 ∧ 0 < g t₂) ∨ (0 < g t₁ ∧ g t₂ < 0) := by
                rcases lt_or_gt_of_ne hg1 with h1n | h1p <;>
                  rcases lt_or_gt_of_ne hg2 with h2n | h2p
                · exfalso
                  apply hidx_ne
                  dsimp only [arrPtSign]
                  have hlt1 : inner ℝ n_p (γ t₁) < c_p := by dsimp [g] at h1n; linarith
                  have hlt2 : inner ℝ n_p (γ t₂) < c_p := by dsimp [g] at h2n; linarith
                  simp [n_p, c_p, hlt1, hlt2]
                · exact Or.inl ⟨h1n, h2p⟩
                · exact Or.inr ⟨h1p, h2n⟩
                · exfalso
                  apply hidx_ne
                  dsimp only [arrPtSign]
                  have hgt1 : ¬ inner ℝ n_p (γ t₁) < c_p := by dsimp [g] at h1p; linarith
                  have hne1 : inner ℝ n_p (γ t₁) ≠ c_p := by dsimp [g] at h1p; linarith
                  have hgt2 : ¬ inner ℝ n_p (γ t₂) < c_p := by dsimp [g] at h2p; linarith
                  have hne2 : inner ℝ n_p (γ t₂) ≠ c_p := by dsimp [g] at h2p; linarith
                  simp [n_p, c_p, hgt1, hne1, hgt2, hne2]
              let t_star : ℝ := (g t₂ * t₁ - g t₁ * t₂) / (g t₂ - g t₁)
              have hden_ne : g t₂ - g t₁ ≠ 0 := by
                rcases hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
              have ht_in : t_star ∈ Set.Ioo t₁ t₂ := by
                dsimp only [t_star]
                rcases hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · have hden_pos : 0 < g t₂ - g t₁ := by linarith
                  constructor
                  · rw [lt_div_iff₀ hden_pos]; nlinarith
                  · rw [div_lt_iff₀ hden_pos]; nlinarith
                · have hden_neg : g t₂ - g t₁ < 0 := by linarith
                  constructor
                  · rw [lt_div_iff_of_neg hden_neg]; nlinarith
                  · rw [div_lt_iff_of_neg hden_neg]; nlinarith
              refine ⟨t_star, ⟨lt_trans ht₁.1 ht_in.1, lt_trans ht_in.2 ht₂.2⟩, ?_⟩
              apply mul_right_cancel₀ hden_ne
              rw [zero_mul, hg_aff t_star]
              dsimp only [t_star]
              have hmul_cancel : (g t₂ * t₁ - g t₁ * t₂) / (g t₂ - g t₁) * α₁ * (g t₂ - g t₁) =
                  (g t₂ * t₁ - g t₁ * t₂) * α₁ := by
                rw [mul_comm _ α₁, mul_assoc, div_mul_cancel₀ _ hden_ne, mul_comm]
              calc (α₀ + (g t₂ * t₁ - g t₁ * t₂) / (g t₂ - g t₁) * α₁) * (g t₂ - g t₁)
                  = α₀ * (g t₂ - g t₁) +
                    ((g t₂ * t₁ - g t₁ * t₂) / (g t₂ - g t₁) * α₁ * (g t₂ - g t₁)) := by ring
                _ = α₀ * (g t₂ - g t₁) + (g t₂ * t₁ - g t₁ * t₂) * α₁ := by rw [hmul_cancel]
                _ = 0 := by rw [hg_aff t₁, hg_aff t₂]; ring
        obtain ⟨t_star, ht_star_mem, hg_star⟩ := hex_root
        have hsign_star : arrPtSign planes (γ t_star) idx = 1 := by
          rw [hPtSign_eq1]
          dsimp [g, n_p, c_p] at hg_star ⊢
          linarith
        have hbot_star : arrDirSubmod planes (arrPtSign planes (γ t_star)) = ⊥ := by
          rw [Submodule.eq_bot_iff]
          intro v hv
          have hv_span := (hγ_submod t_star).1 hv
          rw [Submodule.mem_span_singleton] at hv_span
          obtain ⟨lam, rfl⟩ := hv_span
          have hv_idx := hv idx hsign_star
          rw [inner_smul_right] at hv_idx
          have hlam0 : lam = 0 := (mul_eq_zero.mp hv_idx).resolve_right hα₁_ne
          rw [hlam0, zero_smul]
        have hrk0_star : arrRank planes (arrPtSign planes (γ t_star)) = 0 := by
          dsimp only [arrRank]; rw [hbot_star]; exact finrank_bot ℝ R3
        have hrk1_star := hrk1_Ioo t_star ht_star_mem
        omega
      let m_r : ℝ := (s r0 + s r1) / 2
      have hm_in : m_r ∈ Set.Ioo (s r0) (s r1) := ⟨by dsimp [m_r]; linarith, by dsimp [m_r]; linarith⟩
      let τ₁_r : ArrSign planes.length := arrPtSign planes (γ m_r)
      have hConst : ∀ t ∈ Set.Ioo (s r0) (s r1), arrPtSign planes (γ t) = τ₁_r := by
        intro t ht
        rcases lt_trichotomy t m_r with hlt | rfl | hgt
        · exact hConst_lt t ht m_r hm_in hlt
        · rfl
        · exact (hConst_lt m_r hm_in t ht hgt).symm
      obtain ⟨hτ₁_real, _⟩ := hC4 (γ m_r) (hγ_cube m_r (by linarith [hm_in.1]) (by linarith [hm_in.2]))
      have hrk1_mr : arrRank planes τ₁_r = 1 := hrk1_Ioo m_r hm_in
      obtain ⟨hν₀_real, hν₀_rk, hν₀_bary⟩ := hs_bary r0
      obtain ⟨hν₁_real, hν₁_rk, hν₁_bary⟩ := hs_bary r1
      let ν₀ := arrPtSign planes (γ (s r0))
      let ν₁ := arrPtSign planes (γ (s r1))
      have hle0 : arrSignLe ν₀ τ₁_r := by
        have hrel0 : γ (s r0) ∈ arrRelInt planes 1 ν₀ :=
          (hC4 (γ (s r0)) (hγ_cube (s r0) hsr0_lo (le_trans (le_of_lt hsr_lt) hsr1_hi))).2
        obtain ⟨ε, hε_pos, hε_ball, _⟩ := hC9 ν₀ hν₀_real (γ (s r0)) hrel0
        let D_wd : ℝ := 2 * (‖w_d‖ + 1)
        have hD_pos : 0 < D_wd := by dsimp [D_wd]; linarith [norm_nonneg w_d]
        let δ : ℝ := min ((s r1 - s r0) / 2) (ε / D_wd)
        have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos hε_pos hD_pos)
        have ht_in : s r0 + δ ∈ Set.Ioo (s r0) (s r1) :=
          ⟨by linarith, by linarith [min_le_left ((s r1 - s r0) / 2) (ε / D_wd)]⟩
        have hy_cube : γ (s r0 + δ) ∈ closedCube3 1 :=
          hγ_cube _ (by linarith [ht_in.1]) (by linarith [ht_in.2])
        have hy_ball : γ (s r0 + δ) ∈ Metric.ball (γ (s r0)) ε := by
          rw [Metric.mem_ball, dist_eq_norm, hγ_aff (s r0 + δ), hγ_aff (s r0)]
          have hsub : mkCubePt a 0 + (s r0 + δ) • w_d - (mkCubePt a 0 + s r0 • w_d) = δ • w_d := by
            rw [add_smul]; abel
          rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos]
          have hle : δ ≤ ε / D_wd := min_le_right _ _
          have hmul : δ * D_wd ≤ (ε / D_wd) * D_wd :=
            mul_le_mul_of_nonneg_right hle (le_of_lt hD_pos)
          rw [div_mul_cancel₀ _ (ne_of_gt hD_pos)] at hmul
          dsimp [D_wd] at hmul
          linarith [mul_nonneg (le_of_lt hδ_pos) (norm_nonneg w_d)]
        rw [← hConst (s r0 + δ) ht_in]
        exact hε_ball (γ (s r0 + δ)) ⟨hy_ball, hy_cube⟩
      have hle1 : arrSignLe ν₁ τ₁_r := by
        have hrel1 : γ (s r1) ∈ arrRelInt planes 1 ν₁ :=
          (hC4 (γ (s r1)) (hγ_cube (s r1) (le_trans hsr0_lo (le_of_lt hsr_lt)) hsr1_hi)).2
        obtain ⟨ε, hε_pos, hε_ball, _⟩ := hC9 ν₁ hν₁_real (γ (s r1)) hrel1
        let D_wd : ℝ := 2 * (‖w_d‖ + 1)
        have hD_pos : 0 < D_wd := by dsimp [D_wd]; linarith [norm_nonneg w_d]
        let δ : ℝ := min ((s r1 - s r0) / 2) (ε / D_wd)
        have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos hε_pos hD_pos)
        have ht_in : s r1 - δ ∈ Set.Ioo (s r0) (s r1) :=
          ⟨by linarith [min_le_left ((s r1 - s r0) / 2) (ε / D_wd)], by linarith⟩
        have hy_cube : γ (s r1 - δ) ∈ closedCube3 1 :=
          hγ_cube _ (by linarith [ht_in.1]) (by linarith [ht_in.2])
        have hy_ball : γ (s r1 - δ) ∈ Metric.ball (γ (s r1)) ε := by
          rw [Metric.mem_ball, dist_eq_norm, hγ_aff (s r1 - δ), hγ_aff (s r1)]
          have hsub : mkCubePt a 0 + (s r1 - δ) • w_d - (mkCubePt a 0 + s r1 • w_d) =
              (-δ) • w_d := by
            rw [sub_smul, neg_smul]; abel
          rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hδ_pos]
          have hle : δ ≤ ε / D_wd := min_le_right _ _
          have hmul : δ * D_wd ≤ (ε / D_wd) * D_wd :=
            mul_le_mul_of_nonneg_right hle (le_of_lt hD_pos)
          rw [div_mul_cancel₀ _ (ne_of_gt hD_pos)] at hmul
          dsimp [D_wd] at hmul
          linarith [mul_nonneg (le_of_lt hδ_pos) (norm_nonneg w_d)]
        rw [← hConst (s r1 - δ) ht_in]
        exact hε_ball (γ (s r1 - δ)) ⟨hy_ball, hy_cube⟩
      change arrBary planes 1 ν₀ = γ (s r0) at hν₀_bary
      change arrBary planes 1 ν₁ = γ (s r1) at hν₁_bary
      have hν_ne : ν₀ ≠ ν₁ := by
        intro hEq
        have hγ_eq : γ (s r0) = γ (s r1) := by
          rw [← hν₀_bary, ← hν₁_bary, hEq]
        have ht_eq : t_seg ((γ (s r0)) 0, (γ (s r0)) 1) = t_seg ((γ (s r1)) 0, (γ (s r1)) 1) := by
          rw [hγ_eq]
        change t_seg ((1 - s r0) • a + s r0 • b) = t_seg ((1 - s r1) • a + s r1 • b) at ht_eq
        rw [ht_seg_eval, ht_seg_eval] at ht_eq
        linarith
      have hV0_eq : arrVerts0 planes 1 τ₁_r = {ν₀, ν₁} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          dsimp only [arrVerts0]
          rcases Finset.mem_insert.mp hx with rfl | hx1
          · exact hMemFilter_mpr hν₀_real ⟨hν₀_rk, hle0⟩
          · rw [Finset.mem_singleton.mp hx1]
            exact hMemFilter_mpr hν₁_real ⟨hν₁_rk, hle1⟩
        · rw [hC17 τ₁_r hτ₁_real hrk1_mr, Finset.card_pair hν_ne]
      have hbary_mr : arrBary planes 1 τ₁_r = γ m_r := by
        dsimp only [arrBary]
        rw [hV0_eq, Finset.card_pair hν_ne, Finset.sum_pair hν_ne,
          hRepPt_eq_bary ν₀ hν₀_real hν₀_rk, hRepPt_eq_bary ν₁ hν₁_real hν₁_rk,
          hν₀_bary, hν₁_bary]
        ext j
        fin_cases j <;> simp [γ, m_r, mkCubePt, BraidClosure.mkR3] <;> ring
      exact ⟨hConst, hτ₁_real, hrk1_mr, hle0, hle1, hbary_mr⟩
    
    let f_alt : Fin (2 * K) → ℝ := fun j =>
      if j.val % 2 = 0 then s ⟨j.val / 2, by omega⟩
      else (s ⟨j.val / 2, by omega⟩ + s ⟨j.val / 2 + 1, by omega⟩) / 2
    have hf_alt_mono : StrictMono f_alt := by
      intro j₁ j₂ hj
      change j₁.val < j₂.val at hj
      by_cases hdiv : j₁.val / 2 = j₂.val / 2
      · have hm1 : j₁.val % 2 = 0 := by omega
        have hm2 : j₂.val % 2 ≠ 0 := by omega
        dsimp only [f_alt]
        simp only [hm1, hm2, ↓reduceIte]
        have hlt_s : s ⟨j₂.val / 2, by omega⟩ < s ⟨j₂.val / 2 + 1, by omega⟩ :=
          hs_mono (show j₂.val / 2 < j₂.val / 2 + 1 by omega)
        have hfin_eq : (⟨j₁.val / 2, by omega⟩ : Fin (K + 1)) = ⟨j₂.val / 2, by omega⟩ :=
          Fin.ext hdiv
        rw [hfin_eq]
        linarith
      · have hdiv_lt : j₁.val / 2 + 1 ≤ j₂.val / 2 := by omega
        have hs_le : s ⟨j₁.val / 2 + 1, by omega⟩ ≤ s ⟨j₂.val / 2, by omega⟩ :=
          hs_mono.monotone (show j₁.val / 2 + 1 ≤ j₂.val / 2 from hdiv_lt)
        have hlt1 : s ⟨j₁.val / 2, by omega⟩ < s ⟨j₁.val / 2 + 1, by omega⟩ :=
          hs_mono (show j₁.val / 2 < j₁.val / 2 + 1 by omega)
        have hlt2 : s ⟨j₂.val / 2, by omega⟩ < s ⟨j₂.val / 2 + 1, by omega⟩ :=
          hs_mono (show j₂.val / 2 < j₂.val / 2 + 1 by omega)
        have h1 : f_alt j₁ < s ⟨j₁.val / 2 + 1, by omega⟩ := by
          dsimp only [f_alt]; split_ifs <;> linarith
        have h2 : s ⟨j₂.val / 2, by omega⟩ ≤ f_alt j₂ := by
          dsimp only [f_alt]; split_ifs <;> linarith
        linarith
    let cand : Finset (ArrSign planes.length) :=
      @Finset.filter _ (fun σ : ArrSign planes.length =>
        arrRank planes σ ≤ 1 ∧
        (arrBary planes 1 σ) 2 = 0 ∧
        let q : ℝ × ℝ := ((arrBary planes 1 σ) 0, (arrBary planes 1 σ) 1)
        q ∈ segment ℝ a b ∧ q ≠ b)
        (Classical.decPred _) (arrRealizable planes 1)
    let S : Finset ℝ :=
      @Finset.image _ _ (Classical.decEq ℝ)
        (fun σ : ArrSign planes.length =>
          t_seg ((arrBary planes 1 σ) 0, (arrBary planes 1 σ) 1)) cand
    have hRange_eq : Set.range f_alt = (S : Set ℝ) := by
      ext t
      simp only [Set.mem_range, Finset.mem_coe]
      constructor
      · rintro ⟨j, rfl⟩
        let r : ℕ := j.val / 2
        have hr : r < K := by omega
        dsimp only [S, cand]
        rw [Finset.mem_image]
        by_cases hpar : j.val % 2 = 0
        · obtain ⟨hν_real, hν_rk, hν_bary⟩ := hs_bary ⟨r, by omega⟩
          let ν := arrPtSign planes (γ (s ⟨r, by omega⟩))
          have hsr_lt1 : s ⟨r, by omega⟩ < 1 := by
            rw [← hsK]; exact hs_mono (show r < K from hr)
          have hsr_ge0 : 0 ≤ s ⟨r, by omega⟩ := ((hVi_iff _).mp (hs_mem _)).1
          have hq_eq : ((arrBary planes 1 ν) 0, (arrBary planes 1 ν) 1) =
              (1 - s ⟨r, by omega⟩) • a + s ⟨r, by omega⟩ • b := by
            change ((arrBary planes 1 (arrPtSign planes (γ (s ⟨r, by omega⟩)))) 0,
              (arrBary planes 1 (arrPtSign planes (γ (s ⟨r, by omega⟩)))) 1) = _
            rw [hν_bary]; rfl
          have hq_seg : ((arrBary planes 1 ν) 0, (arrBary planes 1 ν) 1) ∈ segment ℝ a b := by
            rw [hq_eq]; exact ⟨1 - s ⟨r, by omega⟩, s ⟨r, by omega⟩, by linarith, hsr_ge0, by ring, rfl⟩
          have hq_neb : ((arrBary planes 1 ν) 0, (arrBary planes 1 ν) 1) ≠ b := by
            intro hEq
            have ht1 := (ht_seg_eq_one _ hq_seg).mpr hEq
            rw [hq_eq, ht_seg_eval] at ht1
            linarith
          have hν_rk_le : arrRank planes ν ≤ 1 := le_trans (le_of_eq hν_rk) (Nat.zero_le 1)
          have hν_bz0 : (arrBary planes 1 ν) 2 = 0 := by
            change (arrBary planes 1 (arrPtSign planes (γ (s ⟨r, by omega⟩)))) 2 = 0
            rw [hν_bary]; rfl
          refine ⟨ν, hMemFilter_mpr hν_real ⟨hν_rk_le, hν_bz0, hq_seg, hq_neb⟩, ?_⟩
          rw [hq_eq, ht_seg_eval]
          dsimp only [f_alt]
          simp [hpar, r]
        · obtain ⟨_, hτ₁_real, hτ₁_rk, _, _, hτ₁_bary⟩ := hInterval_props r hr
          let m_r : ℝ := (s ⟨r, by omega⟩ + s ⟨r + 1, by omega⟩) / 2
          let τ₁_r := arrPtSign planes (γ m_r)
          have hlt_r : s ⟨r, by omega⟩ < s ⟨r + 1, by omega⟩ :=
            hs_mono (show r < r + 1 by omega)
          have hsr0_ge0 : 0 ≤ s ⟨r, by omega⟩ := ((hVi_iff _).mp (hs_mem _)).1
          have hsr1_le1 : s ⟨r + 1, by omega⟩ ≤ 1 := ((hVi_iff _).mp (hs_mem _)).2.1
          have hmr_ge0 : 0 ≤ m_r := by dsimp [m_r]; linarith
          have hmr_lt1 : m_r < 1 := by dsimp [m_r]; linarith
          have hq_eq : ((arrBary planes 1 τ₁_r) 0, (arrBary planes 1 τ₁_r) 1) =
              (1 - m_r) • a + m_r • b := by
            change ((arrBary planes 1 (arrPtSign planes (γ m_r))) 0,
              (arrBary planes 1 (arrPtSign planes (γ m_r))) 1) = _
            rw [hτ₁_bary]; rfl
          have hq_seg : ((arrBary planes 1 τ₁_r) 0, (arrBary planes 1 τ₁_r) 1) ∈ segment ℝ a b := by
            rw [hq_eq]; exact ⟨1 - m_r, m_r, by linarith, hmr_ge0, by ring, rfl⟩
          have hq_neb : ((arrBary planes 1 τ₁_r) 0, (arrBary planes 1 τ₁_r) 1) ≠ b := by
            intro hEq
            have ht1 := (ht_seg_eq_one _ hq_seg).mpr hEq
            rw [hq_eq, ht_seg_eval] at ht1
            linarith
          have hτ₁_bz0 : (arrBary planes 1 τ₁_r) 2 = 0 := by
            change (arrBary planes 1 (arrPtSign planes (γ m_r))) 2 = 0
            rw [hτ₁_bary]; rfl
          refine ⟨τ₁_r, hMemFilter_mpr hτ₁_real
            ⟨le_of_eq hτ₁_rk, hτ₁_bz0, hq_seg, hq_neb⟩, ?_⟩
          rw [hq_eq, ht_seg_eval]
          dsimp only [f_alt]
          simp [hpar, m_r, r]
      · intro ht_S
        dsimp only [S, cand] at ht_S
        rw [Finset.mem_image] at ht_S
        obtain ⟨σ, hσ_cand, rfl⟩ := ht_S
        rw [hMemFilter] at hσ_cand
        obtain ⟨hσ_real, hσ_rk, hσ_bz0, hq_seg, hq_neb⟩ := hσ_cand
        let q_σ : ℝ × ℝ := ((arrBary planes 1 σ) 0, (arrBary planes 1 σ) 1)
        let t₀ : ℝ := t_seg q_σ
        obtain ⟨ht₀_0, ht₀_le1, hq_eq⟩ := ht_seg_mem q_σ hq_seg
        have ht₀_ne1 : t₀ ≠ 1 := fun h1 => hq_neb ((ht_seg_eq_one q_σ hq_seg).mp h1)
        have ht₀_lt1 : t₀ < 1 := lt_of_le_of_ne ht₀_le1 ht₀_ne1
        have hb_eq_γ : arrBary planes 1 σ = γ t₀ := by
          ext j
          fin_cases j
          · exact congrArg Prod.fst hq_eq
          · exact congrArg Prod.snd hq_eq
          · exact hσ_bz0
        have hσ_eq_sign : arrPtSign planes (γ t₀) = σ := by
          rw [← hb_eq_γ]
          exact (hC10 σ hσ_real).2.2.1.2
        by_cases hrk0 : arrRank planes σ = 0
        · have ht₀_in_V : t₀ ∈ V_i :=
            (hVi_iff t₀).mpr ⟨ht₀_0, ht₀_le1, by rw [hσ_eq_sign]; exact hrk0⟩
          obtain ⟨q, hq_s⟩ := hs_surj t₀ ht₀_in_V
          have hq_ltK : q.val < K := by
            by_contra hge
            have hqK : q = ⟨K, Nat.lt_succ_self K⟩ := Fin.ext (show q.val = K by omega)
            rw [hqK, hsK] at hq_s
            linarith
          refine ⟨⟨2 * q.val, by omega⟩, ?_⟩
          dsimp only [f_alt]
          have hmod : (2 * q.val) % 2 = 0 := by omega
          have hdiv : (2 * q.val) / 2 = q.val := by omega
          simp only [hmod, ↓reduceIte]
          have hfin : (⟨(2 * q.val) / 2, by omega⟩ : Fin (K + 1)) = q := Fin.ext hdiv
          rw [hfin, hq_s]
        · have hrk1 : arrRank planes σ = 1 := by omega
          have ht₀_notin_V : t₀ ∉ V_i := by
            intro hin
            have hr0 := ((hVi_iff t₀).mp hin).2.2
            rw [hσ_eq_sign] at hr0
            exact hrk0 hr0
          let R_le : Finset (Fin (K + 1)) :=
            @Finset.filter _ (fun q : Fin (K + 1) => s q ≤ t₀) (Classical.decPred _) Finset.univ
          have hR_ne : R_le.Nonempty :=
            ⟨⟨0, Nat.zero_lt_succ K⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith [hs0]⟩⟩
          let q_max : Fin (K + 1) := R_le.max' hR_ne
          have hq_max_le : s q_max ≤ t₀ := (Finset.mem_filter.mp (Finset.max'_mem R_le hR_ne)).2
          have hq_max_ne : s q_max ≠ t₀ := fun hEq => ht₀_notin_V (hEq ▸ hs_mem q_max)
          have hq_max_lt : s q_max < t₀ := lt_of_le_of_ne hq_max_le hq_max_ne
          have hq_max_ltK : q_max.val < K := by
            by_contra hge
            have hqK : q_max = ⟨K, Nat.lt_succ_self K⟩ := Fin.ext (show q_max.val = K by omega)
            rw [hqK, hsK] at hq_max_le
            linarith
          let q_next : Fin (K + 1) := ⟨q_max.val + 1, by omega⟩
          have ht₀_lt_next : t₀ < s q_next := by
            by_contra hge
            have hle_t : s q_next ≤ t₀ := le_of_not_gt hge
            have hmem_next : q_next ∈ R_le := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle_t⟩
            have hle_max : q_next ≤ q_max := Finset.le_max' R_le q_next hmem_next
            change q_max.val + 1 ≤ q_max.val at hle_max
            omega
          obtain ⟨hConst, _, _, _, _, hbary_mr⟩ := hInterval_props q_max.val hq_max_ltK
          have ht₀_Ioo : t₀ ∈ Set.Ioo (s ⟨q_max.val, by omega⟩) (s ⟨q_max.val + 1, by omega⟩) :=
            ⟨hq_max_lt, ht₀_lt_next⟩
          have hσ_eq_mr : σ = arrPtSign planes
              (γ ((s ⟨q_max.val, by omega⟩ + s ⟨q_max.val + 1, by omega⟩) / 2)) :=
            hσ_eq_sign.symm.trans (hConst t₀ ht₀_Ioo)
          have hγ_eq_mr : γ t₀ =
              γ ((s ⟨q_max.val, by omega⟩ + s ⟨q_max.val + 1, by omega⟩) / 2) :=
            hb_eq_γ.symm.trans ((congrArg (arrBary planes 1) hσ_eq_mr).trans hbary_mr)
          have ht₀_eq_mr : t₀ = (s ⟨q_max.val, by omega⟩ + s ⟨q_max.val + 1, by omega⟩) / 2 := by
            have h := congrArg (fun x : R3 => t_seg (x 0, x 1)) hγ_eq_mr
            dsimp only at h
            change t_seg ((1 - t₀) • a + t₀ • b) =
              t_seg ((1 - ((s ⟨q_max.val, by omega⟩ + s ⟨q_max.val + 1, by omega⟩) / 2)) • a +
                ((s ⟨q_max.val, by omega⟩ + s ⟨q_max.val + 1, by omega⟩) / 2) • b) at h
            rwa [ht_seg_eval, ht_seg_eval] at h
          refine ⟨⟨2 * q_max.val + 1, by omega⟩, ?_⟩
          dsimp only [f_alt]
          have hmod : (2 * q_max.val + 1) % 2 ≠ 0 := by omega
          have hdiv : (2 * q_max.val + 1) / 2 = q_max.val := by omega
          simp only [hmod, ↓reduceIte]
          have hfin0 : (⟨(2 * q_max.val + 1) / 2, by omega⟩ : Fin (K + 1)) =
              ⟨q_max.val, by omega⟩ := Fin.ext hdiv
          have hfin1 : (⟨(2 * q_max.val + 1) / 2 + 1, by omega⟩ : Fin (K + 1)) =
              ⟨q_max.val + 1, by omega⟩ :=
            Fin.ext (show (2 * q_max.val + 1) / 2 + 1 = q_max.val + 1 by omega)
          rw [hfin0, hfin1]
          exact ht₀_eq_mr.symm
    have hS_eq_img : S = @Finset.image _ _ (Classical.decEq ℝ) f_alt Finset.univ := by
      ext x
      rw [← Finset.mem_coe, ← hRange_eq, Finset.mem_image]
      simp [Set.mem_range]
    have hCardS : S.card = 2 * K := by
      rw [hS_eq_img, Finset.card_image_of_injective _ hf_alt_mono.injective, Finset.card_fin]
    have hts_eq : ts i = List.ofFn f_alt := by
      change chsEdgeSubdivParams planes C₂_pos i = List.ofFn f_alt
      dsimp only [chsEdgeSubdivParams]
      change List.ofFn (fun m : Fin S.card => ((S.orderIsoOfFin rfl) m).val) = List.ofFn f_alt
      rw [hOfFn_iso S (2 * K) hCardS]
      let g_S : Fin (2 * K) → ℝ := fun m => ((S.orderIsoOfFin hCardS) m).val
      have hg_mono : StrictMono g_S :=
        (Subtype.strictMono_coe _).comp (S.orderIsoOfFin hCardS).strictMono
      have hg_range : Set.range g_S = (S : Set ℝ) := by
        ext x
        simp only [Set.mem_range, Finset.mem_coe, g_S]
        constructor
        · rintro ⟨m, rfl⟩; exact ((S.orderIsoOfFin hCardS) m).prop
        · intro hx; exact ⟨(S.orderIsoOfFin hCardS).symm ⟨x, hx⟩, by simp⟩
      have hfg : f_alt = g_S :=
        (StrictMono.range_inj_of_wellFoundedLT hf_alt_mono hg_mono).mp
          (hRange_eq.trans hg_range.symm)
      rw [hfg]
    have hts_len : (ts i).length = 2 * K := by
      rw [hts_eq, List.length_ofFn]
    refine ⟨?_, ?_, ?_⟩
    · 
      refine ⟨by omega, ?_, ?_, ?_⟩
      · intro h0
        simp only [hts_eq, List.getElem_ofFn, f_alt]
        norm_num
        exact hs0
      · intro m hm
        have hm' : m + 1 < 2 * K := by omega
        simp only [hts_eq, List.getElem_ofFn]
        exact hf_alt_mono (show m < m + 1 by omega)
      · intro t ht
        rw [hts_eq, List.mem_ofFn] at ht
        obtain ⟨j, rfl⟩ := ht
        have hj0 : 0 ≤ f_alt j := by
          have h0_eq : f_alt ⟨0, by omega⟩ = 0 := by
            dsimp only [f_alt]; norm_num; exact hs0
          rw [← h0_eq]
          exact hf_alt_mono.monotone (show (0 : ℕ) ≤ j.val from Nat.zero_le j.val)
        have hj1 : f_alt j < 1 := by
          let r : ℕ := j.val / 2
          have hr : r < K := by omega
          have hlt_r : s ⟨r, by omega⟩ < s ⟨r + 1, by omega⟩ :=
            hs_mono (show r < r + 1 by omega)
          have hle1 : s ⟨r + 1, by omega⟩ ≤ 1 := ((hVi_iff _).mp (hs_mem _)).2.1
          dsimp only [f_alt]
          split_ifs <;> linarith
        exact ⟨hj0, hj1⟩
    · 
      intro σ hσ_real hσ_rk hσ_bz0
      dsimp only
      intro hq_seg hq_neb
      let q : ℝ × ℝ := ((arrBary planes 1 σ) 0, (arrBary planes 1 σ) 1)
      have hσ_cand : σ ∈ cand := by
        dsimp only [cand]
        exact hMemFilter_mpr hσ_real ⟨hσ_rk, hσ_bz0, hq_seg, hq_neb⟩
      have ht_in_S : t_seg q ∈ S := Finset.mem_image.mpr ⟨σ, hσ_cand, rfl⟩
      have ht_in_range : t_seg q ∈ Set.range f_alt := by
        rw [hRange_eq]; exact ht_in_S
      obtain ⟨j, hj⟩ := ht_in_range
      refine ⟨t_seg q, ?_, (ht_seg_mem q hq_seg).2.2⟩
      rw [hts_eq, List.mem_ofFn]
      exact ⟨j, hj⟩
    · 
      intro m
      let r : ℕ := m.val / 2
      have hm_lt : m.val < 2 * K := by omega
      have hr : r < K := by omega
      obtain ⟨_, hτ₁_real, hτ₁_rk, hle0, hle1, hbary_mr⟩ := hInterval_props r hr
      let m_r : ℝ := (s ⟨r, by omega⟩ + s ⟨r + 1, by omega⟩) / 2
      let τ₁_r := arrPtSign planes (γ m_r)
      change arrBary planes 1 τ₁_r = γ m_r at hbary_mr
      have hlt_r : s ⟨r, by omega⟩ < s ⟨r + 1, by omega⟩ :=
        hs_mono (show r < r + 1 by omega)
      have hsr0_ge0 : 0 ≤ s ⟨r, by omega⟩ := ((hVi_iff _).mp (hs_mem _)).1
      have hsr1_le1 : s ⟨r + 1, by omega⟩ ≤ 1 := ((hVi_iff _).mp (hs_mem _)).2.1
      have hq₁_open : ((arrBary planes 1 τ₁_r) 0, (arrBary planes 1 τ₁_r) 1) ∈ openSegment ℝ a b := by
        rw [hbary_mr]
        exact ⟨1 - m_r, m_r, by dsimp [m_r]; linarith, by dsimp [m_r]; linarith, by ring, rfl⟩
      have hτ₁_z0 : (arrBary planes 1 τ₁_r) 2 = 0 := by rw [hbary_mr]; rfl
      have hUniq_τ₂ := hWing_uniq i τ₁_r hτ₁_real hτ₁_rk hτ₁_z0 hq₁_open
      by_cases hpar : m.val % 2 = 0
      · 
        obtain ⟨hν₀_real, hν₀_rk, hν₀_bary⟩ := hs_bary ⟨r, by omega⟩
        let ν₀ := arrPtSign planes (γ (s ⟨r, by omega⟩))
        change arrBary planes 1 ν₀ = γ (s ⟨r, by omega⟩) at hν₀_bary
        have hm1_lt : m.val + 1 < (ts i).length := by omega
        have ht_lo : (ts i)[m.val]'m.isLt = s ⟨r, by omega⟩ := by
          simp only [hts_eq, List.getElem_ofFn, f_alt, hpar, ↓reduceIte, r]
        have ht_hi : (if hm : m.val + 1 < (ts i).length then (ts i)[m.val + 1]'hm else 1) = m_r := by
          split_ifs
          simp only [hts_eq, List.getElem_ofFn, f_alt]
          have hmod1 : (m.val + 1) % 2 ≠ 0 := by omega
          have hdiv1 : (m.val + 1) / 2 = r := by omega
          simp only [hmod1, ↓reduceIte]
          have hf0 : (⟨(m.val + 1) / 2, by omega⟩ : Fin (K + 1)) = ⟨r, by omega⟩ := Fin.ext hdiv1
          have hf1 : (⟨(m.val + 1) / 2 + 1, by omega⟩ : Fin (K + 1)) = ⟨r + 1, by omega⟩ :=
            Fin.ext (show (m.val + 1) / 2 + 1 = r + 1 by omega)
          rw [hf0, hf1]
        refine ⟨ν₀, hν₀_real, τ₁_r, hτ₁_real, hν₀_rk, hτ₁_rk, hle0,
          by rw [hν₀_bary]; rfl, hτ₁_z0, ?_, hUniq_τ₂⟩
        rw [ht_lo, ht_hi, hν₀_bary, hbary_mr]
      · 
        obtain ⟨hν₁_real, hν₁_rk, hν₁_bary⟩ := hs_bary ⟨r + 1, by omega⟩
        let ν₁ := arrPtSign planes (γ (s ⟨r + 1, by omega⟩))
        change arrBary planes 1 ν₁ = γ (s ⟨r + 1, by omega⟩) at hν₁_bary
        have ht_lo : (ts i)[m.val]'m.isLt = m_r := by
          simp only [hts_eq, List.getElem_ofFn, f_alt, hpar, ↓reduceIte, m_r, r]
        have ht_hi : (if hm : m.val + 1 < (ts i).length then (ts i)[m.val + 1]'hm else 1) =
            s ⟨r + 1, by omega⟩ := by
          split_ifs with hm1_lt
          · simp only [hts_eq, List.getElem_ofFn, f_alt]
            have hmod1 : (m.val + 1) % 2 = 0 := by omega
            have hdiv1 : (m.val + 1) / 2 = r + 1 := by omega
            simp only [hmod1, ↓reduceIte]
            have hf0 : (⟨(m.val + 1) / 2, by omega⟩ : Fin (K + 1)) = ⟨r + 1, by omega⟩ :=
              Fin.ext hdiv1
            rw [hf0]
          · have hrK : r + 1 = K := by omega
            have hfK : (⟨r + 1, by omega⟩ : Fin (K + 1)) = ⟨K, Nat.lt_succ_self K⟩ := Fin.ext hrK
            rw [hfK, hsK]
        refine ⟨ν₁, hν₁_real, τ₁_r, hτ₁_real, hν₁_rk, hτ₁_rk, hle1,
          by rw [hν₁_bary]; rfl, hτ₁_z0, ?_, hUniq_τ₂⟩
        rw [ht_lo, ht_hi, hν₁_bary, hbary_mr]
        exact Set.pair_comm (γ m_r) (γ (s ⟨r + 1, by omega⟩))
  
  refine ⟨hT7, fun i => (hEdge_alt i).1, ?_, fun i m => (hEdge_alt i).2.2 m⟩
  intro σ hσ hrk hz0
  let q : ℝ × ℝ := ((arrBary planes 1 σ) 0, (arrBary planes 1 σ) 1)
  constructor
  · intro hq_C2
    rw [← hEdge_pos] at hq_C2
    dsimp only [polyEdgeSet2D] at hq_C2
    rw [Set.mem_iUnion] at hq_C2
    obtain ⟨i, hq_seg⟩ := hq_C2
    let b := C₂_pos[(i.val + 1) % C₂_pos.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
    by_cases hqb : q = b
    · let i' : Fin C₂_pos.length :=
        ⟨(i.val + 1) % C₂_pos.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
      have hlen_i' : 0 < (ts i').length := Nat.lt_of_lt_of_le Nat.zero_lt_one (hEdge_alt i').1.1
      have h0_eq : (ts i')[0]'hlen_i' = 0 := (hEdge_alt i').1.2.1 hlen_i'
      have h0_mem : (0 : ℝ) ∈ ts i' := by
        rw [← h0_eq]
        exact List.getElem_mem hlen_i'
      refine ⟨i', 0, h0_mem, ?_⟩
      change q = (1 - (0 : ℝ)) • (C₂_pos[i'.val]'i'.isLt) +
        (0 : ℝ) • (C₂_pos[(i'.val + 1) % C₂_pos.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i'.isLt)))
      simp [hqb, b, i']
    · obtain ⟨t, ht_mem, hq_eq⟩ := (hEdge_alt i).2.1 σ hσ hrk hz0 hq_seg hqb
      exact ⟨i, t, ht_mem, hq_eq⟩
  · rintro ⟨i, t, ht_mem, hq_eq⟩
    obtain ⟨ht0, ht1⟩ := (hEdge_alt i).1.2.2.2 t ht_mem
    rw [← hEdge_pos]
    dsimp only [polyEdgeSet2D]
    rw [Set.mem_iUnion]
    refine ⟨i, 1 - t, t, by linarith, ht0, by ring, hq_eq.symm⟩


theorem chs_annular_closure_and_c2_subdivision : ∀ (planes : List (R3 × ℝ)) (C₂ C₂_rim : List (ℝ × ℝ)),
      IsSimplePoly2D C₂ →
      IsSimplePoly2D C₂_rim →
      jordanDisk2D C₂_rim ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} →
      IsCompact (jordanDisk2D C₂) →
      IsCompact (jordanDisk2D C₂_rim) →
      IsOpen (jordanInt2D C₂) →
      IsOpen (jordanInt2D C₂_rim) →
      jordanDisk2D C₂ ⊆ jordanInt2D C₂_rim →
      HasCubeGridPlanes planes 1 1 →
      ArrPosetDiamondAndCarrierSpec planes 1 1 →
      (∀ p ∈ chsPolyEdgePlanes C₂, p ∈ planes) →
      (∀ p ∈ chsPolyEdgePlanes C₂_rim, p ∈ planes) →
      ∃ C₂_sub : List (ℝ × ℝ),
        ChsPolySubdivAndTrapSpec planes C₂ C₂_rim C₂_sub :=
by
  intro planes C₂ C₂_rim
    hSimp_C2 hSimp_rim hRim_sub hComp_C2 hComp_rim hOpen_C2 hOpen_rim
    hC2_sub_rim hGrid hArr hEdge_C2 hEdge_rim
  have hWind : WindingEngineSpec := w_ray_engine_and_triangle
  have hMeisters : ∀ (Q : List (ℝ × ℝ)), IsSimplePoly2D Q →
      ∃ (ε : ℤ) (tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
        PolyTriangulationData Q ε tris := by
    intro Q hQ
    obtain ⟨ε, tris, hPT, _⟩ := meisters_polygon_triangulation_and_parabola_homeo hWind Q hQ
    exact ⟨ε, tris, hPT⟩
  obtain ⟨hNe_U, hOpen_U, hClos_U, C₂_pos, hSimp_pos, hEdge_pos, hUndir_pos, hwRay_pos, hJump_pos⟩ :=
    chs_annular_closure_and_ccw_norm hWind hMeisters C₂ C₂_rim
      hSimp_C2 hSimp_rim hComp_C2 hComp_rim hOpen_C2 hOpen_rim hC2_sub_rim
  let ts : Fin C₂_pos.length → List ℝ := chsEdgeSubdivParams planes C₂_pos
  obtain ⟨hT7, hTs_valid, hT8_ts, hT9_ts⟩ :=
    chs_edge_covector_trap_and_alternating_params hWind planes C₂ C₂_rim C₂_pos
      hSimp_C2 hSimp_rim hSimp_pos hEdge_pos hUndir_pos
      hRim_sub hC2_sub_rim hJump_pos hGrid hArr hEdge_C2 hEdge_rim
  let C₂_sub : List (ℝ × ℝ) := chsSubdivPoly2D C₂_pos ts
  obtain ⟨hSimp_sub, hEdge_sub_pos, hwRay_sub_pos, hMem_sub, hLookup_sub⟩ :=
    chs_simple_poly_param_subdivision hWind C₂_pos ts hSimp_pos hTs_valid
  refine ⟨C₂_sub, hNe_U, hOpen_U, hClos_U, hSimp_sub, hEdge_sub_pos.trans hEdge_pos, ?_, hT7, ?_, ?_⟩
  · intro x hx
    rw [hwRay_sub_pos x]
    rw [hEdge_sub_pos] at hx
    exact hwRay_pos x hx
  · intro σ hσ hrk hz0
    exact (hT8_ts σ hσ hrk hz0).trans
      (hMem_sub ((arrBary planes 1 σ) 0, (arrBary planes 1 σ) 1)).symm
  · intro j
    obtain ⟨i, m, hu₀, hu₁⟩ := hLookup_sub j
    dsimp only at hu₀ hu₁ ⊢
    rw [hu₀, hu₁]
    exact hT9_ts i m


theorem chs_half_slab_chambers_and_hull_mesh : ∀ (planes : List (R3 × ℝ)) (C₂ C₂_rim C₂_sub : List (ℝ × ℝ))
      (ε₀ : ℝ) (cells_Φ : List PolyCell3) (Φ₂₁ : R3 → R3) (isPos : Bool),
      jordanDisk2D C₂_rim ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} →
      IsCompact (jordanDisk2D C₂) →
      IsCompact (jordanDisk2D C₂_rim) →
      IsOpen (jordanInt2D C₂) →
      IsOpen (jordanInt2D C₂_rim) →
      jordanDisk2D C₂ ⊆ jordanInt2D C₂_rim →
      0 < ε₀ → ε₀ < 1 →
      (let B_col2 : Set (ℝ × ℝ) := jordanDisk2D C₂_rim \ jordanInt2D C₂
       let W_col2 : Set R3 := {x : R3 | (x 0, x 1) ∈ B_col2 ∧ |x 2| ≤ ε₀}
       let sgn : ℝ := if isPos then 1 else -1
       let W_half : Set R3 := {y : R3 | (y 0, y 1) ∈ B_col2 ∧ 0 ≤ sgn * (y 2) ∧ |y 2| ≤ ε₀}
       let tets := chsBuildHalfTets planes C₂ C₂_rim ε₀ isPos
       IsCompact B_col2 →
       IsPolyCellPartition W_col2 cells_Φ →
       (∀ H ∈ cells_Φ, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn Φ₂₁ A (polyCellSet H)) →
       HasCubeGridPlanes planes 1 1 →
       (BraidClosure.mkR3 0 0 1, ε₀) ∈ planes →
       (BraidClosure.mkR3 0 0 (-1), ε₀) ∈ planes →
       (∀ p ∈ cells_Φ.flatten, p.1 ≠ 0 → p ∈ planes) →
       ArrPosetDiamondAndCarrierSpec planes 1 1 →
       ChsPolySubdivAndTrapSpec planes C₂ C₂_rim C₂_sub →
       tets ≠ [] ∧
       tets.Nodup ∧
       (∀ T ∈ tets, 0 < tetDet T ∧
         (∀ v ∈ tetVertSet3 T, 0 ≤ sgn * (v 2)) ∧
         (∃ v ∈ tetVertSet3 T, 0 < sgn * (v 2))) ∧
       (⋃ T ∈ tets, convexHull ℝ (tetVertSet3 T)) = W_half ∧
       (∀ T₁ ∈ tets, ∀ T₂ ∈ tets,
         convexHull ℝ (tetVertSet3 T₁) ∩ convexHull ℝ (tetVertSet3 T₂) =
           convexHull ℝ (tetVertSet3 T₁ ∩ tetVertSet3 T₂)) ∧
       (∀ T ∈ tets, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn Φ₂₁ A (convexHull ℝ (tetVertSet3 T)))) :=
by
  classical
  intro planes C₂ C₂_rim C₂_sub ε₀ cells_Φ Φ₂₁ isPos
    hRim_sub hComp_C2 hComp_rim hOpen_C2 hOpen_rim
    _hC2_sub_rim hε₀ hε₀_lt1
    B_col2 W_col2 sgn W_half tets
    hComp_Bcol2 hPart_Φ hAff_Φ
    hGrid hSlab_pos hSlab_neg hCells_Φ_sub hArr hTrap
  have hMkR3_0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := fun _ _ _ => rfl
  have hMkR3_1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := fun _ _ _ => rfl
  have hMkR3_2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := fun _ _ _ => rfl
  have hInnerR3 : ∀ a b : R3, inner ℝ a b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
    intro a b
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have hSgn_sq : sgn * sgn = 1 := by
    dsimp [sgn]; cases isPos <;> norm_num
  rcases hTrap with ⟨hU_ne, hOpen_U, hClos_U, _hTrap4, _hTrap5, _hTrap6, hTrap7, _hTrap8, _hTrap9⟩
  let U_ann : Set (ℝ × ℝ) := jordanInt2D C₂_rim \ jordanDisk2D C₂
  let V_half : Set R3 := {y : R3 | (y 0, y 1) ∈ U_ann ∧ 0 < sgn * (y 2) ∧ |y 2| < ε₀}
  let G : Set R3 := {x : R3 | x ∈ V_half ∧ ∀ p ∈ planes, inner ℝ p.1 x ≠ p.2}

  
  have hU_sub_B : U_ann ⊆ B_col2 := by
    dsimp only [U_ann, B_col2]
    rw [← hClos_U]
    exact subset_closure
  have hV_sub_W : V_half ⊆ W_half :=
    fun y hy => ⟨hU_sub_B hy.1, le_of_lt hy.2.1, le_of_lt hy.2.2⟩
  have hV_openCube : V_half ⊆ openCube3 1 := by
    intro y hy i
    have hxy : (y 0, y 1) ∈ B_col2 := hU_sub_B hy.1
    obtain ⟨hy0, hy1⟩ := hRim_sub hxy.1
    fin_cases i
    · exact hy0
    · exact hy1
    · exact lt_trans hy.2.2 hε₀_lt1
  have hOpen_sub_closed : openCube3 1 ⊆ closedCube3 1 :=
    fun _ hx i => le_of_lt (hx i)
  have hCont_coord : ∀ i : Fin 3, Continuous (fun y : R3 => y i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  let π_XY : R3 → ℝ × ℝ := fun y => (y 0, y 1)
  have hCont_XY : Continuous π_XY := (hCont_coord 0).prodMk (hCont_coord 1)
  have hClosed_W : IsClosed W_half := by
    have hEq : W_half = (π_XY ⁻¹' B_col2) ∩
        ({y : R3 | 0 ≤ sgn * (y 2)} ∩ {y : R3 | |y 2| ≤ ε₀}) := by
      ext y
      simp only [W_half, π_XY, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
    rw [hEq]
    exact (hComp_Bcol2.isClosed.preimage hCont_XY).inter
      ((isClosed_le continuous_const (continuous_const.mul (hCont_coord 2))).inter
        (isClosed_le (hCont_coord 2).abs continuous_const))
  have hOpen_V : IsOpen V_half := by
    have hEq : V_half = (π_XY ⁻¹' U_ann) ∩
        ({y : R3 | 0 < sgn * (y 2)} ∩ {y : R3 | |y 2| < ε₀}) := by
      ext y
      simp only [V_half, π_XY, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
    rw [hEq]
    exact (hOpen_U.preimage hCont_XY).inter
      ((isOpen_lt continuous_const (continuous_const.mul (hCont_coord 2))).inter
        (isOpen_lt (hCont_coord 2).abs continuous_const))

  
  have hBallAvoid : ∀ (L : List (R3 × ℝ)), (∀ p ∈ L, p.1 ≠ 0) →
      ∀ (y : R3) (r : ℝ), 0 < r →
      ∃ x ∈ Metric.ball y r, ∀ p ∈ L, inner ℝ p.1 x ≠ p.2 := by
    intro L
    induction L with
    | nil =>
      intro _ y r hr
      exact ⟨y, Metric.mem_ball_self hr, fun _ hp => nomatch hp⟩
    | cons hd tl ih =>
      rcases hd with ⟨n, c⟩
      intro hL_ne y r hr
      have hn_ne : n ≠ 0 := hL_ne (n, c) List.mem_cons_self
      have hn_pos : 0 < ‖n‖ := norm_pos_iff.mpr hn_ne
      have hn_nz : ‖n‖ ≠ 0 := ne_of_gt hn_pos
      have h2n_ne : 2 * ‖n‖ ≠ 0 := mul_ne_zero two_ne_zero hn_nz
      have htl_ne : ∀ p ∈ tl, p.1 ≠ 0 :=
        fun p hp => hL_ne p (List.mem_cons_of_mem _ hp)
      by_cases heq : inner ℝ n y = c
      · let t : ℝ := r / (2 * ‖n‖)
        have ht_pos : 0 < t := div_pos hr (by linarith)
        let y₁ : R3 := y + t • n
        have hr1_pos : 0 < r / 3 := by linarith
        obtain ⟨x, hx_ball, hx_tl⟩ := ih htl_ne y₁ (r / 3) hr1_pos
        have hx_dist1 : ‖x - y₁‖ < r / 3 := by
          simpa only [Metric.mem_ball, dist_eq_norm] using hx_ball
        have hy1_sub : y₁ - y = t • n := by dsimp [y₁]; abel
        have hy1_norm : ‖y₁ - y‖ = r / 2 := by
          rw [hy1_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
          calc t * ‖n‖ = ((2 * ‖n‖) * t) / 2 := by ring
            _ = r / 2 := by rw [mul_div_cancel₀ r h2n_ne]
        have hx_in_r : x ∈ Metric.ball y r := by
          rw [Metric.mem_ball, dist_eq_norm]
          have htri : ‖x - y‖ ≤ ‖x - y₁‖ + ‖y₁ - y‖ := by
            calc ‖x - y‖ = ‖(x - y₁) + (y₁ - y)‖ := by abel_nf
              _ ≤ ‖x - y₁‖ + ‖y₁ - y‖ := norm_add_le _ _
          linarith
        have hx_nc : inner ℝ n x ≠ c := by
          have hsplit : x = y + t • n + (x - y₁) := by dsimp [y₁]; abel
          have htn_sq : t * ‖n‖ ^ 2 = r * ‖n‖ / 2 := by
            calc t * ‖n‖ ^ 2 = ((2 * ‖n‖) * t) * ‖n‖ / 2 := by ring
              _ = r * ‖n‖ / 2 := by rw [mul_div_cancel₀ r h2n_ne]
          have hval : inner ℝ n x = c + r * ‖n‖ / 2 + inner ℝ n (x - y₁) := by
            conv_lhs => rw [hsplit]
            rw [inner_add_right, inner_add_right, heq, inner_smul_right,
              real_inner_self_eq_norm_sq, htn_sq]
          have hcs : |inner ℝ n (x - y₁)| ≤ ‖n‖ * ‖x - y₁‖ :=
            abs_real_inner_le_norm n (x - y₁)
          have hcs_lt : ‖n‖ * ‖x - y₁‖ < ‖n‖ * (r / 3) :=
            mul_lt_mul_of_pos_left hx_dist1 hn_pos
          have hlo : -(‖n‖ * (r / 3)) < inner ℝ n (x - y₁) := by
            linarith [(abs_le.mp hcs).1]
          have hprod_pos : 0 < r * ‖n‖ := mul_pos hr hn_pos
          intro hxc
          linarith
        exact ⟨x, hx_in_r, fun p hp => by
          rcases List.mem_cons.mp hp with rfl | hptl
          · exact hx_nc
          · exact hx_tl p hptl⟩
      · let d : ℝ := |inner ℝ n y - c|
        have hd_pos : 0 < d := abs_pos.mpr (sub_ne_zero.mpr heq)
        let r₂ : ℝ := min (r / 2) (d / (2 * ‖n‖))
        have hr₂_pos : 0 < r₂ := lt_min (by linarith) (div_pos hd_pos (by linarith))
        obtain ⟨x, hx_ball, hx_tl⟩ := ih htl_ne y r₂ hr₂_pos
        have hx_dist : ‖x - y‖ < r₂ := by
          simpa only [Metric.mem_ball, dist_eq_norm] using hx_ball
        have hx_lt_r2 : ‖x - y‖ < r / 2 := lt_of_lt_of_le hx_dist (min_le_left _ _)
        have hx_lt_d : ‖x - y‖ < d / (2 * ‖n‖) := lt_of_lt_of_le hx_dist (min_le_right _ _)
        have hx_in_r : x ∈ Metric.ball y r := by
          rw [Metric.mem_ball, dist_eq_norm]
          linarith
        have hx_nc : inner ℝ n x ≠ c := by
          intro hxc
          have hdiff : inner ℝ n (x - y) = c - inner ℝ n y := by
            rw [inner_sub_right, hxc]
          have habs_eq : |inner ℝ n (x - y)| = d := by
            rw [hdiff, abs_sub_comm]
          have hcs : |inner ℝ n (x - y)| ≤ ‖n‖ * ‖x - y‖ :=
            abs_real_inner_le_norm n (x - y)
          have hlt : ‖n‖ * ‖x - y‖ < d / 2 := by
            calc ‖n‖ * ‖x - y‖ < ‖n‖ * (d / (2 * ‖n‖)) :=
                  mul_lt_mul_of_pos_left hx_lt_d hn_pos
              _ = ((2 * ‖n‖) * (d / (2 * ‖n‖))) / 2 := by ring
              _ = d / 2 := by rw [mul_div_cancel₀ d h2n_ne]
          linarith
        exact ⟨x, hx_in_r, fun p hp => by
          rcases List.mem_cons.mp hp with rfl | hptl
          · exact hx_nc
          · exact hx_tl p hptl⟩

  have hSgn_half_bounds : -(ε₀ / 2) ≤ sgn * (ε₀ / 2) ∧ sgn * (ε₀ / 2) ≤ ε₀ / 2 := by
    dsimp [sgn]
    cases isPos <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> exact ⟨by linarith, by linarith⟩
  have hW_closG : W_half ⊆ closure G := by
    intro y hy
    rw [Metric.mem_closure_iff]
    intro r hr
    have hy_closU : (y 0, y 1) ∈ closure U_ann := by
      rw [hClos_U]
      exact hy.1
    have hr6 : 0 < r / 6 := by linarith
    obtain ⟨q', hq'_U, hq'_dist⟩ := Metric.mem_closure_iff.mp hy_closU (r / 6) hr6
    rw [Prod.dist_eq] at hq'_dist
    have hq0_lt : |q'.1 - y 0| < r / 6 := by
      have h1 : dist (y 0) q'.1 < r / 6 := lt_of_le_of_lt (le_max_left _ _) hq'_dist
      rwa [Real.dist_eq, abs_sub_comm] at h1
    have hq1_lt : |q'.2 - y 1| < r / 6 := by
      have h2 : dist (y 1) q'.2 < r / 6 := lt_of_le_of_lt (le_max_right _ _) hq'_dist
      rwa [Real.dist_eq, abs_sub_comm] at h2
    let lam : ℝ := min (1 / 2) (r / 12)
    have hlam_pos : 0 < lam := lt_min (by norm_num) (by linarith)
    have hlam_le_half : lam ≤ 1 / 2 := min_le_left _ _
    have hlam_le_r12 : lam ≤ r / 12 := min_le_right _ _
    have h1lam_pos : 0 < 1 - lam := by linarith
    rcases abs_le.mp hy.2.2 with ⟨hy2_lo, hy2_hi⟩
    let z' : ℝ := (1 - lam) * (y 2) + lam * (sgn * (ε₀ / 2))
    let y' : R3 := BraidClosure.mkR3 q'.1 q'.2 z'
    have hy'_V : y' ∈ V_half := by
      refine ⟨?_, ?_, ?_⟩
      · rw [hMkR3_0, hMkR3_1]
        exact hq'_U
      · rw [hMkR3_2]
        have hcalc : sgn * z' = (1 - lam) * (sgn * (y 2)) + lam * ((sgn * sgn) * (ε₀ / 2)) := by
          dsimp [z']; ring
        rw [hcalc, hSgn_sq, one_mul]
        have hterm1 : 0 ≤ (1 - lam) * (sgn * (y 2)) :=
          mul_nonneg (le_of_lt h1lam_pos) hy.2.1
        have hterm2 : 0 < lam * (ε₀ / 2) := mul_pos hlam_pos (by linarith)
        linarith
      · rw [hMkR3_2]
        exact abs_lt.mpr ⟨by dsimp [z']; nlinarith [hSgn_half_bounds.1],
          by dsimp [z']; nlinarith [hSgn_half_bounds.2]⟩
    have hz'_lt : |z' - y 2| < r / 6 := by
      have hz_diff : z' - y 2 = lam * (sgn * (ε₀ / 2) - y 2) := by dsimp [z']; ring
      rw [hz_diff]
      exact abs_lt.mpr ⟨by nlinarith [hSgn_half_bounds.1], by nlinarith [hSgn_half_bounds.2]⟩
    have hy'_dist : ‖y' - y‖ < r / 2 := by
      have hsq : ‖y' - y‖ ^ 2 = ∑ i : Fin 3, ‖(y' - y).ofLp i‖ ^ 2 :=
        PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (y' - y)
      rw [Fin.sum_univ_three] at hsq
      have hc0 : ‖(y' - y).ofLp 0‖ ^ 2 = (q'.1 - y 0) ^ 2 := by
        change |y' 0 - y 0| ^ 2 = (q'.1 - y 0) ^ 2
        rw [hMkR3_0, sq_abs]
      have hc1 : ‖(y' - y).ofLp 1‖ ^ 2 = (q'.2 - y 1) ^ 2 := by
        change |y' 1 - y 1| ^ 2 = (q'.2 - y 1) ^ 2
        rw [hMkR3_1, sq_abs]
      have hc2 : ‖(y' - y).ofLp 2‖ ^ 2 = (z' - y 2) ^ 2 := by
        change |y' 2 - y 2| ^ 2 = (z' - y 2) ^ 2
        rw [hMkR3_2, sq_abs]
      rw [hc0, hc1, hc2] at hsq
      rcases abs_lt.mp hq0_lt with ⟨hq0a, hq0b⟩
      rcases abs_lt.mp hq1_lt with ⟨hq1a, hq1b⟩
      rcases abs_lt.mp hz'_lt with ⟨hza, hzb⟩
      have hsq0 : (q'.1 - y 0) ^ 2 < (r / 6) ^ 2 := by nlinarith
      have hsq1 : (q'.2 - y 1) ^ 2 < (r / 6) ^ 2 := by nlinarith
      have hsq2 : (z' - y 2) ^ 2 < (r / 6) ^ 2 := by nlinarith
      have hnorm_nonneg : 0 ≤ ‖y' - y‖ := norm_nonneg _
      nlinarith
    obtain ⟨ρ_V, hρ_V_pos, hρ_V_sub⟩ := Metric.isOpen_iff.mp hOpen_V y' hy'_V
    let ρ₀ : ℝ := min (r / 2) ρ_V
    have hρ₀_pos : 0 < ρ₀ := lt_min (by linarith) hρ_V_pos
    obtain ⟨x, hx_ball, hx_av⟩ := hBallAvoid planes hGrid.2.2.1 y' ρ₀ hρ₀_pos
    have hx_V : x ∈ V_half :=
      hρ_V_sub (Metric.ball_subset_ball (min_le_right _ _) hx_ball)
    have hx_lt_r2 : ‖x - y'‖ < r / 2 := by
      have h1 : dist x y' < r / 2 := lt_of_lt_of_le hx_ball (min_le_left _ _)
      rwa [dist_eq_norm] at h1
    refine ⟨x, ⟨hx_V, hx_av⟩, ?_⟩
    rw [dist_comm, dist_eq_norm]
    have htri : ‖x - y‖ ≤ ‖x - y'‖ + ‖y' - y‖ := by
      calc ‖x - y‖ = ‖(x - y') + (y' - y)‖ := by abel_nf
        _ ≤ ‖x - y'‖ + ‖y' - y‖ := norm_add_le _ _
    linarith
  have hG_ne : G.Nonempty := by
    obtain ⟨q₀, hq₀_U⟩ := hU_ne
    let y₀ : R3 := BraidClosure.mkR3 q₀.1 q₀.2 0
    have hy₀_W : y₀ ∈ W_half := by
      refine ⟨?_, ?_, ?_⟩
      · rw [hMkR3_0, hMkR3_1]
        exact hU_sub_B hq₀_U
      · rw [hMkR3_2, mul_zero]
      · rw [hMkR3_2, abs_zero]
        exact le_of_lt hε₀
    obtain ⟨x₀, hx₀_G, _⟩ := Metric.mem_closure_iff.mp (hW_closG hy₀_W) 1 zero_lt_one
    exact ⟨x₀, hx₀_G⟩

  
  rcases hArr with ⟨hC1, hC2, _hC3, hC4, _hC5, hC6, hC7, _hC8, _hC9,
    hC10, _hC11, _hC12, _hC13, _hC14, _hC15, _hC16, _hC17, _hC18, _hC19, _hC20, hC21⟩
  let chambers := chsHalfChambers planes C₂ C₂_rim ε₀ isPos
  have hG_cov : G ⊆ ⋃ τ ∈ chambers, arrClosedFace planes 1 τ := by
    rintro x ⟨hx_V, hx_av⟩
    have hx_cube : x ∈ closedCube3 1 := hOpen_sub_closed (hV_openCube hx_V)
    let τ := arrPtSign planes x
    obtain ⟨hτ_real, hx_rel⟩ := hC4 x hx_cube
    have hτ_ne1 : ∀ i : Fin planes.length, τ i ≠ 1 := by
      intro i
      have hp_mem : planes[i.val]'i.isLt ∈ planes := List.getElem_mem _
      have hne : inner ℝ (planes[i.val]'i.isLt).1 x ≠ (planes[i.val]'i.isLt).2 :=
        hx_av _ hp_mem
      dsimp only [τ, arrPtSign]
      by_cases hlt : inner ℝ (planes[i.val]'i.isLt).1 x < (planes[i.val]'i.isLt).2
      · simp only [hlt, ↓reduceIte]; decide
      · simp only [hlt, hne, ↓reduceIte]; decide
    have hSubmod_top : arrDirSubmod planes τ = ⊤ := by
      ext v
      simp only [Submodule.mem_top, iff_true]
      change ∀ i : Fin planes.length, τ i = 1 → inner ℝ (planes[i.val]'i.isLt).1 v = 0
      intro i hi
      exact absurd hi (hτ_ne1 i)
    have hrk3 : arrRank planes τ = 3 := by
      unfold arrRank
      rw [hSubmod_top, finrank_top, finrank_euclideanSpace_fin]
    have hτ_ch : τ ∈ chambers := by
      dsimp only [chambers, chsHalfChambers]
      exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
        ⟨hτ_real, hrk3, ⟨x, hx_rel, hx_V⟩⟩
    have hx_closed : x ∈ arrClosedFace planes 1 τ := by
      rw [(hC10 τ hτ_real).2.2.2]
      exact subset_closure hx_rel
    exact Set.mem_iUnion₂.mpr ⟨τ, hτ_ch, hx_closed⟩

  have hz0_mem : (BraidClosure.mkR3 0 0 1, (0 : ℝ)) ∈ planes := by
    apply hGrid.2.2.2
    unfold arrGridPlanes
    rw [show List.finRange 3 = [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩] from rfl,
        show List.range (2 * 1 + 1) = [0, 1, 2] from rfl]
    simp [arrAxisVec]
  have hSameStrict : ∀ (n : R3) (c : ℝ), (n, c) ∈ planes →
      ∀ (x y : R3), arrPtSign planes x = arrPtSign planes y →
      (inner ℝ n y < c → inner ℝ n x < c) ∧
      (c < inner ℝ n y → c < inner ℝ n x) := by
    intro n c hmem x y hsign
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hmem
    let i : Fin planes.length := ⟨idx, hidx_lt⟩
    have hi_eq : planes[i.val]'i.isLt = (n, c) := hidx_eq
    have hsi : arrPtSign planes x i = arrPtSign planes y i := congrFun hsign i
    unfold arrPtSign at hsi
    rw [hi_eq] at hsi
    dsimp only at hsi
    constructor
    · intro hlt_y
      simp only [hlt_y, ↓reduceIte] at hsi
      split_ifs at hsi with hlt_x heq_x
      · exact hlt_x
      · exact absurd hsi (by decide)
      · exact absurd hsi (by decide)
    · intro hgt_y
      have hnot_lt_y : ¬ (inner ℝ n y < c) := not_lt.mpr (le_of_lt hgt_y)
      have hne_y : inner ℝ n y ≠ c := ne_of_gt hgt_y
      simp only [hnot_lt_y, hne_y, ↓reduceIte] at hsi
      split_ifs at hsi with hlt_x heq_x
      · exact absurd hsi (by decide)
      · exact absurd hsi (by decide)
      · exact lt_of_le_of_ne (not_lt.mp hlt_x) (Ne.symm heq_x)
  have hInner_posZ : ∀ w : R3, inner ℝ (BraidClosure.mkR3 0 0 1) w = w 2 := by
    intro w; rw [hInnerR3]; simp [BraidClosure.mkR3]
  have hInner_negZ : ∀ w : R3, inner ℝ (BraidClosure.mkR3 0 0 (-1)) w = -(w 2) := by
    intro w; rw [hInnerR3]; simp [BraidClosure.mkR3]

  have hCh_all : ∀ τ ∈ chambers,
      (τ ∈ arrRealizable planes 1 ∧ arrRank planes τ = 3) ∧
      arrClosedFace planes 1 τ ⊆ W_half ∧
      0 < sgn * ((arrBary planes 1 τ) 2) ∧
      (∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn Φ₂₁ A (arrClosedFace planes 1 τ)) := by
    intro τ hτ
    have hτ_filt := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hτ
    have hτ_real : τ ∈ arrRealizable planes 1 := hτ_filt.1
    have hrk3 : arrRank planes τ = 3 := hτ_filt.2.1
    obtain ⟨y_star, hy_rel, hy_V⟩ := hτ_filt.2.2
    have hy_closed : y_star ∈ arrClosedFace planes 1 τ := by
      rw [(hC10 τ hτ_real).2.2.2]
      exact subset_closure hy_rel
    have hRel_sub_V : arrRelInt planes 1 τ ⊆ V_half := by
      let S : Set (ℝ × ℝ) := π_XY '' arrRelInt planes 1 τ
      have hPre_S : IsPreconnected S :=
        ((hC7 τ hτ_real).2.2.2.isPreconnected).image π_XY hCont_XY.continuousOn
      have hy_not_edge_rim : π_XY y_star ∉ polyEdgeSet2D C₂_rim := hy_V.1.1.1
      have hy_not_edge_C2 : π_XY y_star ∉ polyEdgeSet2D C₂ :=
        fun hE => hy_V.1.2 (Or.inl hE)
      have hS_no_rim : ∀ q ∈ S, q ∉ polyEdgeSet2D C₂_rim := by
        rintro q ⟨x, hx_rel, rfl⟩ hq_edge
        exact hy_not_edge_rim
          ((hTrap7 C₂_rim (by simp) τ hτ_real ⟨x, hx_rel, hq_edge⟩).1 y_star hy_closed)
      have hS_no_C2 : ∀ q ∈ S, q ∉ polyEdgeSet2D C₂ := by
        rintro q ⟨x, hx_rel, rfl⟩ hq_edge
        exact hy_not_edge_C2
          ((hTrap7 C₂ (by simp) τ hτ_real ⟨x, hx_rel, hq_edge⟩).1 y_star hy_closed)
      have hS_in_rim : S ⊆ jordanInt2D C₂_rim := by
        refine hPre_S.subset_left_of_subset_union hOpen_rim
          (isOpen_compl_iff.mpr hComp_rim.isClosed) ?_ ?_
          ⟨π_XY y_star, Set.mem_image_of_mem π_XY hy_rel, hy_V.1.1⟩
        · rw [Set.disjoint_left]
          intro p hp_int hp_compl
          exact hp_compl (Or.inr hp_int)
        · intro q hqS
          by_cases hq_int : q ∈ jordanInt2D C₂_rim
          · exact Or.inl hq_int
          · right
            rintro (hq_edge | hq_int')
            · exact hS_no_rim q hqS hq_edge
            · exact hq_int hq_int'
      have hS_out_C2 : S ⊆ (jordanDisk2D C₂)ᶜ := by
        refine hPre_S.subset_right_of_subset_union hOpen_C2
          (isOpen_compl_iff.mpr hComp_C2.isClosed) ?_ ?_
          ⟨π_XY y_star, Set.mem_image_of_mem π_XY hy_rel, hy_V.1.2⟩
        · rw [Set.disjoint_left]
          intro p hp_int hp_compl
          exact hp_compl (Or.inr hp_int)
        · intro q hqS
          by_cases hq_int : q ∈ jordanInt2D C₂
          · exact Or.inl hq_int
          · right
            rintro (hq_edge | hq_int')
            · exact hS_no_C2 q hqS hq_edge
            · exact hq_int hq_int'
      intro x hx_rel
      have hsign_xy : arrPtSign planes x = arrPtSign planes y_star :=
        hx_rel.2.trans hy_rel.2.symm
      have hx_U : (x 0, x 1) ∈ U_ann :=
        ⟨hS_in_rim (Set.mem_image_of_mem π_XY hx_rel),
         hS_out_C2 (Set.mem_image_of_mem π_XY hx_rel)⟩
      rcases abs_lt.mp hy_V.2.2 with ⟨hy2_gt, hy2_lt⟩
      have hx2_lt : x 2 < ε₀ := by
        have h := (hSameStrict (BraidClosure.mkR3 0 0 1) ε₀ hSlab_pos x y_star hsign_xy).1
        rw [hInner_posZ, hInner_posZ] at h
        exact h hy2_lt
      have hx2_neg_lt : -(x 2) < ε₀ := by
        have h := (hSameStrict (BraidClosure.mkR3 0 0 (-1)) ε₀ hSlab_neg x y_star hsign_xy).1
        rw [hInner_negZ, hInner_negZ] at h
        exact h (by linarith)
      have hx2_abs : |x 2| < ε₀ := abs_lt.mpr ⟨by linarith, hx2_lt⟩
      have hx2_sgn : 0 < sgn * (x 2) := by
        have hy_sgn : 0 < sgn * (y_star 2) := hy_V.2.1
        have hz0 := hSameStrict (BraidClosure.mkR3 0 0 1) 0 hz0_mem x y_star hsign_xy
        rw [hInner_posZ, hInner_posZ] at hz0
        dsimp [sgn] at hy_sgn ⊢
        cases isPos
        · dsimp at hy_sgn ⊢
          have hx_neg : x 2 < 0 := hz0.1 (by linarith)
          linarith
        · dsimp at hy_sgn ⊢
          have hx_pos : 0 < x 2 := hz0.2 (by linarith)
          linarith
      exact ⟨hx_U, hx2_sgn, hx2_abs⟩
    have hb_rel : arrBary planes 1 τ ∈ arrRelInt planes 1 τ := (hC10 τ hτ_real).2.2.1
    have hb_V : arrBary planes 1 τ ∈ V_half := hRel_sub_V hb_rel
    have hClosed_sub_W : arrClosedFace planes 1 τ ⊆ W_half := by
      rw [(hC10 τ hτ_real).2.2.2]
      exact closure_minimal (Set.Subset.trans hRel_sub_V hV_sub_W) hClosed_W
    have hb_Wcol2 : arrBary planes 1 τ ∈ W_col2 := by
      have hb_W : arrBary planes 1 τ ∈ W_half := hV_sub_W hb_V
      exact ⟨hb_W.1, hb_W.2.2⟩
    rw [hPart_Φ.2.2] at hb_Wcol2
    obtain ⟨H, hH_mem, hb_H⟩ := hb_Wcol2
    obtain ⟨A, hEqA⟩ := hAff_Φ H hH_mem
    have hClosed_sub_H : arrClosedFace planes 1 τ ⊆ polyCellSet H := by
      intro x hx p hp
      by_cases hp0 : p.1 = 0
      · have hb_le : inner ℝ p.1 (arrBary planes 1 τ) ≤ p.2 := hb_H p hp
        rw [hp0, inner_zero_left] at hb_le ⊢
        exact hb_le
      · have hp_flat : p ∈ cells_Φ.flatten := List.mem_flatten.mpr ⟨H, hH_mem, hp⟩
        have hp_pl : p ∈ planes := hCells_Φ_sub p hp_flat hp0
        obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hp_pl
        let i : Fin planes.length := ⟨idx, hidx_lt⟩
        have hi_eq : planes[i.val]'i.isLt = p := hidx_eq
        have hb_le : inner ℝ p.1 (arrBary planes 1 τ) ≤ p.2 := hb_H p hp
        have hτi_ne2 : τ i ≠ 2 := by
          rw [← hb_rel.2]
          unfold arrPtSign
          rw [hi_eq]
          dsimp only
          split_ifs with hlt heq
          · decide
          · decide
          · exact absurd (lt_of_le_of_ne hb_le heq) hlt
        have hx_le := (hx.2 i).1 hτi_ne2
        rwa [hi_eq] at hx_le
    exact ⟨⟨hτ_real, hrk3⟩, hClosed_sub_W, hb_V.2.1, ⟨A, hEqA.mono hClosed_sub_H⟩⟩

  
  have hCh_ne : chambers.Nonempty := by
    obtain ⟨x₀, hx₀_G⟩ := hG_ne
    obtain ⟨τ₀, hτ₀_ch, _⟩ := Set.mem_iUnion₂.mp (hG_cov hx₀_G)
    exact ⟨τ₀, hτ₀_ch⟩
  have hCh_sub : ∀ τ ∈ chambers, τ ∈ arrRealizable planes 1 ∧ arrRank planes τ = 3 :=
    fun τ hτ => (hCh_all τ hτ).1
  have hUnion_W : (⋃ τ ∈ chambers, arrClosedFace planes 1 τ) = W_half := by
    apply Set.Subset.antisymm
    · exact Set.iUnion₂_subset fun τ hτ => (hCh_all τ hτ).2.1
    · have hClosed_U : IsClosed (⋃ τ ∈ chambers, arrClosedFace planes 1 τ) :=
        isClosed_biUnion_finset fun τ hτ => (hC7 τ (hCh_sub τ hτ).1).2.1.isClosed
      exact Set.Subset.trans hW_closG (closure_minimal hG_cov hClosed_U)

  
  let K := arrBuildCombMan3 planes 1 chambers
  let mkT : Fin K.n × Fin K.n × Fin K.n × Fin K.n → Tet3 :=
    fun t => (K.pos t.1, K.pos t.2.1, K.pos t.2.2.1, K.pos t.2.2.2)
  have htets_eq : tets = K.tets.map mkT := rfl
  rcases hC21 chambers hCh_ne hCh_sub with
    ⟨hK_act, hK_inj, _hK_img, hK_pos, hK_ne, hK_nodup, _hK_cov, hK_det,
     hK_geomInj, hK_carr, _hK_newB, _hK_oldB, hK_flag, _hK_face2⟩
  have hM1 : tets ≠ [] := by
    rw [htets_eq]
    cases hKt : K.tets with
    | nil => exact absurd hKt hK_ne
    | cons hd tl => simp
  have hInj_pos : Function.Injective K.pos := by
    intro v₁ v₂ hEq
    have hPt : ∀ v : Fin K.n, arrPtSign planes (K.pos v) = arrVertOf planes 1 chambers v := by
      intro v
      obtain ⟨hv_act, hv_pos⟩ := hK_pos v
      have hv_real : arrVertOf planes 1 chambers v ∈ arrRealizable planes 1 :=
        ((hK_act _).mp hv_act).1
      rw [hv_pos]
      exact ((hC10 _ hv_real).2.2.1).2
    apply hK_inj
    rw [← hPt v₁, ← hPt v₂, hEq]
  have hInj_mkT : Function.Injective mkT := by
    rintro ⟨a₁, b₁, c₁, d₁⟩ ⟨a₂, b₂, c₂, d₂⟩ hEq
    dsimp only [mkT] at hEq
    have h1 : K.pos a₁ = K.pos a₂ := congrArg Prod.fst hEq
    have h2 : K.pos b₁ = K.pos b₂ := congrArg (fun q => q.2.1) hEq
    have h3 : K.pos c₁ = K.pos c₂ := congrArg (fun q => q.2.2.1) hEq
    have h4 : K.pos d₁ = K.pos d₂ := congrArg (fun q => q.2.2.2) hEq
    rw [hInj_pos h1, hInj_pos h2, hInj_pos h3, hInj_pos h4]
  have hM2 : tets.Nodup := by
    rw [htets_eq]
    exact (List.Nodup.of_map tetFinset hK_nodup).map hInj_mkT

  let L_geom : (Fin K.n → ℝ) →ₗ[ℝ] R3 := {
    toFun := K.geomMap
    map_add' := fun x y => by
      simp only [CombMan3.geomMap, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    map_smul' := fun r x => by
      simp only [CombMan3.geomMap, Pi.smul_apply, smul_eq_mul, mul_smul,
        RingHom.id_apply, Finset.smul_sum]
  }
  have hSimpHull : ∀ s : Finset (Fin K.n),
      K.geomMap '' simplexCarrier K.n s = convexHull ℝ (K.pos '' (s : Set (Fin K.n))) := by
    intro s
    apply Set.Subset.antisymm
    · rintro y ⟨w, ⟨hw0, hw1, hws⟩, rfl⟩
      have hsum_w : ∑ i ∈ s, w i = 1 := by
        calc ∑ i ∈ s, w i = ∑ i ∈ Finset.univ, w i :=
              Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => hws i hi)
          _ = 1 := hw1
      have hsum_pos : K.geomMap w = ∑ i ∈ s, w i • K.pos i := by
        unfold CombMan3.geomMap
        exact (Finset.sum_subset (Finset.subset_univ s)
          (fun i _ hi => by rw [hws i hi, zero_smul])).symm
      rw [hsum_pos]
      exact (convex_convexHull ℝ (K.pos '' (s : Set (Fin K.n)))).sum_mem
        (fun i _ => hw0 i) hsum_w
        (fun i hi => subset_convexHull ℝ _ (Set.mem_image_of_mem K.pos hi))
    · refine convexHull_min ?_ ?_
      · rintro y ⟨v, hv, rfl⟩
        let w : Fin K.n → ℝ := Pi.single v 1
        have hw_mem : w ∈ simplexCarrier K.n s := by
          refine ⟨?_, ?_, ?_⟩
          · intro i
            dsimp only [w]
            by_cases hiv : i = v
            · subst hiv; rw [Pi.single_eq_same]; norm_num
            · rw [Pi.single_eq_of_ne hiv]
          · dsimp only [w]
            rw [Finset.sum_eq_single v
              (fun i _ hiv => Pi.single_eq_of_ne hiv 1)
              (fun hv_abs => absurd (Finset.mem_univ v) hv_abs),
              Pi.single_eq_same]
          · intro i hi_not
            dsimp only [w]
            have hiv : i ≠ v := fun h => hi_not (h ▸ hv)
            exact Pi.single_eq_of_ne hiv 1
        have hw_geom : K.geomMap w = K.pos v := by
          unfold CombMan3.geomMap
          dsimp only [w]
          rw [Finset.sum_eq_single v
            (fun i _ hiv => by rw [Pi.single_eq_of_ne hiv, zero_smul])
            (fun hv_abs => absurd (Finset.mem_univ v) hv_abs),
            Pi.single_eq_same, one_smul]
        exact ⟨w, hw_mem, hw_geom⟩
      · have hConvSimp : Convex ℝ (simplexCarrier K.n s) := by
          intro w₁ hw₁ w₂ hw₂ a b ha hb hab
          refine ⟨?_, ?_, ?_⟩
          · intro i
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            exact add_nonneg (mul_nonneg ha (hw₁.1 i)) (mul_nonneg hb (hw₂.1 i))
          · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              Finset.sum_add_distrib, ← Finset.mul_sum, hw₁.2.1, hw₂.2.1, mul_one]
            exact hab
          · intro i hi
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              hw₁.2.2 i hi, hw₂.2.2 i hi, mul_zero, add_zero]
        exact hConvSimp.linear_image L_geom

  have hVertImg : ∀ t : Fin K.n × Fin K.n × Fin K.n × Fin K.n,
      tetVertSet3 (mkT t) = K.pos '' (tetFinset t : Set (Fin K.n)) := by
    intro t
    ext x
    simp [mkT, tetVertSet3, tetFinset]
  have hTetHullEq : ∀ t : Fin K.n × Fin K.n × Fin K.n × Fin K.n,
      convexHull ℝ (tetVertSet3 (mkT t)) = K.geomMap '' simplexCarrier K.n (tetFinset t) := by
    intro t
    rw [hVertImg t, ← hSimpHull (tetFinset t)]
  have hM4 : (⋃ T ∈ tets, convexHull ℝ (tetVertSet3 T)) = W_half := by
    have hEqCarr : (⋃ T ∈ tets, convexHull ℝ (tetVertSet3 T)) = K.geomMap '' K.carrier := by
      ext x
      constructor
      · intro hx
        rcases Set.mem_iUnion₂.mp hx with ⟨T, hT, hxT⟩
        rw [htets_eq] at hT
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hT
        rw [hTetHullEq t] at hxT
        rcases hxT with ⟨w, hw, rfl⟩
        exact ⟨w, ⟨t, ht, hw⟩, rfl⟩
      · rintro ⟨w, ⟨t, ht, hw⟩, rfl⟩
        refine Set.mem_iUnion₂.mpr ⟨mkT t, ?_, ?_⟩
        · rw [htets_eq]
          exact List.mem_map_of_mem ht
        · rw [hTetHullEq t]
          exact ⟨w, hw, rfl⟩
    rw [hEqCarr, hK_carr, hUnion_W]
  have hM5 : ∀ T₁ ∈ tets, ∀ T₂ ∈ tets,
      convexHull ℝ (tetVertSet3 T₁) ∩ convexHull ℝ (tetVertSet3 T₂) =
        convexHull ℝ (tetVertSet3 T₁ ∩ tetVertSet3 T₂) := by
    intro T₁ hT₁ T₂ hT₂
    rw [htets_eq] at hT₁ hT₂
    obtain ⟨t₁, ht₁, rfl⟩ := List.mem_map.mp hT₁
    obtain ⟨t₂, ht₂, rfl⟩ := List.mem_map.mp hT₂
    apply Set.Subset.antisymm
    · rintro x ⟨hx₁, hx₂⟩
      rw [hTetHullEq t₁] at hx₁
      rw [hTetHullEq t₂] at hx₂
      rcases hx₁ with ⟨w₁, hw₁, rfl⟩
      rcases hx₂ with ⟨w₂, hw₂, hw_eq⟩
      have hw₁_carr : w₁ ∈ K.carrier := ⟨t₁, ht₁, hw₁⟩
      have hw₂_carr : w₂ ∈ K.carrier := ⟨t₂, ht₂, hw₂⟩
      have hw12 : w₁ = w₂ := hK_geomInj hw₁_carr hw₂_carr hw_eq.symm
      have hw₁_inter : w₁ ∈ simplexCarrier K.n (tetFinset t₁ ∩ tetFinset t₂) := by
        refine ⟨hw₁.1, hw₁.2.1, ?_⟩
        intro i hi_not
        rw [Finset.mem_inter, not_and_or] at hi_not
        rcases hi_not with hi1 | hi2
        · exact hw₁.2.2 i hi1
        · rw [hw12]
          exact hw₂.2.2 i hi2
      have hx_mem : K.geomMap w₁ ∈ K.geomMap '' simplexCarrier K.n (tetFinset t₁ ∩ tetFinset t₂) :=
        Set.mem_image_of_mem K.geomMap hw₁_inter
      rw [hSimpHull, Finset.coe_inter, Set.image_inter hInj_pos, ← hVertImg t₁, ← hVertImg t₂] at hx_mem
      exact hx_mem
    · intro x hx
      exact ⟨convexHull_mono Set.inter_subset_left hx, convexHull_mono Set.inter_subset_right hx⟩

  have hTetChamber : ∀ T ∈ tets, ∃ σ₃ ∈ chambers,
      arrBary planes 1 σ₃ ∈ tetVertSet3 T ∧
      convexHull ℝ (tetVertSet3 T) ⊆ arrClosedFace planes 1 σ₃ := by
    intro T hT
    rw [htets_eq] at hT
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hT
    have hs_mem : tetFinset t ∈ K.tets.map tetFinset := List.mem_map_of_mem ht
    obtain ⟨_, F, hF_mem, hF_img⟩ := (hK_flag (tetFinset t)).mp hs_mem
    have hF_spec : IsArrFlag4 planes 1 chambers F :=
      ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hF_mem).2
    rcases F with ⟨σ₀, σ₁, σ₂, σ₃⟩
    rcases hF_spec with ⟨hσ₀_real, hσ₁_real, hσ₂_real, hσ₃_ch,
      _hrk0, _hrk1, _hrk2, _hrk3, hle01, hle12, hle23⟩
    dsimp only at hF_img hσ₀_real hσ₁_real hσ₂_real hσ₃_ch hle01 hle12 hle23
    have hσ₃_real : σ₃ ∈ arrRealizable planes 1 := (hCh_sub σ₃ hσ₃_ch).1
    have hVertSet : tetVertSet3 (mkT t) =
        {arrBary planes 1 σ₀, arrBary planes 1 σ₁, arrBary planes 1 σ₂, arrBary planes 1 σ₃} := by
      have hpos_eq : K.pos = (arrBary planes 1) ∘ (arrVertOf planes 1 chambers) := by
        funext v; exact (hK_pos v).2
      rw [hVertImg t, hpos_eq, Set.image_comp, ← Finset.coe_image, hF_img]
      ext x
      simp
    have hBaryIn : ∀ σ ∈ arrRealizable planes 1, arrSignLe σ σ₃ →
        arrBary planes 1 σ ∈ arrClosedFace planes 1 σ₃ := by
      intro σ hσ hle
      apply (hC6 σ hσ σ₃ hσ₃_real).mpr hle
      rw [(hC10 σ hσ).2.2.2]
      exact subset_closure (hC10 σ hσ).2.2.1
    have hle13 : arrSignLe σ₁ σ₃ := hC2 σ₁ σ₂ σ₃ hle12 hle23
    have hle03 : arrSignLe σ₀ σ₃ := hC2 σ₀ σ₁ σ₃ hle01 hle13
    refine ⟨σ₃, hσ₃_ch, ?_, ?_⟩
    · rw [hVertSet]; simp
    · refine convexHull_min ?_ (hC7 σ₃ hσ₃_real).2.2.1
      rw [hVertSet]
      intro v hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact hBaryIn σ₀ hσ₀_real hle03
      · exact hBaryIn σ₁ hσ₁_real hle13
      · exact hBaryIn σ₂ hσ₂_real hle23
      · exact hBaryIn σ₃ hσ₃_real (hC1 σ₃)
  have hM3 : ∀ T ∈ tets, 0 < tetDet T ∧
      (∀ v ∈ tetVertSet3 T, 0 ≤ sgn * (v 2)) ∧
      (∃ v ∈ tetVertSet3 T, 0 < sgn * (v 2)) := by
    intro T hT
    have hDet : 0 < tetDet T := by
      rw [htets_eq] at hT
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hT
      exact hK_det t ht
    obtain ⟨σ₃, hσ₃_ch, hb3_mem, hHull_sub⟩ := hTetChamber T hT
    obtain ⟨_, hFace_W, hb3_pos, _⟩ := hCh_all σ₃ hσ₃_ch
    refine ⟨hDet, ?_, ⟨arrBary planes 1 σ₃, hb3_mem, hb3_pos⟩⟩
    intro v hv
    have hv_W : v ∈ W_half := hFace_W (hHull_sub (subset_convexHull ℝ _ hv))
    exact hv_W.2.1
  have hM6 : ∀ T ∈ tets, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn Φ₂₁ A (convexHull ℝ (tetVertSet3 T)) := by
    intro T hT
    obtain ⟨σ₃, hσ₃_ch, _, hHull_sub⟩ := hTetChamber T hT
    obtain ⟨_, _, _, ⟨A, hEqA⟩⟩ := hCh_all σ₃ hσ₃_ch
    exact ⟨A, hEqA.mono hHull_sub⟩
  exact ⟨hM1, hM2, hM3, hM4, hM5, hM6⟩


theorem chs_base_tri_geom_and_affinity : ∀ (planes : List (R3 × ℝ)) (C₂ C₂_rim C₂_sub : List (ℝ × ℝ))
      (ε₀ : ℝ) (cells_Φ : List PolyCell3) (Φ₂₁ : R3 → R3),
      jordanDisk2D C₂_rim ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} →
      IsCompact (jordanDisk2D C₂) →
      IsCompact (jordanDisk2D C₂_rim) →
      IsOpen (jordanInt2D C₂) →
      IsOpen (jordanInt2D C₂_rim) →
      jordanDisk2D C₂ ⊆ jordanInt2D C₂_rim →
      0 < ε₀ → ε₀ < 1 →
      (let B_col2 : Set (ℝ × ℝ) := jordanDisk2D C₂_rim \ jordanInt2D C₂
       let W_col2 : Set R3 := {x : R3 | (x 0, x 1) ∈ B_col2 ∧ |x 2| ≤ ε₀}
       let T₀ := chsBuildBaseT0 planes C₂ C₂_rim
       IsCompact B_col2 →
       IsPolyCellPartition W_col2 cells_Φ →
       (∀ H ∈ cells_Φ, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn Φ₂₁ A (polyCellSet H)) →
       HasCubeGridPlanes planes 1 1 →
       (∀ p ∈ cells_Φ.flatten, p.1 ≠ 0 → p ∈ planes) →
       ArrPosetDiamondAndCarrierSpec planes 1 1 →
       ChsPolySubdivAndTrapSpec planes C₂ C₂_rim C₂_sub →
       T₀ ≠ [] ∧
       T₀.Nodup ∧
       (∀ Δ ∈ T₀, 0 < det2D (Δ.2.1 - Δ.1) (Δ.2.2 - Δ.1)) ∧
       List.Pairwise (fun Δ₁ Δ₂ => Disjoint (triInt2D Δ₁) (triInt2D Δ₂)) T₀ ∧
       (⋃ Δ ∈ T₀, triHull2D Δ) = B_col2 ∧
       (∀ Δ₁ ∈ T₀, ∀ Δ₂ ∈ T₀,
         triHull2D Δ₁ ∩ triHull2D Δ₂ = convexHull ℝ (tri2Verts Δ₁ ∩ tri2Verts Δ₂)) ∧
       (∀ Δ ∈ T₀, ∃ A : R3 →ᵃ[ℝ] R3,
         ∀ q ∈ triHull2D Δ, Φ₂₁ (mkCubePt q 0) = A (mkCubePt q 0))) :=
by
  classical
  intro planes C₂ C₂_rim C₂_sub ε₀ cells_Φ Φ₂₁
    hRim_sub hComp_C2 hComp_rim hOpen_C2 hOpen_rim
    _hC2_sub_rim hε₀ hε₀_lt1 B_col2 W_col2 T₀
    hComp_Bcol2 hPart_Φ hAff_Φ hGrid hCells_Φ_sub hArr hTrap
  rcases hArr with ⟨hC1, hC2, _hC3, hC4, _hC5, hC6, hC7, _hC8, hC9,
    hC10, _hC11, _hC12, _hC13, _hC14, hC15, _hC16, _hC17, _hC18, _hC19, _hC20, hC21⟩
  rcases hTrap with ⟨hU_ne, hU_open, hU_clos, _hB1, _hB2, _hB3, hTrap7, _hTrap8, _hTrap9⟩
  let U_ann : Set (ℝ × ℝ) := jordanInt2D C₂_rim \ jordanDisk2D C₂
  have hU_sub_Bcol2 : U_ann ⊆ B_col2 :=
    fun _ hq => ⟨Or.inr hq.1, fun h => hq.2 (Or.inr h)⟩
  have hInnerR3 : ∀ a b : R3, inner ℝ a b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
    intro a b
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have hz0_mem : (BraidClosure.mkR3 0 0 1, (0 : ℝ)) ∈ planes := by
    apply hGrid.2.2.2
    unfold arrGridPlanes
    rw [show List.finRange 3 = [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩] from rfl,
        show List.range (2 * 1 + 1) = [0, 1, 2] from rfl]
    simp [arrAxisVec]
  obtain ⟨idx_z0, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hz0_mem
  let i_z0 : Fin planes.length := ⟨idx_z0, hidx_lt⟩
  have hi_z0 : planes[i_z0.val]'i_z0.isLt = (BraidClosure.mkR3 0 0 1, (0 : ℝ)) := hidx_eq
  have hInner_z0 : ∀ x : R3, inner ℝ (BraidClosure.mkR3 0 0 1) x = x 2 := by
    intro x
    rw [hInnerR3]
    simp [BraidClosure.mkR3]
  have hPtSign_z0_eq1 : ∀ x : R3, arrPtSign planes x i_z0 = 1 ↔ x 2 = 0 := by
    intro x
    unfold arrPtSign
    rw [hi_z0]
    dsimp only
    rw [hInner_z0]
    constructor
    · intro h
      split_ifs at h with hlt heq
      · exact absurd h (by decide)
      · exact heq
      · exact absurd h (by decide)
    · intro hx2
      simp [hx2]
  have hPtSign_z0_eq2 : ∀ x : R3, arrPtSign planes x i_z0 = 2 ↔ 0 < x 2 := by
    intro x
    unfold arrPtSign
    rw [hi_z0]
    dsimp only
    rw [hInner_z0]
    constructor
    · intro h
      split_ifs at h with hlt heq
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · have hge : 0 ≤ x 2 := not_lt.mp hlt
        exact lt_of_le_of_ne hge (Ne.symm heq)
    · intro hx2
      have hnotlt : ¬ (x 2 < 0) := by linarith
      have hne0 : x 2 ≠ 0 := by linarith
      simp [hnotlt, hne0]
  have hBary_z0_iff : ∀ τ ∈ arrRealizable planes 1,
      τ i_z0 = 1 ↔ (arrBary planes 1 τ) 2 = 0 := by
    intro τ hτ
    have hb_rel := (hC10 τ hτ).2.2.1
    rw [← hPtSign_z0_eq1 (arrBary planes 1 τ), hb_rel.2]
  have hBary_zpos_iff : ∀ τ ∈ arrRealizable planes 1,
      τ i_z0 = 2 ↔ 0 < (arrBary planes 1 τ) 2 := by
    intro τ hτ
    have hb_rel := (hC10 τ hτ).2.2.1
    rw [← hPtSign_z0_eq2 (arrBary planes 1 τ), hb_rel.2]
  have hDown_z0 : ∀ σ ∈ arrRealizable planes 1, ∀ τ ∈ arrRealizable planes 1,
      arrSignLe σ τ → (arrBary planes 1 τ) 2 = 0 → (arrBary planes 1 σ) 2 = 0 := by
    intro σ hσ τ hτ hle hτ0
    have hτ1 : τ i_z0 = 1 := (hBary_z0_iff τ hτ).mpr hτ0
    have hσ1 : σ i_z0 = 1 := by
      rcases hle i_z0 with heq | h1
      · rw [heq, hτ1]
      · exact h1
    exact (hBary_z0_iff σ hσ).mp hσ1
  have hMkCube_id : ∀ x : R3, x 2 = 0 → mkCubePt (x 0, x 1) 0 = x := by
    intro x hx2
    ext j
    fin_cases j
    · simp [mkCubePt, BraidClosure.mkR3]
    · simp [mkCubePt, BraidClosure.mkR3]
    · simpa [mkCubePt, BraidClosure.mkR3] using hx2.symm
  let ι_XY : (ℝ × ℝ) →ₗ[ℝ] R3 := {
    toFun := fun q => mkCubePt q 0
    map_add' := fun p q => by
      ext j; fin_cases j <;> simp [mkCubePt, BraidClosure.mkR3]
    map_smul' := fun r q => by
      ext j; fin_cases j <;> simp [mkCubePt, BraidClosure.mkR3]
  }
  let π_XY_lin : R3 →ₗ[ℝ] (ℝ × ℝ) := {
    toFun := fun x => (x 0, x 1)
    map_add' := fun x y => by ext <;> simp
    map_smul' := fun r x => by ext <;> simp
  }
  let ℓ_z : R3 →ₗ[ℝ] ℝ := {
    toFun := fun x => x 2
    map_add' := fun x y => by simp
    map_smul' := fun r x => by simp
  }
  let P_XY : Submodule ℝ R3 := LinearMap.ker ℓ_z
  have hFinrank_PXY : Module.finrank ℝ ↥P_XY = 2 := by
    have hRangeTop : LinearMap.range ℓ_z = ⊤ := by
      rw [eq_top_iff]
      intro r _
      refine ⟨BraidClosure.mkR3 0 0 r, ?_⟩
      change (BraidClosure.mkR3 0 0 r) 2 = r
      simp [BraidClosure.mkR3]
    have hRankRange : Module.finrank ℝ ↥(LinearMap.range ℓ_z) = 1 := by
      rw [hRangeTop, finrank_top, Module.finrank_self]
    have hSum := LinearMap.finrank_range_add_finrank_ker ℓ_z
    have hR3 : Module.finrank ℝ R3 = 3 := by
      simpa using (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
    change Module.finrank ℝ ↥(LinearMap.range ℓ_z) + Module.finrank ℝ ↥P_XY = Module.finrank ℝ R3 at hSum
    omega
  have hSubmod_le_PXY : ∀ τ : ArrSign planes.length,
      τ i_z0 = 1 → arrDirSubmod planes τ ≤ P_XY := by
    intro τ hτ1 v hv
    have hz : inner ℝ (planes[i_z0.val]'i_z0.isLt).1 v = 0 := hv i_z0 hτ1
    rw [hi_z0] at hz
    dsimp only at hz
    rw [hInner_z0] at hz
    exact hz
  have hFace2_normals : ∀ τ ∈ arrRealizable planes 1,
      arrRank planes τ = 2 → (arrBary planes 1 τ) 2 = 0 →
      ∀ i : Fin planes.length, τ i = 1 →
        (planes[i.val]'i.isLt).1 0 = 0 ∧
        (planes[i.val]'i.isLt).1 1 = 0 ∧
        (planes[i.val]'i.isLt).1 2 ≠ 0 := by
    intro τ hτ hrk hb0 i hi1
    have hτ_z0 : τ i_z0 = 1 := (hBary_z0_iff τ hτ).mpr hb0
    have hEqP : arrDirSubmod planes τ = P_XY := by
      apply Submodule.eq_of_le_of_finrank_eq (hSubmod_le_PXY τ hτ_z0)
      change arrRank planes τ = Module.finrank ℝ ↥P_XY
      rw [hrk, hFinrank_PXY]
    have he0_P : BraidClosure.mkR3 1 0 0 ∈ P_XY := by
      change (BraidClosure.mkR3 1 0 0) 2 = 0
      simp [BraidClosure.mkR3]
    have he1_P : BraidClosure.mkR3 0 1 0 ∈ P_XY := by
      change (BraidClosure.mkR3 0 1 0) 2 = 0
      simp [BraidClosure.mkR3]
    rw [← hEqP] at he0_P he1_P
    have hn0 : (planes[i.val]'i.isLt).1 0 = 0 := by
      have h := he0_P i hi1
      rw [hInnerR3] at h
      simp [BraidClosure.mkR3] at h
      exact h
    have hn1 : (planes[i.val]'i.isLt).1 1 = 0 := by
      have h := he1_P i hi1
      rw [hInnerR3] at h
      simp [BraidClosure.mkR3] at h
      exact h
    have hn_ne : (planes[i.val]'i.isLt).1 ≠ 0 :=
      hGrid.2.2.1 (planes[i.val]'i.isLt) (List.getElem_mem _)
    have hn2 : (planes[i.val]'i.isLt).1 2 ≠ 0 := by
      intro h2
      apply hn_ne
      ext j
      fin_cases j
      · simpa using hn0
      · simpa using hn1
      · simpa using h2
    exact ⟨hn0, hn1, hn2⟩
  have hMkTri_verts : ∀ f : ArrSign planes.length × ArrSign planes.length × ArrSign planes.length,
      tri2Verts (chsMkTri2 planes f) =
        {((arrBary planes 1 f.1) 0, (arrBary planes 1 f.1) 1),
         ((arrBary planes 1 f.2.1) 0, (arrBary planes 1 f.2.1) 1),
         ((arrBary planes 1 f.2.2) 0, (arrBary planes 1 f.2.2) 1)} := by
    intro f
    unfold chsMkTri2
    dsimp only
    split_ifs
    · rfl
    · ext p
      simp only [tri2Verts, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
  have hFlag_lift_verts : ∀ f ∈ chsBaseFlags2 planes C₂ C₂_rim,
      (fun p => mkCubePt p 0) '' tri2Verts (chsMkTri2 planes f) =
        {arrBary planes 1 f.1, arrBary planes 1 f.2.1, arrBary planes 1 f.2.2} := by
    intro f hf
    have hf' : IsChsBaseFlag2 planes C₂ C₂_rim f :=
      ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hf).2
    rcases hf' with ⟨hf0, hf1, hf2_base, _, _, hle01, hle12⟩
    have hf2_filt := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hf2_base
    have hf2_real : f.2.2 ∈ arrRealizable planes 1 := hf2_filt.1
    have hb2_z0 : (arrBary planes 1 f.2.2) 2 = 0 := hf2_filt.2.2.1
    have hb1_z0 : (arrBary planes 1 f.2.1) 2 = 0 := hDown_z0 f.2.1 hf1 f.2.2 hf2_real hle12 hb2_z0
    have hb0_z0 : (arrBary planes 1 f.1) 2 = 0 := hDown_z0 f.1 hf0 f.2.1 hf1 hle01 hb1_z0
    rw [hMkTri_verts f]
    simp only [Set.image_insert_eq, Set.image_singleton,
      hMkCube_id _ hb0_z0, hMkCube_id _ hb1_z0, hMkCube_id _ hb2_z0]
  have hRelInt_sub_closed : ∀ τ ∈ arrRealizable planes 1,
      arrRelInt planes 1 τ ⊆ arrClosedFace planes 1 τ := by
    intro τ hτ
    rw [(hC10 τ hτ).2.2.2]
    exact subset_closure
  have hHull_in_closed : ∀ f ∈ chsBaseFlags2 planes C₂ C₂_rim,
      ∀ q ∈ triHull2D (chsMkTri2 planes f),
        mkCubePt q 0 ∈ arrClosedFace planes 1 f.2.2 := by
    intro f hf q hq
    have hf' : IsChsBaseFlag2 planes C₂ C₂_rim f :=
      ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hf).2
    rcases hf' with ⟨hf0, hf1, hf2_base, _, _, hle01, hle12⟩
    have hf2_real : f.2.2 ∈ arrRealizable planes 1 :=
      ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hf2_base).1
    have hle02 : arrSignLe f.1 f.2.2 := hC2 f.1 f.2.1 f.2.2 hle01 hle12
    have hb0_in : arrBary planes 1 f.1 ∈ arrClosedFace planes 1 f.2.2 :=
      (hC6 f.1 hf0 f.2.2 hf2_real).mpr hle02
        (hRelInt_sub_closed f.1 hf0 (hC10 f.1 hf0).2.2.1)
    have hb1_in : arrBary planes 1 f.2.1 ∈ arrClosedFace planes 1 f.2.2 :=
      (hC6 f.2.1 hf1 f.2.2 hf2_real).mpr hle12
        (hRelInt_sub_closed f.2.1 hf1 (hC10 f.2.1 hf1).2.2.1)
    have hb2_in : arrBary planes 1 f.2.2 ∈ arrClosedFace planes 1 f.2.2 :=
      hRelInt_sub_closed f.2.2 hf2_real (hC10 f.2.2 hf2_real).2.2.1
    have hImg : ι_XY q ∈ ι_XY '' convexHull ℝ (tri2Verts (chsMkTri2 planes f)) :=
      Set.mem_image_of_mem ι_XY hq
    rw [LinearMap.image_convexHull] at hImg
    have hSetEq : (⇑ι_XY) '' tri2Verts (chsMkTri2 planes f) =
        {arrBary planes 1 f.1, arrBary planes 1 f.2.1, arrBary planes 1 f.2.2} :=
      hFlag_lift_verts f hf
    rw [hSetEq] at hImg
    refine convexHull_min ?_ (hC7 f.2.2 hf2_real).2.2.1 hImg
    intro x hx
    rcases hx with rfl | rfl | rfl
    · exact hb0_in
    · exact hb1_in
    · exact hb2_in
  have hFlag_inj_verts : ∀ f ∈ chsBaseFlags2 planes C₂ C₂_rim,
      ∀ f' ∈ chsBaseFlags2 planes C₂ C₂_rim,
        tri2Verts (chsMkTri2 planes f) = tri2Verts (chsMkTri2 planes f') → f = f' := by
    intro f hf f' hf' hEqV
    have hf_spec : IsChsBaseFlag2 planes C₂ C₂_rim f :=
      ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hf).2
    have hf'_spec : IsChsBaseFlag2 planes C₂ C₂_rim f' :=
      ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hf').2
    rcases hf_spec with ⟨hf0, hf1, hf2_b, hrk0, hrk1, _, _⟩
    rcases hf'_spec with ⟨hf'0, hf'1, hf'2_b, hrk'0, hrk'1, _, _⟩
    have hf2_filt := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hf2_b
    have hf'2_filt := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hf'2_b
    have hf2 : f.2.2 ∈ arrRealizable planes 1 := hf2_filt.1
    have hf'2 : f'.2.2 ∈ arrRealizable planes 1 := hf'2_filt.1
    have hrk2 : arrRank planes f.2.2 = 2 := hf2_filt.2.1
    have hrk'2 : arrRank planes f'.2.2 = 2 := hf'2_filt.2.1
    have hLiftEq : ({arrBary planes 1 f.1, arrBary planes 1 f.2.1, arrBary planes 1 f.2.2} : Set R3) =
        {arrBary planes 1 f'.1, arrBary planes 1 f'.2.1, arrBary planes 1 f'.2.2} := by
      rw [← hFlag_lift_verts f hf, ← hFlag_lift_verts f' hf', hEqV]
    have hSignEq : ({f.1, f.2.1, f.2.2} : Set (ArrSign planes.length)) =
        {f'.1, f'.2.1, f'.2.2} := by
      have hImg := congrArg (Set.image (arrPtSign planes)) hLiftEq
      simpa only [Set.image_insert_eq, Set.image_singleton,
        (hC10 f.1 hf0).2.2.1.2, (hC10 f.2.1 hf1).2.2.1.2, (hC10 f.2.2 hf2).2.2.1.2,
        (hC10 f'.1 hf'0).2.2.1.2, (hC10 f'.2.1 hf'1).2.2.1.2, (hC10 f'.2.2 hf'2).2.2.1.2] using hImg
    have h0_mem : f.1 ∈ ({f'.1, f'.2.1, f'.2.2} : Set (ArrSign planes.length)) := by
      rw [← hSignEq]; simp
    have h1_mem : f.2.1 ∈ ({f'.1, f'.2.1, f'.2.2} : Set (ArrSign planes.length)) := by
      rw [← hSignEq]; simp
    have h2_mem : f.2.2 ∈ ({f'.1, f'.2.1, f'.2.2} : Set (ArrSign planes.length)) := by
      rw [← hSignEq]; simp
    have h0_eq : f.1 = f'.1 := by
      rcases h0_mem with h | h | h
      · exact h
      · exfalso; have hr := congrArg (arrRank planes) h; omega
      · exfalso; have hr := congrArg (arrRank planes) h; omega
    have h1_eq : f.2.1 = f'.2.1 := by
      rcases h1_mem with h | h | h
      · exfalso; have hr := congrArg (arrRank planes) h; omega
      · exact h
      · exfalso; have hr := congrArg (arrRank planes) h; omega
    have h2_eq : f.2.2 = f'.2.2 := by
      rcases h2_mem with h | h | h
      · exfalso; have hr := congrArg (arrRank planes) h; omega
      · exfalso; have hr := congrArg (arrRank planes) h; omega
      · exact h
    exact Prod.ext h0_eq (Prod.ext h1_eq h2_eq)
  have hB5 : T₀.Nodup := by
    refine List.Nodup.map_on ?_ (chsBaseFlags2 planes C₂ C₂_rim).nodup_toList
    intro f hf f' hf' hEq
    exact hFlag_inj_verts f (Finset.mem_toList.mp hf) f' (Finset.mem_toList.mp hf')
      (congrArg tri2Verts hEq)
  have hVertInj : ∀ Δ₁ ∈ T₀, ∀ Δ₂ ∈ T₀, tri2Verts Δ₁ = tri2Verts Δ₂ → Δ₁ = Δ₂ := by
    intro Δ₁ hΔ₁ Δ₂ hΔ₂ hEqV
    obtain ⟨f₁, hf₁, rfl⟩ := List.mem_map.mp hΔ₁
    obtain ⟨f₂, hf₂, rfl⟩ := List.mem_map.mp hΔ₂
    have hfEq := hFlag_inj_verts f₁ (Finset.mem_toList.mp hf₁) f₂ (Finset.mem_toList.mp hf₂) hEqV
    rw [hfEq]
  have hCont_πXY : Continuous (fun x : R3 => (x 0, x 1)) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).prodMk
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1)
  have hEdgeCompl : ∀ Q : List (ℝ × ℝ),
      (polyEdgeSet2D Q)ᶜ = jordanInt2D Q ∪ (jordanDisk2D Q)ᶜ ∧
      Disjoint (jordanInt2D Q) (jordanDisk2D Q)ᶜ := by
    intro Q
    refine ⟨?_, Set.disjoint_left.mpr fun p hpI hpNotD => hpNotD (Or.inr hpI)⟩
    ext p
    simp only [Set.mem_compl_iff, Set.mem_union]
    constructor
    · intro hpNotE
      by_cases hpI : p ∈ jordanInt2D Q
      · exact Or.inl hpI
      · right
        rintro (hE | hI)
        · exact hpNotE hE
        · exact hpI hI
    · rintro (hpI | hpNotD)
      · exact hpI.1
      · exact fun hE => hpNotD (Or.inl hE)
  have hTrapFace2 : ∀ τ₂ ∈ arrRealizable planes 1,
      arrRank planes τ₂ = 2 →
      (arrBary planes 1 τ₂) 2 = 0 →
      (∃ x₀ ∈ arrRelInt planes 1 τ₂, (x₀ 0, x₀ 1) ∈ U_ann) →
      τ₂ ∈ chsBaseFaces2 planes C₂ C₂_rim ∧
      ∀ y ∈ arrClosedFace planes 1 τ₂, (y 0, y 1) ∈ B_col2 := by
    intro τ₂ hτ₂ hrk2 hb2_0 ⟨x₀, hx₀_rel, hx₀_U⟩
    let S : Set (ℝ × ℝ) := (fun x : R3 => (x 0, x 1)) '' arrRelInt planes 1 τ₂
    have hPreS : IsPreconnected S :=
      ((hC7 τ₂ hτ₂).2.2.2).isPreconnected.image _ hCont_πXY.continuousOn
    have hNoEdge : ∀ Q ∈ ([C₂, C₂_rim] : List (List (ℝ × ℝ))), S ⊆ (polyEdgeSet2D Q)ᶜ := by
      rintro Q hQ _ ⟨x, hx, rfl⟩ hEdge
      have hle1 := (hTrap7 Q hQ τ₂ hτ₂ ⟨x, hx, hEdge⟩).2 hb2_0
      omega
    have hS_rim : S ⊆ jordanInt2D C₂_rim := by
      have hSub : S ⊆ jordanInt2D C₂_rim ∪ (jordanDisk2D C₂_rim)ᶜ := by
        rw [← (hEdgeCompl C₂_rim).1]
        exact hNoEdge C₂_rim (by simp)
      exact hPreS.subset_left_of_subset_union hOpen_rim hComp_rim.isClosed.isOpen_compl
        (hEdgeCompl C₂_rim).2 hSub ⟨(x₀ 0, x₀ 1), Set.mem_image_of_mem _ hx₀_rel, hx₀_U.1⟩
    have hS_C2 : S ⊆ (jordanDisk2D C₂)ᶜ := by
      have hSub : S ⊆ (jordanDisk2D C₂)ᶜ ∪ jordanInt2D C₂ := by
        rw [Set.union_comm, ← (hEdgeCompl C₂).1]
        exact hNoEdge C₂ (by simp)
      exact hPreS.subset_left_of_subset_union hComp_C2.isClosed.isOpen_compl hOpen_C2
        (hEdgeCompl C₂).2.symm hSub ⟨(x₀ 0, x₀ 1), Set.mem_image_of_mem _ hx₀_rel, hx₀_U.2⟩
    have hS_U : S ⊆ U_ann := fun q hq => ⟨hS_rim hq, hS_C2 hq⟩
    have hb2_U : ((arrBary planes 1 τ₂) 0, (arrBary planes 1 τ₂) 1) ∈ U_ann :=
      hS_U (Set.mem_image_of_mem _ (hC10 τ₂ hτ₂).2.2.1)
    have hτ₂_base : τ₂ ∈ chsBaseFaces2 planes C₂ C₂_rim :=
      (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hτ₂, hrk2, hb2_0, hb2_U⟩
    refine ⟨hτ₂_base, ?_⟩
    have hRel_pre : arrRelInt planes 1 τ₂ ⊆ (fun y : R3 => (y 0, y 1)) ⁻¹' B_col2 := by
      intro x hx
      exact hU_sub_Bcol2 (hS_U (Set.mem_image_of_mem _ hx))
    have hClosed_pre : IsClosed ((fun y : R3 => (y 0, y 1)) ⁻¹' B_col2) :=
      hComp_Bcol2.isClosed.preimage hCont_πXY
    have hClos_sub : arrClosedFace planes 1 τ₂ ⊆ (fun y : R3 => (y 0, y 1)) ⁻¹' B_col2 := by
      rw [(hC10 τ₂ hτ₂).2.2.2]
      exact closure_minimal hRel_pre hClosed_pre
    intro y hy
    exact hClos_sub hy
  have hAvoid2D : ∀ (L : List ((ℝ × ℝ) × ℝ)), (∀ l ∈ L, l.1 ≠ (0, 0)) →
      ∀ (y : ℝ × ℝ) (r : ℝ), 0 < r →
        ∃ q : ℝ × ℝ, dist q y < r ∧ ∀ l ∈ L, l.1.1 * q.1 + l.1.2 * q.2 ≠ l.2 := by
    intro L
    induction L with
    | nil =>
      intro _ y r hr
      exact ⟨y, by simpa using hr, fun _ h => False.elim (List.not_mem_nil h)⟩
    | cons hd tl ih =>
      intro hL_ne y r hr
      let d := hd.1
      let c := hd.2
      have hd_ne : d ≠ (0, 0) := hL_ne hd List.mem_cons_self
      have htl_ne : ∀ l ∈ tl, l.1 ≠ (0, 0) :=
        fun l hl => hL_ne l (List.mem_cons_of_mem _ hl)
      let M : ℝ := |d.1| + |d.2| + 1
      have hM_pos : 0 < M := by
        dsimp only [M]
        linarith [abs_nonneg d.1, abs_nonneg d.2]
      have hM_ne : M ≠ 0 := ne_of_gt hM_pos
      have hLip : ∀ (a b : ℝ × ℝ) (ρ : ℝ), 0 < ρ → dist a b < ρ →
          |(d.1 * a.1 + d.2 * a.2) - (d.1 * b.1 + d.2 * b.2)| < M * ρ := by
        intro a b ρ hρ hdist
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hdist
        have ha1 : |a.1 - b.1| < ρ := lt_of_le_of_lt (le_max_left _ _) hdist
        have ha2 : |a.2 - b.2| < ρ := lt_of_le_of_lt (le_max_right _ _) hdist
        have hEq : (d.1 * a.1 + d.2 * a.2) - (d.1 * b.1 + d.2 * b.2) =
            d.1 * (a.1 - b.1) + d.2 * (a.2 - b.2) := by ring
        rw [hEq]
        calc |d.1 * (a.1 - b.1) + d.2 * (a.2 - b.2)|
            ≤ |d.1 * (a.1 - b.1)| + |d.2 * (a.2 - b.2)| := abs_add_le _ _
          _ = |d.1| * |a.1 - b.1| + |d.2| * |a.2 - b.2| := by rw [abs_mul, abs_mul]
          _ ≤ |d.1| * ρ + |d.2| * ρ :=
              add_le_add
                (mul_le_mul_of_nonneg_left (le_of_lt ha1) (abs_nonneg _))
                (mul_le_mul_of_nonneg_left (le_of_lt ha2) (abs_nonneg _))
          _ < (|d.1| + |d.2| + 1) * ρ := by linarith
      by_cases hy_ne : d.1 * y.1 + d.2 * y.2 ≠ c
      · let gap : ℝ := |d.1 * y.1 + d.2 * y.2 - c|
        have hgap : 0 < gap := abs_pos.mpr (sub_ne_zero.mpr hy_ne)
        let ρ : ℝ := min r (gap / M)
        have hρ : 0 < ρ := lt_min hr (div_pos hgap hM_pos)
        obtain ⟨q, hq_dist, hq_tl⟩ := ih htl_ne y ρ hρ
        refine ⟨q, lt_of_lt_of_le hq_dist (min_le_left _ _), ?_⟩
        intro l hl
        rcases List.mem_cons.mp hl with rfl | htl
        · intro hqc
          have hdiff := hLip q y ρ hρ hq_dist
          have hle : M * ρ ≤ gap := by
            calc M * ρ ≤ M * (gap / M) :=
                  mul_le_mul_of_nonneg_left (min_le_right _ _) (le_of_lt hM_pos)
              _ = gap := mul_div_cancel₀ gap hM_ne
          have hEqGap : |(d.1 * q.1 + d.2 * q.2) - (d.1 * y.1 + d.2 * y.2)| = gap := by
            change |(d.1 * q.1 + d.2 * q.2) - (d.1 * y.1 + d.2 * y.2)| =
              |(d.1 * y.1 + d.2 * y.2) - c|
            rw [hqc, abs_sub_comm]
          linarith
        · exact hq_tl l htl
      · push_neg at hy_ne
        have hd_sq : 0 < d.1 ^ 2 + d.2 ^ 2 := by
          by_contra hle
          push_neg at hle
          have hd1 : d.1 = 0 := by nlinarith [sq_nonneg d.1, sq_nonneg d.2]
          have hd2 : d.2 = 0 := by nlinarith [sq_nonneg d.1, sq_nonneg d.2]
          exact hd_ne (Prod.ext hd1 hd2)
        let μ : ℝ := r / (2 * M)
        have hμ_pos : 0 < μ := div_pos hr (by linarith)
        have hμM : μ * M = r / 2 := by
          dsimp only [μ]
          calc (r / (2 * M)) * M = (r / 2) * (M / M) := by ring
            _ = r / 2 := by rw [div_self hM_ne, mul_one]
        let y₁ : ℝ × ℝ := (y.1 + μ * d.1, y.2 + μ * d.2)
        have hy₁_dist : dist y₁ y ≤ r / 2 := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          have h1 : |y₁.1 - y.1| ≤ r / 2 := by
            change |(y.1 + μ * d.1) - y.1| ≤ r / 2
            rw [add_sub_cancel_left, abs_mul, abs_of_pos hμ_pos]
            calc μ * |d.1| ≤ μ * M := by
                  apply mul_le_mul_of_nonneg_left _ (le_of_lt hμ_pos)
                  dsimp only [M]
                  linarith [abs_nonneg d.2]
              _ = r / 2 := hμM
          have h2 : |y₁.2 - y.2| ≤ r / 2 := by
            change |(y.2 + μ * d.2) - y.2| ≤ r / 2
            rw [add_sub_cancel_left, abs_mul, abs_of_pos hμ_pos]
            calc μ * |d.2| ≤ μ * M := by
                  apply mul_le_mul_of_nonneg_left _ (le_of_lt hμ_pos)
                  dsimp only [M]
                  linarith [abs_nonneg d.1]
              _ = r / 2 := hμM
          exact max_le h1 h2
        let gap₁ : ℝ := μ * (d.1 ^ 2 + d.2 ^ 2)
        have hgap₁ : 0 < gap₁ := mul_pos hμ_pos hd_sq
        have hy₁_val : d.1 * y₁.1 + d.2 * y₁.2 - c = gap₁ := by
          dsimp only [y₁, gap₁]
          linear_combination hy_ne
        let ρ : ℝ := min (r / 3) (gap₁ / M)
        have hρ : 0 < ρ := lt_min (by linarith) (div_pos hgap₁ hM_pos)
        obtain ⟨q, hq_dist, hq_tl⟩ := ih htl_ne y₁ ρ hρ
        have hq_y : dist q y < r := by
          have hlt3 : dist q y₁ < r / 3 := lt_of_lt_of_le hq_dist (min_le_left _ _)
          linarith [dist_triangle q y₁ y]
        refine ⟨q, hq_y, ?_⟩
        intro l hl
        rcases List.mem_cons.mp hl with rfl | htl
        · intro hqc
          have hdiff := hLip q y₁ ρ hρ hq_dist
          have hle : M * ρ ≤ gap₁ := by
            calc M * ρ ≤ M * (gap₁ / M) :=
                  mul_le_mul_of_nonneg_left (min_le_right _ _) (le_of_lt hM_pos)
              _ = gap₁ := mul_div_cancel₀ gap₁ hM_ne
          have hEqGap : |(d.1 * q.1 + d.2 * q.2) - (d.1 * y₁.1 + d.2 * y₁.2)| = gap₁ := by
            change |(d.1 * q.1 + d.2 * q.2) - (d.1 * y₁.1 + d.2 * y₁.2)| = gap₁
            rw [hqc, abs_sub_comm, hy₁_val, abs_of_pos hgap₁]
          linarith
        · exact hq_tl l htl
  let lines2D : List ((ℝ × ℝ) × ℝ) :=
    (planes.filter (fun p => decide ((p.1 0, p.1 1) ≠ (0, 0)))).map
      (fun p => ((p.1 0, p.1 1), p.2))
  have hLines2D_ne : ∀ l ∈ lines2D, l.1 ≠ (0, 0) := by
    intro l hl
    rcases List.mem_map.mp hl with ⟨p, hp_filt, rfl⟩
    exact of_decide_eq_true (List.mem_filter.mp hp_filt).2
  have hDenseBase2 : ∀ q₀ ∈ U_ann, ∀ ε : ℝ, 0 < ε →
      ∃ (q : ℝ × ℝ) (τ₂ : ArrSign planes.length),
        dist q₀ q < ε ∧
        τ₂ ∈ chsBaseFaces2 planes C₂ C₂_rim ∧
        mkCubePt q 0 ∈ arrClosedFace planes 1 τ₂ := by
    intro q₀ hq₀ ε hε
    obtain ⟨r₁, hr₁_pos, hBall_sub⟩ := Metric.isOpen_iff.mp hU_open q₀ hq₀
    obtain ⟨q, hq_dist, hq_avoid⟩ := hAvoid2D lines2D hLines2D_ne q₀ (min ε r₁) (lt_min hε hr₁_pos)
    have hq_U : q ∈ U_ann := hBall_sub (lt_of_lt_of_le hq_dist (min_le_right _ _))
    have hq_sq : |q.1| < 1 ∧ |q.2| < 1 := hRim_sub (Or.inr hq_U.1)
    let x : R3 := mkCubePt q 0
    have hx_cube : x ∈ closedCube3 1 := by
      intro j
      fin_cases j
      · change |q.1| ≤ 1; exact le_of_lt hq_sq.1
      · change |q.2| ≤ 1; exact le_of_lt hq_sq.2
      · change |(0 : ℝ)| ≤ 1; norm_num
    let τ₂ : ArrSign planes.length := arrPtSign planes x
    obtain ⟨hτ₂_real, hx_rel⟩ := hC4 x hx_cube
    have hx_z0 : x 2 = 0 := by simp [x, mkCubePt, BraidClosure.mkR3]
    have hτ₂_z0 : τ₂ i_z0 = 1 := (hPtSign_z0_eq1 x).mpr hx_z0
    have hb2_z0 : (arrBary planes 1 τ₂) 2 = 0 := (hBary_z0_iff τ₂ hτ₂_real).mp hτ₂_z0
    have hEqP : arrDirSubmod planes τ₂ = P_XY := by
      apply le_antisymm (hSubmod_le_PXY τ₂ hτ₂_z0)
      intro v hv i hi1
      have hv_z0 : v 2 = 0 := hv
      have hSign_i : arrPtSign planes x i = 1 := by
        rw [hx_rel.2]; exact hi1
      have hDot_eq : inner ℝ (planes[i.val]'i.isLt).1 x = (planes[i.val]'i.isLt).2 := by
        unfold arrPtSign at hSign_i
        dsimp only at hSign_i
        split_ifs at hSign_i with hlt heq
        · exact absurd hSign_i (by decide)
        · exact heq
        · exact absurd hSign_i (by decide)
      have hxy_zero : ((planes[i.val]'i.isLt).1 0, (planes[i.val]'i.isLt).1 1) = (0, 0) := by
        by_contra hne
        have hp_filt : planes[i.val]'i.isLt ∈
            planes.filter (fun p => decide ((p.1 0, p.1 1) ≠ (0, 0))) :=
          List.mem_filter.mpr ⟨List.getElem_mem _, decide_eq_true hne⟩
        have hl_mem : (((planes[i.val]'i.isLt).1 0, (planes[i.val]'i.isLt).1 1),
            (planes[i.val]'i.isLt).2) ∈ lines2D :=
          List.mem_map.mpr ⟨planes[i.val]'i.isLt, hp_filt, rfl⟩
        apply hq_avoid _ hl_mem
        have hDot_q : inner ℝ (planes[i.val]'i.isLt).1 x =
            (planes[i.val]'i.isLt).1 0 * q.1 + (planes[i.val]'i.isLt).1 1 * q.2 := by
          rw [hInnerR3]
          simp [x, mkCubePt, BraidClosure.mkR3]
        linarith
      have hp0 : (planes[i.val]'i.isLt).1 0 = 0 := congrArg Prod.fst hxy_zero
      have hp1 : (planes[i.val]'i.isLt).1 1 = 0 := congrArg Prod.snd hxy_zero
      rw [hInnerR3, hp0, hp1, hv_z0]
      ring
    have hrk2 : arrRank planes τ₂ = 2 := by
      change Module.finrank ℝ ↥(arrDirSubmod planes τ₂) = 2
      rw [hEqP, hFinrank_PXY]
    have hx_xy : (x 0, x 1) = q := by
      ext <;> simp [x, mkCubePt, BraidClosure.mkR3]
    have hτ₂_base : τ₂ ∈ chsBaseFaces2 planes C₂ C₂_rim :=
      (hTrapFace2 τ₂ hτ₂_real hrk2 hb2_z0 ⟨x, hx_rel, by rwa [hx_xy]⟩).1
    refine ⟨q, τ₂, ?_, hτ₂_base, hRelInt_sub_closed τ₂ hτ₂_real hx_rel⟩
    rw [dist_comm]
    exact lt_of_lt_of_le hq_dist (min_le_left _ _)
  obtain ⟨q_seed, hq_seed⟩ := hU_ne
  obtain ⟨_, τ₂_seed, _, hτ₂_seed_base, _⟩ := hDenseBase2 q_seed hq_seed 1 zero_lt_one
  have hB4 : T₀ ≠ [] := by
    have hτ₂_filt := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hτ₂_seed_base
    have hτ₂_real : τ₂_seed ∈ arrRealizable planes 1 := hτ₂_filt.1
    have hrk2 : arrRank planes τ₂_seed = 2 := hτ₂_filt.2.1
    obtain ⟨τ₁_seed, hτ₁_real, hlt12, hrk1_eq⟩ := hC15 τ₂_seed hτ₂_real (by omega)
    have hrk1 : arrRank planes τ₁_seed = 1 := by omega
    obtain ⟨τ₀_seed, hτ₀_real, hlt01, hrk0_eq⟩ := hC15 τ₁_seed hτ₁_real (by omega)
    have hrk0 : arrRank planes τ₀_seed = 0 := by omega
    have hf_mem : (τ₀_seed, τ₁_seed, τ₂_seed) ∈ chsBaseFlags2 planes C₂ C₂_rim :=
      (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
        ⟨Finset.mem_univ _, hτ₀_real, hτ₁_real, hτ₂_seed_base, hrk0, hrk1, hlt01.1, hlt12.1⟩
    have hΔ_mem : chsMkTri2 planes (τ₀_seed, τ₁_seed, τ₂_seed) ∈ T₀ :=
      List.mem_map.mpr ⟨(τ₀_seed, τ₁_seed, τ₂_seed), Finset.mem_toList.mpr hf_mem, rfl⟩
    intro hNil
    rw [hNil] at hΔ_mem
    exact List.not_mem_nil hΔ_mem
  let chambers_up : Finset (ArrSign planes.length) :=
    @Finset.filter _ (fun τ₃ : ArrSign planes.length =>
      arrRank planes τ₃ = 3 ∧ 0 < (arrBary planes 1 τ₃) 2)
      (Classical.decPred _) (arrRealizable planes 1)
  have hLiftBase : ∀ τ₂ ∈ chsBaseFaces2 planes C₂ C₂_rim,
      ∃ σ₃ ∈ chambers_up,
        arrSignLe τ₂ σ₃ ∧
        ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn Φ₂₁ A (arrClosedFace planes 1 σ₃) := by
    intro τ₂ hτ₂_base
    have hτ₂_filt := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hτ₂_base
    have hτ₂_real : τ₂ ∈ arrRealizable planes 1 := hτ₂_filt.1
    have hrk2 : arrRank planes τ₂ = 2 := hτ₂_filt.2.1
    have hb2_z0 : (arrBary planes 1 τ₂) 2 = 0 := hτ₂_filt.2.2.1
    have hb2_U : ((arrBary planes 1 τ₂) 0, (arrBary planes 1 τ₂) 1) ∈ U_ann := hτ₂_filt.2.2.2
    let b₂ : R3 := arrBary planes 1 τ₂
    have hb2_rel : b₂ ∈ arrRelInt planes 1 τ₂ := (hC10 τ₂ hτ₂_real).2.2.1
    have hb2_B : (b₂ 0, b₂ 1) ∈ B_col2 := hU_sub_Bcol2 hb2_U
    have hb2_sq : |b₂ 0| < 1 ∧ |b₂ 1| < 1 := hRim_sub (Or.inr hb2_U.1)
    obtain ⟨ε_C9, hε_C9_pos, hBall_le, _⟩ := hC9 τ₂ hτ₂_real b₂ hb2_rel
    let δ : ℝ := min ε_C9 ε₀ / 2
    have hδ_pos : 0 < δ := half_pos (lt_min hε_C9_pos hε₀)
    have hδ_lt_C9 : δ < ε_C9 := by
      dsimp only [δ]
      linarith [min_le_left ε_C9 ε₀]
    have hδ_le_ε₀ : δ ≤ ε₀ := by
      dsimp only [δ]
      linarith [min_le_right ε_C9 ε₀]
    let y_up : R3 := b₂ + δ • BraidClosure.mkR3 0 0 1
    have hy_coords : y_up 0 = b₂ 0 ∧ y_up 1 = b₂ 1 ∧ y_up 2 = δ := by
      refine ⟨?_, ?_, ?_⟩
      · simp [y_up, BraidClosure.mkR3]
      · simp [y_up, BraidClosure.mkR3]
      · simp [y_up, b₂, BraidClosure.mkR3, hb2_z0]
    have hy_cube : y_up ∈ closedCube3 1 := by
      intro j
      fin_cases j
      · change |y_up 0| ≤ 1; rw [hy_coords.1]; exact le_of_lt hb2_sq.1
      · change |y_up 1| ≤ 1; rw [hy_coords.2.1]; exact le_of_lt hb2_sq.2
      · change |y_up 2| ≤ 1; rw [hy_coords.2.2, abs_of_pos hδ_pos]; linarith
    have hy_ball : y_up ∈ Metric.ball b₂ ε_C9 := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : y_up - b₂ = δ • BraidClosure.mkR3 0 0 1 := by
        dsimp only [y_up]; abel
      rw [hdiff]
      have hsq : ‖δ • BraidClosure.mkR3 0 0 1‖ ^ 2 = δ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ), Fin.sum_univ_three]
        simp [BraidClosure.mkR3, Real.norm_eq_abs]
      have hnorm_eq : ‖δ • BraidClosure.mkR3 0 0 1‖ = δ := by
        nlinarith [norm_nonneg (δ • BraidClosure.mkR3 0 0 1)]
      linarith
    have hy_W : y_up ∈ W_col2 := by
      refine ⟨?_, ?_⟩
      · rw [hy_coords.1, hy_coords.2.1]; exact hb2_B
      · rw [hy_coords.2.2, abs_of_pos hδ_pos]; exact hδ_le_ε₀
    let σ₃ : ArrSign planes.length := arrPtSign planes y_up
    obtain ⟨hσ₃_real, hy_rel⟩ := hC4 y_up hy_cube
    have hle_23 : arrSignLe τ₂ σ₃ := hBall_le y_up ⟨hy_ball, hy_cube⟩
    have hσ₃_no1 : ∀ i : Fin planes.length, σ₃ i ≠ 1 := by
      intro i
      by_cases hτ1 : τ₂ i = 1
      · obtain ⟨hn0, hn1, hn2⟩ := hFace2_normals τ₂ hτ₂_real hrk2 hb2_z0 i hτ1
        have hb2_sign : arrPtSign planes b₂ i = 1 := by
          rw [hb2_rel.2]; exact hτ1
        have hb2_dot : inner ℝ (planes[i.val]'i.isLt).1 b₂ = (planes[i.val]'i.isLt).2 := by
          unfold arrPtSign at hb2_sign
          dsimp only at hb2_sign
          split_ifs at hb2_sign with hlt heq
          · exact absurd hb2_sign (by decide)
          · exact heq
          · exact absurd hb2_sign (by decide)
        have hy_dot_ne : inner ℝ (planes[i.val]'i.isLt).1 y_up ≠ (planes[i.val]'i.isLt).2 := by
          have hy_dot : inner ℝ (planes[i.val]'i.isLt).1 y_up =
              (planes[i.val]'i.isLt).2 + δ * ((planes[i.val]'i.isLt).1 2) := by
            have h1 : inner ℝ (planes[i.val]'i.isLt).1 y_up =
                inner ℝ (planes[i.val]'i.isLt).1 b₂ +
                δ * inner ℝ (planes[i.val]'i.isLt).1 (BraidClosure.mkR3 0 0 1) := by
              dsimp only [y_up]
              rw [inner_add_right, inner_smul_right]
            rw [h1, hb2_dot, hInnerR3]
            simp [BraidClosure.mkR3]
          rw [hy_dot]
          intro hEq
          have hmul0 : δ * ((planes[i.val]'i.isLt).1 2) = 0 := by linarith
          exact mul_ne_zero (ne_of_gt hδ_pos) hn2 hmul0
        intro hσ1
        change arrPtSign planes y_up i = 1 at hσ1
        unfold arrPtSign at hσ1
        dsimp only at hσ1
        rw [if_neg hy_dot_ne] at hσ1
        split_ifs at hσ1 <;> exact absurd hσ1 (by decide)
      · rcases hle_23 i with heq | h1
        · rw [← heq]; exact hτ1
        · exact absurd h1 hτ1
    have hrk3 : arrRank planes σ₃ = 3 := by
      have hTop : arrDirSubmod planes σ₃ = ⊤ := by
        rw [eq_top_iff]
        intro v _ i hi1
        exact absurd hi1 (hσ₃_no1 i)
      change Module.finrank ℝ ↥(arrDirSubmod planes σ₃) = 3
      rw [hTop, finrank_top]
      simpa using (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
    have hb3_zpos : 0 < (arrBary planes 1 σ₃) 2 := by
      apply (hBary_zpos_iff σ₃ hσ₃_real).mp
      change arrPtSign planes y_up i_z0 = 2
      apply (hPtSign_z0_eq2 y_up).mpr
      rw [hy_coords.2.2]
      exact hδ_pos
    have hσ₃_up : σ₃ ∈ chambers_up :=
      (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hσ₃_real, hrk3, hb3_zpos⟩
    have hy_W' : ∃ H ∈ cells_Φ, y_up ∈ polyCellSet H := by
      have hEq := hPart_Φ.2.2
      rw [hEq] at hy_W
      exact hy_W
    obtain ⟨H, hH_mem, hy_H⟩ := hy_W'
    obtain ⟨A, hAff_H⟩ := hAff_Φ H hH_mem
    have hSub_H : arrClosedFace planes 1 σ₃ ⊆ polyCellSet H := by
      intro x hx p hp
      by_cases hp0 : p.1 = 0
      · have hy_p : inner ℝ p.1 y_up ≤ p.2 := hy_H p hp
        rw [hp0, inner_zero_left] at hy_p ⊢
        exact hy_p
      · have hp_planes : p ∈ planes :=
          hCells_Φ_sub p (List.mem_flatten.mpr ⟨H, hH_mem, hp⟩) hp0
        obtain ⟨idx, hlt, hp_eq⟩ := List.mem_iff_getElem.mp hp_planes
        let i : Fin planes.length := ⟨idx, hlt⟩
        have hi_eq : planes[i.val]'i.isLt = p := hp_eq
        have hy_le : inner ℝ (planes[i.val]'i.isLt).1 y_up ≤ (planes[i.val]'i.isLt).2 := by
          rw [hi_eq]; exact hy_H p hp
        have hσ₃_ne2 : σ₃ i ≠ 2 := by
          have hno1 : arrPtSign planes y_up i ≠ 1 := hσ₃_no1 i
          change arrPtSign planes y_up i ≠ 2
          unfold arrPtSign at hno1 ⊢
          dsimp only at hno1 ⊢
          split_ifs with hlt_dot heq_dot
          · decide
          · exfalso; apply hno1; simp [hlt_dot, heq_dot]
          · exfalso
            have hge : (planes[i.val]'i.isLt).2 ≤ inner ℝ (planes[i.val]'i.isLt).1 y_up :=
              not_lt.mp hlt_dot
            exact heq_dot (le_antisymm hy_le hge)
        have hx_le := (hx.2 i).1 hσ₃_ne2
        rwa [hi_eq] at hx_le
    exact ⟨σ₃, hσ₃_up, hle_23, A, hAff_H.mono hSub_H⟩
  have hB13 : ∀ Δ ∈ T₀, ∃ A : R3 →ᵃ[ℝ] R3,
      ∀ q ∈ triHull2D Δ, Φ₂₁ (mkCubePt q 0) = A (mkCubePt q 0) := by
    intro Δ hΔ
    obtain ⟨f, hf_list, rfl⟩ := List.mem_map.mp hΔ
    have hf : f ∈ chsBaseFlags2 planes C₂ C₂_rim := Finset.mem_toList.mp hf_list
    have hf_spec : IsChsBaseFlag2 planes C₂ C₂_rim f :=
      ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hf).2
    have hτ₂_base : f.2.2 ∈ chsBaseFaces2 planes C₂ C₂_rim := hf_spec.2.2.1
    have hτ₂_real : f.2.2 ∈ arrRealizable planes 1 :=
      ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hτ₂_base).1
    obtain ⟨σ₃, hσ₃_up, hle_23, A, hEqOn_A⟩ := hLiftBase f.2.2 hτ₂_base
    have hσ₃_real : σ₃ ∈ arrRealizable planes 1 :=
      ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hσ₃_up).1
    refine ⟨A, ?_⟩
    intro q hq
    have hx_τ₂ : mkCubePt q 0 ∈ arrClosedFace planes 1 f.2.2 := hHull_in_closed f hf q hq
    have hx_σ₃ : mkCubePt q 0 ∈ arrClosedFace planes 1 σ₃ :=
      (hC6 f.2.2 hτ₂_real σ₃ hσ₃_real).mpr hle_23 hx_τ₂
    exact hEqOn_A hx_σ₃
  obtain ⟨σ₃_seed, hσ₃_seed_up, _, _⟩ := hLiftBase τ₂_seed hτ₂_seed_base
  have hChUp_ne : chambers_up.Nonempty := ⟨σ₃_seed, hσ₃_seed_up⟩
  have hChUp_sub : ∀ τ ∈ chambers_up, τ ∈ arrRealizable planes 1 ∧ arrRank planes τ = 3 := by
    intro τ hτ
    have hτ' := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hτ
    exact ⟨hτ'.1, hτ'.2.1⟩
  let K_up := arrBuildCombMan3 planes 1 chambers_up
  rcases hC21 chambers_up hChUp_ne hChUp_sub with
    ⟨hKup_act, _hKup_inj, hKup_img, hKup_pos, _hKup_ne, _hKup_nodup, _hKup_cov, hKup_det,
     hKup_geomInj, _hKup_carr, _hKup_newB, _hKup_oldB, hKup_flag, hKup_face2⟩
  let L_up : (Fin K_up.n → ℝ) →ₗ[ℝ] R3 := {
    toFun := K_up.geomMap
    map_add' := fun w₁ w₂ => by
      simp only [CombMan3.geomMap, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    map_smul' := fun r w => by
      simp only [CombMan3.geomMap, Pi.smul_apply, smul_eq_mul, mul_smul,
        RingHom.id_apply, Finset.smul_sum]
  }
  have hConvSimplex : ∀ s : Finset (Fin K_up.n), Convex ℝ (simplexCarrier K_up.n s) := by
    intro s u hu v hv a b ha hb hab
    refine ⟨?_, ?_, ?_⟩
    · intro i
      exact add_nonneg (mul_nonneg ha (hu.1 i)) (mul_nonneg hb (hv.1 i))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hu.2.1, hv.2.1, ← add_mul, hab, one_mul]
    · intro i hi
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hu.2.2 i hi, hv.2.2 i hi,
        mul_zero, add_zero]
  have hSingleSimplex : ∀ (s : Finset (Fin K_up.n)) (v : Fin K_up.n),
      v ∈ s →
      Pi.single v (1 : ℝ) ∈ simplexCarrier K_up.n s ∧
      L_up (Pi.single v (1 : ℝ)) = K_up.pos v := by
    intro s v hv
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro i
      by_cases h : i = v
      · subst h; simp
      · rw [Pi.single_eq_of_ne h]
    · exact Fintype.sum_pi_single' v (1 : ℝ)
    · intro i hi
      have hne : i ≠ v := fun h => hi (h ▸ hv)
      rw [Pi.single_eq_of_ne hne]
    · change K_up.geomMap (Pi.single v (1 : ℝ)) = K_up.pos v
      unfold CombMan3.geomMap
      rw [Finset.sum_eq_single v]
      · simp
      · intro i _ hne
        rw [Pi.single_eq_of_ne hne, zero_smul]
      · intro hnot
        exact absurd (Finset.mem_univ v) hnot
  have hFlagToTet : ∀ f ∈ chsBaseFlags2 planes C₂ C₂_rim,
      ∃ (σ₃ : ArrSign planes.length) (v₀ v₁ v₂ v₃ : Fin K_up.n)
        (t : Fin K_up.n × Fin K_up.n × Fin K_up.n × Fin K_up.n),
        σ₃ ∈ chambers_up ∧
        t ∈ K_up.tets ∧
        tetFinset t = {v₀, v₁, v₂, v₃} ∧
        K_up.pos v₀ = arrBary planes 1 f.1 ∧
        K_up.pos v₁ = arrBary planes 1 f.2.1 ∧
        K_up.pos v₂ = arrBary planes 1 f.2.2 ∧
        K_up.pos v₃ = arrBary planes 1 σ₃ := by
    intro f hf
    have hf_spec : IsChsBaseFlag2 planes C₂ C₂_rim f :=
      ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hf).2
    rcases hf_spec with ⟨hf0, hf1, hf2_base, hrk0, hrk1, hle01, hle12⟩
    have hf2_filt := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hf2_base
    have hf2_real : f.2.2 ∈ arrRealizable planes 1 := hf2_filt.1
    have hrk2 : arrRank planes f.2.2 = 2 := hf2_filt.2.1
    obtain ⟨σ₃, hσ₃_up, hle23, _⟩ := hLiftBase f.2.2 hf2_base
    have hrk3 : arrRank planes σ₃ = 3 := (hChUp_sub σ₃ hσ₃_up).2
    have hσ₃_real : σ₃ ∈ arrRealizable planes 1 := (hChUp_sub σ₃ hσ₃_up).1
    have hle13 : arrSignLe f.2.1 σ₃ := hC2 f.2.1 f.2.2 σ₃ hle12 hle23
    have hle03 : arrSignLe f.1 σ₃ := hC2 f.1 f.2.1 σ₃ hle01 hle13
    have hAct0 : f.1 ∈ arrActiveVerts planes 1 chambers_up :=
      (hKup_act f.1).mpr ⟨hf0, σ₃, hσ₃_up, hle03⟩
    have hAct1 : f.2.1 ∈ arrActiveVerts planes 1 chambers_up :=
      (hKup_act f.2.1).mpr ⟨hf1, σ₃, hσ₃_up, hle13⟩
    have hAct2 : f.2.2 ∈ arrActiveVerts planes 1 chambers_up :=
      (hKup_act f.2.2).mpr ⟨hf2_real, σ₃, hσ₃_up, hle23⟩
    have hAct3 : σ₃ ∈ arrActiveVerts planes 1 chambers_up :=
      (hKup_act σ₃).mpr ⟨hσ₃_real, σ₃, hσ₃_up, hC1 σ₃⟩
    rw [← hKup_img] at hAct0 hAct1 hAct2 hAct3
    obtain ⟨v₀, _, hv₀⟩ := Finset.mem_image.mp hAct0
    obtain ⟨v₁, _, hv₁⟩ := Finset.mem_image.mp hAct1
    obtain ⟨v₂, _, hv₂⟩ := Finset.mem_image.mp hAct2
    obtain ⟨v₃, _, hv₃⟩ := Finset.mem_image.mp hAct3
    have hv_ne01 : v₀ ≠ v₁ := fun h => by
      have hr := congrArg (fun u => arrRank planes (arrVertOf planes 1 chambers_up u)) h
      rw [hv₀, hv₁] at hr; omega
    have hv_ne02 : v₀ ≠ v₂ := fun h => by
      have hr := congrArg (fun u => arrRank planes (arrVertOf planes 1 chambers_up u)) h
      rw [hv₀, hv₂] at hr; omega
    have hv_ne03 : v₀ ≠ v₃ := fun h => by
      have hr := congrArg (fun u => arrRank planes (arrVertOf planes 1 chambers_up u)) h
      rw [hv₀, hv₃] at hr; omega
    have hv_ne12 : v₁ ≠ v₂ := fun h => by
      have hr := congrArg (fun u => arrRank planes (arrVertOf planes 1 chambers_up u)) h
      rw [hv₁, hv₂] at hr; omega
    have hv_ne13 : v₁ ≠ v₃ := fun h => by
      have hr := congrArg (fun u => arrRank planes (arrVertOf planes 1 chambers_up u)) h
      rw [hv₁, hv₃] at hr; omega
    have hv_ne23 : v₂ ≠ v₃ := fun h => by
      have hr := congrArg (fun u => arrRank planes (arrVertOf planes 1 chambers_up u)) h
      rw [hv₂, hv₃] at hr; omega
    let s : Finset (Fin K_up.n) := {v₀, v₁, v₂, v₃}
    have hs_card : s.card = 4 := by
      dsimp only [s]
      rw [Finset.card_insert_of_notMem (by simp [hv_ne01, hv_ne02, hv_ne03]),
          Finset.card_insert_of_notMem (by simp [hv_ne12, hv_ne13]),
          Finset.card_insert_of_notMem (by simp [hv_ne23]),
          Finset.card_singleton]
    let F : ArrSign planes.length × ArrSign planes.length ×
        ArrSign planes.length × ArrSign planes.length := (f.1, f.2.1, f.2.2, σ₃)
    have hF_mem : F ∈ arrFlags planes 1 chambers_up :=
      (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
        ⟨Finset.mem_univ F, hf0, hf1, hf2_real, hσ₃_up,
         hrk0, hrk1, hrk2, hrk3, hle01, hle12, hle23⟩
    have hs_img : s.image (arrVertOf planes 1 chambers_up) = {F.1, F.2.1, F.2.2.1, F.2.2.2} := by
      dsimp only [s, F]
      simp [hv₀, hv₁, hv₂, hv₃]
    have hs_map : s ∈ K_up.tets.map tetFinset := (hKup_flag s).mpr ⟨hs_card, F, hF_mem, hs_img⟩
    obtain ⟨t, ht_mem, ht_eq⟩ := List.mem_map.mp hs_map
    refine ⟨σ₃, v₀, v₁, v₂, v₃, t, hσ₃_up, ht_mem, ht_eq, ?_, ?_, ?_, ?_⟩
    · rw [(hKup_pos v₀).2, hv₀]
    · rw [(hKup_pos v₁).2, hv₁]
    · rw [(hKup_pos v₂).2, hv₂]
    · rw [(hKup_pos v₃).2, hv₃]
  have hDet3Span2 : ∀ (u w : R3) (a₁ c₁ a₂ c₂ a₃ c₃ : ℝ),
      det3Vec (a₁ • u + c₁ • w) (a₂ • u + c₂ • w) (a₃ • u + c₃ • w) = 0 := by
    intro u w a₁ c₁ a₂ c₂ a₃ c₃
    simp only [det3Vec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hB6 : ∀ Δ ∈ T₀, 0 < det2D (Δ.2.1 - Δ.1) (Δ.2.2 - Δ.1) := by
    intro Δ hΔ
    obtain ⟨f, hf_list, rfl⟩ := List.mem_map.mp hΔ
    have hf : f ∈ chsBaseFlags2 planes C₂ C₂_rim := Finset.mem_toList.mp hf_list
    have hf_spec : IsChsBaseFlag2 planes C₂ C₂_rim f :=
      ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hf).2
    rcases hf_spec with ⟨hf0, hf1, hf2_base, hrk0, hrk1, hle01, hle12⟩
    have hf2_filt := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hf2_base
    have hf2_real : f.2.2 ∈ arrRealizable planes 1 := hf2_filt.1
    have hb2_z0 : (arrBary planes 1 f.2.2) 2 = 0 := hf2_filt.2.2.1
    have hb1_z0 : (arrBary planes 1 f.2.1) 2 = 0 := hDown_z0 f.2.1 hf1 f.2.2 hf2_real hle12 hb2_z0
    have hb0_z0 : (arrBary planes 1 f.1) 2 = 0 := hDown_z0 f.1 hf0 f.2.1 hf1 hle01 hb1_z0
    obtain ⟨σ₃, v₀, v₁, v₂, v₃, t, _, ht_mem, ht_set, hpos0, hpos1, hpos2, hpos3⟩ :=
      hFlagToTet f hf
    let b₀ := arrBary planes 1 f.1
    let b₁ := arrBary planes 1 f.2.1
    let b₂ := arrBary planes 1 f.2.2
    let b₃ := arrBary planes 1 σ₃
    let p₀ : ℝ × ℝ := (b₀ 0, b₀ 1)
    let p₁ : ℝ × ℝ := (b₁ 0, b₁ 1)
    let p₂ : ℝ × ℝ := (b₂ 0, b₂ 1)
    have hDet2_ne : det2D (p₁ - p₀) (p₂ - p₀) ≠ 0 := by
      intro hDet0
      have hp1_ne_p0 : p₁ ≠ p₀ := by
        intro hpEq
        have hbEq : b₁ = b₀ := by
          ext j
          fin_cases j
          · exact congrArg Prod.fst hpEq
          · exact congrArg Prod.snd hpEq
          · change b₁ 2 = b₀ 2; rw [hb1_z0, hb0_z0]
        have hSignEq : f.2.1 = f.1 := by
          dsimp only [b₁, b₀] at hbEq
          rw [← (hC10 f.2.1 hf1).2.2.1.2, ← (hC10 f.1 hf0).2.2.1.2, hbEq]
        have hr := congrArg (arrRank planes) hSignEq
        omega
      let dx : ℝ := p₁.1 - p₀.1
      let dy : ℝ := p₁.2 - p₀.2
      have hD_pos : 0 < dx ^ 2 + dy ^ 2 := by
        by_contra hle
        push_neg at hle
        have hdx : dx = 0 := by nlinarith [sq_nonneg dx, sq_nonneg dy]
        have hdy : dy = 0 := by nlinarith [sq_nonneg dx, sq_nonneg dy]
        apply hp1_ne_p0
        ext
        · dsimp only [dx] at hdx; linarith
        · dsimp only [dy] at hdy; linarith
      have hD_ne : dx ^ 2 + dy ^ 2 ≠ 0 := ne_of_gt hD_pos
      let lam : ℝ := (dx * (p₂.1 - p₀.1) + dy * (p₂.2 - p₀.2)) / (dx ^ 2 + dy ^ 2)
      have hDet0_exp : dx * (p₂.2 - p₀.2) - dy * (p₂.1 - p₀.1) = 0 := hDet0
      have hb2_col : b₂ - b₀ = lam • (b₁ - b₀) := by
        ext j
        fin_cases j
        · change b₂ 0 - b₀ 0 = lam * (b₁ 0 - b₀ 0)
          change p₂.1 - p₀.1 = lam * dx
          apply mul_right_cancel₀ hD_ne
          have hmul : lam * dx * (dx ^ 2 + dy ^ 2) =
              (dx * (p₂.1 - p₀.1) + dy * (p₂.2 - p₀.2)) * dx := by
            dsimp only [lam]
            calc ((dx * (p₂.1 - p₀.1) + dy * (p₂.2 - p₀.2)) / (dx ^ 2 + dy ^ 2)) * dx *
                  (dx ^ 2 + dy ^ 2)
                = ((dx * (p₂.1 - p₀.1) + dy * (p₂.2 - p₀.2)) / (dx ^ 2 + dy ^ 2) *
                    (dx ^ 2 + dy ^ 2)) * dx := by ring
              _ = (dx * (p₂.1 - p₀.1) + dy * (p₂.2 - p₀.2)) * dx := by
                  rw [div_mul_cancel₀ _ hD_ne]
          rw [hmul]
          linear_combination -dy * hDet0_exp
        · change b₂ 1 - b₀ 1 = lam * (b₁ 1 - b₀ 1)
          change p₂.2 - p₀.2 = lam * dy
          apply mul_right_cancel₀ hD_ne
          have hmul : lam * dy * (dx ^ 2 + dy ^ 2) =
              (dx * (p₂.1 - p₀.1) + dy * (p₂.2 - p₀.2)) * dy := by
            dsimp only [lam]
            calc ((dx * (p₂.1 - p₀.1) + dy * (p₂.2 - p₀.2)) / (dx ^ 2 + dy ^ 2)) * dy *
                  (dx ^ 2 + dy ^ 2)
                = ((dx * (p₂.1 - p₀.1) + dy * (p₂.2 - p₀.2)) / (dx ^ 2 + dy ^ 2) *
                    (dx ^ 2 + dy ^ 2)) * dy := by ring
              _ = (dx * (p₂.1 - p₀.1) + dy * (p₂.2 - p₀.2)) * dy := by
                  rw [div_mul_cancel₀ _ hD_ne]
          rw [hmul]
          linear_combination dx * hDet0_exp
        · change b₂ 2 - b₀ 2 = lam * (b₁ 2 - b₀ 2)
          rw [hb2_z0, hb1_z0, hb0_z0]
          ring
      have hVertSpan : ∀ u ∈ tetFinset t,
          ∃ α β : ℝ, K_up.pos u - b₀ = α • (b₁ - b₀) + β • (b₃ - b₀) := by
        intro u hu
        rw [ht_set] at hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · exact ⟨0, 0, by rw [hpos0]; simp [b₀]⟩
        · exact ⟨1, 0, by rw [hpos1]; simp [b₀, b₁]⟩
        · exact ⟨lam, 0, by rw [hpos2]; simpa [b₀, b₁, b₂] using hb2_col⟩
        · exact ⟨0, 1, by rw [hpos3]; simp [b₀, b₃]⟩
      obtain ⟨α₀, β₀, ht0⟩ := hVertSpan t.1 (by simp [tetFinset])
      obtain ⟨α₁, β₁, ht1⟩ := hVertSpan t.2.1 (by simp [tetFinset])
      obtain ⟨α₂, β₂, ht2⟩ := hVertSpan t.2.2.1 (by simp [tetFinset])
      obtain ⟨α₃, β₃, ht3⟩ := hVertSpan t.2.2.2 (by simp [tetFinset])
      have hd1 : K_up.pos t.2.1 - K_up.pos t.1 =
          (α₁ - α₀) • (b₁ - b₀) + (β₁ - β₀) • (b₃ - b₀) := by
        calc K_up.pos t.2.1 - K_up.pos t.1
            = (K_up.pos t.2.1 - b₀) - (K_up.pos t.1 - b₀) := by abel
          _ = (α₁ • (b₁ - b₀) + β₁ • (b₃ - b₀)) - (α₀ • (b₁ - b₀) + β₀ • (b₃ - b₀)) := by
              rw [ht1, ht0]
          _ = (α₁ - α₀) • (b₁ - b₀) + (β₁ - β₀) • (b₃ - b₀) := by
              rw [sub_smul, sub_smul]; abel
      have hd2 : K_up.pos t.2.2.1 - K_up.pos t.1 =
          (α₂ - α₀) • (b₁ - b₀) + (β₂ - β₀) • (b₃ - b₀) := by
        calc K_up.pos t.2.2.1 - K_up.pos t.1
            = (K_up.pos t.2.2.1 - b₀) - (K_up.pos t.1 - b₀) := by abel
          _ = (α₂ • (b₁ - b₀) + β₂ • (b₃ - b₀)) - (α₀ • (b₁ - b₀) + β₀ • (b₃ - b₀)) := by
              rw [ht2, ht0]
          _ = (α₂ - α₀) • (b₁ - b₀) + (β₂ - β₀) • (b₃ - b₀) := by
              rw [sub_smul, sub_smul]; abel
      have hd3 : K_up.pos t.2.2.2 - K_up.pos t.1 =
          (α₃ - α₀) • (b₁ - b₀) + (β₃ - β₀) • (b₃ - b₀) := by
        calc K_up.pos t.2.2.2 - K_up.pos t.1
            = (K_up.pos t.2.2.2 - b₀) - (K_up.pos t.1 - b₀) := by abel
          _ = (α₃ • (b₁ - b₀) + β₃ • (b₃ - b₀)) - (α₀ • (b₁ - b₀) + β₀ • (b₃ - b₀)) := by
              rw [ht3, ht0]
          _ = (α₃ - α₀) • (b₁ - b₀) + (β₃ - β₀) • (b₃ - b₀) := by
              rw [sub_smul, sub_smul]; abel
      have hDetPos := hKup_det t ht_mem
      rw [hd1, hd2, hd3, hDet3Span2] at hDetPos
      exact lt_irrefl 0 hDetPos
    unfold chsMkTri2
    change 0 < det2D
      ((if @decide (0 < det2D (p₁ - p₀) (p₂ - p₀)) (Classical.propDecidable _) then
          (p₀, p₁, p₂) else (p₀, p₂, p₁)).2.1 -
       (if @decide (0 < det2D (p₁ - p₀) (p₂ - p₀)) (Classical.propDecidable _) then
          (p₀, p₁, p₂) else (p₀, p₂, p₁)).1)
      ((if @decide (0 < det2D (p₁ - p₀) (p₂ - p₀)) (Classical.propDecidable _) then
          (p₀, p₁, p₂) else (p₀, p₂, p₁)).2.2 -
       (if @decide (0 < det2D (p₁ - p₀) (p₂ - p₀)) (Classical.propDecidable _) then
          (p₀, p₁, p₂) else (p₀, p₂, p₁)).1)
    split_ifs with hdec
    · exact @of_decide_eq_true _ (Classical.propDecidable _) hdec
    · have hnotpos : ¬ (0 < det2D (p₁ - p₀) (p₂ - p₀)) :=
        fun hp => hdec (@decide_eq_true _ (Classical.propDecidable _) hp)
      have hlt : det2D (p₁ - p₀) (p₂ - p₀) < 0 :=
        lt_of_le_of_ne (not_lt.mp hnotpos) hDet2_ne
      have hanti : det2D (p₂ - p₀) (p₁ - p₀) = - det2D (p₁ - p₀) (p₂ - p₀) := by
        simp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
      linarith
  have hBaryLift : ∀ Δ ∈ T₀, ∀ q ∈ triHull2D Δ,
      ∃ w ∈ K_up.carrier,
        K_up.geomMap w = mkCubePt q 0 ∧
        (∀ i : Fin K_up.n, 0 ≤ w i) ∧
        (∑ i : Fin K_up.n, w i = 1) ∧
        (∀ i : Fin K_up.n, w i ≠ 0 → ((K_up.pos i) 0, (K_up.pos i) 1) ∈ tri2Verts Δ) := by
    intro Δ hΔ q hq
    obtain ⟨f, hf_list, rfl⟩ := List.mem_map.mp hΔ
    have hf : f ∈ chsBaseFlags2 planes C₂ C₂_rim := Finset.mem_toList.mp hf_list
    have hf_spec : IsChsBaseFlag2 planes C₂ C₂_rim f :=
      ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hf).2
    rcases hf_spec with ⟨hf0, hf1, hf2_base, _, _, hle01, hle12⟩
    have hf2_filt := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hf2_base
    have hf2_real : f.2.2 ∈ arrRealizable planes 1 := hf2_filt.1
    have hb2_z0 : (arrBary planes 1 f.2.2) 2 = 0 := hf2_filt.2.2.1
    have hb1_z0 : (arrBary planes 1 f.2.1) 2 = 0 := hDown_z0 f.2.1 hf1 f.2.2 hf2_real hle12 hb2_z0
    have hb0_z0 : (arrBary planes 1 f.1) 2 = 0 := hDown_z0 f.1 hf0 f.2.1 hf1 hle01 hb1_z0
    obtain ⟨σ₃, v₀, v₁, v₂, v₃, t, hσ₃_up, ht_mem, ht_set, hpos0, hpos1, hpos2, hpos3⟩ :=
      hFlagToTet f hf
    have hb3_zpos : 0 < (arrBary planes 1 σ₃) 2 :=
      ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hσ₃_up).2.2
    have hImg : ι_XY q ∈ ι_XY '' convexHull ℝ (tri2Verts (chsMkTri2 planes f)) :=
      Set.mem_image_of_mem ι_XY hq
    rw [LinearMap.image_convexHull] at hImg
    have hSetEq : (⇑ι_XY) '' tri2Verts (chsMkTri2 planes f) =
        {arrBary planes 1 f.1, arrBary planes 1 f.2.1, arrBary planes 1 f.2.2} :=
      hFlag_lift_verts f hf
    rw [hSetEq] at hImg
    have hSubIm : ({arrBary planes 1 f.1, arrBary planes 1 f.2.1, arrBary planes 1 f.2.2} : Set R3) ⊆
        L_up '' simplexCarrier K_up.n (tetFinset t) := by
      intro y hy
      rcases hy with rfl | rfl | rfl
      · obtain ⟨hm, heq⟩ := hSingleSimplex (tetFinset t) v₀ (by rw [ht_set]; simp)
        exact ⟨Pi.single v₀ 1, hm, heq.trans hpos0⟩
      · obtain ⟨hm, heq⟩ := hSingleSimplex (tetFinset t) v₁ (by rw [ht_set]; simp)
        exact ⟨Pi.single v₁ 1, hm, heq.trans hpos1⟩
      · obtain ⟨hm, heq⟩ := hSingleSimplex (tetFinset t) v₂ (by rw [ht_set]; simp)
        exact ⟨Pi.single v₂ 1, hm, heq.trans hpos2⟩
    have hx_in_im : mkCubePt q 0 ∈ L_up '' simplexCarrier K_up.n (tetFinset t) :=
      convexHull_min hSubIm ((hConvSimplex (tetFinset t)).linear_image L_up) hImg
    obtain ⟨w, hw_simp, hw_eq⟩ := hx_in_im
    have hw_carr : w ∈ K_up.carrier := ⟨t, ht_mem, hw_simp⟩
    have hw_z : ∑ i : Fin K_up.n, w i * (K_up.pos i) 2 = 0 := by
      have hz1 : ℓ_z (L_up w) = ℓ_z (mkCubePt q 0) := congrArg ℓ_z hw_eq
      have hz_rhs : ℓ_z (mkCubePt q 0) = 0 := by
        change (mkCubePt q 0) 2 = 0
        simp [mkCubePt, BraidClosure.mkR3]
      have hz_lhs : ℓ_z (L_up w) = ∑ i : Fin K_up.n, w i * (K_up.pos i) 2 := by
        change ℓ_z (∑ i : Fin K_up.n, w i • K_up.pos i) = _
        rw [map_sum]
        rfl
      rw [hz_lhs, hz_rhs] at hz1
      exact hz1
    have hw_v3_zero : w v₃ = 0 := by
      have hSingle : ∑ i : Fin K_up.n, w i * (K_up.pos i) 2 = w v₃ * (K_up.pos v₃) 2 := by
        apply Finset.sum_eq_single v₃
        · intro i _ hne
          by_cases hi_t : i ∈ tetFinset t
          · rw [ht_set] at hi_t
            simp only [Finset.mem_insert, Finset.mem_singleton] at hi_t
            rcases hi_t with rfl | rfl | rfl | rfl
            · rw [hpos0, hb0_z0, mul_zero]
            · rw [hpos1, hb1_z0, mul_zero]
            · rw [hpos2, hb2_z0, mul_zero]
            · exact absurd rfl hne
          · rw [hw_simp.2.2 i hi_t, zero_mul]
        · intro hnot
          exact absurd (Finset.mem_univ v₃) hnot
      rw [hSingle, hpos3] at hw_z
      exact (mul_eq_zero.mp hw_z).resolve_right (ne_of_gt hb3_zpos)
    refine ⟨w, hw_carr, hw_eq, hw_simp.1, hw_simp.2.1, ?_⟩
    intro i hwi_ne
    have hi_t : i ∈ tetFinset t := by
      by_contra hnot
      exact hwi_ne (hw_simp.2.2 i hnot)
    rw [ht_set] at hi_t
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi_t
    rw [hMkTri_verts f]
    rcases hi_t with rfl | rfl | rfl | rfl
    · rw [hpos0]; simp
    · rw [hpos1]; simp
    · rw [hpos2]; simp
    · exact absurd hw_v3_zero hwi_ne
  have hB9 : ∀ Δ₁ ∈ T₀, ∀ Δ₂ ∈ T₀,
      triHull2D Δ₁ ∩ triHull2D Δ₂ = convexHull ℝ (tri2Verts Δ₁ ∩ tri2Verts Δ₂) := by
    intro Δ₁ hΔ₁ Δ₂ hΔ₂
    apply Set.Subset.antisymm
    · intro q ⟨hq₁, hq₂⟩
      obtain ⟨w₁, hw₁_carr, hw₁_eq, hw₁_nonneg, hw₁_sum, hw₁_supp⟩ := hBaryLift Δ₁ hΔ₁ q hq₁
      obtain ⟨w₂, hw₂_carr, hw₂_eq, _, _, hw₂_supp⟩ := hBaryLift Δ₂ hΔ₂ q hq₂
      have hw_eq : w₁ = w₂ := hKup_geomInj hw₁_carr hw₂_carr (hw₁_eq.trans hw₂_eq.symm)
      let S_pos : Finset (Fin K_up.n) :=
        @Finset.filter _ (fun i : Fin K_up.n => w₁ i ≠ 0) (Classical.decPred _) Finset.univ
      have hSumS : ∑ i ∈ S_pos, w₁ i = 1 := by
        rw [Finset.sum_subset (Finset.subset_univ S_pos)]
        · exact hw₁_sum
        · intro i _ hi_not
          by_contra hne
          exact hi_not ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ i, hne⟩)
      have hq_sum : q = ∑ i ∈ S_pos, w₁ i • π_XY_lin (K_up.pos i) := by
        have hq_pi : q = π_XY_lin (mkCubePt q 0) := by
          ext <;> simp [π_XY_lin, mkCubePt, BraidClosure.mkR3]
        have hgeom_pi : π_XY_lin (K_up.geomMap w₁) = ∑ i : Fin K_up.n, w₁ i • π_XY_lin (K_up.pos i) := by
          change π_XY_lin (∑ i : Fin K_up.n, w₁ i • K_up.pos i) = _
          rw [map_sum]
          simp only [map_smul]
        rw [hq_pi, ← hw₁_eq, hgeom_pi, ← Finset.sum_subset (Finset.subset_univ S_pos)]
        intro i _ hi_not
        have hw0 : w₁ i = 0 := by
          by_contra hne
          exact hi_not ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ i, hne⟩)
        rw [hw0, zero_smul]
      rw [hq_sum]
      refine (convex_convexHull ℝ (tri2Verts Δ₁ ∩ tri2Verts Δ₂)).sum_mem
        (fun i _ => hw₁_nonneg i) hSumS ?_
      intro i hi
      have hwi_ne : w₁ i ≠ 0 :=
        ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hi).2
      have hwi2_ne : w₂ i ≠ 0 := by rwa [← hw_eq]
      exact subset_convexHull ℝ (tri2Verts Δ₁ ∩ tri2Verts Δ₂)
        ⟨hw₁_supp i hwi_ne, hw₂_supp i hwi2_ne⟩
    · exact fun q hq => ⟨convexHull_mono Set.inter_subset_left hq,
        convexHull_mono Set.inter_subset_right hq⟩
  have hB8 : (⋃ Δ ∈ T₀, triHull2D Δ) = B_col2 := by
    apply Set.Subset.antisymm
    · intro q hq
      rw [Set.mem_iUnion₂] at hq
      obtain ⟨Δ, hΔ, hq_hull⟩ := hq
      obtain ⟨f, hf_list, rfl⟩ := List.mem_map.mp hΔ
      have hf : f ∈ chsBaseFlags2 planes C₂ C₂_rim := Finset.mem_toList.mp hf_list
      have hf_spec : IsChsBaseFlag2 planes C₂ C₂_rim f :=
        ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hf).2
      have hτ₂_base : f.2.2 ∈ chsBaseFaces2 planes C₂ C₂_rim := hf_spec.2.2.1
      have hτ₂_filt := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hτ₂_base
      have hx_in : mkCubePt q 0 ∈ arrClosedFace planes 1 f.2.2 := hHull_in_closed f hf q hq_hull
      have hClosed_B := (hTrapFace2 f.2.2 hτ₂_filt.1 hτ₂_filt.2.1 hτ₂_filt.2.2.1
        ⟨arrBary planes 1 f.2.2, (hC10 f.2.2 hτ₂_filt.1).2.2.1, hτ₂_filt.2.2.2⟩).2
      have hq_eq : ((mkCubePt q 0) 0, (mkCubePt q 0) 1) = q := by
        ext <;> simp [mkCubePt, BraidClosure.mkR3]
      rw [← hq_eq]
      exact hClosed_B (mkCubePt q 0) hx_in
    · have hFaceInUnion : ∀ τ₂ ∈ chsBaseFaces2 planes C₂ C₂_rim,
          ∀ x ∈ arrClosedFace planes 1 τ₂,
            (x 0, x 1) ∈ ⋃ Δ ∈ T₀, triHull2D Δ := by
        intro τ₂ hτ₂_base x hx
        have hτ₂_filt := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hτ₂_base
        have hτ₂_real : τ₂ ∈ arrRealizable planes 1 := hτ₂_filt.1
        have hrk2 : arrRank planes τ₂ = 2 := hτ₂_filt.2.1
        obtain ⟨σ₃, hσ₃_up, hle23, _⟩ := hLiftBase τ₂ hτ₂_base
        have hτ₂_act : τ₂ ∈ arrActiveVerts planes 1 chambers_up :=
          (hKup_act τ₂).mpr ⟨hτ₂_real, σ₃, hσ₃_up, hle23⟩
        have hx' := hx
        rw [hKup_face2 τ₂ hτ₂_act hrk2] at hx'
        obtain ⟨s, _, ⟨τ₀, hτ₀_act, τ₁, hτ₁_act, hrk0, hrk1, hle01, hle12, hs_img⟩, hw_mem⟩ := hx'
        obtain ⟨w, hw_simp, hw_eq⟩ := hw_mem
        have hτ₀_real : τ₀ ∈ arrRealizable planes 1 := ((hKup_act τ₀).mp hτ₀_act).1
        have hτ₁_real : τ₁ ∈ arrRealizable planes 1 := ((hKup_act τ₁).mp hτ₁_act).1
        let fl := (τ₀, τ₁, τ₂)
        have hfl_mem : fl ∈ chsBaseFlags2 planes C₂ C₂_rim :=
          (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
            ⟨Finset.mem_univ fl, hτ₀_real, hτ₁_real, hτ₂_base, hrk0, hrk1, hle01, hle12⟩
        let Δ := chsMkTri2 planes fl
        have hΔ_mem : Δ ∈ T₀ :=
          List.mem_map.mpr ⟨fl, Finset.mem_toList.mpr hfl_mem, rfl⟩
        have hSumS : ∑ i ∈ s, w i = 1 := by
          rw [Finset.sum_subset (Finset.subset_univ s)]
          · exact hw_simp.2.1
          · intro i _ hi_not
            exact hw_simp.2.2 i hi_not
        have hx_pi : (x 0, x 1) = ∑ i ∈ s, w i • π_XY_lin (K_up.pos i) := by
          change π_XY_lin x = _
          rw [← hw_eq]
          change π_XY_lin (∑ i : Fin K_up.n, w i • K_up.pos i) = _
          rw [map_sum]
          simp only [map_smul]
          rw [← Finset.sum_subset (Finset.subset_univ s)]
          intro i _ hi_not
          rw [hw_simp.2.2 i hi_not, zero_smul]
        refine Set.mem_iUnion₂.mpr ⟨Δ, hΔ_mem, ?_⟩
        rw [hx_pi]
        refine (convex_convexHull ℝ (tri2Verts Δ)).sum_mem
          (fun i _ => hw_simp.1 i) hSumS ?_
        intro i hi
        apply subset_convexHull ℝ (tri2Verts Δ)
        rw [hMkTri_verts fl, (hKup_pos i).2]
        have hVertMem : arrVertOf planes 1 chambers_up i ∈ ({τ₀, τ₁, τ₂} : Finset (ArrSign planes.length)) := by
          rw [← hs_img]
          exact Finset.mem_image_of_mem _ hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hVertMem
        rcases hVertMem with hEq | hEq | hEq
        · rw [hEq]; simp [π_XY_lin, fl]
        · rw [hEq]; simp [π_XY_lin, fl]
        · rw [hEq]; simp [π_XY_lin, fl]
      have hU_sub_clos : U_ann ⊆ closure (⋃ Δ ∈ T₀, triHull2D Δ) := by
        intro q₀ hq₀
        rw [Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨q, τ₂, hdist, hτ₂_base, hx_in⟩ := hDenseBase2 q₀ hq₀ ε hε
        have hq_eq : ((mkCubePt q 0) 0, (mkCubePt q 0) 1) = q := by
          ext <;> simp [mkCubePt, BraidClosure.mkR3]
        have hq_mem : q ∈ ⋃ Δ ∈ T₀, triHull2D Δ := by
          rw [← hq_eq]
          exact hFaceInUnion τ₂ hτ₂_base (mkCubePt q 0) hx_in
        exact ⟨q, hq_mem, hdist⟩
      have hClosedUnion : IsClosed (⋃ Δ ∈ T₀, triHull2D Δ) := by
        have hEqFin : (⋃ Δ ∈ T₀, triHull2D Δ) = ⋃ Δ ∈ (T₀.toFinset : Set _), triHull2D Δ := by
          ext p; simp
        rw [hEqFin]
        refine Set.Finite.isClosed_biUnion T₀.toFinset.finite_toSet ?_
        intro Δ _
        have hFinVerts : ({Δ.1, Δ.2.1, Δ.2.2} : Set (ℝ × ℝ)).Finite :=
          ((Set.finite_singleton Δ.2.2).insert Δ.2.1).insert Δ.1
        exact (hFinVerts.isCompact_convexHull ℝ).isClosed
      rw [hClosedUnion.closure_eq] at hU_sub_clos
      change jordanDisk2D C₂_rim \ jordanInt2D C₂ ⊆ _
      rw [← hU_clos]
      exact closure_minimal hU_sub_clos hClosedUnion
  have hB7 : List.Pairwise (fun Δ₁ Δ₂ => Disjoint (triInt2D Δ₁) (triInt2D Δ₂)) T₀ := by
    refine List.Pairwise.imp_of_mem ?_ hB5
    intro Δ₁ Δ₂ hΔ₁ hΔ₂ hne
    let a := Δ₁.1
    let b := Δ₁.2.1
    let c := Δ₁.2.2
    have hDetPos : 0 < det2D (b - a) (c - a) := hB6 Δ₁ hΔ₁
    have hab : a ≠ b := by
      intro hEq
      have hd0 : det2D (b - a) (c - a) = 0 := by
        dsimp only [a, b] at hEq ⊢
        rw [← hEq]; simp [det2D]
      linarith
    have hac : a ≠ c := by
      intro hEq
      have hd0 : det2D (b - a) (c - a) = 0 := by
        dsimp only [a, c] at hEq ⊢
        rw [← hEq]; simp [det2D]
      linarith
    have hbc : b ≠ c := by
      intro hEq
      have hd0 : det2D (b - a) (c - a) = 0 := by
        dsimp only [b, c] at hEq ⊢
        rw [← hEq]; simp [det2D]; ring
      linarith
    let S₁ : Finset (ℝ × ℝ) := {a, b, c}
    let S₂ : Finset (ℝ × ℝ) := {Δ₂.1, Δ₂.2.1, Δ₂.2.2}
    have hCard1 : S₁.card = 3 := by
      dsimp only [S₁]
      rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
          Finset.card_insert_of_notMem (by simp [hbc]),
          Finset.card_singleton]
    have hCard2 : S₂.card ≤ 3 := by
      dsimp only [S₂]
      have h1 := Finset.card_insert_le Δ₂.1 ({Δ₂.2.1, Δ₂.2.2} : Finset (ℝ × ℝ))
      have h2 := Finset.card_insert_le Δ₂.2.1 ({Δ₂.2.2} : Finset (ℝ × ℝ))
      rw [Finset.card_singleton] at h2
      omega
    have hNotSub : ¬ (tri2Verts Δ₁ ⊆ tri2Verts Δ₂) := by
      intro hSub
      have hFinSub : S₁ ⊆ S₂ := by
        intro x hx
        have hx1 : x ∈ tri2Verts Δ₁ := by simpa [S₁, a, b, c, tri2Verts] using hx
        have hx2 : x ∈ tri2Verts Δ₂ := hSub hx1
        simpa [S₂, tri2Verts] using hx2
      have hFinEq : S₁ = S₂ := Finset.eq_of_subset_of_card_le hFinSub (by omega)
      have hSetEq : tri2Verts Δ₁ = tri2Verts Δ₂ := by
        ext x
        have hiff := Finset.ext_iff.mp hFinEq x
        simpa [S₁, S₂, a, b, c, tri2Verts] using hiff
      exact hne (hVertInj Δ₁ hΔ₁ Δ₂ hΔ₂ hSetEq)
    have hMissing : a ∉ tri2Verts Δ₂ ∨ b ∉ tri2Verts Δ₂ ∨ c ∉ tri2Verts Δ₂ := by
      by_contra hAll
      push_neg at hAll
      apply hNotSub
      intro x hx
      rcases hx with rfl | rfl | rfl
      · exact hAll.1
      · exact hAll.2.1
      · exact hAll.2.2
    have hInterEdges : triHull2D Δ₁ ∩ triHull2D Δ₂ ⊆ triEdges2D Δ₁ := by
      rw [hB9 Δ₁ hΔ₁ Δ₂ hΔ₂]
      rcases hMissing with ha_out | hb_out | hc_out
      · have hSubPair : tri2Verts Δ₁ ∩ tri2Verts Δ₂ ⊆ ({b, c} : Set (ℝ × ℝ)) := by
          rintro x ⟨hx1, hx2⟩
          rcases hx1 with rfl | rfl | rfl
          · exact absurd hx2 ha_out
          · exact Or.inl rfl
          · exact Or.inr rfl
        intro q hq
        have hq_seg : q ∈ segment ℝ b c := by
          rw [← convexHull_pair b c]
          exact convexHull_mono hSubPair hq
        exact Or.inl (Or.inr hq_seg)
      · have hSubPair : tri2Verts Δ₁ ∩ tri2Verts Δ₂ ⊆ ({c, a} : Set (ℝ × ℝ)) := by
          rintro x ⟨hx1, hx2⟩
          rcases hx1 with rfl | rfl | rfl
          · exact Or.inr rfl
          · exact absurd hx2 hb_out
          · exact Or.inl rfl
        intro q hq
        have hq_seg : q ∈ segment ℝ c a := by
          rw [← convexHull_pair c a]
          exact convexHull_mono hSubPair hq
        exact Or.inr hq_seg
      · have hSubPair : tri2Verts Δ₁ ∩ tri2Verts Δ₂ ⊆ ({a, b} : Set (ℝ × ℝ)) := by
          rintro x ⟨hx1, hx2⟩
          rcases hx1 with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hx2 hc_out
        intro q hq
        have hq_seg : q ∈ segment ℝ a b := by
          rw [← convexHull_pair a b]
          exact convexHull_mono hSubPair hq
        exact Or.inl (Or.inl hq_seg)
    rw [Set.disjoint_left]
    intro q hq₁ hq₂
    exact hq₁.2 (hInterEdges ⟨hq₁.1, hq₂.1⟩)
  exact ⟨hB4, hB5, hB6, hB7, hB8, hB9, hB13⟩


theorem chs_base_tri_bdry_and_radial_deg_two : ∀ (planes : List (R3 × ℝ)) (C₂ C₂_rim C₂_sub : List (ℝ × ℝ)),
      jordanDisk2D C₂_rim ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} →
      IsCompact (jordanDisk2D C₂) →
      IsCompact (jordanDisk2D C₂_rim) →
      IsOpen (jordanInt2D C₂) →
      IsOpen (jordanInt2D C₂_rim) →
      jordanDisk2D C₂ ⊆ jordanInt2D C₂_rim →
      IsCompact (jordanDisk2D C₂_rim \ jordanInt2D C₂) →
      HasCubeGridPlanes planes 1 1 →
      ArrPosetDiamondAndCarrierSpec planes 1 1 →
      ChsPolySubdivAndTrapSpec planes C₂ C₂_rim C₂_sub →
      (let T₀ := chsBuildBaseT0 planes C₂ C₂_rim
       (∀ Δ ∈ T₀, ∀ p ∈ tri2Verts Δ, p ∈ polyEdgeSet2D C₂ ↔ p ∈ C₂_sub) ∧
       (∀ j : Fin C₂_sub.length,
         let u₀ := C₂_sub[j.val]'j.isLt
         let u₁ := C₂_sub[(j.val + 1) % C₂_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))
         ∃! Δ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
           Δ ∈ T₀ ∧ ({u₀, u₁} : Set (ℝ × ℝ)) ⊆ tri2Verts Δ) ∧
       (∀ u ∈ C₂_sub, ∀ v : ℝ × ℝ, v ∉ polyEdgeSet2D C₂ →
         (∃ Δ ∈ T₀, ({u, v} : Set (ℝ × ℝ)) ⊆ tri2Verts Δ) →
         ∃ Δ₁ ∈ T₀, ∃ Δ₂ ∈ T₀, Δ₁ ≠ Δ₂ ∧
           ({u, v} : Set (ℝ × ℝ)) ⊆ tri2Verts Δ₁ ∧
           ({u, v} : Set (ℝ × ℝ)) ⊆ tri2Verts Δ₂ ∧
           ∀ Δ ∈ T₀, ({u, v} : Set (ℝ × ℝ)) ⊆ tri2Verts Δ → Δ = Δ₁ ∨ Δ = Δ₂)) :=
by
  classical
  intro planes C₂ C₂_rim C₂_sub
    hRim_sub _hComp_C2 hComp_rim hOpen_C2 _hOpen_rim hC2_sub_rim
    hComp_Bcol2 hGrid hArr hTrap T₀
  rcases hArr with ⟨_hC1, hC2, _hC3, hC4, _hC5, hC6, hC7, _hC8, hC9,
    hC10, _hC11, _hC12, _hC13, _hC14, hC15, _hC16, hC17, hC18, _hC19, _hC20, _hC21⟩
  rcases hTrap with ⟨_hU_ne, hU_open, _hU_clos, _hSimp_sub, hEdge_sub, _hwRay_sub,
    hTrap7, hTrap8, hTrap9⟩
  let U_ann : Set (ℝ × ℝ) := jordanInt2D C₂_rim \ jordanDisk2D C₂
  let B_col2 : Set (ℝ × ℝ) := jordanDisk2D C₂_rim \ jordanInt2D C₂
  let π_XY : R3 → ℝ × ℝ := fun x => (x 0, x 1)
  have hCont_πXY : Continuous π_XY :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).prodMk
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1)

  
  have hInnerR3 : ∀ a b : R3, inner ℝ a b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
    intro a b
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have hNormSqR3 : ∀ x : R3, ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    intro x
    have hsq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at hsq
    have h0 : ‖x.ofLp 0‖ ^ 2 = x 0 ^ 2 := by
      change |x 0| ^ 2 = x 0 ^ 2; exact sq_abs _
    have h1 : ‖x.ofLp 1‖ ^ 2 = x 1 ^ 2 := by
      change |x 1| ^ 2 = x 1 ^ 2; exact sq_abs _
    have h2 : ‖x.ofLp 2‖ ^ 2 = x 2 ^ 2 := by
      change |x 2| ^ 2 = x 2 ^ 2; exact sq_abs _
    rw [h0, h1, h2] at hsq
    exact hsq
  have hMk_id : ∀ x : R3, x 2 = 0 → mkCubePt (x 0, x 1) 0 = x := by
    intro x hx2
    ext j
    fin_cases j <;> simp [mkCubePt, BraidClosure.mkR3, hx2]
  have hMk_inj : Function.Injective (fun p : ℝ × ℝ => mkCubePt p 0) := by
    intro p q h
    have h0 : (mkCubePt p 0) 0 = (mkCubePt q 0) 0 := congrArg (fun v : R3 => v 0) h
    have h1 : (mkCubePt p 0) 1 = (mkCubePt q 0) 1 := congrArg (fun v : R3 => v 1) h
    exact Prod.ext h0 h1
  have hPtSign_eq1_iff : ∀ (x : R3) (i : Fin planes.length),
      arrPtSign planes x i = 1 ↔ inner ℝ (planes[i.val]'i.isLt).1 x = (planes[i.val]'i.isLt).2 := by
    intro x i
    unfold arrPtSign
    dsimp only
    split_ifs with hlt heq
    · exact ⟨fun h => absurd h (by decide), fun h => absurd h (ne_of_lt hlt)⟩
    · exact ⟨fun _ => heq, fun _ => rfl⟩
    · exact ⟨fun h => absurd h (by decide), fun h => absurd h heq⟩
  have hSameScaledSign : ∀ (x₁ x₂ : R3) (i : Fin planes.length) (c u s₁ s₂ : ℝ),
      c = (planes[i.val]'i.isLt).2 →
      inner ℝ (planes[i.val]'i.isLt).1 x₁ = c + s₁ * u →
      inner ℝ (planes[i.val]'i.isLt).1 x₂ = c + s₂ * u →
      ((0 < s₁ ∧ 0 < s₂) ∨ (s₁ < 0 ∧ s₂ < 0)) →
      arrPtSign planes x₁ i = arrPtSign planes x₂ i := by
    intro x₁ x₂ i c u s₁ s₂ hc hx₁ hx₂ hs
    unfold arrPtSign
    dsimp only
    rw [hx₁, hx₂, ← hc]
    rcases lt_trichotomy u 0 with hu_neg | rfl | hu_pos
    · rcases hs with ⟨hs₁, hs₂⟩ | ⟨hs₁, hs₂⟩
      · have h1 : c + s₁ * u < c := by nlinarith
        have h2 : c + s₂ * u < c := by nlinarith
        simp only [h1, h2, ↓reduceIte]
      · have h1 : ¬ (c + s₁ * u < c) := by nlinarith
        have h1' : c + s₁ * u ≠ c := by nlinarith
        have h2 : ¬ (c + s₂ * u < c) := by nlinarith
        have h2' : c + s₂ * u ≠ c := by nlinarith
        simp only [h1, h1', h2, h2', ↓reduceIte]
    · simp
    · rcases hs with ⟨hs₁, hs₂⟩ | ⟨hs₁, hs₂⟩
      · have h1 : ¬ (c + s₁ * u < c) := by nlinarith
        have h1' : c + s₁ * u ≠ c := by nlinarith
        have h2 : ¬ (c + s₂ * u < c) := by nlinarith
        have h2' : c + s₂ * u ≠ c := by nlinarith
        simp only [h1, h1', h2, h2', ↓reduceIte]
      · have h1 : c + s₁ * u < c := by nlinarith
        have h2 : c + s₂ * u < c := by nlinarith
        simp only [h1, h2, ↓reduceIte]

  have hz0_mem : (BraidClosure.mkR3 0 0 1, (0 : ℝ)) ∈ planes := by
    apply hGrid.2.2.2
    unfold arrGridPlanes
    rw [show List.finRange 3 = [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩] from rfl,
        show List.range (2 * 1 + 1) = [0, 1, 2] from rfl]
    simp [arrAxisVec]
  obtain ⟨idx_z0, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hz0_mem
  let i_z0 : Fin planes.length := ⟨idx_z0, hidx_lt⟩
  have hi_z0 : planes[i_z0.val]'i_z0.isLt = (BraidClosure.mkR3 0 0 1, (0 : ℝ)) := hidx_eq
  have hInner_z0 : ∀ x : R3, inner ℝ (BraidClosure.mkR3 0 0 1) x = x 2 := by
    intro x
    rw [hInnerR3]
    simp [BraidClosure.mkR3]
  have hPtSign_z0 : ∀ x : R3, arrPtSign planes x i_z0 = 1 ↔ x 2 = 0 := by
    intro x
    rw [hPtSign_eq1_iff, hi_z0]
    dsimp only
    rw [hInner_z0 x]
  have hBarySign : ∀ τ ∈ arrRealizable planes 1, arrPtSign planes (arrBary planes 1 τ) = τ :=
    fun τ hτ => (hC10 τ hτ).2.2.1.2
  have hBary_z0_iff : ∀ τ ∈ arrRealizable planes 1, τ i_z0 = 1 ↔ (arrBary planes 1 τ) 2 = 0 := by
    intro τ hτ
    have h := hPtSign_z0 (arrBary planes 1 τ)
    rwa [hBarySign τ hτ] at h
  have hDown_z0 : ∀ σ ∈ arrRealizable planes 1, ∀ τ ∈ arrRealizable planes 1,
      arrSignLe σ τ → (arrBary planes 1 τ) 2 = 0 → (arrBary planes 1 σ) 2 = 0 := by
    intro σ hσ τ hτ hle hz0
    have hτ1 : τ i_z0 = 1 := (hBary_z0_iff τ hτ).mpr hz0
    have hσ1 : σ i_z0 = 1 := by
      rcases hle i_z0 with heq | h1
      · exact heq.trans hτ1
      · exact h1
    exact (hBary_z0_iff σ hσ).mp hσ1
  have hRelInt_sub_closed : ∀ τ ∈ arrRealizable planes 1,
      arrRelInt planes 1 τ ⊆ arrClosedFace planes 1 τ := by
    intro τ hτ
    rw [(hC10 τ hτ).2.2.2]
    exact subset_closure

  
  have hMkTri_verts : ∀ f : ArrSign planes.length × ArrSign planes.length × ArrSign planes.length,
      tri2Verts (chsMkTri2 planes f) =
        {((arrBary planes 1 f.1) 0, (arrBary planes 1 f.1) 1),
         ((arrBary planes 1 f.2.1) 0, (arrBary planes 1 f.2.1) 1),
         ((arrBary planes 1 f.2.2) 0, (arrBary planes 1 f.2.2) 1)} := by
    intro f
    unfold chsMkTri2
    dsimp only
    split_ifs
    · rfl
    · ext p
      simp only [tri2Verts, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
  have hFlag_lift_verts : ∀ f ∈ chsBaseFlags2 planes C₂ C₂_rim,
      (fun p => mkCubePt p 0) '' tri2Verts (chsMkTri2 planes f) =
        {arrBary planes 1 f.1, arrBary planes 1 f.2.1, arrBary planes 1 f.2.2} := by
    intro f hf
    have hf' : IsChsBaseFlag2 planes C₂ C₂_rim f :=
      ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hf).2
    rcases hf' with ⟨hf0, hf1, hf2_base, _, _, hle01, hle12⟩
    have hf2_filt := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hf2_base
    have hf2_real : f.2.2 ∈ arrRealizable planes 1 := hf2_filt.1
    have hb2_z0 : (arrBary planes 1 f.2.2) 2 = 0 := hf2_filt.2.2.1
    have hb1_z0 : (arrBary planes 1 f.2.1) 2 = 0 := hDown_z0 f.2.1 hf1 f.2.2 hf2_real hle12 hb2_z0
    have hb0_z0 : (arrBary planes 1 f.1) 2 = 0 := hDown_z0 f.1 hf0 f.2.1 hf1 hle01 hb1_z0
    rw [hMkTri_verts f]
    simp only [Set.image_insert_eq, Set.image_singleton,
      hMk_id _ hb0_z0, hMk_id _ hb1_z0, hMk_id _ hb2_z0]
  have hFlag_sign_verts : ∀ f ∈ chsBaseFlags2 planes C₂ C₂_rim,
      arrPtSign planes '' ((fun p => mkCubePt p 0) '' tri2Verts (chsMkTri2 planes f)) =
        {f.1, f.2.1, f.2.2} := by
    intro f hf
    have hf' : IsChsBaseFlag2 planes C₂ C₂_rim f :=
      ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hf).2
    rcases hf' with ⟨hf0, hf1, hf2_base, _, _, _, _⟩
    have hf2_real : f.2.2 ∈ arrRealizable planes 1 :=
      ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hf2_base).1
    rw [hFlag_lift_verts f hf]
    simp only [Set.image_insert_eq, Set.image_singleton,
      hBarySign f.1 hf0, hBarySign f.2.1 hf1, hBarySign f.2.2 hf2_real]
  have hMkTri_inj : ∀ f₁ ∈ chsBaseFlags2 planes C₂ C₂_rim,
      ∀ f₂ ∈ chsBaseFlags2 planes C₂ C₂_rim,
      chsMkTri2 planes f₁ = chsMkTri2 planes f₂ → f₁ = f₂ := by
    intro f₁ hf₁ f₂ hf₂ hEq
    have hf₁' : IsChsBaseFlag2 planes C₂ C₂_rim f₁ :=
      ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hf₁).2
    have hf₂' : IsChsBaseFlag2 planes C₂ C₂_rim f₂ :=
      ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hf₂).2
    have hrk1_0 : arrRank planes f₁.1 = 0 := hf₁'.2.2.2.1
    have hrk1_1 : arrRank planes f₁.2.1 = 1 := hf₁'.2.2.2.2.1
    have hrk1_2 : arrRank planes f₁.2.2 = 2 :=
      ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hf₁'.2.2.1).2.1
    have hrk2_0 : arrRank planes f₂.1 = 0 := hf₂'.2.2.2.1
    have hrk2_1 : arrRank planes f₂.2.1 = 1 := hf₂'.2.2.2.2.1
    have hrk2_2 : arrRank planes f₂.2.2 = 2 :=
      ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hf₂'.2.2.1).2.1
    have hSetEq : ({f₁.1, f₁.2.1, f₁.2.2} : Set (ArrSign planes.length)) =
        {f₂.1, f₂.2.1, f₂.2.2} := by
      calc ({f₁.1, f₁.2.1, f₁.2.2} : Set _)
          = arrPtSign planes '' ((fun p => mkCubePt p 0) '' tri2Verts (chsMkTri2 planes f₁)) :=
            (hFlag_sign_verts f₁ hf₁).symm
        _ = arrPtSign planes '' ((fun p => mkCubePt p 0) '' tri2Verts (chsMkTri2 planes f₂)) := by
            rw [hEq]
        _ = {f₂.1, f₂.2.1, f₂.2.2} := hFlag_sign_verts f₂ hf₂
    have hm0 : f₁.1 ∈ ({f₂.1, f₂.2.1, f₂.2.2} : Set _) := by rw [← hSetEq]; simp
    have hm1 : f₁.2.1 ∈ ({f₂.1, f₂.2.1, f₂.2.2} : Set _) := by rw [← hSetEq]; simp
    have hm2 : f₁.2.2 ∈ ({f₂.1, f₂.2.1, f₂.2.2} : Set _) := by rw [← hSetEq]; simp
    have he0 : f₁.1 = f₂.1 := by
      rcases hm0 with h | h | h
      · exact h
      · exfalso; have := congrArg (arrRank planes) h; omega
      · exfalso; have := congrArg (arrRank planes) h; omega
    have he1 : f₁.2.1 = f₂.2.1 := by
      rcases hm1 with h | h | h
      · exfalso; have := congrArg (arrRank planes) h; omega
      · exact h
      · exfalso; have := congrArg (arrRank planes) h; omega
    have he2 : f₁.2.2 = f₂.2.2 := by
      rcases hm2 with h | h | h
      · exfalso; have := congrArg (arrRank planes) h; omega
      · exfalso; have := congrArg (arrRank planes) h; omega
      · exact h
    exact Prod.ext he0 (Prod.ext he1 he2)

  have hT0_iff : ∀ Δ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      Δ ∈ T₀ ↔ ∃ f ∈ chsBaseFlags2 planes C₂ C₂_rim, chsMkTri2 planes f = Δ := by
    intro Δ
    change Δ ∈ (chsBaseFlags2 planes C₂ C₂_rim).toList.map (chsMkTri2 planes) ↔ _
    simp only [List.mem_map, Finset.mem_toList]

  have hB10 : ∀ Δ ∈ T₀, ∀ p ∈ tri2Verts Δ, p ∈ polyEdgeSet2D C₂ ↔ p ∈ C₂_sub := by
    intro Δ hΔ p hp
    constructor
    · intro hp_edge
      obtain ⟨f, hf, rfl⟩ := (hT0_iff Δ).mp hΔ
      have hf' : IsChsBaseFlag2 planes C₂ C₂_rim f :=
        ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hf).2
      rcases hf' with ⟨hf0, hf1, hf2_base, hrk0, hrk1, hle01, hle12⟩
      have hf2_filt := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hf2_base
      have hf2_real : f.2.2 ∈ arrRealizable planes 1 := hf2_filt.1
      have hb2_z0 : (arrBary planes 1 f.2.2) 2 = 0 := hf2_filt.2.2.1
      have hb1_z0 : (arrBary planes 1 f.2.1) 2 = 0 := hDown_z0 f.2.1 hf1 f.2.2 hf2_real hle12 hb2_z0
      have hb0_z0 : (arrBary planes 1 f.1) 2 = 0 := hDown_z0 f.1 hf0 f.2.1 hf1 hle01 hb1_z0
      rw [hMkTri_verts f] at hp
      rcases hp with rfl | rfl | rfl
      · exact (hTrap8 f.1 hf0 (by omega) hb0_z0).mp hp_edge
      · exact (hTrap8 f.2.1 hf1 (by omega) hb1_z0).mp hp_edge
      · exfalso
        exact hf2_filt.2.2.2.2 (Or.inl hp_edge)
    · intro hp_sub
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp_sub
      rw [← hEdge_sub]
      exact Set.mem_iUnion.mpr ⟨⟨i, hi⟩, left_mem_segment ℝ _ _⟩

  have hB11 : ∀ j : Fin C₂_sub.length,
      let u₀ := C₂_sub[j.val]'j.isLt
      let u₁ := C₂_sub[(j.val + 1) % C₂_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))
      ∃! Δ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
        Δ ∈ T₀ ∧ ({u₀, u₁} : Set (ℝ × ℝ)) ⊆ tri2Verts Δ := by
    intro j u₀ u₁
    obtain ⟨τ₀, hτ₀_real, τ₁, hτ₁_real, hrk0, hrk1, hle01, _hz0_0, _hz0_1,
      hPairEq, τ₂_star, ⟨hτ₂_base, hle12⟩, hτ₂_uniq⟩ := hTrap9 j
    let f_star : ArrSign planes.length × ArrSign planes.length × ArrSign planes.length :=
      (τ₀, τ₁, τ₂_star)
    have hf_star : f_star ∈ chsBaseFlags2 planes C₂ C₂_rim :=
      (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
        ⟨Finset.mem_univ _, hτ₀_real, hτ₁_real, hτ₂_base, hrk0, hrk1, hle01, hle12⟩
    refine ⟨chsMkTri2 planes f_star, ⟨(hT0_iff _).mpr ⟨f_star, hf_star, rfl⟩, ?_⟩, ?_⟩
    · refine (Set.image_subset_image_iff hMk_inj).mp ?_
      rw [Set.image_insert_eq, Set.image_singleton, hPairEq, hFlag_lift_verts f_star hf_star]
      intro x hx
      rcases hx with rfl | rfl <;> simp [f_star]
    · rintro Δ' ⟨hΔ'_mem, hSub'⟩
      obtain ⟨f', hf', rfl⟩ := (hT0_iff Δ').mp hΔ'_mem
      have hf'_spec : IsChsBaseFlag2 planes C₂ C₂_rim f' :=
        ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hf').2
      have hrk'_0 : arrRank planes f'.1 = 0 := hf'_spec.2.2.2.1
      have hrk'_1 : arrRank planes f'.2.1 = 1 := hf'_spec.2.2.2.2.1
      have hrk'_2 : arrRank planes f'.2.2 = 2 :=
        ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hf'_spec.2.2.1).2.1
      have hSubLift : ({arrBary planes 1 τ₀, arrBary planes 1 τ₁} : Set R3) ⊆
          (fun p => mkCubePt p 0) '' tri2Verts (chsMkTri2 planes f') := by
        rw [← hPairEq]
        rintro x (rfl | rfl)
        · exact Set.mem_image_of_mem (fun p => mkCubePt p 0) (hSub' (Or.inl rfl))
        · exact Set.mem_image_of_mem (fun p => mkCubePt p 0) (hSub' (Or.inr rfl))
      have hSubSign : ({τ₀, τ₁} : Set (ArrSign planes.length)) ⊆ {f'.1, f'.2.1, f'.2.2} := by
        rw [← hFlag_sign_verts f' hf']
        have hImg := Set.image_mono (f := arrPtSign planes) hSubLift
        simpa only [Set.image_insert_eq, Set.image_singleton,
          hBarySign τ₀ hτ₀_real, hBarySign τ₁ hτ₁_real] using hImg
      have hm0 : τ₀ ∈ ({f'.1, f'.2.1, f'.2.2} : Set _) := hSubSign (by simp)
      have hm1 : τ₁ ∈ ({f'.1, f'.2.1, f'.2.2} : Set _) := hSubSign (by simp)
      have he0 : f'.1 = τ₀ := by
        rcases hm0 with h | h | h
        · exact h.symm
        · exfalso; have := congrArg (arrRank planes) h; omega
        · exfalso; have := congrArg (arrRank planes) h; omega
      have he1 : f'.2.1 = τ₁ := by
        rcases hm1 with h | h | h
        · exfalso; have := congrArg (arrRank planes) h; omega
        · exact h.symm
        · exfalso; have := congrArg (arrRank planes) h; omega
      have he2 : f'.2.2 = τ₂_star := by
        apply hτ₂_uniq
        refine ⟨hf'_spec.2.2.1, ?_⟩
        have hle' := hf'_spec.2.2.2.2.2.2
        rwa [he1] at hle'
      have hf_eq : f' = f_star := Prod.ext he0 (Prod.ext he1 he2)
      rw [hf_eq]

  
  have hFaceTrap : ∀ τ₂ ∈ arrRealizable planes 1,
      arrRank planes τ₂ = 2 →
      (arrBary planes 1 τ₂) 2 = 0 →
      (∃ y₀ ∈ arrRelInt planes 1 τ₂, (y₀ 0, y₀ 1) ∈ U_ann) →
      τ₂ ∈ chsBaseFaces2 planes C₂ C₂_rim ∧
      ∀ x ∈ arrClosedFace planes 1 τ₂, (x 0, x 1) ∈ B_col2 := by
    intro τ₂ hτ₂ hrk2 hz0 ⟨y₀, hy₀_rel, hy₀_U⟩
    let S : Set (ℝ × ℝ) := π_XY '' arrRelInt planes 1 τ₂
    have hPreconn_S : IsPreconnected S :=
      ((hC7 τ₂ hτ₂).2.2.2).isPreconnected.image π_XY hCont_πXY.continuousOn
    have hNoEdge_C2 : ∀ q ∈ S, q ∉ polyEdgeSet2D C₂ := by
      rintro q ⟨x, hx, rfl⟩ hq_edge
      have hle1 := (hTrap7 C₂ (by simp) τ₂ hτ₂ ⟨x, hx, hq_edge⟩).2 hz0
      omega
    have hNoEdge_rim : ∀ q ∈ S, q ∉ polyEdgeSet2D C₂_rim := by
      rintro q ⟨x, hx, rfl⟩ hq_edge
      have hle1 := (hTrap7 C₂_rim (by simp) τ₂ hτ₂ ⟨x, hx, hq_edge⟩).2 hz0
      omega
    let U₂ : Set (ℝ × ℝ) := jordanInt2D C₂ ∪ (jordanDisk2D C₂_rim)ᶜ
    have hOpen_U₂ : IsOpen U₂ := hOpen_C2.union hComp_rim.isClosed.isOpen_compl
    have hDisj_U : Disjoint U_ann U₂ := by
      rw [Set.disjoint_left]
      rintro q ⟨hq_rim, hq_not_C2⟩ (hq_intC2 | hq_compl)
      · exact hq_not_C2 (Or.inr hq_intC2)
      · exact hq_compl (Or.inr hq_rim)
    have hSub_union : S ⊆ U_ann ∪ U₂ := by
      intro q hq
      by_cases hC2 : q ∈ jordanDisk2D C₂
      · rcases hC2 with hE | hI
        · exact absurd hE (hNoEdge_C2 q hq)
        · exact Or.inr (Or.inl hI)
      · by_cases hRim : q ∈ jordanDisk2D C₂_rim
        · rcases hRim with hE | hI
          · exact absurd hE (hNoEdge_rim q hq)
          · exact Or.inl ⟨hI, hC2⟩
        · exact Or.inr (Or.inr hRim)
    have hSeed : (S ∩ U_ann).Nonempty :=
      ⟨π_XY y₀, Set.mem_image_of_mem π_XY hy₀_rel, hy₀_U⟩
    have hS_sub : S ⊆ U_ann :=
      hPreconn_S.subset_left_of_subset_union hU_open hOpen_U₂ hDisj_U hSub_union hSeed
    have hb_U : ((arrBary planes 1 τ₂) 0, (arrBary planes 1 τ₂) 1) ∈ U_ann :=
      hS_sub (Set.mem_image_of_mem π_XY (hC10 τ₂ hτ₂).2.2.1)
    have hτ₂_base : τ₂ ∈ chsBaseFaces2 planes C₂ C₂_rim :=
      (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hτ₂, hrk2, hz0, hb_U⟩
    have hU_sub_B : U_ann ⊆ B_col2 := by
      rintro q ⟨hq_rim, hq_not_C2⟩
      exact ⟨Or.inr hq_rim, fun hI => hq_not_C2 (Or.inr hI)⟩
    have hRel_sub : arrRelInt planes 1 τ₂ ⊆ π_XY ⁻¹' B_col2 := by
      intro x hx
      exact hU_sub_B (hS_sub (Set.mem_image_of_mem π_XY hx))
    have hClosed_pre : IsClosed (π_XY ⁻¹' B_col2) :=
      hComp_Bcol2.isClosed.preimage hCont_πXY
    have hClos_sub : arrClosedFace planes 1 τ₂ ⊆ π_XY ⁻¹' B_col2 := by
      rw [(hC10 τ₂ hτ₂).2.2.2]
      exact closure_minimal hRel_sub hClosed_pre
    exact ⟨hτ₂_base, fun x hx => hClos_sub hx⟩

  have hDownEdge : ∀ Q ∈ ([C₂, C₂_rim] : List (List (ℝ × ℝ))),
      ∀ α ∈ arrRealizable planes 1, ∀ β ∈ arrRealizable planes 1,
      arrSignLe β α →
      ((arrBary planes 1 α) 0, (arrBary planes 1 α) 1) ∈ polyEdgeSet2D Q →
      ((arrBary planes 1 β) 0, (arrBary planes 1 β) 1) ∈ polyEdgeSet2D Q := by
    intro Q hQ α hα β hβ hle hEdge_α
    have hbβ_in : arrBary planes 1 β ∈ arrClosedFace planes 1 α :=
      (hC6 β hβ α hα).mpr hle (hRelInt_sub_closed β hβ (hC10 β hβ).2.2.1)
    exact (hTrap7 Q hQ α hα ⟨arrBary planes 1 α, (hC10 α hα).2.2.1, hEdge_α⟩).1
      (arrBary planes 1 β) hbβ_in

  have hRadInt : ∀ α ∈ arrRealizable planes 1, ∀ β ∈ arrRealizable planes 1,
      ∀ σ₂ ∈ chsBaseFaces2 planes C₂ C₂_rim,
      (arrBary planes 1 β) 2 = 0 →
      arrSignLe α β → arrSignLe β σ₂ →
      ((arrBary planes 1 α) 0, (arrBary planes 1 α) 1) ∈ polyEdgeSet2D C₂ →
      ((arrBary planes 1 β) 0, (arrBary planes 1 β) 1) ∉ polyEdgeSet2D C₂ →
      ((arrBary planes 1 β) 0, (arrBary planes 1 β) 1) ∈ U_ann ∧
      arrBary planes 1 β ∈ openCube3 1 := by
    intro α hα β hβ σ₂ hσ₂_base hz0_β hle_αβ hle_β2 hu_C2 hv_not_C2
    have hσ₂_filt := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hσ₂_base
    have hσ₂_real : σ₂ ∈ arrRealizable planes 1 := hσ₂_filt.1
    have hσ₂_clos := (hFaceTrap σ₂ hσ₂_real hσ₂_filt.2.1 hσ₂_filt.2.2.1
      ⟨arrBary planes 1 σ₂, (hC10 σ₂ hσ₂_real).2.2.1, hσ₂_filt.2.2.2⟩).2
    have hbβ_in_σ₂ : arrBary planes 1 β ∈ arrClosedFace planes 1 σ₂ :=
      (hC6 β hβ σ₂ hσ₂_real).mpr hle_β2 (hRelInt_sub_closed β hβ (hC10 β hβ).2.2.1)
    have hv_B : ((arrBary planes 1 β) 0, (arrBary planes 1 β) 1) ∈ B_col2 :=
      hσ₂_clos (arrBary planes 1 β) hbβ_in_σ₂
    have hv_not_rim : ((arrBary planes 1 β) 0, (arrBary planes 1 β) 1) ∉ polyEdgeSet2D C₂_rim := by
      intro hv_rim
      have hu_rim : ((arrBary planes 1 α) 0, (arrBary planes 1 α) 1) ∈ polyEdgeSet2D C₂_rim :=
        hDownEdge C₂_rim (by simp) β hβ α hα hle_αβ hv_rim
      have hu_int_rim : ((arrBary planes 1 α) 0, (arrBary planes 1 α) 1) ∈ jordanInt2D C₂_rim :=
        hC2_sub_rim (Or.inl hu_C2)
      exact hu_int_rim.1 hu_rim
    have hv_int_rim : ((arrBary planes 1 β) 0, (arrBary planes 1 β) 1) ∈ jordanInt2D C₂_rim := by
      rcases hv_B.1 with hE | hI
      · exact absurd hE hv_not_rim
      · exact hI
    have hv_not_diskC2 : ((arrBary planes 1 β) 0, (arrBary planes 1 β) 1) ∉ jordanDisk2D C₂ := by
      rintro (hE | hI)
      · exact hv_not_C2 hE
      · exact hv_B.2 hI
    have hv_U : ((arrBary planes 1 β) 0, (arrBary planes 1 β) 1) ∈ U_ann :=
      ⟨hv_int_rim, hv_not_diskC2⟩
    have hv_sq := hRim_sub (Or.inr hv_int_rim)
    refine ⟨hv_U, ?_⟩
    intro i
    fin_cases i
    · exact hv_sq.1
    · exact hv_sq.2
    · change |(arrBary planes 1 β) 2| < 1
      rw [hz0_β, abs_zero]
      norm_num

  
  let e₀ : R3 := BraidClosure.mkR3 1 0 0
  let e₁ : R3 := BraidClosure.mkR3 0 1 0
  have he₀_z : e₀ 2 = 0 := by simp [e₀, BraidClosure.mkR3]
  have he₁_z : e₁ 2 = 0 := by simp [e₁, BraidClosure.mkR3]
  have hFinrank2 : ∀ (M : Submodule ℝ R3),
      e₀ ∈ M → e₁ ∈ M → (∀ w ∈ M, w 2 = 0) → Module.finrank ℝ M = 2 := by
    intro M he0 he1 hz
    let φ : (ℝ × ℝ) →ₗ[ℝ] M := {
      toFun := fun p => ⟨p.1 • e₀ + p.2 • e₁,
        M.add_mem (M.smul_mem p.1 he0) (M.smul_mem p.2 he1)⟩
      map_add' := fun p q => by
        apply Subtype.ext
        ext j
        fin_cases j <;> simp [e₀, e₁, BraidClosure.mkR3]
      map_smul' := fun r p => by
        apply Subtype.ext
        ext j
        fin_cases j <;> simp [e₀, e₁, BraidClosure.mkR3]
    }
    have hInj : Function.Injective φ := by
      intro p q h
      have hval : (φ p).1 = (φ q).1 := congrArg Subtype.val h
      have h0 : (φ p).1 0 = (φ q).1 0 := congrArg (fun v : R3 => v 0) hval
      have h1 : (φ p).1 1 = (φ q).1 1 := congrArg (fun v : R3 => v 1) hval
      simp [φ, e₀, e₁, BraidClosure.mkR3] at h0 h1
      exact Prod.ext h0 h1
    have hSurj : Function.Surjective φ := by
      rintro ⟨w, hw⟩
      refine ⟨(w 0, w 1), ?_⟩
      apply Subtype.ext
      ext j
      fin_cases j <;> simp [φ, e₀, e₁, BraidClosure.mkR3, hz w hw]
    have heq := (LinearEquiv.ofBijective φ ⟨hInj, hSurj⟩).finrank_eq
    rw [← heq, Module.finrank_prod, Module.finrank_self]

  have hTwoWings : ∀ (β : ArrSign planes.length) (r_ball : ℝ),
      β ∈ arrRealizable planes 1 →
      arrRank planes β = 1 →
      (arrBary planes 1 β) 2 = 0 →
      arrBary planes 1 β ∈ openCube3 1 →
      0 < r_ball →
      ∃ τ₂_a ∈ arrRealizable planes 1, ∃ τ₂_b ∈ arrRealizable planes 1, ∃ y_a y_b : R3,
        τ₂_a ≠ τ₂_b ∧
        arrRank planes τ₂_a = 2 ∧ (arrBary planes 1 τ₂_a) 2 = 0 ∧ arrSignLe β τ₂_a ∧
        arrRank planes τ₂_b = 2 ∧ (arrBary planes 1 τ₂_b) 2 = 0 ∧ arrSignLe β τ₂_b ∧
        y_a ∈ arrRelInt planes 1 τ₂_a ∧ ‖y_a - arrBary planes 1 β‖ < r_ball ∧
        y_b ∈ arrRelInt planes 1 τ₂_b ∧ ‖y_b - arrBary planes 1 β‖ < r_ball ∧
        ∀ τ₂ ∈ arrRealizable planes 1,
          arrRank planes τ₂ = 2 → (arrBary planes 1 τ₂) 2 = 0 → arrSignLe β τ₂ →
          τ₂ = τ₂_a ∨ τ₂ = τ₂_b := by
    intro β r_ball hβ hrk_β hz0_β hCube_β hr_ball
    let V : R3 := arrBary planes 1 β
    have hV_rel : V ∈ arrRelInt planes 1 β := (hC10 β hβ).2.2.1
    have hβ_iz0 : β i_z0 = 1 := (hBary_z0_iff β hβ).mpr hz0_β
    obtain ⟨α', hα'_real, ⟨hle_α'β, hne_α'β⟩, _hrk_α'1⟩ := hC15 β hβ (by omega)
    let U' : R3 := arrBary planes 1 α'
    have hz0_α' : U' 2 = 0 := hDown_z0 α' hα'_real β hβ hle_α'β hz0_β
    have hVU_ne : V ≠ U' := by
      intro hEq
      apply hne_α'β
      calc α' = arrPtSign planes U' := (hBarySign α' hα'_real).symm
        _ = arrPtSign planes V := by rw [hEq]
        _ = β := hBarySign β hβ
    let d : R3 := V - U'
    have hd_ne : d ≠ 0 := sub_ne_zero.mpr hVU_ne
    have hd2 : d 2 = 0 := by
      change V 2 - U' 2 = 0
      rw [hz0_β, hz0_α', sub_self]
    let S_d : ℝ := d 0 ^ 2 + d 1 ^ 2
    have hSd_eq : ‖d‖ ^ 2 = S_d := by
      rw [hNormSqR3 d, hd2]
      ring
    have hd_norm_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
    have hSd_pos : 0 < S_d := by
      rw [← hSd_eq]
      exact sq_pos_of_pos hd_norm_pos
    have hSd_ne : S_d ≠ 0 := ne_of_gt hSd_pos
    have hd_dir : d ∈ arrDirSubmod planes β := by
      intro i hi
      have hα'i : α' i = 1 := by
        rcases hle_α'β i with heq | h1
        · exact heq.trans hi
        · exact h1
      have hVi : inner ℝ (planes[i.val]'i.isLt).1 V = (planes[i.val]'i.isLt).2 :=
        (hPtSign_eq1_iff V i).mp (by rw [hBarySign β hβ]; exact hi)
      have hUi : inner ℝ (planes[i.val]'i.isLt).1 U' = (planes[i.val]'i.isLt).2 :=
        (hPtSign_eq1_iff U' i).mp (by rw [hBarySign α' hα'_real]; exact hα'i)
      dsimp only [d]
      rw [inner_sub_right, hVi, hUi, sub_self]
    let n_perp : R3 := BraidClosure.mkR3 (-(d 1)) (d 0) 0
    have hn0 : n_perp 0 = -(d 1) := by simp [n_perp, BraidClosure.mkR3]
    have hn1 : n_perp 1 = d 0 := by simp [n_perp, BraidClosure.mkR3]
    have hn2 : n_perp 2 = 0 := by simp [n_perp, BraidClosure.mkR3]
    have hn_sq : ‖n_perp‖ ^ 2 = S_d := by
      rw [hNormSqR3 n_perp, hn0, hn1, hn2]
      dsimp only [S_d]
      ring
    have hn_ne : n_perp ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hn_sq
      linarith
    have hn_pos : 0 < ‖n_perp‖ := norm_pos_iff.mpr hn_ne
    have hOrtho2D : ∀ w : R3, w 2 = 0 →
        w = (inner ℝ d w / S_d) • d + (inner ℝ n_perp w / S_d) • n_perp := by
      intro w hw2
      have hId : inner ℝ d w = d 0 * w 0 + d 1 * w 1 := by
        rw [hInnerR3, hd2, hw2]
        ring
      have hIn : inner ℝ n_perp w = -(d 1) * w 0 + d 0 * w 1 := by
        rw [hInnerR3, hn0, hn1, hn2, hw2]
        ring
      ext j
      fin_cases j <;> dsimp only
      · change w 0 = (inner ℝ d w / S_d) * d 0 + (inner ℝ n_perp w / S_d) * n_perp 0
        apply mul_left_cancel₀ hSd_ne
        calc S_d * w 0
            = (d 0 ^ 2 + d 1 ^ 2) * w 0 := rfl
          _ = (d 0 * w 0 + d 1 * w 1) * d 0 + (-(d 1) * w 0 + d 0 * w 1) * (-(d 1)) := by ring
          _ = inner ℝ d w * d 0 + inner ℝ n_perp w * n_perp 0 := by rw [hId, hIn, hn0]
          _ = (S_d * (inner ℝ d w / S_d)) * d 0 + (S_d * (inner ℝ n_perp w / S_d)) * n_perp 0 := by
              rw [mul_div_cancel₀ _ hSd_ne, mul_div_cancel₀ _ hSd_ne]
          _ = S_d * ((inner ℝ d w / S_d) * d 0 + (inner ℝ n_perp w / S_d) * n_perp 0) := by ring
      · change w 1 = (inner ℝ d w / S_d) * d 1 + (inner ℝ n_perp w / S_d) * n_perp 1
        apply mul_left_cancel₀ hSd_ne
        calc S_d * w 1
            = (d 0 ^ 2 + d 1 ^ 2) * w 1 := rfl
          _ = (d 0 * w 0 + d 1 * w 1) * d 1 + (-(d 1) * w 0 + d 0 * w 1) * d 0 := by ring
          _ = inner ℝ d w * d 1 + inner ℝ n_perp w * n_perp 1 := by rw [hId, hIn, hn1]
          _ = (S_d * (inner ℝ d w / S_d)) * d 1 + (S_d * (inner ℝ n_perp w / S_d)) * n_perp 1 := by
              rw [mul_div_cancel₀ _ hSd_ne, mul_div_cancel₀ _ hSd_ne]
          _ = S_d * ((inner ℝ d w / S_d) * d 1 + (inner ℝ n_perp w / S_d) * n_perp 1) := by ring
      · change w 2 = (inner ℝ d w / S_d) * d 2 + (inner ℝ n_perp w / S_d) * n_perp 2
        rw [hw2, hd2, hn2]
        ring
    have hZeroProj : ∀ (i : Fin planes.length), β i = 1 →
        inner ℝ (planes[i.val]'i.isLt).1 n_perp = 0 →
        ∀ w : R3, w 2 = 0 → inner ℝ (planes[i.val]'i.isLt).1 w = 0 := by
      intro i hβi hIn0 w hw2
      have hd0 : inner ℝ (planes[i.val]'i.isLt).1 d = 0 := hd_dir i hβi
      rw [hOrtho2D w hw2, inner_add_right, inner_smul_right, inner_smul_right, hd0, hIn0]
      ring
    have hn_not_dir : n_perp ∉ arrDirSubmod planes β := by
      intro hn_dir
      have he0_mem : e₀ ∈ arrDirSubmod planes β := by
        rw [hOrtho2D e₀ he₀_z]
        exact (arrDirSubmod planes β).add_mem
          ((arrDirSubmod planes β).smul_mem _ hd_dir)
          ((arrDirSubmod planes β).smul_mem _ hn_dir)
      have he1_mem : e₁ ∈ arrDirSubmod planes β := by
        rw [hOrtho2D e₁ he₁_z]
        exact (arrDirSubmod planes β).add_mem
          ((arrDirSubmod planes β).smul_mem _ hd_dir)
          ((arrDirSubmod planes β).smul_mem _ hn_dir)
      have hz_sub : ∀ w ∈ arrDirSubmod planes β, w 2 = 0 := by
        intro w hw
        have hw0 := hw i_z0 hβ_iz0
        rw [hi_z0] at hw0
        simpa only [hInner_z0] using hw0
      have hrk2 : arrRank planes β = 2 :=
        hFinrank2 (arrDirSubmod planes β) he0_mem he1_mem hz_sub
      omega
    have hExists_i0 : ∃ i₀ : Fin planes.length,
        β i₀ = 1 ∧ inner ℝ (planes[i₀.val]'i₀.isLt).1 n_perp ≠ 0 := by
      by_contra hAll
      apply hn_not_dir
      intro i hi
      by_contra hne
      exact hAll ⟨i, hi, hne⟩
    obtain ⟨i₀, hβ_i0, hIn_i0⟩ := hExists_i0

    obtain ⟨ε_C9, hε_C9_pos, hε_C9_spec, _⟩ := hC9 β hβ V hV_rel
    let r_cube : ℝ := min (1 - |V 0|) (min (1 - |V 1|) (1 - |V 2|))
    have hr_cube_pos : 0 < r_cube :=
      lt_min (by linarith [hCube_β 0])
        (lt_min (by linarith [hCube_β 1]) (by linarith [hCube_β 2]))
    let r_min : ℝ := min (min ε_C9 r_ball) r_cube
    have hr_min_pos : 0 < r_min :=
      lt_min (lt_min hε_C9_pos hr_ball) hr_cube_pos
    let δ : ℝ := r_min / (2 * ‖n_perp‖)
    have hδ_pos : 0 < δ := div_pos hr_min_pos (by linarith)

    have hPertWing : ∀ s : ℝ, s ≠ 0 → |s| = δ →
        let y := V + s • n_perp
        let τ := arrPtSign planes y
        τ ∈ arrRealizable planes 1 ∧
        arrRank planes τ = 2 ∧
        (arrBary planes 1 τ) 2 = 0 ∧
        arrSignLe β τ ∧
        y ∈ arrRelInt planes 1 τ ∧
        ‖y - V‖ < r_ball := by
      intro s hs_ne hs_abs y τ
      have hnorm_diff : ‖y - V‖ = r_min / 2 := by
        have hsub : y - V = s • n_perp := by dsimp [y]; abel
        rw [hsub, norm_smul, Real.norm_eq_abs, hs_abs]
        dsimp [δ]
        field_simp [ne_of_gt hn_pos]
      have hlt_min : ‖y - V‖ < r_min := by linarith
      have hr_le_C9 : r_min ≤ ε_C9 := le_trans (min_le_left _ _) (min_le_left _ _)
      have hr_le_ball : r_min ≤ r_ball := le_trans (min_le_left _ _) (min_le_right _ _)
      have hr_le_cube : r_min ≤ r_cube := min_le_right _ _
      have hy_ball_r : ‖y - V‖ < r_ball := lt_of_lt_of_le hlt_min hr_le_ball
      have hy_ball_C9 : y ∈ Metric.ball V ε_C9 := by
        rw [Metric.mem_ball, dist_eq_norm]
        exact lt_of_lt_of_le hlt_min hr_le_C9
      have hy_cube : y ∈ closedCube3 1 := by
        intro j
        have hcoord : |y j - V j| ≤ ‖y - V‖ := by
          simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (y - V) j
        have hlt_rc : |y j - V j| < r_cube :=
          lt_of_le_of_lt hcoord (lt_of_lt_of_le hlt_min hr_le_cube)
        have htri_abs : |y j| - |V j| ≤ |y j - V j| := abs_sub_abs_le_abs_sub (y j) (V j)
        have hr_le_j : r_cube ≤ 1 - |V j| := by
          fin_cases j
          · exact min_le_left _ _
          · exact le_trans (min_le_right _ _) (min_le_left _ _)
          · exact le_trans (min_le_right _ _) (min_le_right _ _)
        linarith
      have hy2 : y 2 = 0 := by
        change V 2 + s * n_perp 2 = 0
        rw [hz0_β, hn2]
        ring
      obtain ⟨hτ_real, hy_rel⟩ := hC4 y hy_cube
      have hle_βτ : arrSignLe β τ := hε_C9_spec y ⟨hy_ball_C9, hy_cube⟩
      have hτ_iz0 : τ i_z0 = 1 := (hPtSign_z0 y).mpr hy2
      have hbτ_z0 : (arrBary planes 1 τ) 2 = 0 := (hBary_z0_iff τ hτ_real).mp hτ_iz0
      have hDir_w : ∀ w : R3, w 2 = 0 → w ∈ arrDirSubmod planes τ := by
        intro w hw2 i hτi
        have hβi : β i = 1 := by
          rcases hle_βτ i with heq | h1
          · exact heq.trans hτi
          · exact h1
        have hVi : inner ℝ (planes[i.val]'i.isLt).1 V = (planes[i.val]'i.isLt).2 :=
          (hPtSign_eq1_iff V i).mp (by rw [hBarySign β hβ]; exact hβi)
        have hyi : inner ℝ (planes[i.val]'i.isLt).1 y = (planes[i.val]'i.isLt).2 :=
          (hPtSign_eq1_iff y i).mp hτi
        dsimp only [y] at hyi
        rw [inner_add_right, inner_smul_right, hVi] at hyi
        have hs_mul : s * inner ℝ (planes[i.val]'i.isLt).1 n_perp = 0 := by linarith
        have hIn0 : inner ℝ (planes[i.val]'i.isLt).1 n_perp = 0 :=
          (mul_eq_zero.mp hs_mul).resolve_left hs_ne
        exact hZeroProj i hβi hIn0 w hw2
      have hz_sub : ∀ w ∈ arrDirSubmod planes τ, w 2 = 0 := by
        intro w hw
        have hw0 := hw i_z0 hτ_iz0
        rw [hi_z0] at hw0
        simpa only [hInner_z0] using hw0
      have hrk_τ : arrRank planes τ = 2 :=
        hFinrank2 (arrDirSubmod planes τ) (hDir_w e₀ he₀_z) (hDir_w e₁ he₁_z) hz_sub
      exact ⟨hτ_real, hrk_τ, hbτ_z0, hle_βτ, hy_rel, hy_ball_r⟩

    let y_a : R3 := V + δ • n_perp
    let y_b : R3 := V + (-δ) • n_perp
    let τ₂_a : ArrSign planes.length := arrPtSign planes y_a
    let τ₂_b : ArrSign planes.length := arrPtSign planes y_b
    obtain ⟨hτa_real, hτa_rk, hτa_z0, hle_βa, hya_rel, hya_ball⟩ :=
      hPertWing δ (ne_of_gt hδ_pos) (abs_of_pos hδ_pos)
    obtain ⟨hτb_real, hτb_rk, hτb_z0, hle_βb, hyb_rel, hyb_ball⟩ :=
      hPertWing (-δ) (neg_ne_zero.mpr (ne_of_gt hδ_pos)) (by rw [abs_neg, abs_of_pos hδ_pos])

    have hne_ab : τ₂_a ≠ τ₂_b := by
      intro hEq
      have hEq_i0 : τ₂_a i₀ = τ₂_b i₀ := congrFun hEq i₀
      have hVi0 : inner ℝ (planes[i₀.val]'i₀.isLt).1 V = (planes[i₀.val]'i₀.isLt).2 :=
        (hPtSign_eq1_iff V i₀).mp (by rw [hBarySign β hβ]; exact hβ_i0)
      have hya_i0 : inner ℝ (planes[i₀.val]'i₀.isLt).1 y_a =
          (planes[i₀.val]'i₀.isLt).2 + δ * inner ℝ (planes[i₀.val]'i₀.isLt).1 n_perp := by
        dsimp [y_a]
        rw [inner_add_right, inner_smul_right, hVi0]
      have hyb_i0 : inner ℝ (planes[i₀.val]'i₀.isLt).1 y_b =
          (planes[i₀.val]'i₀.isLt).2 + (-δ) * inner ℝ (planes[i₀.val]'i₀.isLt).1 n_perp := by
        dsimp [y_b]
        rw [inner_add_right, inner_smul_right, hVi0]
      dsimp only [τ₂_a, τ₂_b] at hEq_i0
      unfold arrPtSign at hEq_i0
      dsimp only at hEq_i0
      rw [hya_i0, hyb_i0] at hEq_i0
      let c₀ := (planes[i₀.val]'i₀.isLt).2
      let u₀ := inner ℝ (planes[i₀.val]'i₀.isLt).1 n_perp
      change (if c₀ + δ * u₀ < c₀ then (0 : Fin 3) else if c₀ + δ * u₀ = c₀ then 1 else 2) =
          (if c₀ + -δ * u₀ < c₀ then (0 : Fin 3) else if c₀ + -δ * u₀ = c₀ then 1 else 2) at hEq_i0
      rcases lt_or_gt_of_ne hIn_i0 with hu_neg | hu_pos
      · have h1 : c₀ + δ * u₀ < c₀ := by nlinarith
        have h2 : ¬ (c₀ + -δ * u₀ < c₀) := by nlinarith
        have h2' : c₀ + -δ * u₀ ≠ c₀ := by nlinarith
        simp only [h1, h2, h2', ↓reduceIte] at hEq_i0
        exact absurd hEq_i0 (by decide)
      · have h1 : ¬ (c₀ + δ * u₀ < c₀) := by nlinarith
        have h1' : c₀ + δ * u₀ ≠ c₀ := by nlinarith
        have h2 : c₀ + -δ * u₀ < c₀ := by nlinarith
        simp only [h1, h1', h2, ↓reduceIte] at hEq_i0
        exact absurd hEq_i0 (by decide)

    refine ⟨τ₂_a, hτa_real, τ₂_b, hτb_real, y_a, y_b,
      hne_ab, hτa_rk, hτa_z0, hle_βa, hτb_rk, hτb_z0, hle_βb,
      hya_rel, hya_ball, hyb_rel, hyb_ball, ?_⟩
    intro τ₂ hτ₂_real hτ₂_rk hτ₂_z0 hle_β2
    let B : R3 := arrBary planes 1 τ₂
    have hBV2 : (B - V) 2 = 0 := by
      change B 2 - V 2 = 0
      rw [hτ₂_z0, hz0_β, sub_self]
    let lam_d : ℝ := inner ℝ d (B - V) / S_d
    let lam_n : ℝ := inner ℝ n_perp (B - V) / S_d
    have hB_exp : B = V + lam_d • d + lam_n • n_perp := by
      have hexp := hOrtho2D (B - V) hBV2
      change B - V = lam_d • d + lam_n • n_perp at hexp
      calc B = V + (B - V) := by abel
        _ = V + lam_d • d + lam_n • n_perp := by rw [hexp]; abel
    have hInner_B_act : ∀ i : Fin planes.length, β i = 1 →
        inner ℝ (planes[i.val]'i.isLt).1 B =
          (planes[i.val]'i.isLt).2 + lam_n * inner ℝ (planes[i.val]'i.isLt).1 n_perp := by
      intro i hβi
      have hVi : inner ℝ (planes[i.val]'i.isLt).1 V = (planes[i.val]'i.isLt).2 :=
        (hPtSign_eq1_iff V i).mp (by rw [hBarySign β hβ]; exact hβi)
      have hdi : inner ℝ (planes[i.val]'i.isLt).1 d = 0 := hd_dir i hβi
      rw [hB_exp, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, hVi, hdi]
      ring
    rcases lt_trichotomy lam_n 0 with hlam_neg | hlam_zero | hlam_pos
    · right
      funext i
      by_cases hβi : β i = 1
      · have hVi : inner ℝ (planes[i.val]'i.isLt).1 V = (planes[i.val]'i.isLt).2 :=
          (hPtSign_eq1_iff V i).mp (by rw [hBarySign β hβ]; exact hβi)
        have hyb_i : inner ℝ (planes[i.val]'i.isLt).1 y_b =
            (planes[i.val]'i.isLt).2 + (-δ) * inner ℝ (planes[i.val]'i.isLt).1 n_perp := by
          dsimp [y_b]
          rw [inner_add_right, inner_smul_right, hVi]
        rw [← hBarySign τ₂ hτ₂_real]
        exact hSameScaledSign B y_b i _ _ lam_n (-δ) rfl (hInner_B_act i hβi) hyb_i
          (Or.inr ⟨hlam_neg, by linarith⟩)
      · have h1 : τ₂ i = β i := ((hle_β2 i).resolve_right hβi).symm
        have h2 : τ₂_b i = β i := ((hle_βb i).resolve_right hβi).symm
        exact h1.trans h2.symm
    · exfalso
      have hEq_β : τ₂ = β := by
        funext i
        by_cases hβi : β i = 1
        · have hBi : inner ℝ (planes[i.val]'i.isLt).1 B = (planes[i.val]'i.isLt).2 := by
            rw [hInner_B_act i hβi, hlam_zero]
            ring
          have hSign1 : τ₂ i = 1 := by
            rw [← hBarySign τ₂ hτ₂_real]
            exact (hPtSign_eq1_iff B i).mpr hBi
          exact hSign1.trans hβi.symm
        · exact ((hle_β2 i).resolve_right hβi).symm
      rw [hEq_β] at hτ₂_rk
      omega
    · left
      funext i
      by_cases hβi : β i = 1
      · have hVi : inner ℝ (planes[i.val]'i.isLt).1 V = (planes[i.val]'i.isLt).2 :=
          (hPtSign_eq1_iff V i).mp (by rw [hBarySign β hβ]; exact hβi)
        have hya_i : inner ℝ (planes[i.val]'i.isLt).1 y_a =
            (planes[i.val]'i.isLt).2 + δ * inner ℝ (planes[i.val]'i.isLt).1 n_perp := by
          dsimp [y_a]
          rw [inner_add_right, inner_smul_right, hVi]
        rw [← hBarySign τ₂ hτ₂_real]
        exact hSameScaledSign B y_a i _ _ lam_n δ rfl (hInner_B_act i hβi) hya_i
          (Or.inl ⟨hlam_pos, hδ_pos⟩)
      · have h1 : τ₂ i = β i := ((hle_β2 i).resolve_right hβi).symm
        have h2 : τ₂_a i = β i := ((hle_βa i).resolve_right hβi).symm
        exact h1.trans h2.symm

  
  refine ⟨hB10, hB11, ?_⟩
  intro u hu_sub v hv_not_C2 ⟨Δ₀, hΔ₀_mem, huv₀⟩
  have hu_C2 : u ∈ polyEdgeSet2D C₂ :=
    (hB10 Δ₀ hΔ₀_mem u (huv₀ (Or.inl rfl))).mpr hu_sub
  have huv_ne : u ≠ v := fun heq => hv_not_C2 (heq ▸ hu_C2)
  let U : R3 := mkCubePt u 0
  let V : R3 := mkCubePt v 0
  have hUV_ne : U ≠ V := fun heq => huv_ne (hMk_inj heq)
  let α : ArrSign planes.length := arrPtSign planes U
  let β : ArrSign planes.length := arrPtSign planes V

  obtain ⟨f₀, hf₀, rfl⟩ := (hT0_iff Δ₀).mp hΔ₀_mem
  rcases f₀ with ⟨σ₀, σ₁, σ₂⟩
  have hf₀_spec : IsChsBaseFlag2 planes C₂ C₂_rim (σ₀, σ₁, σ₂) :=
    ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hf₀).2
  rcases hf₀_spec with ⟨hσ₀_real, hσ₁_real, hσ₂_base, hrk_σ₀, hrk_σ₁, hle_σ₀σ₁, hle_σ₁σ₂⟩
  have hσ₂_filt := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hσ₂_base
  have hσ₂_real : σ₂ ∈ arrRealizable planes 1 := hσ₂_filt.1
  have hrk_σ₂ : arrRank planes σ₂ = 2 := hσ₂_filt.2.1

  have hUV_in_f0 : ({U, V} : Set R3) ⊆
      {arrBary planes 1 σ₀, arrBary planes 1 σ₁, arrBary planes 1 σ₂} := by
    rw [← hFlag_lift_verts (σ₀, σ₁, σ₂) hf₀]
    rintro x (rfl | rfl)
    · exact Set.mem_image_of_mem (fun p => mkCubePt p 0) (huv₀ (Or.inl rfl))
    · exact Set.mem_image_of_mem (fun p => mkCubePt p 0) (huv₀ (Or.inr rfl))
  have hU_mem0 : U ∈ ({arrBary planes 1 σ₀, arrBary planes 1 σ₁, arrBary planes 1 σ₂} : Set R3) :=
    hUV_in_f0 (Or.inl rfl)
  have hV_mem0 : V ∈ ({arrBary planes 1 σ₀, arrBary planes 1 σ₁, arrBary planes 1 σ₂} : Set R3) :=
    hUV_in_f0 (Or.inr rfl)
  have hα_props : (α = σ₀ ∨ α = σ₁ ∨ α = σ₂) ∧ U = arrBary planes 1 α := by
    rcases hU_mem0 with h | h | h
    · have hα : α = σ₀ := by dsimp [α]; rw [h, hBarySign σ₀ hσ₀_real]
      exact ⟨Or.inl hα, by rw [hα]; exact h⟩
    · have hα : α = σ₁ := by dsimp [α]; rw [h, hBarySign σ₁ hσ₁_real]
      exact ⟨Or.inr (Or.inl hα), by rw [hα]; exact h⟩
    · have hα : α = σ₂ := by dsimp [α]; rw [h, hBarySign σ₂ hσ₂_real]
      exact ⟨Or.inr (Or.inr hα), by rw [hα]; exact h⟩
  have hβ_props : (β = σ₀ ∨ β = σ₁ ∨ β = σ₂) ∧ V = arrBary planes 1 β := by
    rcases hV_mem0 with h | h | h
    · have hβ : β = σ₀ := by dsimp [β]; rw [h, hBarySign σ₀ hσ₀_real]
      exact ⟨Or.inl hβ, by rw [hβ]; exact h⟩
    · have hβ : β = σ₁ := by dsimp [β]; rw [h, hBarySign σ₁ hσ₁_real]
      exact ⟨Or.inr (Or.inl hβ), by rw [hβ]; exact h⟩
    · have hβ : β = σ₂ := by dsimp [β]; rw [h, hBarySign σ₂ hσ₂_real]
      exact ⟨Or.inr (Or.inr hβ), by rw [hβ]; exact h⟩
  obtain ⟨hα_cases, hU_bary⟩ := hα_props
  obtain ⟨hβ_cases, hV_bary⟩ := hβ_props
  have hαβ_ne : α ≠ β := by
    intro hEq
    apply hUV_ne
    rw [hU_bary, hV_bary, hEq]
  have hu_bary_xy : ((arrBary planes 1 α) 0, (arrBary planes 1 α) 1) = u := by
    rw [← hU_bary]
    rfl
  have hv_bary_xy : ((arrBary planes 1 β) 0, (arrBary planes 1 β) 1) = v := by
    rw [← hV_bary]
    rfl
  have hv_bary_z0 : (arrBary planes 1 β) 2 = 0 := by
    rw [← hV_bary]
    rfl

  have hFlag_uv_iff : ∀ f ∈ chsBaseFlags2 planes C₂ C₂_rim,
      ({u, v} : Set (ℝ × ℝ)) ⊆ tri2Verts (chsMkTri2 planes f) ↔
      α ∈ ({f.1, f.2.1, f.2.2} : Set (ArrSign planes.length)) ∧
      β ∈ ({f.1, f.2.1, f.2.2} : Set (ArrSign planes.length)) := by
    intro f hf
    rw [← Set.image_subset_image_iff hMk_inj, Set.image_insert_eq, Set.image_singleton]
    change ({U, V} : Set R3) ⊆ (fun p => mkCubePt p 0) '' tri2Verts (chsMkTri2 planes f) ↔ _
    constructor
    · intro hSub
      rw [← hFlag_sign_verts f hf]
      exact ⟨Set.mem_image_of_mem (arrPtSign planes) (hSub (Or.inl rfl)),
             Set.mem_image_of_mem (arrPtSign planes) (hSub (Or.inr rfl))⟩
    · rintro ⟨hα_in, hβ_in⟩
      rw [hFlag_lift_verts f hf]
      intro x hx
      rcases hx with rfl | rfl
      · rw [hU_bary]
        rcases hα_in with h | h | h <;> (rw [h]; simp)
      · rw [hV_bary]
        rcases hβ_in with h | h | h <;> (rw [h]; simp)

  have hα_ne_σ₂ : α ≠ σ₂ := by
    intro hEq
    have hu_Uann : u ∈ U_ann := by
      rw [← hu_bary_xy, hEq]
      exact hσ₂_filt.2.2.2
    exact hu_Uann.2 (Or.inl hu_C2)

  rcases hα_cases with hα0 | hα1 | hα2
  · 
    rcases hβ_cases with hβ0 | hβ1 | hβ2
    · exact absurd (hα0.trans hβ0.symm) hαβ_ne
    · 
      have hα_real : α ∈ arrRealizable planes 1 := hα0 ▸ hσ₀_real
      have hβ_real : β ∈ arrRealizable planes 1 := hβ1 ▸ hσ₁_real
      have hrk_α : arrRank planes α = 0 := hα0 ▸ hrk_σ₀
      have hrk_β : arrRank planes β = 1 := hβ1 ▸ hrk_σ₁
      have hle_αβ : arrSignLe α β := by rw [hα0, hβ1]; exact hle_σ₀σ₁
      have hle_βσ₂ : arrSignLe β σ₂ := by rw [hβ1]; exact hle_σ₁σ₂
      have hu_C2' : ((arrBary planes 1 α) 0, (arrBary planes 1 α) 1) ∈ polyEdgeSet2D C₂ := by
        rwa [hu_bary_xy]
      have hv_not_C2' : ((arrBary planes 1 β) 0, (arrBary planes 1 β) 1) ∉ polyEdgeSet2D C₂ := by
        rwa [hv_bary_xy]
      obtain ⟨hv_Uann, hCube_β⟩ :=
        hRadInt α hα_real β hβ_real σ₂ hσ₂_base hv_bary_z0 hle_αβ hle_βσ₂ hu_C2' hv_not_C2'
      have hOpen_pre : IsOpen (π_XY ⁻¹' U_ann) := hU_open.preimage hCont_πXY
      obtain ⟨r_ball, hr_ball_pos, hr_ball_sub⟩ :=
        Metric.isOpen_iff.mp hOpen_pre (arrBary planes 1 β) hv_Uann
      obtain ⟨τ₂_a, hτa_real, τ₂_b, hτb_real, y_a, y_b,
        hne_ab, hτa_rk, hτa_z0, hle_βa, hτb_rk, hτb_z0, hle_βb,
        hya_rel, hya_ball, hyb_rel, hyb_ball, hExhaust⟩ :=
        hTwoWings β r_ball hβ_real hrk_β hv_bary_z0 hCube_β hr_ball_pos
      have hya_U : (y_a 0, y_a 1) ∈ U_ann :=
        hr_ball_sub (by rwa [Metric.mem_ball, dist_eq_norm])
      have hyb_U : (y_b 0, y_b 1) ∈ U_ann :=
        hr_ball_sub (by rwa [Metric.mem_ball, dist_eq_norm])
      have hτa_base : τ₂_a ∈ chsBaseFaces2 planes C₂ C₂_rim :=
        (hFaceTrap τ₂_a hτa_real hτa_rk hτa_z0 ⟨y_a, hya_rel, hya_U⟩).1
      have hτb_base : τ₂_b ∈ chsBaseFaces2 planes C₂ C₂_rim :=
        (hFaceTrap τ₂_b hτb_real hτb_rk hτb_z0 ⟨y_b, hyb_rel, hyb_U⟩).1
      let f₁ : ArrSign planes.length × ArrSign planes.length × ArrSign planes.length :=
        (α, β, τ₂_a)
      let f₂ : ArrSign planes.length × ArrSign planes.length × ArrSign planes.length :=
        (α, β, τ₂_b)
      have hf₁ : f₁ ∈ chsBaseFlags2 planes C₂ C₂_rim :=
        (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
          ⟨Finset.mem_univ _, hα_real, hβ_real, hτa_base, hrk_α, hrk_β, hle_αβ, hle_βa⟩
      have hf₂ : f₂ ∈ chsBaseFlags2 planes C₂ C₂_rim :=
        (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
          ⟨Finset.mem_univ _, hα_real, hβ_real, hτb_base, hrk_α, hrk_β, hle_αβ, hle_βb⟩
      refine ⟨chsMkTri2 planes f₁, (hT0_iff _).mpr ⟨f₁, hf₁, rfl⟩,
              chsMkTri2 planes f₂, (hT0_iff _).mpr ⟨f₂, hf₂, rfl⟩, ?_, ?_, ?_, ?_⟩
      · intro hEq
        have hf_eq := hMkTri_inj f₁ hf₁ f₂ hf₂ hEq
        exact hne_ab (congrArg (fun x => x.2.2) hf_eq)
      · exact (hFlag_uv_iff f₁ hf₁).mpr ⟨by simp [f₁], by simp [f₁]⟩
      · exact (hFlag_uv_iff f₂ hf₂).mpr ⟨by simp [f₂], by simp [f₂]⟩
      · intro Δ hΔ hSub
        obtain ⟨f, hf, rfl⟩ := (hT0_iff Δ).mp hΔ
        obtain ⟨hα_in, hβ_in⟩ := (hFlag_uv_iff f hf).mp hSub
        have hf_spec : IsChsBaseFlag2 planes C₂ C₂_rim f :=
          ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hf).2
        have hf_rk0 : arrRank planes f.1 = 0 := hf_spec.2.2.2.1
        have hf_rk1 : arrRank planes f.2.1 = 1 := hf_spec.2.2.2.2.1
        have hf2_filt := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hf_spec.2.2.1
        have hf_rk2 : arrRank planes f.2.2 = 2 := hf2_filt.2.1
        have he0 : f.1 = α := by
          rcases hα_in with h | h | h
          · exact h.symm
          · exfalso; have := congrArg (arrRank planes) h; omega
          · exfalso; have := congrArg (arrRank planes) h; omega
        have he1 : f.2.1 = β := by
          rcases hβ_in with h | h | h
          · exfalso; have := congrArg (arrRank planes) h; omega
          · exact h.symm
          · exfalso; have := congrArg (arrRank planes) h; omega
        have hle_β_f2 : arrSignLe β f.2.2 := by
          have hle' := hf_spec.2.2.2.2.2.2
          rwa [he1] at hle'
        rcases hExhaust f.2.2 hf2_filt.1 hf_rk2 hf2_filt.2.2.1 hle_β_f2 with he2 | he2
        · left; rw [show f = f₁ from Prod.ext he0 (Prod.ext he1 he2)]
        · right; rw [show f = f₂ from Prod.ext he0 (Prod.ext he1 he2)]
    · 
      have hα_real : α ∈ arrRealizable planes 1 := hα0 ▸ hσ₀_real
      have hβ_base : β ∈ chsBaseFaces2 planes C₂ C₂_rim := hβ2 ▸ hσ₂_base
      have hβ_real : β ∈ arrRealizable planes 1 := hβ2 ▸ hσ₂_real
      have hrk_α : arrRank planes α = 0 := hα0 ▸ hrk_σ₀
      have hrk_β : arrRank planes β = 2 := hβ2 ▸ hrk_σ₂
      have hle_αβ : arrSignLe α β := by
        rw [hα0, hβ2]
        exact hC2 σ₀ σ₁ σ₂ hle_σ₀σ₁ hle_σ₁σ₂
      let S₁ := @Finset.filter _ (fun τ₁ : ArrSign planes.length =>
        arrRank planes τ₁ = 1 ∧ arrSignLe α τ₁ ∧ arrSignLe τ₁ β)
        (Classical.decPred _) (arrRealizable planes 1)
      have hCard2 : S₁.card = 2 := hC18 α hα_real β hβ_real hrk_α hrk_β hle_αβ
      obtain ⟨τ₁_a, τ₁_b, hne_ab, hS₁_eq⟩ := Finset.card_eq_two.mp hCard2
      have hτa_mem : τ₁_a ∈ S₁ := by rw [hS₁_eq]; simp
      have hτb_mem : τ₁_b ∈ S₁ := by rw [hS₁_eq]; simp
      obtain ⟨hτa_real, hτa_rk, hle_αa, hle_aβ⟩ :=
        (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hτa_mem
      obtain ⟨hτb_real, hτb_rk, hle_αb, hle_bβ⟩ :=
        (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hτb_mem
      let f₁ : ArrSign planes.length × ArrSign planes.length × ArrSign planes.length :=
        (α, τ₁_a, β)
      let f₂ : ArrSign planes.length × ArrSign planes.length × ArrSign planes.length :=
        (α, τ₁_b, β)
      have hf₁ : f₁ ∈ chsBaseFlags2 planes C₂ C₂_rim :=
        (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
          ⟨Finset.mem_univ _, hα_real, hτa_real, hβ_base, hrk_α, hτa_rk, hle_αa, hle_aβ⟩
      have hf₂ : f₂ ∈ chsBaseFlags2 planes C₂ C₂_rim :=
        (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
          ⟨Finset.mem_univ _, hα_real, hτb_real, hβ_base, hrk_α, hτb_rk, hle_αb, hle_bβ⟩
      refine ⟨chsMkTri2 planes f₁, (hT0_iff _).mpr ⟨f₁, hf₁, rfl⟩,
              chsMkTri2 planes f₂, (hT0_iff _).mpr ⟨f₂, hf₂, rfl⟩, ?_, ?_, ?_, ?_⟩
      · intro hEq
        have hf_eq := hMkTri_inj f₁ hf₁ f₂ hf₂ hEq
        exact hne_ab (congrArg (fun x => x.2.1) hf_eq)
      · exact (hFlag_uv_iff f₁ hf₁).mpr ⟨by simp [f₁], by simp [f₁]⟩
      · exact (hFlag_uv_iff f₂ hf₂).mpr ⟨by simp [f₂], by simp [f₂]⟩
      · intro Δ hΔ hSub
        obtain ⟨f, hf, rfl⟩ := (hT0_iff Δ).mp hΔ
        obtain ⟨hα_in, hβ_in⟩ := (hFlag_uv_iff f hf).mp hSub
        have hf_spec : IsChsBaseFlag2 planes C₂ C₂_rim f :=
          ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hf).2
        have hf_rk0 : arrRank planes f.1 = 0 := hf_spec.2.2.2.1
        have hf_rk1 : arrRank planes f.2.1 = 1 := hf_spec.2.2.2.2.1
        have hf_rk2 : arrRank planes f.2.2 = 2 :=
          ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hf_spec.2.2.1).2.1
        have he0 : f.1 = α := by
          rcases hα_in with h | h | h
          · exact h.symm
          · exfalso; have := congrArg (arrRank planes) h; omega
          · exfalso; have := congrArg (arrRank planes) h; omega
        have he2 : f.2.2 = β := by
          rcases hβ_in with h | h | h
          · exfalso; have := congrArg (arrRank planes) h; omega
          · exfalso; have := congrArg (arrRank planes) h; omega
          · exact h.symm
        have hf1_mem : f.2.1 ∈ S₁ := by
          refine (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hf_spec.2.1, hf_rk1, ?_, ?_⟩
          · have h := hf_spec.2.2.2.2.2.1; rwa [he0] at h
          · have h := hf_spec.2.2.2.2.2.2; rwa [he2] at h
        rw [hS₁_eq] at hf1_mem
        rcases Finset.mem_insert.mp hf1_mem with he1 | he1'
        · left; rw [show f = f₁ from Prod.ext he0 (Prod.ext he1 he2)]
        · right
          rw [Finset.mem_singleton] at he1'
          rw [show f = f₂ from Prod.ext he0 (Prod.ext he1' he2)]
  · 
    rcases hβ_cases with hβ0 | hβ1 | hβ2
    · exfalso
      have hα_real : α ∈ arrRealizable planes 1 := hα1 ▸ hσ₁_real
      have hβ_real : β ∈ arrRealizable planes 1 := hβ0 ▸ hσ₀_real
      have hle_βα : arrSignLe β α := by rw [hβ0, hα1]; exact hle_σ₀σ₁
      have hu_C2' : ((arrBary planes 1 α) 0, (arrBary planes 1 α) 1) ∈ polyEdgeSet2D C₂ := by
        rwa [hu_bary_xy]
      have hv_C2' : ((arrBary planes 1 β) 0, (arrBary planes 1 β) 1) ∈ polyEdgeSet2D C₂ :=
        hDownEdge C₂ (by simp) α hα_real β hβ_real hle_βα hu_C2'
      rw [hv_bary_xy] at hv_C2'
      exact hv_not_C2 hv_C2'
    · exact absurd (hα1.trans hβ1.symm) hαβ_ne
    · 
      have hα_real : α ∈ arrRealizable planes 1 := hα1 ▸ hσ₁_real
      have hβ_base : β ∈ chsBaseFaces2 planes C₂ C₂_rim := hβ2 ▸ hσ₂_base
      have hrk_α : arrRank planes α = 1 := hα1 ▸ hrk_σ₁
      have hrk_β : arrRank planes β = 2 := hβ2 ▸ hrk_σ₂
      have hle_αβ : arrSignLe α β := by rw [hα1, hβ2]; exact hle_σ₁σ₂
      have hCard2 : (arrVerts0 planes 1 α).card = 2 := hC17 α hα_real hrk_α
      obtain ⟨τ₀_a, τ₀_b, hne_ab, hV0_eq⟩ := Finset.card_eq_two.mp hCard2
      have hτa_mem : τ₀_a ∈ arrVerts0 planes 1 α := by rw [hV0_eq]; simp
      have hτb_mem : τ₀_b ∈ arrVerts0 planes 1 α := by rw [hV0_eq]; simp
      obtain ⟨hτa_real, hτa_rk, hle_aα⟩ :=
        (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hτa_mem
      obtain ⟨hτb_real, hτb_rk, hle_bα⟩ :=
        (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hτb_mem
      let f₁ : ArrSign planes.length × ArrSign planes.length × ArrSign planes.length :=
        (τ₀_a, α, β)
      let f₂ : ArrSign planes.length × ArrSign planes.length × ArrSign planes.length :=
        (τ₀_b, α, β)
      have hf₁ : f₁ ∈ chsBaseFlags2 planes C₂ C₂_rim :=
        (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
          ⟨Finset.mem_univ _, hτa_real, hα_real, hβ_base, hτa_rk, hrk_α, hle_aα, hle_αβ⟩
      have hf₂ : f₂ ∈ chsBaseFlags2 planes C₂ C₂_rim :=
        (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
          ⟨Finset.mem_univ _, hτb_real, hα_real, hβ_base, hτb_rk, hrk_α, hle_bα, hle_αβ⟩
      refine ⟨chsMkTri2 planes f₁, (hT0_iff _).mpr ⟨f₁, hf₁, rfl⟩,
              chsMkTri2 planes f₂, (hT0_iff _).mpr ⟨f₂, hf₂, rfl⟩, ?_, ?_, ?_, ?_⟩
      · intro hEq
        have hf_eq := hMkTri_inj f₁ hf₁ f₂ hf₂ hEq
        exact hne_ab (congrArg Prod.fst hf_eq)
      · exact (hFlag_uv_iff f₁ hf₁).mpr ⟨by simp [f₁], by simp [f₁]⟩
      · exact (hFlag_uv_iff f₂ hf₂).mpr ⟨by simp [f₂], by simp [f₂]⟩
      · intro Δ hΔ hSub
        obtain ⟨f, hf, rfl⟩ := (hT0_iff Δ).mp hΔ
        obtain ⟨hα_in, hβ_in⟩ := (hFlag_uv_iff f hf).mp hSub
        have hf_spec : IsChsBaseFlag2 planes C₂ C₂_rim f :=
          ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hf).2
        have hf_rk0 : arrRank planes f.1 = 0 := hf_spec.2.2.2.1
        have hf_rk1 : arrRank planes f.2.1 = 1 := hf_spec.2.2.2.2.1
        have hf_rk2 : arrRank planes f.2.2 = 2 :=
          ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hf_spec.2.2.1).2.1
        have he1 : f.2.1 = α := by
          rcases hα_in with h | h | h
          · exfalso; have := congrArg (arrRank planes) h; omega
          · exact h.symm
          · exfalso; have := congrArg (arrRank planes) h; omega
        have he2 : f.2.2 = β := by
          rcases hβ_in with h | h | h
          · exfalso; have := congrArg (arrRank planes) h; omega
          · exfalso; have := congrArg (arrRank planes) h; omega
          · exact h.symm
        have hf0_mem : f.1 ∈ arrVerts0 planes 1 α := by
          refine (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hf_spec.1, hf_rk0, ?_⟩
          have h := hf_spec.2.2.2.2.2.1; rwa [he1] at h
        rw [hV0_eq] at hf0_mem
        rcases Finset.mem_insert.mp hf0_mem with he0 | he0'
        · left; rw [show f = f₁ from Prod.ext he0 (Prod.ext he1 he2)]
        · right
          rw [Finset.mem_singleton] at he0'
          rw [show f = f₂ from Prod.ext he0' (Prod.ext he1 he2)]
  · exact absurd hα2 hα_ne_σ₂


theorem chs_base_tri_and_half_slab_cells : ∀ (planes : List (R3 × ℝ)) (C₂ C₂_rim C₂_sub : List (ℝ × ℝ))
      (ε₀ : ℝ) (cells_Φ : List PolyCell3) (Φ₂₁ : R3 → R3),
      IsSimplePoly2D C₂ →
      IsSimplePoly2D C₂_rim →
      jordanDisk2D C₂_rim ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} →
      IsCompact (jordanDisk2D C₂) →
      IsCompact (jordanDisk2D C₂_rim) →
      IsOpen (jordanInt2D C₂) →
      IsOpen (jordanInt2D C₂_rim) →
      jordanDisk2D C₂ ⊆ jordanInt2D C₂_rim →
      0 < ε₀ → ε₀ < 1 →
      (let B_col2 : Set (ℝ × ℝ) := jordanDisk2D C₂_rim \ jordanInt2D C₂
       let W_col2 : Set R3 := {x : R3 | (x 0, x 1) ∈ B_col2 ∧ |x 2| ≤ ε₀}
       IsCompact B_col2 →
       IsPolyCellPartition W_col2 cells_Φ →
       (∀ H ∈ cells_Φ, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn Φ₂₁ A (polyCellSet H)) →
       HasCubeGridPlanes planes 1 1 →
       (BraidClosure.mkR3 0 0 1, ε₀) ∈ planes →
       (BraidClosure.mkR3 0 0 (-1), ε₀) ∈ planes →
       (∀ p ∈ cells_Φ.flatten, p.1 ≠ 0 → p ∈ planes) →
       ArrPosetDiamondAndCarrierSpec planes 1 1 →
       ChsPolySubdivAndTrapSpec planes C₂ C₂_rim C₂_sub →
       CollarBaseTriSpec C₂ C₂_rim Φ₂₁ C₂_sub (chsBuildBaseT0 planes C₂ C₂_rim) ∧
       ∀ isPos : Bool,
         ChsHalfSlabCellsSpec C₂ C₂_rim ε₀ Φ₂₁ (chsBuildBaseT0 planes C₂ C₂_rim) isPos
           (chsBuildHalfTets planes C₂ C₂_rim ε₀ isPos)) :=
by
  classical
  intro planes C₂ C₂_rim C₂_sub ε₀ cells_Φ Φ₂₁
    _hSimp_C2 _hSimp_rim hRim_sub hComp_C2 hComp_rim hOpen_C2 hOpen_rim
    hC2_sub_rim hε₀ hε₀_lt1 B_col2 W_col2 hComp_Bcol2 hPart_Φ hAff_Φ
    hGrid hSlab_pos hSlab_neg hCells_Φ_sub hArr hTrap
  obtain ⟨hB4, hB5, hB6, hB7, hB8, hB9, hB13⟩ :=
    chs_base_tri_geom_and_affinity planes C₂ C₂_rim C₂_sub ε₀ cells_Φ Φ₂₁
      hRim_sub hComp_C2 hComp_rim hOpen_C2 hOpen_rim hC2_sub_rim hε₀ hε₀_lt1
      hComp_Bcol2 hPart_Φ hAff_Φ hGrid hCells_Φ_sub hArr hTrap
  obtain ⟨hB10, hB11, hB12⟩ :=
    chs_base_tri_bdry_and_radial_deg_two planes C₂ C₂_rim C₂_sub
      hRim_sub hComp_C2 hComp_rim hOpen_C2 hOpen_rim hC2_sub_rim
      hComp_Bcol2 hGrid hArr hTrap
  have hBase : CollarBaseTriSpec C₂ C₂_rim Φ₂₁ C₂_sub (chsBuildBaseT0 planes C₂ C₂_rim) :=
    ⟨hTrap.2.2.2.1, hTrap.2.2.2.2.1, hTrap.2.2.2.2.2.1,
     hB4, hB5, hB6, hB7, hB8, hB9, hB10, hB11, hB12, hB13⟩
  
  have hInnerR3 : ∀ a b : R3, inner ℝ a b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
    intro a b
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have hCrossR3 : ∀ u v w : R3,
      inner ℝ (crossR3 u v) w =
        (u 1 * v 2 - u 2 * v 1) * w 0 +
        (u 2 * v 0 - u 0 * v 2) * w 1 +
        (u 0 * v 1 - u 1 * v 0) * w 2 := by
    intro u v w
    rw [hInnerR3, crossR3]
    simp [BraidClosure.mkR3]
  have hCrossDet : ∀ a b c : R3, inner ℝ (crossR3 b c) a = det3Vec a b c := by
    intro a b c; rw [hCrossR3, det3Vec]; ring
  have hCrossZ1 : ∀ a b : R3, inner ℝ (crossR3 a b) a = 0 := by
    intro a b; rw [hCrossR3]; ring
  have hCrossZ2 : ∀ a b : R3, inner ℝ (crossR3 a b) b = 0 := by
    intro a b; rw [hCrossR3]; ring
  have hDetCyc : ∀ a b c : R3, det3Vec b c a = det3Vec a b c := by
    intro a b c; simp only [det3Vec]; ring
  have hCramerGen : ∀ (a b c w : R3) (j : Fin 3),
      inner ℝ (crossR3 b c) w * a j +
      inner ℝ (crossR3 c a) w * b j +
      inner ℝ (crossR3 a b) w * c j = det3Vec a b c * w j := by
    intro a b c w j
    rw [hCrossR3, hCrossR3, hCrossR3, det3Vec]
    fin_cases j <;> dsimp <;> ring
  have hTetHull : ∀ T : Tet3, 0 < tetDet T →
      polyCellSet (tetCell T) = convexHull ℝ (tetVertSet3 T) := by
    intro T hD
    have hD_ne : tetDet T ≠ 0 := ne_of_gt hD
    let u₁ : R3 := T.2.1 - T.1
    let u₂ : R3 := T.2.2.1 - T.1
    let u₃ : R3 := T.2.2.2 - T.1
    have hN1_u1 : inner ℝ (tetNormal1 T) u₁ = tetDet T := hCrossDet u₁ u₂ u₃
    have hN1_u2 : inner ℝ (tetNormal1 T) u₂ = 0 := hCrossZ1 u₂ u₃
    have hN1_u3 : inner ℝ (tetNormal1 T) u₃ = 0 := hCrossZ2 u₂ u₃
    have hN2_u1 : inner ℝ (tetNormal2 T) u₁ = 0 := hCrossZ2 u₃ u₁
    have hN2_u2 : inner ℝ (tetNormal2 T) u₂ = tetDet T :=
      (hCrossDet u₂ u₃ u₁).trans (hDetCyc u₁ u₂ u₃)
    have hN2_u3 : inner ℝ (tetNormal2 T) u₃ = 0 := hCrossZ1 u₃ u₁
    have hN3_u1 : inner ℝ (tetNormal3 T) u₁ = 0 := hCrossZ1 u₁ u₂
    have hN3_u2 : inner ℝ (tetNormal3 T) u₂ = 0 := hCrossZ2 u₁ u₂
    have hN3_u3 : inner ℝ (tetNormal3 T) u₃ = tetDet T :=
      (hCrossDet u₃ u₁ u₂).trans ((hDetCyc u₂ u₃ u₁).trans (hDetCyc u₁ u₂ u₃))
    have hRecons : ∀ x : R3,
        tetBary0 T x • T.1 + tetBary1 T x • T.2.1 +
        tetBary2 T x • T.2.2.1 + tetBary3 T x • T.2.2.2 = x := by
      intro x
      ext j
      have hCj :
          inner ℝ (tetNormal1 T) (x - T.1) * (T.2.1 j - T.1 j) +
          inner ℝ (tetNormal2 T) (x - T.1) * (T.2.2.1 j - T.1 j) +
          inner ℝ (tetNormal3 T) (x - T.1) * (T.2.2.2 j - T.1 j) =
          tetDet T * (x j - T.1 j) := by
        simpa only [tetNormal1, tetNormal2, tetNormal3, tetDet, PiLp.sub_apply] using
          hCramerGen (T.2.1 - T.1) (T.2.2.1 - T.1) (T.2.2.2 - T.1) (x - T.1) j
      change (tetBary0 T x • T.1 + tetBary1 T x • T.2.1 +
        tetBary2 T x • T.2.2.1 + tetBary3 T x • T.2.2.2) j = x j
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        tetBary0, tetBary1, tetBary2, tetBary3]
      apply mul_left_cancel₀ hD_ne
      calc tetDet T *
            ((1 - inner ℝ (tetNormal1 T) (x - T.1) / tetDet T -
                  inner ℝ (tetNormal2 T) (x - T.1) / tetDet T -
                  inner ℝ (tetNormal3 T) (x - T.1) / tetDet T) * T.1 j +
              inner ℝ (tetNormal1 T) (x - T.1) / tetDet T * T.2.1 j +
              inner ℝ (tetNormal2 T) (x - T.1) / tetDet T * T.2.2.1 j +
              inner ℝ (tetNormal3 T) (x - T.1) / tetDet T * T.2.2.2 j)
          = tetDet T * T.1 j +
            (tetDet T * (inner ℝ (tetNormal1 T) (x - T.1) / tetDet T)) * (T.2.1 j - T.1 j) +
            (tetDet T * (inner ℝ (tetNormal2 T) (x - T.1) / tetDet T)) * (T.2.2.1 j - T.1 j) +
            (tetDet T * (inner ℝ (tetNormal3 T) (x - T.1) / tetDet T)) * (T.2.2.2 j - T.1 j) := by ring
        _ = tetDet T * T.1 j +
            (inner ℝ (tetNormal1 T) (x - T.1) * (T.2.1 j - T.1 j) +
             inner ℝ (tetNormal2 T) (x - T.1) * (T.2.2.1 j - T.1 j) +
             inner ℝ (tetNormal3 T) (x - T.1) * (T.2.2.2 j - T.1 j)) := by
            rw [mul_div_cancel₀ _ hD_ne, mul_div_cancel₀ _ hD_ne, mul_div_cancel₀ _ hD_ne]
            ring
        _ = tetDet T * T.1 j + tetDet T * (x j - T.1 j) := by rw [hCj]
        _ = tetDet T * x j := by ring
    apply Set.Subset.antisymm
    · intro x hx
      have hx1 : inner ℝ (-tetNormal1 T) x ≤ inner ℝ (-tetNormal1 T) T.1 :=
        hx (-tetNormal1 T, inner ℝ (-tetNormal1 T) T.1) (by simp [tetCell])
      have hx2 : inner ℝ (-tetNormal2 T) x ≤ inner ℝ (-tetNormal2 T) T.1 :=
        hx (-tetNormal2 T, inner ℝ (-tetNormal2 T) T.1) (by simp [tetCell])
      have hx3 : inner ℝ (-tetNormal3 T) x ≤ inner ℝ (-tetNormal3 T) T.1 :=
        hx (-tetNormal3 T, inner ℝ (-tetNormal3 T) T.1) (by simp [tetCell])
      have hx0 : inner ℝ (tetNormal0 T) x ≤ inner ℝ (tetNormal0 T) T.1 + tetDet T :=
        hx (tetNormal0 T, inner ℝ (tetNormal0 T) T.1 + tetDet T) (by simp [tetCell])
      rw [inner_neg_left, inner_neg_left] at hx1 hx2 hx3
      have hb1_num : 0 ≤ inner ℝ (tetNormal1 T) (x - T.1) := by
        rw [inner_sub_right]; linarith
      have hb2_num : 0 ≤ inner ℝ (tetNormal2 T) (x - T.1) := by
        rw [inner_sub_right]; linarith
      have hb3_num : 0 ≤ inner ℝ (tetNormal3 T) (x - T.1) := by
        rw [inner_sub_right]; linarith
      have hb1 : 0 ≤ tetBary1 T x := div_nonneg hb1_num (le_of_lt hD)
      have hb2 : 0 ≤ tetBary2 T x := div_nonneg hb2_num (le_of_lt hD)
      have hb3 : 0 ≤ tetBary3 T x := div_nonneg hb3_num (le_of_lt hD)
      have hsum_num :
          inner ℝ (tetNormal1 T) (x - T.1) +
          inner ℝ (tetNormal2 T) (x - T.1) +
          inner ℝ (tetNormal3 T) (x - T.1) ≤ tetDet T := by
        have h0_sub : inner ℝ (tetNormal0 T) (x - T.1) ≤ tetDet T := by
          rw [inner_sub_right]; linarith
        simpa only [tetNormal0, inner_add_left] using h0_sub
      have hb0 : 0 ≤ tetBary0 T x := by
        dsimp [tetBary0, tetBary1, tetBary2, tetBary3]
        have hdiv :
            (inner ℝ (tetNormal1 T) (x - T.1) +
             inner ℝ (tetNormal2 T) (x - T.1) +
             inner ℝ (tetNormal3 T) (x - T.1)) / tetDet T ≤ 1 :=
          (div_le_one hD).mpr hsum_num
        linarith [show (inner ℝ (tetNormal1 T) (x - T.1) +
            inner ℝ (tetNormal2 T) (x - T.1) +
            inner ℝ (tetNormal3 T) (x - T.1)) / tetDet T =
            inner ℝ (tetNormal1 T) (x - T.1) / tetDet T +
            inner ℝ (tetNormal2 T) (x - T.1) / tetDet T +
            inner ℝ (tetNormal3 T) (x - T.1) / tetDet T by ring]
      refine mem_convexHull_of_exists_fintype
        ![tetBary0 T x, tetBary1 T x, tetBary2 T x, tetBary3 T x]
        ![T.1, T.2.1, T.2.2.1, T.2.2.2] ?_ ?_ ?_ ?_
      · intro i; fin_cases i <;> assumption
      · rw [Fin.sum_univ_four]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, tetBary0]
        ring
      · intro i; fin_cases i <;> simp [tetVertSet3]
      · rw [Fin.sum_univ_four]
        simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, add_assoc]
          using hRecons x
    · refine convexHull_min ?_ ?_
      · intro v hv p hp
        have hv' : v = T.1 ∨ v = T.2.1 ∨ v = T.2.2.1 ∨ v = T.2.2.2 := by
          simpa [tetVertSet3] using hv
        simp only [tetCell, List.mem_cons, List.not_mem_nil, or_false] at hp
        have hCheck : ∀ w : R3, v = T.1 + w →
            0 ≤ inner ℝ (tetNormal1 T) w →
            0 ≤ inner ℝ (tetNormal2 T) w →
            0 ≤ inner ℝ (tetNormal3 T) w →
            inner ℝ (tetNormal1 T) w + inner ℝ (tetNormal2 T) w + inner ℝ (tetNormal3 T) w ≤ tetDet T →
            inner ℝ p.1 v ≤ p.2 := by
          intro w hvw hw1 hw2 hw3 hw0
          subst hvw
          rcases hp with rfl | rfl | rfl | rfl
          · rw [inner_neg_left, inner_neg_left, inner_add_right]; linarith
          · rw [inner_neg_left, inner_neg_left, inner_add_right]; linarith
          · rw [inner_neg_left, inner_neg_left, inner_add_right]; linarith
          · simp only [tetNormal0, inner_add_right, inner_add_left]
            linarith
        rcases hv' with rfl | rfl | rfl | rfl
        · exact hCheck 0 (by abel) (by simp) (by simp) (by simp) (by simp; linarith)
        · exact hCheck u₁ (by dsimp [u₁]; abel)
            (by linarith [hN1_u1]) (by linarith [hN2_u1]) (by linarith [hN3_u1])
            (by linarith [hN1_u1, hN2_u1, hN3_u1])
        · exact hCheck u₂ (by dsimp [u₂]; abel)
            (by linarith [hN1_u2]) (by linarith [hN2_u2]) (by linarith [hN3_u2])
            (by linarith [hN1_u2, hN2_u2, hN3_u2])
        · exact hCheck u₃ (by dsimp [u₃]; abel)
            (by linarith [hN1_u3]) (by linarith [hN2_u3]) (by linarith [hN3_u3])
            (by linarith [hN1_u3, hN2_u3, hN3_u3])
      · intro x hx y hy a b ha hb hab p hp
        rw [inner_add_right, inner_smul_right, inner_smul_right]
        calc a * inner ℝ p.1 x + b * inner ℝ p.1 y
            ≤ a * p.2 + b * p.2 :=
              add_le_add (mul_le_mul_of_nonneg_left (hx p hp) ha)
                (mul_le_mul_of_nonneg_left (hy p hp) hb)
          _ = (a + b) * p.2 := by ring
          _ = p.2 := by rw [hab, one_mul]
  refine ⟨hBase, ?_⟩
  intro isPos
  obtain ⟨hM1, hM2, hM3, hM4_hull, hM5_hull, hM6_hull⟩ :=
    chs_half_slab_chambers_and_hull_mesh planes C₂ C₂_rim C₂_sub ε₀ cells_Φ Φ₂₁ isPos
      hRim_sub hComp_C2 hComp_rim hOpen_C2 hOpen_rim hC2_sub_rim hε₀ hε₀_lt1
      hComp_Bcol2 hPart_Φ hAff_Φ hGrid hSlab_pos hSlab_neg hCells_Φ_sub hArr hTrap
  let tets := chsBuildHalfTets planes C₂ C₂_rim ε₀ isPos
  have hCellEq : ∀ T ∈ tets, polyCellSet (tetCell T) = convexHull ℝ (tetVertSet3 T) :=
    fun T hT => hTetHull T (hM3 T hT).1
  have hM4 : (⋃ T ∈ tets, polyCellSet (tetCell T)) =
      {y : R3 | (y 0, y 1) ∈ B_col2 ∧
        0 ≤ (if isPos then (1 : ℝ) else -1) * (y 2) ∧ |y 2| ≤ ε₀} := by
    have hUnionEq : (⋃ T ∈ tets, polyCellSet (tetCell T)) =
        (⋃ T ∈ tets, convexHull ℝ (tetVertSet3 T)) := by
      ext y
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨T, hT, hy⟩
        rw [hCellEq T hT] at hy
        exact ⟨T, hT, hy⟩
      · rintro ⟨T, hT, hy⟩
        rw [← hCellEq T hT] at hy
        exact ⟨T, hT, hy⟩
    exact hUnionEq.trans hM4_hull
  have hM5 : ∀ T₁ ∈ tets, ∀ T₂ ∈ tets,
      polyCellSet (tetCell T₁) ∩ polyCellSet (tetCell T₂) =
        convexHull ℝ (tetVertSet3 T₁ ∩ tetVertSet3 T₂) := by
    intro T₁ hT₁ T₂ hT₂
    rw [hCellEq T₁ hT₁, hCellEq T₂ hT₂]
    exact hM5_hull T₁ hT₁ T₂ hT₂
  have hM6 : ∀ T ∈ tets, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn Φ₂₁ A (polyCellSet (tetCell T)) := by
    intro T hT
    rw [hCellEq T hT]
    exact hM6_hull T hT
  have hv_B : ∀ T ∈ tets, ∀ v ∈ tetVertSet3 T,
      (v 0, v 1) ∈ jordanDisk2D C₂_rim \ jordanInt2D C₂ := by
    intro T hT v hv
    have hv_mem : v ∈ ⋃ T' ∈ tets, convexHull ℝ (tetVertSet3 T') :=
      Set.mem_iUnion₂.mpr ⟨T, hT, subset_convexHull ℝ (tetVertSet3 T) hv⟩
    rw [hM4_hull] at hv_mem
    exact hv_mem.1
  
  have hM7 : ∀ T ∈ tets, ∃ Δ ∈ chsBuildBaseT0 planes C₂ C₂_rim,
      {v ∈ tetVertSet3 T | v 2 = 0} ⊆ (fun p => mkCubePt p 0) '' tri2Verts Δ := by
    rcases hArr with ⟨_hC1, hC2, _hC3, _hC4, hC5, hC6, hC7, _hC8, _hC9,
      hC10, _hC11, hC12, _hC13, _hC14, _hC15, hC16, _hC17, _hC18, _hC19, _hC20, hC21⟩
    rcases hTrap with ⟨_hU_ne, _hU_open, _hU_clos, _hB1, _hB2, _hB3, hTrap7, _hTrap8, _hTrap9⟩
    let U_ann : Set (ℝ × ℝ) := jordanInt2D C₂_rim \ jordanDisk2D C₂
    let T₀ := chsBuildBaseT0 planes C₂ C₂_rim
    let chambers := chsHalfChambers planes C₂ C₂_rim ε₀ isPos
    let K := arrBuildCombMan3 planes 1 chambers
    have hCh_ne : chambers.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hEmpty
      apply hM1
      have hFl_empty : arrFlags planes 1 chambers = ∅ := by
        ext F
        unfold arrFlags
        rw [(@Finset.mem_filter _ _ (Classical.decPred _) _ _)]
        simp [IsArrFlag4, hEmpty]
      change (arrBuildCombMan3 planes 1 chambers).tets.map _ = []
      unfold arrBuildCombMan3
      simp [hFl_empty]
    have hCh_sub : ∀ τ ∈ chambers, τ ∈ arrRealizable planes 1 ∧ arrRank planes τ = 3 := by
      intro τ hτ
      have hτ' := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hτ
      exact ⟨hτ'.1, hτ'.2.1⟩
    rcases hC21 chambers hCh_ne hCh_sub with
      ⟨_hK_act, _hK_inj, _hK_img, hK_pos, _hK_ne, _hK_nodup, _hK_cov, _hK_det,
       _hK_geomInj, _hK_carr, _hK_newB, _hK_oldB, hK_flag, _hK_face2⟩
    have hz0_mem : (BraidClosure.mkR3 0 0 1, (0 : ℝ)) ∈ planes := by
      apply hGrid.2.2.2
      unfold arrGridPlanes
      rw [show List.finRange 3 = [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩] from rfl,
          show List.range (2 * 1 + 1) = [0, 1, 2] from rfl]
      simp [arrAxisVec]
    obtain ⟨idx_z0, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hz0_mem
    let i_z0 : Fin planes.length := ⟨idx_z0, hidx_lt⟩
    have hi_z0 : planes[i_z0.val]'i_z0.isLt = (BraidClosure.mkR3 0 0 1, (0 : ℝ)) := hidx_eq
    have hInner_z0 : ∀ x : R3, inner ℝ (BraidClosure.mkR3 0 0 1) x = x 2 := by
      intro x
      rw [hInnerR3]
      simp [BraidClosure.mkR3]
    have hPtSign_z0 : ∀ x : R3, arrPtSign planes x i_z0 = 1 ↔ x 2 = 0 := by
      intro x
      unfold arrPtSign
      rw [hi_z0]
      dsimp only
      rw [hInner_z0]
      constructor
      · intro h
        split_ifs at h with hlt heq
        · exact absurd h (by decide)
        · exact heq
        · exact absurd h (by decide)
      · intro hx2
        simp [hx2]
    have hBary_z0_iff : ∀ τ ∈ arrRealizable planes 1,
        τ i_z0 = 1 ↔ (arrBary planes 1 τ) 2 = 0 := by
      intro τ hτ
      have hb_rel := (hC10 τ hτ).2.2.1
      rw [← hPtSign_z0 (arrBary planes 1 τ), hb_rel.2]
    have hDown_z0 : ∀ σ ∈ arrRealizable planes 1, ∀ τ ∈ arrRealizable planes 1,
        arrSignLe σ τ → (arrBary planes 1 τ) 2 = 0 → (arrBary planes 1 σ) 2 = 0 := by
      intro σ hσ τ hτ hle hτ0
      have hτ1 : τ i_z0 = 1 := (hBary_z0_iff τ hτ).mpr hτ0
      have hσ1 : σ i_z0 = 1 := by
        rcases hle i_z0 with heq | h1
        · rw [heq, hτ1]
        · exact h1
      exact (hBary_z0_iff σ hσ).mp hσ1
    have hMkCube_id : ∀ x : R3, x 2 = 0 → mkCubePt (x 0, x 1) 0 = x := by
      intro x hx2
      ext j
      fin_cases j
      · simp [mkCubePt, BraidClosure.mkR3]
      · simp [mkCubePt, BraidClosure.mkR3]
      · simpa [mkCubePt, BraidClosure.mkR3] using hx2.symm
    let ι_XY : (ℝ × ℝ) →ₗ[ℝ] R3 := {
      toFun := fun q => mkCubePt q 0
      map_add' := fun p q => by
        ext j; fin_cases j <;> simp [mkCubePt, BraidClosure.mkR3]
      map_smul' := fun r q => by
        ext j; fin_cases j <;> simp [mkCubePt, BraidClosure.mkR3]
    }
    have hMkTri_verts : ∀ f : ArrSign planes.length × ArrSign planes.length × ArrSign planes.length,
        tri2Verts (chsMkTri2 planes f) =
          {((arrBary planes 1 f.1) 0, (arrBary planes 1 f.1) 1),
           ((arrBary planes 1 f.2.1) 0, (arrBary planes 1 f.2.1) 1),
           ((arrBary planes 1 f.2.2) 0, (arrBary planes 1 f.2.2) 1)} := by
      intro f
      unfold chsMkTri2
      dsimp only
      split_ifs
      · rfl
      · ext p
        simp only [tri2Verts, Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
    have hFlag_lift_verts : ∀ f ∈ chsBaseFlags2 planes C₂ C₂_rim,
        (fun p => mkCubePt p 0) '' tri2Verts (chsMkTri2 planes f) =
          {arrBary planes 1 f.1, arrBary planes 1 f.2.1, arrBary planes 1 f.2.2} := by
      intro f hf
      have hf' : IsChsBaseFlag2 planes C₂ C₂_rim f :=
        ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hf).2
      rcases hf' with ⟨hf0, hf1, hf2_base, _, _, hle01, hle12⟩
      have hf2_filt := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hf2_base
      have hf2_real : f.2.2 ∈ arrRealizable planes 1 := hf2_filt.1
      have hb2_z0 : (arrBary planes 1 f.2.2) 2 = 0 := hf2_filt.2.2.1
      have hb1_z0 : (arrBary planes 1 f.2.1) 2 = 0 := hDown_z0 f.2.1 hf1 f.2.2 hf2_real hle12 hb2_z0
      have hb0_z0 : (arrBary planes 1 f.1) 2 = 0 := hDown_z0 f.1 hf0 f.2.1 hf1 hle01 hb1_z0
      rw [hMkTri_verts f]
      simp only [Set.image_insert_eq, Set.image_singleton,
        hMkCube_id _ hb0_z0, hMkCube_id _ hb1_z0, hMkCube_id _ hb2_z0]
    have hRelInt_sub_closed : ∀ τ ∈ arrRealizable planes 1,
        arrRelInt planes 1 τ ⊆ arrClosedFace planes 1 τ := by
      intro τ hτ
      rw [(hC10 τ hτ).2.2.2]
      exact subset_closure
    have hHull_in_closed : ∀ f ∈ chsBaseFlags2 planes C₂ C₂_rim,
        ∀ q ∈ triHull2D (chsMkTri2 planes f),
          mkCubePt q 0 ∈ arrClosedFace planes 1 f.2.2 := by
      intro f hf q hq
      have hf' : IsChsBaseFlag2 planes C₂ C₂_rim f :=
        ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hf).2
      rcases hf' with ⟨hf0, hf1, hf2_base, _, _, hle01, hle12⟩
      have hf2_real : f.2.2 ∈ arrRealizable planes 1 :=
        ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hf2_base).1
      have hle02 : arrSignLe f.1 f.2.2 := hC2 f.1 f.2.1 f.2.2 hle01 hle12
      have hb0_in : arrBary planes 1 f.1 ∈ arrClosedFace planes 1 f.2.2 :=
        (hC6 f.1 hf0 f.2.2 hf2_real).mpr hle02
          (hRelInt_sub_closed f.1 hf0 (hC10 f.1 hf0).2.2.1)
      have hb1_in : arrBary planes 1 f.2.1 ∈ arrClosedFace planes 1 f.2.2 :=
        (hC6 f.2.1 hf1 f.2.2 hf2_real).mpr hle12
          (hRelInt_sub_closed f.2.1 hf1 (hC10 f.2.1 hf1).2.2.1)
      have hb2_in : arrBary planes 1 f.2.2 ∈ arrClosedFace planes 1 f.2.2 :=
        hRelInt_sub_closed f.2.2 hf2_real (hC10 f.2.2 hf2_real).2.2.1
      have hImg : ι_XY q ∈ ι_XY '' convexHull ℝ (tri2Verts (chsMkTri2 planes f)) :=
        Set.mem_image_of_mem ι_XY hq
      rw [LinearMap.image_convexHull] at hImg
      have hSetEq : (⇑ι_XY) '' tri2Verts (chsMkTri2 planes f) =
          {arrBary planes 1 f.1, arrBary planes 1 f.2.1, arrBary planes 1 f.2.2} :=
        hFlag_lift_verts f hf
      rw [hSetEq] at hImg
      refine convexHull_min ?_ (hC7 f.2.2 hf2_real).2.2.1 hImg
      intro x hx
      rcases hx with rfl | rfl | rfl
      · exact hb0_in
      · exact hb1_in
      · exact hb2_in
    have hMakeDelta : ∀ f : ArrSign planes.length × ArrSign planes.length × ArrSign planes.length,
        IsChsBaseFlag2 planes C₂ C₂_rim f →
        chsMkTri2 planes f ∈ T₀ ∧
        (fun p => mkCubePt p 0) '' tri2Verts (chsMkTri2 planes f) =
          {arrBary planes 1 f.1, arrBary planes 1 f.2.1, arrBary planes 1 f.2.2} := by
      intro f hf
      have hf_mem : f ∈ chsBaseFlags2 planes C₂ C₂_rim :=
        (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ f, hf⟩
      exact ⟨List.mem_map.mpr ⟨f, Finset.mem_toList.mpr hf_mem, rfl⟩,
        hFlag_lift_verts f hf_mem⟩
    intro T hT
    obtain ⟨t, ht_mem, rfl⟩ := List.mem_map.mp hT
    have hs_mem : tetFinset t ∈ K.tets.map tetFinset := List.mem_map_of_mem ht_mem
    obtain ⟨_, F, hF_mem, hF_img⟩ := (hK_flag (tetFinset t)).mp hs_mem
    have hF_spec : IsArrFlag4 planes 1 chambers F :=
      ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hF_mem).2
    rcases F with ⟨σ₀, σ₁, σ₂, σ₃⟩
    rcases hF_spec with ⟨hσ₀_real, hσ₁_real, hσ₂_real, hσ₃_ch,
      hrk0, hrk1, hrk2, hrk3, hle01, hle12, hle23⟩
    dsimp only at hF_img hσ₀_real hσ₁_real hσ₂_real hσ₃_ch hrk0 hrk1 hrk2 hrk3 hle01 hle12 hle23
    have hσ₃_real : σ₃ ∈ arrRealizable planes 1 := (hCh_sub σ₃ hσ₃_ch).1
    let b₀ := arrBary planes 1 σ₀
    let b₁ := arrBary planes 1 σ₁
    let b₂ := arrBary planes 1 σ₂
    let b₃ := arrBary planes 1 σ₃
    have hVertSet : tetVertSet3 (K.pos t.1, K.pos t.2.1, K.pos t.2.2.1, K.pos t.2.2.2) =
        {b₀, b₁, b₂, b₃} := by
      have h1 : tetVertSet3 (K.pos t.1, K.pos t.2.1, K.pos t.2.2.1, K.pos t.2.2.2) =
          K.pos '' (tetFinset t : Set (Fin K.n)) := by
        ext x
        simp [tetVertSet3, tetFinset]
      have hpos_eq : K.pos = (arrBary planes 1) ∘ (arrVertOf planes 1 chambers) := by
        funext v; exact (hK_pos v).2
      rw [h1, hpos_eq, Set.image_comp, ← Finset.coe_image, hF_img]
      ext x
      simp [b₀, b₁, b₂, b₃]
    have hb3_ne0 : b₃ 2 ≠ 0 := by
      intro hb3_0
      have h1 : σ₃ i_z0 = 1 := (hBary_z0_iff σ₃ hσ₃_real).mpr hb3_0
      exact (hC12 σ₃ hσ₃_real hrk3).1 i_z0 h1
    by_cases hb2_0 : b₂ 2 = 0
    · 
      have hq2_B : (b₂ 0, b₂ 1) ∈ jordanDisk2D C₂_rim \ jordanInt2D C₂ :=
        hv_B _ hT b₂ (by rw [hVertSet]; simp)
      have hq2_not_C2 : (b₂ 0, b₂ 1) ∉ polyEdgeSet2D C₂ := by
        intro hEdge
        have hle1 := (hTrap7 C₂ (by simp) σ₂ hσ₂_real
          ⟨b₂, (hC10 σ₂ hσ₂_real).2.2.1, hEdge⟩).2 hb2_0
        omega
      have hq2_not_rim : (b₂ 0, b₂ 1) ∉ polyEdgeSet2D C₂_rim := by
        intro hEdge
        have hle1 := (hTrap7 C₂_rim (by simp) σ₂ hσ₂_real
          ⟨b₂, (hC10 σ₂ hσ₂_real).2.2.1, hEdge⟩).2 hb2_0
        omega
      have hq2_U : (b₂ 0, b₂ 1) ∈ U_ann := by
        rcases hq2_B with ⟨hDisk_rim, hNotInt_C2⟩
        have hInt_rim : (b₂ 0, b₂ 1) ∈ jordanInt2D C₂_rim := by
          rcases hDisk_rim with hE | hI
          · exact absurd hE hq2_not_rim
          · exact hI
        have hNotDisk_C2 : (b₂ 0, b₂ 1) ∉ jordanDisk2D C₂ := by
          rintro (hE | hI)
          · exact hq2_not_C2 hE
          · exact hNotInt_C2 hI
        exact ⟨hInt_rim, hNotDisk_C2⟩
      have hσ₂_base : σ₂ ∈ chsBaseFaces2 planes C₂ C₂_rim :=
        (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
          ⟨hσ₂_real, hrk2, hb2_0, hq2_U⟩
      obtain ⟨hΔ_mem, hΔ_verts⟩ := hMakeDelta (σ₀, σ₁, σ₂)
        ⟨hσ₀_real, hσ₁_real, hσ₂_base, hrk0, hrk1, hle01, hle12⟩
      refine ⟨chsMkTri2 planes (σ₀, σ₁, σ₂), hΔ_mem, ?_⟩
      rw [hΔ_verts]
      rintro v ⟨hv_mem, hv_z0⟩
      rw [hVertSet] at hv_mem
      rcases hv_mem with rfl | rfl | rfl | rfl
      · simp [b₀]
      · simp [b₁]
      · simp [b₂]
      · exact absurd hv_z0 hb3_ne0
    · by_cases hb1_0 : b₁ 2 = 0
      · 
        have hq1_B : (b₁ 0, b₁ 1) ∈ jordanDisk2D C₂_rim \ jordanInt2D C₂ :=
          hv_B _ hT b₁ (by rw [hVertSet]; simp)
        rw [← hB8, Set.mem_iUnion₂] at hq1_B
        obtain ⟨Δ', hΔ'_mem, hq1_hull⟩ := hq1_B
        obtain ⟨f', hf'_list, rfl⟩ := List.mem_map.mp hΔ'_mem
        have hf'_mem : f' ∈ chsBaseFlags2 planes C₂ C₂_rim := Finset.mem_toList.mp hf'_list
        have hf'_spec : IsChsBaseFlag2 planes C₂ C₂_rim f' :=
          ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hf'_mem).2
        have hτ₂_base : f'.2.2 ∈ chsBaseFaces2 planes C₂ C₂_rim := hf'_spec.2.2.1
        have hτ₂_real : f'.2.2 ∈ arrRealizable planes 1 :=
          ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hτ₂_base).1
        have hb1_in_closed : b₁ ∈ arrClosedFace planes 1 f'.2.2 := by
          rw [← hMkCube_id b₁ hb1_0]
          exact hHull_in_closed f' hf'_mem (b₁ 0, b₁ 1) hq1_hull
        have hb1_rel := (hC10 σ₁ hσ₁_real).2.2.1
        have hle_σ₁_τ₂ : arrSignLe σ₁ f'.2.2 := by
          have hle' := (hC5 f'.2.2 hτ₂_real b₁ hb1_rel.1).mp hb1_in_closed
          rwa [hb1_rel.2] at hle'
        obtain ⟨hΔ_mem, hΔ_verts⟩ := hMakeDelta (σ₀, σ₁, f'.2.2)
          ⟨hσ₀_real, hσ₁_real, hτ₂_base, hrk0, hrk1, hle01, hle_σ₁_τ₂⟩
        refine ⟨chsMkTri2 planes (σ₀, σ₁, f'.2.2), hΔ_mem, ?_⟩
        rw [hΔ_verts]
        rintro v ⟨hv_mem, hv_z0⟩
        rw [hVertSet] at hv_mem
        rcases hv_mem with rfl | rfl | rfl | rfl
        · simp [b₀]
        · simp [b₁]
        · exact absurd hv_z0 hb2_0
        · exact absurd hv_z0 hb3_ne0
      · by_cases hb0_0 : b₀ 2 = 0
        · 
          have hq0_B : (b₀ 0, b₀ 1) ∈ jordanDisk2D C₂_rim \ jordanInt2D C₂ :=
            hv_B _ hT b₀ (by rw [hVertSet]; simp)
          rw [← hB8, Set.mem_iUnion₂] at hq0_B
          obtain ⟨Δ', hΔ'_mem, hq0_hull⟩ := hq0_B
          obtain ⟨f', hf'_list, rfl⟩ := List.mem_map.mp hΔ'_mem
          have hf'_mem : f' ∈ chsBaseFlags2 planes C₂ C₂_rim := Finset.mem_toList.mp hf'_list
          have hf'_spec : IsChsBaseFlag2 planes C₂ C₂_rim f' :=
            ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hf'_mem).2
          have hτ₂_base : f'.2.2 ∈ chsBaseFaces2 planes C₂ C₂_rim := hf'_spec.2.2.1
          have hτ₂_filt := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hτ₂_base
          have hτ₂_real : f'.2.2 ∈ arrRealizable planes 1 := hτ₂_filt.1
          have hτ₂_rk : arrRank planes f'.2.2 = 2 := hτ₂_filt.2.1
          have hb0_in_closed : b₀ ∈ arrClosedFace planes 1 f'.2.2 := by
            rw [← hMkCube_id b₀ hb0_0]
            exact hHull_in_closed f' hf'_mem (b₀ 0, b₀ 1) hq0_hull
          have hb0_rel := (hC10 σ₀ hσ₀_real).2.2.1
          have hle_σ₀_τ₂ : arrSignLe σ₀ f'.2.2 := by
            have hle' := (hC5 f'.2.2 hτ₂_real b₀ hb0_rel.1).mp hb0_in_closed
            rwa [hb0_rel.2] at hle'
          have hne_σ₀_τ₂ : σ₀ ≠ f'.2.2 := by
            intro hEq
            have hrkEq : arrRank planes σ₀ = arrRank planes f'.2.2 := congrArg _ hEq
            omega
          obtain ⟨τ₁', hτ₁'_real, hle_01', hlt_12', hrk_1'⟩ :=
            hC16 σ₀ hσ₀_real f'.2.2 hτ₂_real ⟨hle_σ₀_τ₂, hne_σ₀_τ₂⟩ (by omega)
          have hrk_τ₁' : arrRank planes τ₁' = 1 := by omega
          obtain ⟨hΔ_mem, hΔ_verts⟩ := hMakeDelta (σ₀, τ₁', f'.2.2)
            ⟨hσ₀_real, hτ₁'_real, hτ₂_base, hrk0, hrk_τ₁', hle_01', hlt_12'.1⟩
          refine ⟨chsMkTri2 planes (σ₀, τ₁', f'.2.2), hΔ_mem, ?_⟩
          rw [hΔ_verts]
          rintro v ⟨hv_mem, hv_z0⟩
          rw [hVertSet] at hv_mem
          rcases hv_mem with rfl | rfl | rfl | rfl
          · simp [b₀]
          · exact absurd hv_z0 hb1_0
          · exact absurd hv_z0 hb2_0
          · exact absurd hv_z0 hb3_ne0
        · 
          refine ⟨T₀.head hB4, List.head_mem hB4, ?_⟩
          rintro v ⟨hv_mem, hv_z0⟩
          rw [hVertSet] at hv_mem
          rcases hv_mem with rfl | rfl | rfl | rfl
          · exact absurd hv_z0 hb0_0
          · exact absurd hv_z0 hb1_0
          · exact absurd hv_z0 hb2_0
          · exact absurd hv_z0 hb3_ne0
  exact ⟨hM1, hM2, hM3, hM4, hM5, hM6, hM7⟩

