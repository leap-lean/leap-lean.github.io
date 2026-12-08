import ChallengeDeps
import Mathlib
import Submission.RasmussenObstruction.Part22
import Submission.RasmussenObstruction.Part29

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem uncurled_collar_frames_embedded (R : ℕ) (X : ℕ → R3 × ℝ) (v₀ k : ℕ)
    (C : StarCollarData R X v₀ k)
    (hImgEq : ∀ V : List R3, 3 ≤ V.length → plPolyImage V = plEdgeUnion V)
    (hSimpleIff : ∀ V : List R3, IsSimplePoly V ↔ SegmentSimple V)
    (hTriNd : ∀ T ∈ hexPolarTriangles R, List.Nodup [T.1, T.2.1, T.2.2])
    (hInj4 : ∀ t₁ ∈ hexPolarTriangles R, ∀ w₁ : ℝ × ℝ × ℝ, IsBarycentric3 w₁ →
      ∀ t₂ ∈ hexPolarTriangles R, ∀ w₂ : ℝ × ℝ × ℝ, IsBarycentric3 w₂ →
        plEvalTri X t₁ w₁ = plEvalTri X t₂ w₂ →
        ∀ u : ℕ, plTriWeight t₁ w₁ u = plTriWeight t₂ w₂ u)
    (hPre :
      let hk_pos := Nat.pos_of_ne_zero (by cases C.hk <;> omega)
      let tStar := (X v₀).2
      let VStar := (X v₀).1
      let pStar := projXY VStar
      let r_mid := C.ρ_out * C.r_ext
      let Q_star := fun s : Fin (2 * k) => plLevelPt X tStar (C.bdyEdges s)
      let W_pt := fun s : Fin (2 * k) => (1 - C.ρ_out) • VStar + C.ρ_out • Q_star s
      let Z_pt := fun s : Fin (2 * k) => (1 - C.ρ_in) • VStar + C.ρ_in • Q_star s
      let S_pt := fun u : ℕ => (1 - C.ρ_in / 2) • VStar + (C.ρ_in / 2) • (X u).1
      0 < C.r_ext ∧ 0 < C.ρ_out ∧ C.ρ_out < 1 / 8 ∧ 0 < C.ρ_in ∧ C.ρ_in < C.ρ_out / 4 ∧
      (∀ t ∈ hexPolarTriangles R, v₀ ∈ [t.1, t.2.1, t.2.2] →
        0 < C.sv * det2XY (X t.1).1 (X t.2.1).1 (X t.2.2).1) ∧
      (∀ t₁ ∈ hexPolarTriangles R, v₀ ∈ [t₁.1, t₁.2.1, t₁.2.2] → ∀ w₁ : ℝ × ℝ × ℝ, IsBarycentric3 w₁ →
        ∀ t₂ ∈ hexPolarTriangles R, v₀ ∈ [t₂.1, t₂.2.1, t₂.2.2] → ∀ w₂ : ℝ × ℝ × ℝ, IsBarycentric3 w₂ →
          projXY (plEvalTri X t₁ w₁).1 = projXY (plEvalTri X t₂ w₂).1 →
          ∀ u : ℕ, plTriWeight t₁ w₁ u = plTriWeight t₂ w₂ u) ∧
      Function.Injective C.bdyEdges ∧
      (∀ s : Fin (2 * k),
        (C.bdyEdges s).1 ≠ v₀ ∧ (C.bdyEdges s).2 ≠ v₀ ∧
        tStar < (X (C.bdyEdges s).1).2 ∧ (X (C.bdyEdges s).2).2 < tStar) ∧
      (∀ j : Fin k,
        1 ≤ (C.lowRuns j).length ∧ 1 ≤ (C.highRuns j).length ∧
        (k = 3 → (C.lowRuns j).length = 1 ∧ (C.highRuns j).length = 1) ∧
        (∀ u ∈ C.lowRuns j, u ∈ hexPolarLink R v₀ ∧ u ≠ v₀ ∧ (X u).2 < tStar) ∧
        (∀ w ∈ C.highRuns j, w ∈ hexPolarLink R v₀ ∧ w ≠ v₀ ∧ tStar < (X w).2)) ∧
      (∀ j₁ j₂ : Fin k, j₁ ≠ j₂ →
        List.Disjoint (C.lowRuns j₁) (C.lowRuns j₂) ∧ List.Disjoint (C.highRuns j₁) (C.highRuns j₂)) ∧
      (∀ j : Fin k,
        let eIn := C.bdyEdges ⟨2 * j.val, by omega⟩
        let eOut := C.bdyEdges ⟨2 * j.val + 1, by omega⟩
        let jNext : Fin k := ⟨(j.val + 1) % k, Nat.mod_lt _ hk_pos⟩
        let eInNext := C.bdyEdges ⟨2 * jNext.val, by omega⟩
        (C.lowRuns j).Nodup ∧ (C.highRuns j).Nodup ∧
        (C.lowRuns j).getD 0 0 = eIn.2 ∧
        (C.lowRuns j).getD ((C.lowRuns j).length - 1) 0 = eOut.2 ∧
        (C.highRuns j).getD 0 0 = eOut.1 ∧
        (C.highRuns j).getD ((C.highRuns j).length - 1) 0 = eInNext.1 ∧
        triMemStar R v₀ eIn.1 ((C.lowRuns j).getD 0 0) ∧
        triMemStar R v₀ ((C.lowRuns j).getD ((C.lowRuns j).length - 1) 0) eOut.1 ∧
        triMemStar R v₀ ((C.highRuns j).getD ((C.highRuns j).length - 1) 0) eInNext.2 ∧
        (∀ r : ℕ, r + 1 < (C.lowRuns j).length →
          triMemStar R v₀ ((C.lowRuns j).getD r 0) ((C.lowRuns j).getD (r + 1) 0)) ∧
        (∀ r : ℕ, r + 1 < (C.highRuns j).length →
          triMemStar R v₀ ((C.highRuns j).getD r 0) ((C.highRuns j).getD (r + 1) 0))) ∧
      (∀ j : Fin k,
        2 ≤ (C.extChains j).length ∧
        (C.extChains j).getD 0 (0, 0) = C.bdyEdges ⟨2 * j.val + 1, by omega⟩ ∧
        (C.extChains j).getD ((C.extChains j).length - 1) (0, 0) =
          C.bdyEdges ⟨2 * (C.nextIn j).val, by omega⟩ ∧
        (∀ idx : ℕ, idx < (C.extChains j).length →
          let e := (C.extChains j).getD idx (0, 0)
          v₀ ∉ [e.1, e.2] ∧ tStar < (X e.1).2 ∧ (X e.2).2 < tStar ∧
          (0 < idx → idx + 1 < (C.extChains j).length → ∀ s : Fin (2 * k), e ≠ C.bdyEdges s)) ∧
        (∀ idx : ℕ, idx + 1 < (C.extChains j).length →
          ∃ T ∈ hexPolarTriangles R, v₀ ∉ [T.1, T.2.1, T.2.2] ∧
            ((C.extChains j).getD idx (0, 0)).1 ∈ [T.1, T.2.1, T.2.2] ∧
            ((C.extChains j).getD idx (0, 0)).2 ∈ [T.1, T.2.1, T.2.2] ∧
            ((C.extChains j).getD (idx + 1) (0, 0)).1 ∈ [T.1, T.2.1, T.2.2] ∧
            ((C.extChains j).getD (idx + 1) (0, 0)).2 ∈ [T.1, T.2.1, T.2.2])) ∧
      (∀ cyc ∈ C.bgCycles,
        3 ≤ cyc.length ∧ cyc.Nodup ∧
        (∀ e ∈ cyc, v₀ ∉ [e.1, e.2] ∧ tStar < (X e.1).2 ∧ (X e.2).2 < tStar ∧
          ∀ s : Fin (2 * k), e ≠ C.bdyEdges s) ∧
        (∀ idx : ℕ, idx < cyc.length →
          ∃ T ∈ hexPolarTriangles R, v₀ ∉ [T.1, T.2.1, T.2.2] ∧
            (cyc.getD idx (0, 0)).1 ∈ [T.1, T.2.1, T.2.2] ∧
            (cyc.getD idx (0, 0)).2 ∈ [T.1, T.2.1, T.2.2] ∧
            (cyc.getD ((idx + 1) % cyc.length) (0, 0)).1 ∈ [T.1, T.2.1, T.2.2] ∧
            (cyc.getD ((idx + 1) % cyc.length) (0, 0)).2 ∈ [T.1, T.2.1, T.2.2])) ∧
      (∀ j₁ j₂ : Fin k, ∀ idx₁ < (C.extChains j₁).length, ∀ idx₂ < (C.extChains j₂).length,
        (C.extChains j₁).getD idx₁ (0, 0) = (C.extChains j₂).getD idx₂ (0, 0) →
        j₁ = j₂ ∧ idx₁ = idx₂) ∧
      (∀ j : Fin k, ∀ e ∈ C.extChains j, ∀ cyc ∈ C.bgCycles, e ∉ cyc) ∧
      (∀ c₁ < C.bgCycles.length, ∀ c₂ < C.bgCycles.length, c₁ ≠ c₂ →
        List.Disjoint (C.bgCycles.getD c₁ []) (C.bgCycles.getD c₂ [])) ∧
      (∀ s : Fin (2 * k),
        4 * C.r_ext ≤ polarRadius (projXY (Q_star s) - pStar) ∧
        polarRadius (projXY (W_pt s) - pStar) ≤ C.r_ext ∧
        dist (projXY (Z_pt s)) pStar ≤ (3 / 4) * r_mid) ∧
      (∀ u ∈ hexPolarLink R v₀, dist (projXY (S_pt u)) pStar ≤ (3 / 4) * r_mid) ∧
      (∀ j : Fin k, ∀ idx : ℕ, idx + 1 < (C.extChains j).length →
        ∀ x ∈ segment ℝ (projXY (plLevelPt X tStar ((C.extChains j).getD idx (0, 0))))
                        (projXY (plLevelPt X tStar ((C.extChains j).getD (idx + 1) (0, 0)))),
          4 * C.r_ext ≤ polarRadius (x - pStar)) ∧
      (∀ cyc ∈ C.bgCycles, ∀ idx < cyc.length,
        ∀ x ∈ segment ℝ (projXY (plLevelPt X tStar (cyc.getD idx (0, 0))))
                        (projXY (plLevelPt X tStar (cyc.getD ((idx + 1) % cyc.length) (0, 0)))),
          4 * C.r_ext ≤ polarRadius (x - pStar))) :
    let hk_pos := Nat.pos_of_ne_zero (by cases C.hk <;> omega)
    let j0 : Fin k := ⟨0, hk_pos⟩
    let tStar := (X v₀).2
    let VStar := (X v₀).1
    let Q_star := fun s : Fin (2 * k) => plLevelPt X tStar (C.bdyEdges s)
    let W_pt := fun s : Fin (2 * k) => (1 - C.ρ_out) • VStar + C.ρ_out • Q_star s
    let Z_pt := fun s : Fin (2 * k) => (1 - C.ρ_in) • VStar + C.ρ_in • Q_star s
    let S_pt := fun u : ℕ => (1 - C.ρ_in / 2) • VStar + (C.ρ_in / 2) • (X u).1
    let uncurlStrand := fun j : Fin k =>
      [Z_pt ⟨2 * j.val + 1, by omega⟩, W_pt ⟨2 * j.val + 1, by omega⟩] ++
      (C.extChains j).map (plLevelPt X tStar) ++
      [W_pt ⟨2 * (C.nextIn j).val, by omega⟩, Z_pt ⟨2 * (C.nextIn j).val, by omega⟩]
    let bgBase := C.bgCycles.map (fun cyc => cyc.map (plLevelPt X tStar))
    ∀ (orbs : List (List (Fin k))) (chFn : Fin k → List R3) (inOf : Fin k → Fin k),
      Function.Bijective inOf →
      (∀ L ∈ orbs, 1 ≤ L.length ∧ L.Nodup ∧
        ∀ idx < L.length, inOf (L.getD ((idx + 1) % L.length) j0) = C.nextIn (L.getD idx j0)) →
      (∀ j : Fin k, ∃! c : Fin orbs.length, j ∈ orbs[c.val]'c.isLt) →
      ((∀ j : Fin k, inOf j = j ∧ chFn j = (C.lowRuns j).map S_pt) ∨
       (∀ j : Fin k, inOf j = ⟨(j.val + 1) % k, Nat.mod_lt _ hk_pos⟩ ∧
         chFn j = ((C.highRuns j).reverse).map S_pt) ∨
       (k = 3 ∧
         inOf ⟨1 % k, Nat.mod_lt _ hk_pos⟩ = j0 ∧
         chFn ⟨1 % k, Nat.mod_lt _ hk_pos⟩ = [VStar] ∧
         inOf j0 = ⟨1 % k, Nat.mod_lt _ hk_pos⟩ ∧
         chFn j0 = ((C.highRuns j0).reverse).map S_pt ∧
         inOf ⟨2 % k, Nat.mod_lt _ hk_pos⟩ = ⟨2 % k, Nat.mod_lt _ hk_pos⟩ ∧
         chFn ⟨2 % k, Nat.mod_lt _ hk_pos⟩ = (C.lowRuns ⟨2 % k, Nat.mod_lt _ hk_pos⟩).map S_pt)) →
      IsEmbeddedPolygonalLink (assembleCollarFrame j0 uncurlStrand chFn bgBase orbs) :=
by
  have hClosedBallDisj : ∀ (pStar : ℝ × ℝ) (r_ext : ℝ), 0 < r_ext →
      ∀ (A B U V : R3),
        (∀ x ∈ segment ℝ (projXY A) (projXY B), 4 * r_ext ≤ polarRadius (x - pStar)) →
        dist (projXY U) pStar ≤ r_ext →
        dist (projXY V) pStar ≤ r_ext →
        Disjoint (segment ℝ A B) (segment ℝ U V) := by
    intro pStar r_ext hr_ext A B U V hExt hU hV
    have hProjSeg : ∀ (X₀ Y₀ p : R3), p ∈ segment ℝ X₀ Y₀ →
        projXY p ∈ segment ℝ (projXY X₀) (projXY Y₀) := by
      intro X₀ Y₀ p hp
      rw [segment_eq_image] at hp ⊢
      rcases hp with ⟨θ, hθ, rfl⟩
      exact ⟨θ, hθ, by simp [projXY, PiLp.add_apply, PiLp.smul_apply]⟩
    rw [Set.disjoint_left]
    intro p hpAB hpUV
    have hRadGe : 4 * r_ext ≤ polarRadius (projXY p - pStar) := hExt _ (hProjSeg A B p hpAB)
    have hDistLe : dist (projXY p) pStar ≤ r_ext := by
      have hSub := (convex_closedBall pStar r_ext).segment_subset
        (Metric.mem_closedBall.mpr hU) (Metric.mem_closedBall.mpr hV)
      exact Metric.mem_closedBall.mp (hSub (hProjSeg U V p hpUV))
    set x := projXY p
    set d := dist x pStar
    have hd0 : 0 ≤ d := dist_nonneg
    have hdx1 : |x.1 - pStar.1| ≤ d := by
      have h : d = max (dist x.1 pStar.1) (dist x.2 pStar.2) := Prod.dist_eq
      rw [Real.dist_eq] at h
      exact le_trans (le_max_left _ _) h.symm.le
    have hdx2 : |x.2 - pStar.2| ≤ d := by
      have h : d = max (dist x.1 pStar.1) (dist x.2 pStar.2) := Prod.dist_eq
      rw [Real.dist_eq] at h
      exact le_trans (le_max_right _ _) h.symm.le
    have hSq1 : (x.1 - pStar.1) ^ 2 ≤ d ^ 2 := by
      nlinarith [sq_abs (x.1 - pStar.1), abs_nonneg (x.1 - pStar.1)]
    have hSq2 : (x.2 - pStar.2) ^ 2 ≤ d ^ 2 := by
      nlinarith [sq_abs (x.2 - pStar.2), abs_nonneg (x.2 - pStar.2)]
    have hRadLe : polarRadius (x - pStar) ≤ 2 * d := by
      unfold polarRadius
      rw [Real.sqrt_le_iff]
      refine ⟨by linarith, ?_⟩
      simp only [Prod.fst_sub, Prod.snd_sub]
      nlinarith
    linarith

  intro hk_pos j0 tStar VStar Q_star W_pt Z_pt S_pt uncurlStrand bgBase
    orbs chFn inOf hInBij hOrbs hPart hWiring
  let pStar := projXY VStar
  let r_mid := C.ρ_out * C.r_ext
  let extPts := fun j : Fin k => (C.extChains j).map (plLevelPt X tStar)

  rcases hPre with ⟨hr_ext, hρ_out, hρ_out_lt, hρ_in, hρ_in_lt,
    _hStarDet, hStarFlatXY, hBdyInj, hBdyProps, hRunProps, hRunDisj, hRunStar,
    hExtProps, hBgProps, hExtInj, hExtBgDisj, hBgPairDisj,
    hScaleBdy, hScaleLink, hScaleExt, hScaleBg⟩

  have hBdyStar : ∀ s : Fin (2 * k),
      ∃ T ∈ hexPolarTriangles R,
        v₀ ∈ [T.1, T.2.1, T.2.2] ∧
        (C.bdyEdges s).1 ∈ [T.1, T.2.1, T.2.2] ∧
        (C.bdyEdges s).2 ∈ [T.1, T.2.1, T.2.2] := by
    have hTriMem : ∀ a b : ℕ, triMemStar R v₀ a b →
        ∃ T ∈ hexPolarTriangles R,
          v₀ ∈ [T.1, T.2.1, T.2.2] ∧ a ∈ [T.1, T.2.1, T.2.2] ∧ b ∈ [T.1, T.2.1, T.2.2] := by
      intro a b h
      rcases h with h1 | h2 | h3
      · exact ⟨(v₀, a, b), h1, by simp, by simp, by simp⟩
      · exact ⟨(a, b, v₀), h2, by simp, by simp, by simp⟩
      · exact ⟨(b, v₀, a), h3, by simp, by simp, by simp⟩
    intro s
    let j : Fin k := ⟨s.val / 2, by omega⟩
    rcases hRunStar j with ⟨_, _, hL0, hLL, _, _, hTriIn, hTriOut, _, _, _⟩
    by_cases hpar : s.val % 2 = 0
    · have hs : s = ⟨2 * j.val, by omega⟩ := Fin.ext (by dsimp [j]; omega)
      rw [hs]; rw [hL0] at hTriIn
      exact hTriMem _ _ hTriIn
    · have hs : s = ⟨2 * j.val + 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
      rw [hs]; rw [hLL] at hTriOut
      obtain ⟨T, hT, hv, h2, h1⟩ := hTriMem _ _ hTriOut
      exact ⟨T, hT, hv, h1, h2⟩

  obtain ⟨hExtSimple, hExtPairDisj, hBgSimple, hExtVsLegs⟩ :=
    exterior_and_outer_leg_4d_barycentric_sep R X v₀ k hk_pos C.ρ_out C.ρ_in
      C.bdyEdges C.nextIn C.extChains C.bgCycles
      ⟨hρ_out, hρ_out_lt, hρ_in, hρ_in_lt⟩
      hTriNd hInj4 hBdyInj hBdyProps hBdyStar
      hExtProps hBgProps hExtInj hExtBgDisj hBgPairDisj

  have hStarSimple :=
    star_collar_legs_and_three_wirings_sep R X v₀ k C.hk C.ρ_out C.ρ_in
      C.bdyEdges C.lowRuns C.highRuns
      ⟨hρ_out, hρ_out_lt, hρ_in, hρ_in_lt⟩
      hTriNd hStarFlatXY hBdyInj hBdyProps
      (fun j =>
        let hj := hRunProps j
        ⟨hj.1, hj.2.1, hj.2.2.1,
         fun u hu => (hj.2.2.2.1 u hu).2,
         fun w hw => (hj.2.2.2.2 w hw).2⟩)
      hRunDisj hRunStar chFn inOf hWiring

  have hMidLeR : (3 / 4 : ℝ) * r_mid ≤ C.r_ext := by
    dsimp [r_mid]
    nlinarith

  have hChLen : ∀ j : Fin k, 1 ≤ (chFn j).length := by
    intro j
    rcases hWiring with hLow | hHigh | ⟨hk3, _, hCh1, _, hCh0, _, hCh2⟩
    · rw [(hLow j).2, List.length_map]; exact (hRunProps j).1
    · rw [(hHigh j).2, List.length_map, List.length_reverse]; exact (hRunProps j).2.1
    · have hj_lt3 : j.val < 3 := by omega
      rcases (by omega : j.val = 0 ∨ j.val = 1 ∨ j.val = 2) with h | h | h
      · have hj0 : j = j0 := Fin.ext (by dsimp [j0]; omega)
        rw [hj0, hCh0, List.length_map, List.length_reverse]; exact (hRunProps j0).2.1
      · have hj1 : j = ⟨1 % k, Nat.mod_lt _ hk_pos⟩ := Fin.ext (by simp [hk3, h])
        rw [hj1, hCh1]; simp
      · have hj2 : j = ⟨2 % k, Nat.mod_lt _ hk_pos⟩ := Fin.ext (by simp [hk3, h])
        rw [hj2, hCh2, List.length_map]; exact (hRunProps _).1

  let chordChain := fun j' : Fin k =>
    [Z_pt ⟨2 * (inOf j').val, by omega⟩] ++ chFn j' ++ [Z_pt ⟨2 * j'.val + 1, by omega⟩]

  have hChordDist : ∀ (j' : Fin k) (v : R3), v ∈ chordChain j' → dist (projXY v) pStar ≤ C.r_ext := by
    intro j' v hv
    simp only [chordChain, List.mem_append, List.mem_singleton] at hv
    rcases hv with (rfl | hvMid) | rfl
    · exact le_trans (hScaleBdy _).2.2 hMidLeR
    · rcases hWiring with hLow | hHigh | ⟨hk3, _, hCh1, _, hCh0, _, hCh2⟩
      · rw [(hLow j').2, List.mem_map] at hvMid
        rcases hvMid with ⟨u, hu, rfl⟩
        exact le_trans (hScaleLink u ((hRunProps j').2.2.2.1 u hu).1) hMidLeR
      · rw [(hHigh j').2, List.mem_map] at hvMid
        rcases hvMid with ⟨w, hw, rfl⟩
        have hw' := List.mem_reverse.mp hw
        exact le_trans (hScaleLink w ((hRunProps j').2.2.2.2 w hw').1) hMidLeR
      · have hj_lt3 : j'.val < 3 := by omega
        rcases (by omega : j'.val = 0 ∨ j'.val = 1 ∨ j'.val = 2) with h | h | h
        · have hj0 : j' = j0 := Fin.ext (by dsimp [j0]; omega)
          rw [hj0, hCh0, List.mem_map] at hvMid
          rcases hvMid with ⟨w, hw, rfl⟩
          exact le_trans (hScaleLink w ((hRunProps j0).2.2.2.2 w (List.mem_reverse.mp hw)).1) hMidLeR
        · have hj1 : j' = ⟨1 % k, Nat.mod_lt _ hk_pos⟩ := Fin.ext (by simp [hk3, h])
          rw [hj1, hCh1, List.mem_singleton] at hvMid
          subst hvMid
          simp [pStar, hr_ext.le]
        · have hj2 : j' = ⟨2 % k, Nat.mod_lt _ hk_pos⟩ := Fin.ext (by simp [hk3, h])
          rw [hj2, hCh2, List.mem_map] at hvMid
          rcases hvMid with ⟨u, hu, rfl⟩
          exact le_trans (hScaleLink u ((hRunProps _).2.2.2.1 u hu).1) hMidLeR
    · exact le_trans (hScaleBdy _).2.2 hMidLeR

  have hChordGetMem : ∀ (j' : Fin k) (a : ℕ), a < (chordChain j').length →
      (chordChain j').getD a 0 ∈ chordChain j' := by
    intro j' a ha
    rw [List.getD_eq_getElem _ 0 ha]
    exact List.getElem_mem ha

  have hExtVsChords :
      (∀ j j' : Fin k, ∀ d a : ℕ,
        d + 1 < (extPts j).length → a + 1 < (chordChain j').length →
        Disjoint
          (segment ℝ ((extPts j).getD d 0) ((extPts j).getD (d + 1) 0))
          (segment ℝ ((chordChain j').getD a 0) ((chordChain j').getD (a + 1) 0))) ∧
      (∀ b < bgBase.length, ∀ d < (bgBase.getD b []).length,
        ∀ j' : Fin k, ∀ a : ℕ, a + 1 < (chordChain j').length →
          let P := bgBase.getD b []
          Disjoint
            (segment ℝ (P.getD d 0) (P.getD ((d + 1) % P.length) 0))
            (segment ℝ ((chordChain j').getD a 0) ((chordChain j').getD (a + 1) 0))) := by
    refine ⟨?_, ?_⟩
    · intro j j' d a hd ha
      have hd_raw : d + 1 < (C.extChains j).length := by simpa [extPts] using hd
      have hGet : ∀ m < (C.extChains j).length,
          (extPts j).getD m 0 = plLevelPt X tStar ((C.extChains j).getD m (0, 0)) := by
        intro m hm
        have hm' : m < (extPts j).length := by simpa [extPts] using hm
        rw [List.getD_eq_getElem _ 0 hm', List.getD_eq_getElem _ (0, 0) hm]; simp [extPts]
      rw [hGet d (by omega), hGet (d + 1) hd_raw]
      exact hClosedBallDisj pStar C.r_ext hr_ext _ _ _ _
        (hScaleExt j d hd_raw)
        (hChordDist j' _ (hChordGetMem j' a (by omega)))
        (hChordDist j' _ (hChordGetMem j' (a + 1) ha))
    · intro b hb d hd j' a ha
      have hb_c : b < C.bgCycles.length := by simpa [bgBase] using hb
      set cyc := C.bgCycles[b]'hb_c
      have hcyc_mem : cyc ∈ C.bgCycles := List.getElem_mem hb_c
      have hP : bgBase.getD b [] = cyc.map (plLevelPt X tStar) := by
        rw [List.getD_eq_getElem _ [] hb]; simp [bgBase, cyc]
      dsimp only
      rw [hP] at hd
      rw [hP]
      rw [List.length_map] at hd ⊢
      have hd' : (d + 1) % cyc.length < cyc.length := Nat.mod_lt _ (Nat.zero_lt_of_lt hd)
      have hGet : ∀ m < cyc.length,
          (cyc.map (plLevelPt X tStar)).getD m 0 = plLevelPt X tStar (cyc.getD m (0, 0)) := by
        intro m hm
        have hm' : m < (cyc.map (plLevelPt X tStar)).length := by simpa using hm
        rw [List.getD_eq_getElem _ 0 hm', List.getD_eq_getElem _ (0, 0) hm]; simp
      rw [hGet d hd, hGet _ hd']
      exact hClosedBallDisj pStar C.r_ext hr_ext _ _ _ _
        (hScaleBg cyc hcyc_mem d hd)
        (hChordDist j' _ (hChordGetMem j' a (by omega)))
        (hChordDist j' _ (hChordGetMem j' (a + 1) ha))

  have hExtEndpoints : ∀ j : Fin k,
      2 ≤ (extPts j).length ∧
      (extPts j).getD 0 0 = Q_star ⟨2 * j.val + 1, by omega⟩ ∧
      (extPts j).getD ((extPts j).length - 1) 0 = Q_star ⟨2 * (C.nextIn j).val, by omega⟩ := by
    intro j
    obtain ⟨hLen2, h0, hLast, _, _⟩ := hExtProps j
    have hLen : (extPts j).length = (C.extChains j).length := List.length_map _
    refine ⟨by omega, ?_, ?_⟩
    · have hc0 : 0 < (C.extChains j).length := by omega
      have he0 : 0 < (extPts j).length := by omega
      rw [List.getD_eq_getElem _ 0 he0]
      dsimp only [extPts, Q_star]
      rw [List.getElem_map, ← List.getD_eq_getElem _ (0, 0) hc0, h0]
    · have hcL : (C.extChains j).length - 1 < (C.extChains j).length := by omega
      have heL : (extPts j).length - 1 < (extPts j).length := by omega
      rw [List.getD_eq_getElem _ 0 heL]
      dsimp only [Q_star]
      have hMapAt : (extPts j)[(extPts j).length - 1]'heL =
          plLevelPt X tStar ((C.extChains j)[(C.extChains j).length - 1]'hcL) := by
        simp [extPts]
      rw [hMapAt, ← List.getD_eq_getElem _ (0, 0) hcL, hLast]

  have hBgLen : ∀ P ∈ bgBase, 3 ≤ P.length := by
    intro P hP
    rw [List.mem_map] at hP
    rcases hP with ⟨cyc, hcyc, rfl⟩
    rw [List.length_map]
    exact (hBgProps cyc hcyc).1

  exact collar_frame_edge_assembly_embedded k hk_pos C.nextIn inOf
    Q_star W_pt Z_pt extPts chFn bgBase orbs
    hImgEq hSimpleIff hInBij hOrbs hPart hExtEndpoints hChLen hBgLen
    hExtSimple hExtPairDisj hBgSimple hExtVsLegs hExtVsChords hStarSimple


theorem collar_presubdiv_isotopy_and_bounds (R : ℕ) (X : ℕ → R3 × ℝ) (v₀ k : ℕ)
    (C : StarCollarData R X v₀ k)
    (hValidC : ValidStarCollarData R X v₀ k C)
    (hMoves : PLLinkMoveToolkit)
    (t δ_pert : ℝ)
    (inOf : Fin k → Fin k)
    (runs : Fin k → List ℕ)
    (spokeEdge : ℕ → ℕ × ℕ)
    (lam : ℕ → ℝ)
    (orbs : List (List (Fin k)))
    (hδ_pert : 0 < δ_pert)
    (hInBij : Function.Bijective inOf)
    (hPre :
      let hk_pos := Nat.pos_of_ne_zero (by cases C.hk <;> omega)
      let j0 : Fin k := ⟨0, hk_pos⟩
      let VStar := (X v₀).1
      let Q_star := fun s : Fin (2 * k) => plLevelPt X (X v₀).2 (C.bdyEdges s)
      let W_pt := fun s : Fin (2 * k) => (1 - C.ρ_out) • VStar + C.ρ_out • Q_star s
      let Z_pt := fun s : Fin (2 * k) => (1 - C.ρ_in) • VStar + C.ρ_in • Q_star s
      let S_pt := fun u : ℕ => (1 - C.ρ_in / 2) • VStar + (C.ρ_in / 2) • (X u).1
      let uncurlStrand := fun j : Fin k =>
        [Z_pt ⟨2 * j.val + 1, by omega⟩, W_pt ⟨2 * j.val + 1, by omega⟩] ++
        (C.extChains j).map (plLevelPt X (X v₀).2) ++
        [W_pt ⟨2 * (C.nextIn j).val, by omega⟩, Z_pt ⟨2 * (C.nextIn j).val, by omega⟩]
      let bgBase := C.bgCycles.map (fun cyc => cyc.map (plLevelPt X (X v₀).2))
      let P_raw_mod :=
        (orbs.map (fun L => L.flatMap (fun j =>
          ((runs j).map (fun u => plLevelPt X t (spokeEdge u))) ++
          (C.extChains j).map (plLevelPt X t)))) ++
        C.bgCycles.map (fun cyc => cyc.map (plLevelPt X t))
      let P_target := assembleCollarFrame j0 uncurlStrand (fun j => (runs j).map S_pt) bgBase orbs
      (∀ L ∈ orbs, 1 ≤ L.length ∧ L.Nodup ∧
        ∀ idx < L.length, inOf (L.getD ((idx + 1) % L.length) j0) = C.nextIn (L.getD idx j0)) ∧
      (∀ j : Fin k, 1 ≤ (runs j).length ∧ ∀ u ∈ runs j, u ∈ hexPolarLink R v₀) ∧
      (∀ j : Fin k, ∀ idx : ℕ, idx < (C.extChains j).length →
        ‖plLevelPt X t ((C.extChains j).getD idx (0, 0)) -
            plLevelPt X (X v₀).2 ((C.extChains j).getD idx (0, 0))‖ <
          min (C.r_ext / 8) (δ_pert / 4)) ∧
      (∀ cyc ∈ C.bgCycles, ∀ idx < cyc.length,
        ‖plLevelPt X t (cyc.getD idx (0, 0)) -
            plLevelPt X (X v₀).2 (cyc.getD idx (0, 0))‖ <
          min (C.r_ext / 8) (δ_pert / 4)) ∧
      (∀ j : Fin k, ∀ u ∈ runs j,
        lam u ∈ Set.Ioo (0 : ℝ) (C.ρ_in / 4) ∧
        plLevelPt X t (spokeEdge u) = (1 - lam u) • VStar + (lam u) • (X u).1 ∧
        4 * lam u * (‖(X u).1 - VStar‖ +
          ‖Q_star ⟨2 * (inOf j).val, by omega⟩ - VStar‖ +
          ‖Q_star ⟨2 * j.val + 1, by omega⟩ - VStar‖ + 1) <
          min (C.r_ext / 8) (δ_pert / 4)) ∧
      IsEmbeddedPolygonalLink P_raw_mod ∧
      (∀ polys' : List (List R3),
        polys'.length = P_target.length →
        (∀ c < P_target.length, (polys'.getD c []).length = (P_target.getD c []).length) →
        (∀ c < P_target.length, ∀ idx < (P_target.getD c []).length,
          ‖(polys'.getD c []).getD idx 0 - (P_target.getD c []).getD idx 0‖ < δ_pert) →
        IsEmbeddedPolygonalLink polys' ∧ PLLinkIsotopic P_target polys')) :
    ∃ inOfInv : Fin k → Fin k,
      let hk_pos := Nat.pos_of_ne_zero (by cases C.hk <;> omega)
      let j0 : Fin k := ⟨0, hk_pos⟩
      let VStar := (X v₀).1
      let pStar := projXY VStar
      let Q_star := fun s : Fin (2 * k) => plLevelPt X (X v₀).2 (C.bdyEdges s)
      let W_pt := fun s : Fin (2 * k) => (1 - C.ρ_out) • VStar + C.ρ_out • Q_star s
      let Z_pt := fun s : Fin (2 * k) => (1 - C.ρ_in) • VStar + C.ρ_in • Q_star s
      let S_pt := fun u : ℕ => (1 - C.ρ_in / 2) • VStar + (C.ρ_in / 2) • (X u).1
      let Q_in_t := fun j : Fin k => plLevelPt X t (C.bdyEdges ⟨2 * (inOf j).val, by omega⟩)
      let Q_out_t := fun j : Fin k => plLevelPt X t (C.bdyEdges ⟨2 * j.val + 1, by omega⟩)
      let W_in_t := fun j : Fin k =>
        let u0 := (runs j).getD 0 0
        (1 - C.ρ_out) • VStar +
          ((C.ρ_out - lam u0) / (1 - lam u0)) • Q_in_t j +
          (((1 - C.ρ_out) * lam u0) / (1 - lam u0)) • (X u0).1
      let Z_in_t := fun j : Fin k =>
        let u0 := (runs j).getD 0 0
        (1 - C.ρ_in) • VStar +
          ((C.ρ_in - lam u0) / (1 - lam u0)) • Q_in_t j +
          (((1 - C.ρ_in) * lam u0) / (1 - lam u0)) • (X u0).1
      let W_out_t := fun j : Fin k =>
        let uLast := (runs j).getD ((runs j).length - 1) 0
        (1 - C.ρ_out) • VStar +
          ((C.ρ_out - lam uLast) / (1 - lam uLast)) • Q_out_t j +
          (((1 - C.ρ_out) * lam uLast) / (1 - lam uLast)) • (X uLast).1
      let Z_out_t := fun j : Fin k =>
        let uLast := (runs j).getD ((runs j).length - 1) 0
        (1 - C.ρ_in) • VStar +
          ((C.ρ_in - lam uLast) / (1 - lam uLast)) • Q_out_t j +
          (((1 - C.ρ_in) * lam uLast) / (1 - lam uLast)) • (X uLast).1
      let ext_t := fun j : Fin k => (C.extChains j).map (plLevelPt X t)
      let spokes_t := fun j : Fin k => (runs j).map (fun u => plLevelPt X t (spokeEdge u))
      let bg_t := C.bgCycles.map (fun cyc => cyc.map (plLevelPt X t))
      let uncurlStrand_t := fun j : Fin k =>
        [Z_out_t j, W_out_t j] ++ ext_t j ++
        [W_in_t (inOfInv (C.nextIn j)), Z_in_t (inOfInv (C.nextIn j))]
      let uncurlStrand := fun j : Fin k =>
        [Z_pt ⟨2 * j.val + 1, by omega⟩, W_pt ⟨2 * j.val + 1, by omega⟩] ++
        (C.extChains j).map (plLevelPt X (X v₀).2) ++
        [W_pt ⟨2 * (C.nextIn j).val, by omega⟩, Z_pt ⟨2 * (C.nextIn j).val, by omega⟩]
      let bgBase := C.bgCycles.map (fun cyc => cyc.map (plLevelPt X (X v₀).2))
      let P_raw_mod :=
        (orbs.map (fun L => L.flatMap (fun j => spokes_t j ++ ext_t j))) ++ bg_t
      let P_target := assembleCollarFrame j0 uncurlStrand (fun j => (runs j).map S_pt) bgBase orbs
      (∀ j : Fin k, inOf (inOfInv j) = j ∧ inOfInv (inOf j) = j) ∧
      (∀ j : Fin k, 2 ≤ (ext_t j).length ∧
        (ext_t j).getD 0 0 = Q_out_t j ∧
        (ext_t j).getD ((ext_t j).length - 1) 0 = Q_in_t (inOfInv (C.nextIn j))) ∧
      (∀ P ∈ bg_t, 3 ≤ P.length) ∧
      IsEmbeddedPolygonalLink (assembleCollarFrame j0 uncurlStrand_t spokes_t bg_t orbs) ∧
      PLLinkIsotopic P_raw_mod (assembleCollarFrame j0 uncurlStrand_t spokes_t bg_t orbs) ∧
      PLLinkIsotopic
        (assembleCollarFrame j0 uncurlStrand_t (fun j => (runs j).map S_pt) bg_t orbs)
        P_target ∧
      (∀ j : Fin k,
        dist (projXY (Z_in_t j)) pStar ≤ C.r_ext ∧
        dist (projXY (Z_out_t j)) pStar ≤ C.r_ext ∧
        ∀ u ∈ runs j,
          dist (projXY (S_pt u)) pStar ≤ C.r_ext ∧
          dist (projXY (plLevelPt X t (spokeEdge u))) pStar ≤ C.r_ext) ∧
      (∀ j : Fin k, ∀ idx : ℕ, idx + 1 < (ext_t j).length →
        ∀ y ∈ segment ℝ ((ext_t j).getD idx 0) ((ext_t j).getD (idx + 1) 0),
          C.r_ext < dist (projXY y) pStar) ∧
      (∀ P ∈ bg_t, ∀ idx < P.length,
        ∀ y ∈ segment ℝ (P.getD idx 0) (P.getD ((idx + 1) % P.length) 0),
          C.r_ext < dist (projXY y) pStar) :=
by
  rcases hValidC with
    ⟨hr_ext, hρ_out_pos, hρ_out_lt, hρ_in_pos, hρ_in_lt,
     _, _, _, _, _, _, _, hExtChains, _, hBgCyclesLen, _,
     hScaleBdy, hScaleLink, hScaleExt, hScaleBg, _⟩
  rcases hMoves with
    ⟨hIsoSymm, hIsoTrans, _, _, hCycAppend, hCycLift, hSubdiv, _, _⟩
  rcases hPre with
    ⟨hOrbs, hRuns, hExtShift, hBgShift, hSpokes, hEmbRaw, hPertBall⟩

  let eInOf : Fin k ≃ Fin k := Equiv.ofBijective inOf hInBij
  let inOfInv : Fin k → Fin k := eInOf.symm
  refine ⟨inOfInv, ?_⟩

  have hk_pos : 0 < k := by
    have hk := C.hk
    omega
  let j0 : Fin k := ⟨0, hk_pos⟩
  let VStar := (X v₀).1
  let pStar := projXY VStar
  let Q_star := fun s : Fin (2 * k) => plLevelPt X (X v₀).2 (C.bdyEdges s)
  let W_pt := fun s : Fin (2 * k) => (1 - C.ρ_out) • VStar + C.ρ_out • Q_star s
  let Z_pt := fun s : Fin (2 * k) => (1 - C.ρ_in) • VStar + C.ρ_in • Q_star s
  let S_pt := fun u : ℕ => (1 - C.ρ_in / 2) • VStar + (C.ρ_in / 2) • (X u).1
  let Q_in_t := fun j : Fin k => plLevelPt X t (C.bdyEdges ⟨2 * (inOf j).val, by omega⟩)
  let Q_out_t := fun j : Fin k => plLevelPt X t (C.bdyEdges ⟨2 * j.val + 1, by omega⟩)
  let W_in_t := fun j : Fin k =>
    let u0 := (runs j).getD 0 0
    (1 - C.ρ_out) • VStar +
      ((C.ρ_out - lam u0) / (1 - lam u0)) • Q_in_t j +
      (((1 - C.ρ_out) * lam u0) / (1 - lam u0)) • (X u0).1
  let Z_in_t := fun j : Fin k =>
    let u0 := (runs j).getD 0 0
    (1 - C.ρ_in) • VStar +
      ((C.ρ_in - lam u0) / (1 - lam u0)) • Q_in_t j +
      (((1 - C.ρ_in) * lam u0) / (1 - lam u0)) • (X u0).1
  let W_out_t := fun j : Fin k =>
    let uLast := (runs j).getD ((runs j).length - 1) 0
    (1 - C.ρ_out) • VStar +
      ((C.ρ_out - lam uLast) / (1 - lam uLast)) • Q_out_t j +
      (((1 - C.ρ_out) * lam uLast) / (1 - lam uLast)) • (X uLast).1
  let Z_out_t := fun j : Fin k =>
    let uLast := (runs j).getD ((runs j).length - 1) 0
    (1 - C.ρ_in) • VStar +
      ((C.ρ_in - lam uLast) / (1 - lam uLast)) • Q_out_t j +
      (((1 - C.ρ_in) * lam uLast) / (1 - lam uLast)) • (X uLast).1
  let ext_t := fun j : Fin k => (C.extChains j).map (plLevelPt X t)
  let spokes_t := fun j : Fin k => (runs j).map (fun u => plLevelPt X t (spokeEdge u))
  let bg_t := C.bgCycles.map (fun cyc => cyc.map (plLevelPt X t))
  let uncurlStrand_t := fun j : Fin k =>
    [Z_out_t j, W_out_t j] ++ ext_t j ++
    [W_in_t (inOfInv (C.nextIn j)), Z_in_t (inOfInv (C.nextIn j))]
  let uncurlStrand := fun j : Fin k =>
    [Z_pt ⟨2 * j.val + 1, by omega⟩, W_pt ⟨2 * j.val + 1, by omega⟩] ++
    (C.extChains j).map (plLevelPt X (X v₀).2) ++
    [W_pt ⟨2 * (C.nextIn j).val, by omega⟩, Z_pt ⟨2 * (C.nextIn j).val, by omega⟩]
  let bgBase := C.bgCycles.map (fun cyc => cyc.map (plLevelPt X (X v₀).2))
  let P_raw_mod :=
    (orbs.map (fun L => L.flatMap (fun j => spokes_t j ++ ext_t j))) ++ bg_t
  let P_target := assembleCollarFrame j0 uncurlStrand (fun j => (runs j).map S_pt) bgBase orbs

  
  have hInInv : ∀ j : Fin k, inOf (inOfInv j) = j ∧ inOfInv (inOf j) = j := by
    intro j
    exact ⟨eInOf.apply_symm_apply j, eInOf.symm_apply_apply j⟩

  have hIdxNext : ∀ j : Fin k,
      (⟨2 * (inOf (inOfInv (C.nextIn j))).val, by omega⟩ : Fin (2 * k)) =
      ⟨2 * (C.nextIn j).val, by omega⟩ := by
    intro j
    ext
    simp [(hInInv (C.nextIn j)).1]

  
  have hMapGetD : ∀ (L : List (ℕ × ℕ)) (s : ℝ) (idx : ℕ), idx < L.length →
      (L.map (plLevelPt X s)).getD idx 0 = plLevelPt X s (L.getD idx (0, 0)) := by
    intro L s idx hidx
    have hidx' : idx < (L.map (plLevelPt X s)).length := by simp [hidx]
    rw [List.getD_eq_getElem _ 0 hidx', List.getElem_map, List.getD_eq_getElem _ (0, 0) hidx]

  
  have hExtEnds : ∀ j : Fin k, 2 ≤ (ext_t j).length ∧
      (ext_t j).getD 0 0 = Q_out_t j ∧
      (ext_t j).getD ((ext_t j).length - 1) 0 = Q_in_t (inOfInv (C.nextIn j)) := by
    intro j
    have hlen : 2 ≤ (C.extChains j).length := (hExtChains j).1
    have hlen_t : (ext_t j).length = (C.extChains j).length := List.length_map _
    refine ⟨by omega, ?_, ?_⟩
    · dsimp only [ext_t, Q_out_t]
      rw [hMapGetD (C.extChains j) t 0 (by omega), (hExtChains j).2.1]
    · rw [hlen_t]
      dsimp only [ext_t, Q_in_t]
      rw [hMapGetD (C.extChains j) t ((C.extChains j).length - 1) (by omega),
          (hExtChains j).2.2, ← hIdxNext j]

  have hBgLen : ∀ P ∈ bg_t, 3 ≤ P.length := by
    intro P hP
    rcases List.mem_map.mp hP with ⟨cyc, hcyc, rfl⟩
    rw [List.length_map]
    exact hBgCyclesLen cyc hcyc

  
  set ε : ℝ := min (C.r_ext / 8) (δ_pert / 4) with hε_def
  have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
  have hε_le_r : ε ≤ C.r_ext / 8 := min_le_left _ _
  have hε_le_δ : ε ≤ δ_pert / 4 := min_le_right _ _

  have hCollarAlg : ∀ (Q_t Q_s U : R3) (lam_u : ℝ),
      lam_u ∈ Set.Ioo (0 : ℝ) (C.ρ_in / 4) →
      ‖Q_t - Q_s‖ < ε →
      4 * lam_u * (‖U - VStar‖ + ‖Q_s - VStar‖ + 1) < ε →
      let q := (1 - lam_u) • VStar + lam_u • U
      let W_t := (1 - C.ρ_out) • VStar +
        ((C.ρ_out - lam_u) / (1 - lam_u)) • Q_t +
        (((1 - C.ρ_out) * lam_u) / (1 - lam_u)) • U
      let Z_t := (1 - C.ρ_in) • VStar +
        ((C.ρ_in - lam_u) / (1 - lam_u)) • Q_t +
        (((1 - C.ρ_in) * lam_u) / (1 - lam_u)) • U
      let W_s := (1 - C.ρ_out) • VStar + C.ρ_out • Q_s
      let Z_s := (1 - C.ρ_in) • VStar + C.ρ_in • Q_s
      let α₁ := (1 - C.ρ_out) / (1 - lam_u)
      let α₂ := (C.ρ_out - C.ρ_in) / (C.ρ_out - lam_u)
      let β₁ := (C.ρ_out - lam_u) / (1 - lam_u)
      let β₂ := (C.ρ_in - lam_u) / (C.ρ_out - lam_u)
      α₁ ∈ Set.Ioo (0 : ℝ) 1 ∧
      α₂ ∈ Set.Ioo (0 : ℝ) 1 ∧
      β₁ ∈ Set.Ioo (0 : ℝ) 1 ∧
      β₂ ∈ Set.Ioo (0 : ℝ) 1 ∧
      (1 - α₁) • Q_t + α₁ • q = W_t ∧
      (1 - α₂) • W_t + α₂ • q = Z_t ∧
      (1 - β₁) • q + β₁ • Q_t = W_t ∧
      (1 - β₂) • q + β₂ • W_t = Z_t ∧
      ‖W_t - W_s‖ < 2 * ε ∧
      ‖Z_t - Z_s‖ < 2 * ε := by
    intro Q_t Q_s U lam_u ⟨hlam_pos, hlam_lt⟩ hQ_shift hlam_bound
    dsimp only
    have h1_pos : 0 < 1 - lam_u := by linarith
    have h2_pos : 0 < C.ρ_out - lam_u := by linarith
    have h1_ne : 1 - lam_u ≠ 0 := ne_of_gt h1_pos
    have h2_ne : C.ρ_out - lam_u ≠ 0 := ne_of_gt h2_pos
    set α₁ := (1 - C.ρ_out) / (1 - lam_u)
    set α₂ := (C.ρ_out - C.ρ_in) / (C.ρ_out - lam_u)
    set β₁ := (C.ρ_out - lam_u) / (1 - lam_u)
    set β₂ := (C.ρ_in - lam_u) / (C.ρ_out - lam_u)
    have hα₁_mem : α₁ ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨div_pos (by linarith) h1_pos, (div_lt_one h1_pos).mpr (by linarith)⟩
    have hα₂_mem : α₂ ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨div_pos (by linarith) h2_pos, (div_lt_one h2_pos).mpr (by linarith)⟩
    have hβ₁_eq : 1 - α₁ = β₁ := by
      dsimp only [α₁, β₁]; field_simp [h1_ne]; ring
    have hβ₂_eq : 1 - α₂ = β₂ := by
      dsimp only [α₂, β₂]; field_simp [h2_ne]; ring
    have hβ₁_mem : β₁ ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by linarith [hα₁_mem.2], by linarith [hα₁_mem.1]⟩
    have hβ₂_mem : β₂ ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by linarith [hα₂_mem.2], by linarith [hα₂_mem.1]⟩
    set q := (1 - lam_u) • VStar + lam_u • U
    set W_t := (1 - C.ρ_out) • VStar +
      ((C.ρ_out - lam_u) / (1 - lam_u)) • Q_t +
      (((1 - C.ρ_out) * lam_u) / (1 - lam_u)) • U
    set Z_t := (1 - C.ρ_in) • VStar +
      ((C.ρ_in - lam_u) / (1 - lam_u)) • Q_t +
      (((1 - C.ρ_in) * lam_u) / (1 - lam_u)) • U
    have hEqW_in : (1 - α₁) • Q_t + α₁ • q = W_t := by
      have hs1 : α₁ * (1 - lam_u) = 1 - C.ρ_out := by
        dsimp only [α₁]; field_simp [h1_ne]
      have hs2 : α₁ * lam_u = ((1 - C.ρ_out) * lam_u) / (1 - lam_u) := by
        dsimp only [α₁]; field_simp [h1_ne]
      dsimp only [q, W_t]
      rw [smul_add, ← mul_smul, ← mul_smul, hs1, hs2, hβ₁_eq]
      dsimp only [β₁]
      abel
    have hEqZ_in : (1 - α₂) • W_t + α₂ • q = Z_t := by
      have hcV : (1 - α₂) * (1 - C.ρ_out) + α₂ * (1 - lam_u) = 1 - C.ρ_in := by
        dsimp only [α₂]; field_simp [h2_ne]; ring
      have hcQ : (1 - α₂) * ((C.ρ_out - lam_u) / (1 - lam_u)) =
          (C.ρ_in - lam_u) / (1 - lam_u) := by
        dsimp only [α₂]; field_simp [h1_ne, h2_ne]; ring
      have hcU : (1 - α₂) * (((1 - C.ρ_out) * lam_u) / (1 - lam_u)) + α₂ * lam_u =
          ((1 - C.ρ_in) * lam_u) / (1 - lam_u) := by
        dsimp only [α₂]; field_simp [h1_ne, h2_ne]; ring
      dsimp only [W_t, q, Z_t]
      rw [smul_add, smul_add, smul_add, ← mul_smul, ← mul_smul, ← mul_smul, ← mul_smul, ← mul_smul]
      calc ((1 - α₂) * (1 - C.ρ_out)) • VStar +
             ((1 - α₂) * ((C.ρ_out - lam_u) / (1 - lam_u))) • Q_t +
             ((1 - α₂) * (((1 - C.ρ_out) * lam_u) / (1 - lam_u))) • U +
             ((α₂ * (1 - lam_u)) • VStar + (α₂ * lam_u) • U)
          = (((1 - α₂) * (1 - C.ρ_out)) • VStar + (α₂ * (1 - lam_u)) • VStar) +
            ((1 - α₂) * ((C.ρ_out - lam_u) / (1 - lam_u))) • Q_t +
            (((1 - α₂) * (((1 - C.ρ_out) * lam_u) / (1 - lam_u))) • U + (α₂ * lam_u) • U) := by abel
        _ = ((1 - α₂) * (1 - C.ρ_out) + α₂ * (1 - lam_u)) • VStar +
            ((1 - α₂) * ((C.ρ_out - lam_u) / (1 - lam_u))) • Q_t +
            ((1 - α₂) * (((1 - C.ρ_out) * lam_u) / (1 - lam_u)) + α₂ * lam_u) • U := by
              rw [← add_smul, ← add_smul]
        _ = (1 - C.ρ_in) • VStar +
            ((C.ρ_in - lam_u) / (1 - lam_u)) • Q_t +
            (((1 - C.ρ_in) * lam_u) / (1 - lam_u)) • U := by rw [hcV, hcQ, hcU]
    have hEqW_out : (1 - β₁) • q + β₁ • Q_t = W_t := by
      have h1β₁ : 1 - β₁ = α₁ := by linarith [hβ₁_eq]
      rw [h1β₁, ← hβ₁_eq, add_comm]
      exact hEqW_in
    have hEqZ_out : (1 - β₂) • q + β₂ • W_t = Z_t := by
      have h1β₂ : 1 - β₂ = α₂ := by linarith [hβ₂_eq]
      rw [h1β₂, ← hβ₂_eq, add_comm]
      exact hEqZ_in
    have hShiftRho : ∀ ρ : ℝ, lam_u < ρ → ρ < 1 →
        ‖((1 - ρ) • VStar + ((ρ - lam_u) / (1 - lam_u)) • Q_t +
            (((1 - ρ) * lam_u) / (1 - lam_u)) • U) -
          ((1 - ρ) • VStar + ρ • Q_s)‖ < 2 * ε := by
      intro ρ hρ_gt hρ_lt1
      set c₁ := (ρ - lam_u) / (1 - lam_u)
      set c₂ := ((1 - ρ) * lam_u) / (1 - lam_u)
      have hc_sum : c₁ + c₂ = ρ := by
        dsimp only [c₁, c₂]; field_simp [h1_ne]; ring
      have hc₁_pos : 0 < c₁ := div_pos (by linarith) h1_pos
      have hc₁_lt1 : c₁ < 1 := (div_lt_one h1_pos).mpr (by linarith)
      have hc₂_pos : 0 < c₂ := div_pos (by nlinarith) h1_pos
      have hc₂_lt : c₂ < 4 * lam_u := by
        dsimp only [c₂]
        rw [div_lt_iff₀ h1_pos]
        nlinarith
      have hvec : ((1 - ρ) • VStar + c₁ • Q_t + c₂ • U) - ((1 - ρ) • VStar + ρ • Q_s) =
          c₁ • (Q_t - Q_s) + c₂ • (U - Q_s) := by
        rw [← hc_sum, add_smul, smul_sub, smul_sub]
        abel
      have hUQ : ‖U - Q_s‖ ≤ ‖U - VStar‖ + ‖Q_s - VStar‖ := by
        have hsub : U - Q_s = (U - VStar) - (Q_s - VStar) := by abel
        rw [hsub]
        exact norm_sub_le _ _
      have hn1 : ‖c₁ • (Q_t - Q_s)‖ < ε := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc₁_pos]
        nlinarith [norm_nonneg (Q_t - Q_s)]
      have hn2 : ‖c₂ • (U - Q_s)‖ < ε := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc₂_pos]
        nlinarith [norm_nonneg (U - Q_s), norm_nonneg (U - VStar), norm_nonneg (Q_s - VStar)]
      rw [hvec]
      exact lt_of_le_of_lt (norm_add_le _ _) (by linarith)
    refine ⟨hα₁_mem, hα₂_mem, hβ₁_mem, hβ₂_mem,
      hEqW_in, hEqZ_in, hEqW_out, hEqZ_out,
      hShiftRho C.ρ_out (by linarith) (by linarith),
      hShiftRho C.ρ_in (by linarith) (by linarith)⟩

  
  have hQOutShift : ∀ j : Fin k,
      ‖Q_out_t j - Q_star ⟨2 * j.val + 1, by omega⟩‖ < ε := by
    intro j
    have hlen : 2 ≤ (C.extChains j).length := (hExtChains j).1
    have h0 := hExtShift j 0 (by omega)
    rw [(hExtChains j).2.1] at h0
    exact h0

  have hQInShift : ∀ j : Fin k,
      ‖Q_in_t j - Q_star ⟨2 * (inOf j).val, by omega⟩‖ < ε := by
    intro j
    let j_prev : Fin k := C.nextIn.symm (inOf j)
    have hlen : 2 ≤ (C.extChains j_prev).length := (hExtChains j_prev).1
    have hlast := hExtShift j_prev ((C.extChains j_prev).length - 1) (by omega)
    have hnxt : (⟨2 * (C.nextIn j_prev).val, by omega⟩ : Fin (2 * k)) =
        ⟨2 * (inOf j).val, by omega⟩ := by
      ext
      simp [j_prev]
    rw [(hExtChains j_prev).2.2, hnxt] at hlast
    exact hlast

  
  let α₁_fn : Fin k → ℝ := fun j =>
    let u0 := (runs j).getD 0 0
    (1 - C.ρ_out) / (1 - lam u0)
  let α₂_fn : Fin k → ℝ := fun j =>
    let u0 := (runs j).getD 0 0
    (C.ρ_out - C.ρ_in) / (C.ρ_out - lam u0)
  let β₁_fn : Fin k → ℝ := fun j =>
    let uLast := (runs j).getD ((runs j).length - 1) 0
    (C.ρ_out - lam uLast) / (1 - lam uLast)
  let β₂_fn : Fin k → ℝ := fun j =>
    let uLast := (runs j).getD ((runs j).length - 1) 0
    (C.ρ_in - lam uLast) / (C.ρ_out - lam uLast)

  have hInProps : ∀ j : Fin k,
      let q0 := (spokes_t j).getD 0 0
      α₁_fn j ∈ Set.Ioo (0 : ℝ) 1 ∧
      α₂_fn j ∈ Set.Ioo (0 : ℝ) 1 ∧
      (1 - α₁_fn j) • Q_in_t j + (α₁_fn j) • q0 = W_in_t j ∧
      (1 - α₂_fn j) • W_in_t j + (α₂_fn j) • q0 = Z_in_t j ∧
      ‖W_in_t j - W_pt ⟨2 * (inOf j).val, by omega⟩‖ < 2 * ε ∧
      ‖Z_in_t j - Z_pt ⟨2 * (inOf j).val, by omega⟩‖ < 2 * ε := by
    intro j
    have hr_len : 1 ≤ (runs j).length := (hRuns j).1
    have h0_lt : 0 < (runs j).length := by omega
    have h0_lt_sp : 0 < (spokes_t j).length := by simp [spokes_t]; omega
    set u0 := (runs j).getD 0 0
    have hu0_eq : u0 = (runs j)[0]'h0_lt := List.getD_eq_getElem (runs j) 0 h0_lt
    have hu0_mem : u0 ∈ runs j := by rw [hu0_eq]; exact List.getElem_mem h0_lt
    obtain ⟨hlam0, hsp0, hbnd0⟩ := hSpokes j u0 hu0_mem
    have hq0_eq : (spokes_t j).getD 0 0 = (1 - lam u0) • VStar + (lam u0) • (X u0).1 := by
      rw [List.getD_eq_getElem _ 0 h0_lt_sp]
      dsimp only [spokes_t]
      rw [List.getElem_map, ← hu0_eq, hsp0]
    have hbnd0' : 4 * lam u0 *
        (‖(X u0).1 - VStar‖ + ‖Q_star ⟨2 * (inOf j).val, by omega⟩ - VStar‖ + 1) < ε := by
      have hnn : 0 ≤ ‖Q_star ⟨2 * j.val + 1, by omega⟩ - VStar‖ := norm_nonneg _
      have hlp : 0 < lam u0 := hlam0.1
      nlinarith
    obtain ⟨hα₁, hα₂, _, _, hW_eq, hZ_eq, _, _, hW_sh, hZ_sh⟩ :=
      hCollarAlg (Q_in_t j) (Q_star ⟨2 * (inOf j).val, by omega⟩) (X u0).1 (lam u0)
        hlam0 (hQInShift j) hbnd0'
    dsimp only
    rw [hq0_eq]
    exact ⟨hα₁, hα₂, hW_eq, hZ_eq, hW_sh, hZ_sh⟩

  have hSpokeGetD : ∀ (j : Fin k) (idx : ℕ), idx < (runs j).length →
      (spokes_t j).getD idx 0 = plLevelPt X t (spokeEdge ((runs j).getD idx 0)) := by
    intro j idx hidx
    dsimp only [spokes_t]
    have hidx' : idx < ((runs j).map (fun u => plLevelPt X t (spokeEdge u))).length := by
      simp [hidx]
    rw [List.getD_eq_getElem _ 0 hidx', List.getElem_map, List.getD_eq_getElem _ 0 hidx]

  have hOutProps : ∀ j : Fin k,
      let qLast := (spokes_t j).getD ((spokes_t j).length - 1) 0
      β₁_fn j ∈ Set.Ioo (0 : ℝ) 1 ∧
      β₂_fn j ∈ Set.Ioo (0 : ℝ) 1 ∧
      (1 - β₁_fn j) • qLast + (β₁_fn j) • Q_out_t j = W_out_t j ∧
      (1 - β₂_fn j) • qLast + (β₂_fn j) • W_out_t j = Z_out_t j ∧
      ‖W_out_t j - W_pt ⟨2 * j.val + 1, by omega⟩‖ < 2 * ε ∧
      ‖Z_out_t j - Z_pt ⟨2 * j.val + 1, by omega⟩‖ < 2 * ε := by
    intro j
    have hr_len : 1 ≤ (runs j).length := (hRuns j).1
    have hsp_len : (spokes_t j).length = (runs j).length := List.length_map _
    have hl_lt : (runs j).length - 1 < (runs j).length := by omega
    set uLast := (runs j).getD ((runs j).length - 1) 0
    have huL_eq : uLast = (runs j)[(runs j).length - 1]'hl_lt :=
      List.getD_eq_getElem (runs j) 0 hl_lt
    have huL_mem : uLast ∈ runs j := by rw [huL_eq]; exact List.getElem_mem hl_lt
    obtain ⟨hlamL, hspL, hbndL⟩ := hSpokes j uLast huL_mem
    have hqL_eq : (spokes_t j).getD ((spokes_t j).length - 1) 0 =
        (1 - lam uLast) • VStar + (lam uLast) • (X uLast).1 := by
      rw [hsp_len, hSpokeGetD j ((runs j).length - 1) hl_lt, hspL]
    have hbndL' : 4 * lam uLast *
        (‖(X uLast).1 - VStar‖ + ‖Q_star ⟨2 * j.val + 1, by omega⟩ - VStar‖ + 1) < ε := by
      have hnn : 0 ≤ ‖Q_star ⟨2 * (inOf j).val, by omega⟩ - VStar‖ := norm_nonneg _
      have hlp : 0 < lam uLast := hlamL.1
      nlinarith
    obtain ⟨_, _, hβ₁, hβ₂, _, _, hW_eq, hZ_eq, hW_sh, hZ_sh⟩ :=
      hCollarAlg (Q_out_t j) (Q_star ⟨2 * j.val + 1, by omega⟩) (X uLast).1 (lam uLast)
        hlamL (hQOutShift j) hbndL'
    dsimp only
    rw [hqL_eq]
    exact ⟨hβ₁, hβ₂, hW_eq, hZ_eq, hW_sh, hZ_sh⟩

  
  have split_first : ∀ {α : Type} (d : α) (V : List α), 1 ≤ V.length →
      V = [V.getD 0 d] ++ V.drop 1 := by
    intro α d V hV
    cases V with
    | nil => simp at hV
    | cons hd tl => rfl

  have split_last : ∀ {α : Type} (d : α) (V : List α), 1 ≤ V.length →
      V = V.take (V.length - 1) ++ [V.getD (V.length - 1) d] := by
    intro α d V hV
    have hdrop : V.drop (V.length - 1) = [V.getD (V.length - 1) d] := by
      apply List.ext_getElem
      · simp; omega
      · intro i hi1 hi2
        have hi0 : i = 0 := by simp at hi2; omega
        subst hi0
        have hlt : V.length - 1 < V.length := by omega
        rw [List.getElem_drop]
        change V[V.length - 1 + 0]'(by omega) = V.getD (V.length - 1) d
        rw [List.getD_eq_getElem V d hlt]
        congr 1
    conv_lhs => rw [← List.take_append_drop (V.length - 1) V, hdrop]

  have flatMap_comp_isotopy : ∀ {α : Type} (xs : List α) (f₀ f₁ : α → List R3),
      (∀ x ∈ xs, ∀ (polys : List (List R3)) (c : ℕ) (hc : c < polys.length)
        (P_pre P_post : List R3),
        IsEmbeddedPolygonalLink polys →
        polys[c]'hc = P_pre ++ f₀ x ++ P_post →
        IsEmbeddedPolygonalLink (polys.set c (P_pre ++ f₁ x ++ P_post)) ∧
          PLLinkIsotopic polys (polys.set c (P_pre ++ f₁ x ++ P_post))) →
      ∀ (cur : List (List R3)) (c : ℕ) (hc : c < cur.length) (L_pre : List R3),
        IsEmbeddedPolygonalLink cur →
        cur[c]'hc = L_pre ++ xs.flatMap f₀ →
        IsEmbeddedPolygonalLink (cur.set c (L_pre ++ xs.flatMap f₁)) ∧
          PLLinkIsotopic cur (cur.set c (L_pre ++ xs.flatMap f₁)) := by
    intro α xs f₀ f₁ hStep
    induction xs with
    | nil =>
        intro cur c hc L_pre hEmb hEq
        simp only [List.flatMap_nil, List.append_nil] at hEq ⊢
        rw [← hEq, List.set_getElem_self]
        exact ⟨hEmb, Relation.ReflTransGen.refl⟩
    | cons x tl ih =>
        intro cur c hc L_pre hEmb hEq
        simp only [List.flatMap_cons] at hEq ⊢
        have hEq1 : cur[c]'hc = L_pre ++ f₀ x ++ tl.flatMap f₀ := by
          simpa [List.append_assoc] using hEq
        obtain ⟨hEmb1, hIso1⟩ :=
          hStep x (List.mem_cons.mpr (Or.inl rfl)) cur c hc L_pre (tl.flatMap f₀) hEmb hEq1
        let cur₁' := cur.set c (L_pre ++ f₁ x ++ tl.flatMap f₀)
        have hc₁ : c < cur₁'.length := by dsimp [cur₁']; rw [List.length_set]; exact hc
        have hEq2 : cur₁'[c]'hc₁ = (L_pre ++ f₁ x) ++ tl.flatMap f₀ := by
          dsimp [cur₁']
          rw [List.getElem_set_self]
        obtain ⟨hEmb2, hIso2⟩ :=
          ih (fun y hy => hStep y (List.mem_cons.mpr (Or.inr hy)))
            cur₁' c hc₁ (L_pre ++ f₁ x) hEmb1 hEq2
        have hIso12 : PLLinkIsotopic cur (cur₁'.set c ((L_pre ++ f₁ x) ++ tl.flatMap f₁)) :=
          hIsoTrans hIso1 hIso2
        dsimp only [cur₁'] at hEmb2 hIso12
        rw [List.set_set, List.append_assoc] at hEmb2 hIso12
        exact ⟨hEmb2, hIso12⟩

  have map_orbs_isotopy : ∀ (G₀ G₁ : List (Fin k) → List R3),
      (∀ L ∈ orbs, ∀ (cur : List (List R3)) (c : ℕ) (hc : c < cur.length),
        IsEmbeddedPolygonalLink cur →
        cur[c]'hc = G₀ L →
        IsEmbeddedPolygonalLink (cur.set c (G₁ L)) ∧
          PLLinkIsotopic cur (cur.set c (G₁ L))) →
      IsEmbeddedPolygonalLink (orbs.map G₀ ++ bg_t) →
      IsEmbeddedPolygonalLink (orbs.map G₁ ++ bg_t) ∧
        PLLinkIsotopic (orbs.map G₀ ++ bg_t) (orbs.map G₁ ++ bg_t) := by
    intro G₀ G₁ hComp hEmb0
    suffices hAux : ∀ (os_todo os_done : List (List (Fin k))),
        (∀ L ∈ os_todo, L ∈ orbs) →
        IsEmbeddedPolygonalLink (os_done.map G₁ ++ os_todo.map G₀ ++ bg_t) →
        IsEmbeddedPolygonalLink ((os_done ++ os_todo).map G₁ ++ bg_t) ∧
          PLLinkIsotopic (os_done.map G₁ ++ os_todo.map G₀ ++ bg_t)
            ((os_done ++ os_todo).map G₁ ++ bg_t) by
      simpa using hAux orbs [] (fun _ h => h) hEmb0
    intro os_todo
    induction os_todo with
    | nil =>
        intro os_done _ hEmb
        simp only [List.map_nil, List.append_nil] at hEmb ⊢
        exact ⟨hEmb, Relation.ReflTransGen.refl⟩
    | cons L tl ih =>
        intro os_done hSub hEmb
        let cur := os_done.map G₁ ++ (L :: tl).map G₀ ++ bg_t
        let c := os_done.length
        have hc : c < cur.length := by simp [cur, c]
        have hcur_c : cur[c]'hc = G₀ L := by
          dsimp only [cur, c]
          rw [List.getElem_append_left (by simp)]
          rw [List.getElem_append_right (by simp)]
          simp
        obtain ⟨hEmb1, hIso1⟩ :=
          hComp L (hSub L (List.mem_cons.mpr (Or.inl rfl))) cur c hc hEmb hcur_c
        have hSetEq : cur.set c (G₁ L) = (os_done ++ [L]).map G₁ ++ tl.map G₀ ++ bg_t := by
          apply List.ext_getElem
          · simp [cur]
          · intro idx hidx1 hidx2
            rw [List.getElem_set]
            split_ifs with heq
            · subst heq
              dsimp only [c]
              rw [List.getElem_append_left (by simp)]
              rw [List.getElem_append_left (by simp)]
              simp
            · by_cases hlt : idx < os_done.length
              · dsimp only [cur]
                rw [List.getElem_append_left (by simp; omega),
                    List.getElem_append_left (by simp [hlt]),
                    List.getElem_append_left (by simp; omega),
                    List.getElem_append_left (by simp; omega)]
                simp only [List.map_append, List.map_singleton]
                rw [List.getElem_append_left (by simp [hlt]), List.getElem_map]
              · have hgt : os_done.length < idx := by dsimp [c] at heq; omega
                by_cases hmid : idx < os_done.length + 1 + tl.length
                · dsimp only [cur]
                  rw [List.getElem_append_left (by simp; omega),
                      List.getElem_append_right (by simp; omega),
                      List.getElem_append_left (by simp; omega),
                      List.getElem_append_right (by simp; omega)]
                  simp only [List.length_map, List.length_append, List.length_singleton,
                    List.map_cons]
                  have hsub_pos : 0 < idx - os_done.length := by omega
                  have hcons : (G₀ L :: List.map G₀ tl)[idx - os_done.length]'(by simp; omega) =
                      (List.map G₀ tl)[idx - os_done.length - 1]'(by simp; omega) := by
                    rcases Nat.exists_eq_succ_of_ne_zero (ne_of_gt hsub_pos) with ⟨m, hm⟩
                    simp [hm]
                  rw [hcons]
                  congr 1
                · dsimp only [cur]
                  rw [List.getElem_append_right (by simp; omega),
                      List.getElem_append_right (by simp; omega)]
                  congr 1
                  simp
        rw [hSetEq] at hEmb1 hIso1
        obtain ⟨hEmb2, hIso2⟩ :=
          ih (os_done ++ [L]) (fun M hM => hSub M (List.mem_cons.mpr (Or.inr hM))) hEmb1
        have hListEq : (os_done ++ [L]) ++ tl = os_done ++ (L :: tl) := by simp
        rw [hListEq] at hEmb2 hIso2
        exact ⟨hEmb2, hIsoTrans hIso1 hIso2⟩

  
  let A_ch : Fin k → List R3 := spokes_t
  let B_st : Fin k → List R3 := fun j => [Z_out_t j, W_out_t j] ++ ext_t j
  let P_out : List (List R3) :=
    (orbs.map (fun L => L.flatMap (fun j => A_ch j ++ B_st j))) ++ bg_t

  have hStage1 : IsEmbeddedPolygonalLink P_out ∧ PLLinkIsotopic P_raw_mod P_out := by
    refine map_orbs_isotopy
      (fun L => L.flatMap (fun j => A_ch j ++ ext_t j))
      (fun L => L.flatMap (fun j => A_ch j ++ B_st j)) ?_ hEmbRaw
    intro L _ cur c hc hEmb hEq
    have hEq0 : cur[c]'hc = ([] : List R3) ++ L.flatMap (fun j => A_ch j ++ ext_t j) := by
      simpa using hEq
    obtain ⟨hEmbF, hIsoF⟩ := flatMap_comp_isotopy L
      (fun j => A_ch j ++ ext_t j)
      (fun j => A_ch j ++ B_st j)
      (fun j _ polys c' hc' P_pre P_post hEmbP hEqP => by
        obtain ⟨hβ₁, hβ₂, hW_eq, hZ_eq, _, _⟩ := hOutProps j
        have hA_len : 1 ≤ (A_ch j).length := by
          dsimp [A_ch, spokes_t]; rw [List.length_map]; exact (hRuns j).1
        have hExt_len : 2 ≤ (ext_t j).length := (hExtEnds j).1
        let sp_init := (A_ch j).take ((A_ch j).length - 1)
        let qLast := (A_ch j).getD ((A_ch j).length - 1) 0
        let ext_tail := (ext_t j).drop 1
        have hA_sp : A_ch j = sp_init ++ [qLast] := split_last 0 (A_ch j) hA_len
        have hExt_sp : ext_t j = [Q_out_t j] ++ ext_tail := by
          have hs := split_first 0 (ext_t j) (by omega)
          rwa [(hExtEnds j).2.1] at hs
        have hEqP1 : polys[c']'hc' =
            (P_pre ++ sp_init) ++ [qLast, Q_out_t j] ++ (ext_tail ++ P_post) := by
          rw [hEqP, hA_sp, hExt_sp]
          simp [List.append_assoc]
        obtain ⟨hEmbP1, hIsoP1⟩ := hSubdiv polys ⟨c', hc'⟩
          (P_pre ++ sp_init) (ext_tail ++ P_post) qLast (Q_out_t j) (β₁_fn j)
          hEmbP hEqP1 hβ₁
        dsimp only at hEmbP1 hIsoP1
        rw [hW_eq] at hEmbP1 hIsoP1
        let polys₁ := polys.set c'
          ((P_pre ++ sp_init) ++ [qLast, W_out_t j, Q_out_t j] ++ (ext_tail ++ P_post))
        have hc1 : c' < polys₁.length := by dsimp [polys₁]; rw [List.length_set]; exact hc'
        have hEqP2 : polys₁[c']'hc1 =
            (P_pre ++ sp_init) ++ [qLast, W_out_t j] ++ (ext_t j ++ P_post) := by
          dsimp only [polys₁]
          rw [List.getElem_set_self, hExt_sp]
          simp [List.append_assoc]
        obtain ⟨hEmbP2, hIsoP2⟩ := hSubdiv polys₁ ⟨c', hc1⟩
          (P_pre ++ sp_init) (ext_t j ++ P_post) qLast (W_out_t j) (β₂_fn j)
          hEmbP1 hEqP2 hβ₂
        dsimp only at hEmbP2 hIsoP2
        rw [hZ_eq] at hEmbP2 hIsoP2
        have hTargetEq :
            (P_pre ++ sp_init) ++ [qLast, Z_out_t j, W_out_t j] ++ (ext_t j ++ P_post) =
            P_pre ++ (A_ch j ++ B_st j) ++ P_post := by
          rw [hA_sp]
          dsimp only [B_st]
          simp [List.append_assoc]
        dsimp only [polys₁] at hEmbP2 hIsoP2
        rw [List.set_set, hTargetEq] at hEmbP2 hIsoP2
        exact ⟨hEmbP2, hIsoTrans hIsoP1 hIsoP2⟩)
      cur c hc [] hEmb hEq0
    simpa using ⟨hEmbF, hIsoF⟩

  
  let P_rot : List (List R3) := assembleCollarFrame j0 B_st A_ch bg_t orbs

  have flatMap_congr_local : ∀ {α β : Type} (xs : List α) (f g : α → List β),
      (∀ x ∈ xs, f x = g x) → xs.flatMap f = xs.flatMap g := by
    intro α β xs f g hfg
    induction xs with
    | nil => rfl
    | cons hd tl ih =>
        simp only [List.flatMap_cons]
        rw [hfg hd (List.mem_cons.mpr (Or.inl rfl)),
            ih (fun x hx => hfg x (List.mem_cons.mpr (Or.inr hx)))]

  have flatMap_map_local : ∀ {α β γ : Type} (xs : List α) (m : α → β) (f : β → List γ),
      (xs.map m).flatMap f = xs.flatMap (fun x => f (m x)) := by
    intro α β γ xs m f
    induction xs with
    | nil => rfl
    | cons hd tl ih => simp only [List.map_cons, List.flatMap_cons, ih]

  have hShiftInd : ∀ (j_end : Fin k) (tl : List (Fin k)) (j_cur : Fin k),
      B_st j_cur ++ tl.flatMap (fun j => A_ch j ++ B_st j) ++ A_ch j_end =
      (List.range (tl.length + 1)).flatMap (fun idx =>
        B_st ((j_cur :: tl).getD idx j0) ++
        A_ch (if idx < tl.length then tl.getD idx j0 else j_end)) := by
    intro j_end tl
    induction tl with
    | nil =>
        intro j_cur
        simp [List.range_one]
    | cons j₁ tl' ih =>
        intro j_cur
        rw [List.range_succ_eq_map]
        simp only [List.flatMap_cons, List.length_cons]
        rw [flatMap_map_local]
        have hHead :
            B_st ((j_cur :: j₁ :: tl').getD 0 j0) ++
              A_ch (if 0 < tl'.length + 1 then (j₁ :: tl').getD 0 j0 else j_end) =
            B_st j_cur ++ A_ch j₁ := by
          simp
        have hTail :
            (List.range (tl'.length + 1)).flatMap (fun idx =>
              B_st ((j_cur :: j₁ :: tl').getD (idx + 1) j0) ++
              A_ch (if idx + 1 < tl'.length + 1 then (j₁ :: tl').getD (idx + 1) j0 else j_end)) =
            (List.range (tl'.length + 1)).flatMap (fun idx =>
              B_st ((j₁ :: tl').getD idx j0) ++
              A_ch (if idx < tl'.length then tl'.getD idx j0 else j_end)) := by
          apply flatMap_congr_local
          intro idx _
          have hlt_iff : (idx + 1 < tl'.length + 1) ↔ (idx < tl'.length) := by omega
          simp [hlt_iff]
        rw [hHead, hTail, ← ih j₁]
        simp [List.append_assoc]

  have hStage2 : IsEmbeddedPolygonalLink P_rot ∧ PLLinkIsotopic P_out P_rot := by
    have hLenEq : P_rot.length = P_out.length := by
      simp [P_rot, P_out, assembleCollarFrame]
    refine hCycLift P_out P_rot hStage1.1 hLenEq ?_
    intro i hiB
    have hiA : i.val < (orbs.map (fun L => L.flatMap (fun j => A_ch j ++ B_st j)) ++ bg_t).length :=
      i.isLt
    have hiB' : i.val < (orbs.map (assembleCollarOrbit j0 B_st A_ch) ++ bg_t).length := by
      simpa [P_rot, assembleCollarFrame] using hiB
    change Relation.ReflTransGen CyclicShiftStep
      ((orbs.map (fun L => L.flatMap (fun j => A_ch j ++ B_st j)) ++ bg_t)[i.val]'hiA)
      ((orbs.map (assembleCollarOrbit j0 B_st A_ch) ++ bg_t)[i.val]'hiB')
    by_cases hi : i.val < orbs.length
    · rw [List.getElem_append_left (by simp [hi]),
          List.getElem_append_left (by simp [hi]),
          List.getElem_map, List.getElem_map]
      set L := orbs[i.val]'hi
      have hL_mem : L ∈ orbs := List.getElem_mem hi
      have hL_len : 1 ≤ L.length := (hOrbs L hL_mem).1
      cases hL_eq : L with
      | nil => rw [hL_eq] at hL_len; simp at hL_len
      | cons j_hd tl =>
          let X_L := A_ch j_hd
          let Y_L := B_st j_hd ++ tl.flatMap (fun j => A_ch j ++ B_st j)
          have hLHS : (j_hd :: tl).flatMap (fun j => A_ch j ++ B_st j) = X_L ++ Y_L := by
            simp [X_L, Y_L, List.append_assoc]
          have hRHS : assembleCollarOrbit j0 B_st A_ch (j_hd :: tl) = Y_L ++ X_L := by
            dsimp only [Y_L, X_L, assembleCollarOrbit]
            rw [hShiftInd j_hd tl j_hd]
            apply flatMap_congr_local
            intro idx hidx_mem
            have hidx_lt : idx < tl.length + 1 := List.mem_range.mp hidx_mem
            simp only [List.length_cons]
            by_cases hlt : idx < tl.length
            · simp only [hlt, ↓reduceIte]
              rw [Nat.mod_eq_of_lt (by omega)]
              rfl
            · have heq : idx + 1 = tl.length + 1 := by omega
              simp only [hlt, ↓reduceIte]
              rw [heq, Nat.mod_self]
              rfl
          rw [hLHS, hRHS]
          exact hCycAppend X_L Y_L
    · rw [List.getElem_append_right (by simp; omega),
          List.getElem_append_right (by simp; omega)]
      have heq_bg :
          bg_t[i.val - (orbs.map (fun L => L.flatMap (fun j => A_ch j ++ B_st j))).length]'(by simp at hiA ⊢; omega) =
          bg_t[i.val - (orbs.map (assembleCollarOrbit j0 B_st A_ch)).length]'(by simp at hiB' ⊢; omega) := by
        congr 1
        simp
      exact heq_bg ▸ Relation.ReflTransGen.refl

  
  let P₂ : List (List R3) := assembleCollarFrame j0 uncurlStrand_t spokes_t bg_t orbs

  have hStage3 : IsEmbeddedPolygonalLink P₂ ∧ PLLinkIsotopic P_rot P₂ := by
    refine map_orbs_isotopy
      (assembleCollarOrbit j0 B_st A_ch)
      (assembleCollarOrbit j0 uncurlStrand_t A_ch) ?_ hStage2.1
    intro L hL_mem cur c hc hEmb hEq
    have hEq0 : cur[c]'hc =
        ([] : List R3) ++
          (List.range L.length).flatMap (fun idx =>
            B_st (L.getD idx j0) ++ A_ch (L.getD ((idx + 1) % L.length) j0)) := by
      simpa [assembleCollarOrbit] using hEq
    obtain ⟨hEmbF, hIsoF⟩ := flatMap_comp_isotopy (List.range L.length)
      (fun idx => B_st (L.getD idx j0) ++ A_ch (L.getD ((idx + 1) % L.length) j0))
      (fun idx => uncurlStrand_t (L.getD idx j0) ++ A_ch (L.getD ((idx + 1) % L.length) j0))
      (fun idx hidx_mem polys c' hc' P_pre P_post hEmbP hEqP => by
        have hidx : idx < L.length := List.mem_range.mp hidx_mem
        let j := L.getD idx j0
        let j' := L.getD ((idx + 1) % L.length) j0
        have hj'_eq : inOfInv (C.nextIn j) = j' := by
          have horb := (hOrbs L hL_mem).2.2 idx hidx
          change inOf j' = C.nextIn j at horb
          rw [← horb, (hInInv j').2]
        obtain ⟨hα₁, hα₂, hW_eq, hZ_eq, _, _⟩ := hInProps j'
        have hExt_len : 2 ≤ (ext_t j).length := (hExtEnds j).1
        have hA_len : 1 ≤ (A_ch j').length := by
          dsimp [A_ch, spokes_t]; rw [List.length_map]; exact (hRuns j').1
        let ext_init := (ext_t j).take ((ext_t j).length - 1)
        let q0 := (A_ch j').getD 0 0
        let sp_tail := (A_ch j').drop 1
        have hExt_sp : ext_t j = ext_init ++ [Q_in_t j'] := by
          have hs := split_last 0 (ext_t j) (by omega)
          rw [(hExtEnds j).2.2, hj'_eq] at hs
          exact hs
        have hA_sp : A_ch j' = [q0] ++ sp_tail := split_first 0 (A_ch j') hA_len
        have hB_sp : B_st j = ([Z_out_t j, W_out_t j] ++ ext_init) ++ [Q_in_t j'] := by
          dsimp only [B_st]
          rw [hExt_sp]
          simp
        have hEqP1 : polys[c']'hc' =
            (P_pre ++ [Z_out_t j, W_out_t j] ++ ext_init) ++
              [Q_in_t j', q0] ++ (sp_tail ++ P_post) := by
          change polys[c']'hc' = P_pre ++ (B_st j ++ A_ch j') ++ P_post at hEqP
          rw [hEqP, hB_sp, hA_sp]
          simp [List.append_assoc]
        obtain ⟨hEmbP1, hIsoP1⟩ := hSubdiv polys ⟨c', hc'⟩
          (P_pre ++ [Z_out_t j, W_out_t j] ++ ext_init) (sp_tail ++ P_post)
          (Q_in_t j') q0 (α₁_fn j') hEmbP hEqP1 hα₁
        dsimp only at hEmbP1 hIsoP1
        rw [hW_eq] at hEmbP1 hIsoP1
        let polys₁ := polys.set c'
          ((P_pre ++ [Z_out_t j, W_out_t j] ++ ext_init) ++
            [Q_in_t j', W_in_t j', q0] ++ (sp_tail ++ P_post))
        have hc1 : c' < polys₁.length := by dsimp [polys₁]; rw [List.length_set]; exact hc'
        have hEqP2 : polys₁[c']'hc1 =
            (P_pre ++ B_st j) ++ [W_in_t j', q0] ++ (sp_tail ++ P_post) := by
          dsimp only [polys₁]
          rw [List.getElem_set_self, hB_sp]
          simp [List.append_assoc]
        obtain ⟨hEmbP2, hIsoP2⟩ := hSubdiv polys₁ ⟨c', hc1⟩
          (P_pre ++ B_st j) (sp_tail ++ P_post) (W_in_t j') q0 (α₂_fn j')
          hEmbP1 hEqP2 hα₂
        dsimp only at hEmbP2 hIsoP2
        rw [hZ_eq] at hEmbP2 hIsoP2
        have hTargetEq :
            (P_pre ++ B_st j) ++ [W_in_t j', Z_in_t j', q0] ++ (sp_tail ++ P_post) =
            P_pre ++ (uncurlStrand_t j ++ A_ch j') ++ P_post := by
          rw [hA_sp]
          dsimp only [uncurlStrand_t, B_st]
          rw [hj'_eq]
          simp [List.append_assoc]
        dsimp only [polys₁] at hEmbP2 hIsoP2
        rw [List.set_set, hTargetEq] at hEmbP2 hIsoP2
        exact ⟨hEmbP2, hIsoTrans hIsoP1 hIsoP2⟩)
      cur c hc [] hEmb hEq0
    simpa [assembleCollarOrbit] using ⟨hEmbF, hIsoF⟩

  have hEmbP₂ : IsEmbeddedPolygonalLink P₂ := hStage3.1
  have hIsoRawP₂ : PLLinkIsotopic P_raw_mod P₂ :=
    hIsoTrans (hIsoTrans hStage1.2 hStage2.2) hStage3.2

  
  let Close : List R3 → List R3 → Prop := fun U V =>
    U.length = V.length ∧ ∀ idx < V.length, ‖U.getD idx 0 - V.getD idx 0‖ < δ_pert

  have close_append : ∀ {U₁ V₁ U₂ V₂ : List R3},
      Close U₁ V₁ → Close U₂ V₂ → Close (U₁ ++ U₂) (V₁ ++ V₂) := by
    intro U₁ V₁ U₂ V₂ ⟨hlen1, hb1⟩ ⟨hlen2, hb2⟩
    refine ⟨by simp [hlen1, hlen2], ?_⟩
    intro idx hidx
    have hidxU : idx < (U₁ ++ U₂).length := by simp [hlen1, hlen2] at hidx ⊢; exact hidx
    rw [List.getD_eq_getElem _ 0 hidxU, List.getD_eq_getElem _ 0 hidx]
    by_cases hlt : idx < V₁.length
    · have hltU : idx < U₁.length := by omega
      rw [List.getElem_append_left hltU, List.getElem_append_left hlt,
          ← List.getD_eq_getElem U₁ 0 hltU, ← List.getD_eq_getElem V₁ 0 hlt]
      exact hb1 idx hlt
    · have hgeU : U₁.length ≤ idx := by omega
      have hgeV : V₁.length ≤ idx := by omega
      have hsubV : idx - V₁.length < V₂.length := by simp at hidx; omega
      have hsubU : idx - U₁.length < U₂.length := by omega
      rw [List.getElem_append_right hgeU, List.getElem_append_right hgeV]
      have heq_sub : idx - U₁.length = idx - V₁.length := by rw [hlen1]
      have hgetU : U₂[idx - U₁.length]'hsubU = U₂.getD (idx - V₁.length) 0 := by
        rw [List.getD_eq_getElem U₂ 0 (by omega)]
        congr 1
      rw [hgetU, ← List.getD_eq_getElem V₂ 0 hsubV]
      exact hb2 (idx - V₁.length) hsubV

  have close_flatMap : ∀ {α : Type} (xs : List α) (g₁ g₂ : α → List R3),
      (∀ x ∈ xs, Close (g₁ x) (g₂ x)) → Close (xs.flatMap g₁) (xs.flatMap g₂) := by
    intro α xs g₁ g₂ hg
    induction xs with
    | nil => exact ⟨rfl, fun _ h => by simp at h⟩
    | cons x tl ih =>
        simp only [List.flatMap_cons]
        exact close_append (hg x (List.mem_cons.mpr (Or.inl rfl)))
          (ih (fun y hy => hg y (List.mem_cons.mpr (Or.inr hy))))

  have close_pair : ∀ {a₁ b₁ a₂ b₂ : R3},
      ‖a₁ - a₂‖ < δ_pert → ‖b₁ - b₂‖ < δ_pert → Close [a₁, b₁] [a₂, b₂] := by
    intro a₁ b₁ a₂ b₂ ha hb
    refine ⟨rfl, ?_⟩
    intro idx hidx
    simp at hidx
    interval_cases idx <;> simpa using ‹_›

  have hCloseStrand : ∀ j : Fin k, Close (uncurlStrand_t j) (uncurlStrand j) := by
    intro j
    obtain ⟨_, _, _, _, hW_out, hZ_out⟩ := hOutProps j
    let j_nxt := inOfInv (C.nextIn j)
    obtain ⟨_, _, _, _, hW_in, hZ_in⟩ := hInProps j_nxt
    rw [hIdxNext j] at hW_in hZ_in
    have hPairOut : Close [Z_out_t j, W_out_t j]
        [Z_pt ⟨2 * j.val + 1, by omega⟩, W_pt ⟨2 * j.val + 1, by omega⟩] :=
      close_pair (by linarith) (by linarith)
    have hPairIn : Close [W_in_t j_nxt, Z_in_t j_nxt]
        [W_pt ⟨2 * (C.nextIn j).val, by omega⟩, Z_pt ⟨2 * (C.nextIn j).val, by omega⟩] :=
      close_pair (by linarith) (by linarith)
    have hMid : Close (ext_t j) ((C.extChains j).map (plLevelPt X (X v₀).2)) := by
      refine ⟨by simp [ext_t], ?_⟩
      intro idx hidx
      rw [List.length_map] at hidx
      dsimp only [ext_t]
      rw [hMapGetD (C.extChains j) t idx hidx, hMapGetD (C.extChains j) (X v₀).2 idx hidx]
      exact lt_of_lt_of_le (hExtShift j idx hidx) (by linarith)
    exact close_append (close_append hPairOut hMid) hPairIn

  let P₃ : List (List R3) :=
    assembleCollarFrame j0 uncurlStrand_t (fun j => (runs j).map S_pt) bg_t orbs

  have hIsoP₃Target : PLLinkIsotopic P₃ P_target := by
    have hLenF : P₃.length = P_target.length := by
      simp [P₃, P_target, assembleCollarFrame, bg_t, bgBase]
    have hCompClose : ∀ c < P_target.length, Close (P₃.getD c []) (P_target.getD c []) := by
      intro c hc
      have hc3 : c < P₃.length := by omega
      dsimp only [P₃, P_target, assembleCollarFrame] at hc hc3 ⊢
      rw [List.getD_eq_getElem _ [] hc3, List.getD_eq_getElem _ [] hc]
      by_cases horb : c < orbs.length
      · rw [List.getElem_append_left (by simp [horb]),
            List.getElem_append_left (by simp [horb]),
            List.getElem_map, List.getElem_map]
        set L := orbs[c]'horb
        exact close_flatMap (List.range L.length) _ _ (fun idx _ =>
          close_append (hCloseStrand (L.getD idx j0))
            ⟨rfl, fun _ _ => by simp [hδ_pert]⟩)
      · rw [List.getElem_append_right (by simp; omega),
            List.getElem_append_right (by simp; omega)]
        simp only [List.length_map]
        have hbg : c - orbs.length < C.bgCycles.length := by
          simp [bgBase] at hc
          omega
        dsimp only [bg_t, bgBase]
        rw [List.getElem_map, List.getElem_map]
        set cyc := C.bgCycles[c - orbs.length]'hbg
        have hcyc_mem : cyc ∈ C.bgCycles := List.getElem_mem hbg
        refine ⟨by simp, ?_⟩
        intro idx hidx
        rw [List.length_map] at hidx
        rw [hMapGetD cyc t idx hidx, hMapGetD cyc (X v₀).2 idx hidx]
        exact lt_of_lt_of_le (hBgShift cyc hcyc_mem idx hidx) (by linarith)
    have hIsoRev : PLLinkIsotopic P_target P₃ :=
      (hPertBall P₃ hLenF
        (fun c hc => (hCompClose c hc).1)
        (fun c hc idx hidx => (hCompClose c hc).2 idx hidx)).2
    exact hIsoSymm hIsoRev

  
  have hProjDist : ∀ A B : R3, dist (projXY A) (projXY B) ≤ ‖A - B‖ := by
    intro A B
    unfold projXY
    rw [Prod.dist_eq]
    apply max_le
    · rw [dist_eq_norm]
      exact PiLp.norm_apply_le (A - B) 0
    · rw [dist_eq_norm]
      exact PiLp.norm_apply_le (A - B) 1

  have hProjLin : ∀ (α β : ℝ) (A B : R3),
      projXY (α • A + β • B) = α • projXY A + β • projXY B := by
    intro α β A B
    unfold projXY
    ext <;> simp

  have hPolarLe : ∀ u v : ℝ × ℝ, polarRadius (u - v) ≤ 2 * dist u v := by
    intro u v
    set d := dist u v
    have hd_nn : 0 ≤ d := dist_nonneg
    have h1 : |u.1 - v.1| ≤ d := by
      dsimp [d]; rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_left _ _
    have h2 : |u.2 - v.2| ≤ d := by
      dsimp [d]; rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_right _ _
    have hsq1 : (u.1 - v.1) ^ 2 ≤ d ^ 2 := by
      nlinarith [sq_abs (u.1 - v.1), abs_nonneg (u.1 - v.1)]
    have hsq2 : (u.2 - v.2) ^ 2 ≤ d ^ 2 := by
      nlinarith [sq_abs (u.2 - v.2), abs_nonneg (u.2 - v.2)]
    unfold polarRadius
    simp only [Prod.fst_sub, Prod.snd_sub]
    exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩

  have hInnerBall : ∀ P_t P_s : R3,
      dist (projXY P_s) pStar ≤ (3 / 4) * (C.ρ_out * C.r_ext) →
      ‖P_t - P_s‖ < C.r_ext / 4 →
      dist (projXY P_t) pStar ≤ C.r_ext := by
    intro P_t P_s hPs hPtPs
    have htri : dist (projXY P_t) pStar ≤
        dist (projXY P_t) (projXY P_s) + dist (projXY P_s) pStar :=
      dist_triangle _ _ _
    have hpj : dist (projXY P_t) (projXY P_s) ≤ ‖P_t - P_s‖ := hProjDist P_t P_s
    nlinarith

  have hExtSep : ∀ a_t b_t a_s b_s : R3,
      ‖a_t - a_s‖ < C.r_ext / 8 →
      ‖b_t - b_s‖ < C.r_ext / 8 →
      (∀ x ∈ segment ℝ (projXY a_s) (projXY b_s),
        4 * C.r_ext ≤ polarRadius (x - pStar)) →
      ∀ y ∈ segment ℝ a_t b_t,
        C.r_ext < dist (projXY y) pStar := by
    intro a_t b_t a_s b_s ha hb hSeg y hy
    rw [segment_eq_image] at hy
    rcases hy with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
    let y_s : R3 := (1 - θ) • a_s + θ • b_s
    have hys_seg : projXY y_s ∈ segment ℝ (projXY a_s) (projXY b_s) := by
      rw [segment_eq_image]
      exact ⟨θ, ⟨hθ0, hθ1⟩, (hProjLin (1 - θ) θ a_s b_s).symm⟩
    have hpol : 4 * C.r_ext ≤ polarRadius (projXY y_s - pStar) := hSeg (projXY y_s) hys_seg
    have hle2 : polarRadius (projXY y_s - pStar) ≤ 2 * dist (projXY y_s) pStar :=
      hPolarLe (projXY y_s) pStar
    have hdist_ys : 2 * C.r_ext ≤ dist (projXY y_s) pStar := by linarith
    have hdiff_eq : ((1 - θ) • a_t + θ • b_t) - y_s =
        (1 - θ) • (a_t - a_s) + θ • (b_t - b_s) := by
      dsimp only [y_s]
      rw [smul_sub, smul_sub]
      abel
    have hdiff_lt : ‖((1 - θ) • a_t + θ • b_t) - y_s‖ < C.r_ext / 8 := by
      rw [hdiff_eq]
      have hn : ‖(1 - θ) • (a_t - a_s) + θ • (b_t - b_s)‖ ≤
          ‖(1 - θ) • (a_t - a_s)‖ + ‖θ • (b_t - b_s)‖ := norm_add_le _ _
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (by linarith), abs_of_nonneg hθ0] at hn
      by_cases hθ_pos : 0 < θ
      · have h1 : (1 - θ) * ‖a_t - a_s‖ ≤ (1 - θ) * (C.r_ext / 8) :=
          mul_le_mul_of_nonneg_left (le_of_lt ha) (by linarith)
        have h2 : θ * ‖b_t - b_s‖ < θ * (C.r_ext / 8) :=
          mul_lt_mul_of_pos_left hb hθ_pos
        linarith
      · have hθ_eq : θ = 0 := by linarith
        subst hθ_eq
        simp only [sub_zero, one_mul, zero_mul, add_zero] at hn
        linarith
    have hpj : dist (projXY ((1 - θ) • a_t + θ • b_t)) (projXY y_s) < C.r_ext / 8 :=
      lt_of_le_of_lt (hProjDist _ _) hdiff_lt
    have htri : dist (projXY y_s) pStar ≤
        dist (projXY y_s) (projXY ((1 - θ) • a_t + θ • b_t)) +
          dist (projXY ((1 - θ) • a_t + θ • b_t)) pStar :=
      dist_triangle _ _ _
    rw [dist_comm (projXY y_s) (projXY ((1 - θ) • a_t + θ • b_t))] at htri
    linarith

  have hBallVerts : ∀ j : Fin k,
      dist (projXY (Z_in_t j)) pStar ≤ C.r_ext ∧
      dist (projXY (Z_out_t j)) pStar ≤ C.r_ext ∧
      ∀ u ∈ runs j,
        dist (projXY (S_pt u)) pStar ≤ C.r_ext ∧
        dist (projXY (plLevelPt X t (spokeEdge u))) pStar ≤ C.r_ext := by
    intro j
    obtain ⟨_, _, _, _, _, hZ_in⟩ := hInProps j
    obtain ⟨_, _, _, _, _, hZ_out⟩ := hOutProps j
    refine ⟨?_, ?_, ?_⟩
    · exact hInnerBall (Z_in_t j) (Z_pt ⟨2 * (inOf j).val, by omega⟩)
        (hScaleBdy ⟨2 * (inOf j).val, by omega⟩).2.2.2 (by linarith)
    · exact hInnerBall (Z_out_t j) (Z_pt ⟨2 * j.val + 1, by omega⟩)
        (hScaleBdy ⟨2 * j.val + 1, by omega⟩).2.2.2 (by linarith)
    · intro u hu
      have hu_lk : u ∈ hexPolarLink R v₀ := (hRuns j).2 u hu
      obtain ⟨⟨hlam_pos, _⟩, hsp_eq, hsp_bnd⟩ := hSpokes j u hu
      refine ⟨?_, ?_⟩
      · exact hInnerBall (S_pt u) (S_pt u) (hScaleLink u hu_lk) (by simp [hr_ext])
      · have hqV : plLevelPt X t (spokeEdge u) - VStar = (lam u) • ((X u).1 - VStar) := by
          dsimp only [VStar]
          rw [hsp_eq, sub_smul, one_smul, smul_sub]
          abel
        have hq_norm : ‖plLevelPt X t (spokeEdge u) - VStar‖ < C.r_ext / 4 := by
          rw [hqV, norm_smul, Real.norm_eq_abs, abs_of_pos hlam_pos]
          have hnn1 : 0 ≤ ‖Q_star ⟨2 * (inOf j).val, by omega⟩ - VStar‖ := norm_nonneg _
          have hnn2 : 0 ≤ ‖Q_star ⟨2 * j.val + 1, by omega⟩ - VStar‖ := norm_nonneg _
          have hnn3 : 0 ≤ ‖(X u).1 - VStar‖ := norm_nonneg _
          nlinarith
        exact hInnerBall (plLevelPt X t (spokeEdge u)) VStar
          (by dsimp [pStar]; rw [dist_self]; nlinarith) hq_norm

  have hExtOut : ∀ j : Fin k, ∀ idx : ℕ, idx + 1 < (ext_t j).length →
      ∀ y ∈ segment ℝ ((ext_t j).getD idx 0) ((ext_t j).getD (idx + 1) 0),
        C.r_ext < dist (projXY y) pStar := by
    intro j idx hidx y hy
    have hidx_c : idx + 1 < (C.extChains j).length := by simpa [ext_t] using hidx
    dsimp only [ext_t] at hy
    rw [hMapGetD (C.extChains j) t idx (by omega),
        hMapGetD (C.extChains j) t (idx + 1) hidx_c] at hy
    exact hExtSep
      (plLevelPt X t ((C.extChains j).getD idx (0, 0)))
      (plLevelPt X t ((C.extChains j).getD (idx + 1) (0, 0)))
      (plLevelPt X (X v₀).2 ((C.extChains j).getD idx (0, 0)))
      (plLevelPt X (X v₀).2 ((C.extChains j).getD (idx + 1) (0, 0)))
      (lt_of_lt_of_le (hExtShift j idx (by omega)) hε_le_r)
      (lt_of_lt_of_le (hExtShift j (idx + 1) hidx_c) hε_le_r)
      (hScaleExt j idx hidx_c)
      y hy

  have hBgOut : ∀ P ∈ bg_t, ∀ idx < P.length,
      ∀ y ∈ segment ℝ (P.getD idx 0) (P.getD ((idx + 1) % P.length) 0),
        C.r_ext < dist (projXY y) pStar := by
    intro P hP idx hidx y hy
    rcases List.mem_map.mp hP with ⟨cyc, hcyc, rfl⟩
    rw [List.length_map] at hidx hy
    have hcyc_len : 3 ≤ cyc.length := hBgCyclesLen cyc hcyc
    have hmod_lt : (idx + 1) % cyc.length < cyc.length := Nat.mod_lt _ (by omega)
    rw [hMapGetD cyc t idx hidx, hMapGetD cyc t ((idx + 1) % cyc.length) hmod_lt] at hy
    exact hExtSep
      (plLevelPt X t (cyc.getD idx (0, 0)))
      (plLevelPt X t (cyc.getD ((idx + 1) % cyc.length) (0, 0)))
      (plLevelPt X (X v₀).2 (cyc.getD idx (0, 0)))
      (plLevelPt X (X v₀).2 (cyc.getD ((idx + 1) % cyc.length) (0, 0)))
      (lt_of_lt_of_le (hBgShift cyc hcyc idx hidx) hε_le_r)
      (lt_of_lt_of_le (hBgShift cyc hcyc ((idx + 1) % cyc.length) hmod_lt) hε_le_r)
      (hScaleBg cyc hcyc idx hidx)
      y hy

  exact ⟨hInInv, hExtEnds, hBgLen, hEmbP₂, hIsoRawP₂, hIsoP₃Target,
    hBallVerts, hExtOut, hBgOut⟩


theorem star_passage_ear_hull_geometry (R : ℕ) (X : ℕ → R3 × ℝ) (v₀ k : ℕ)
    (C : StarCollarData R X v₀ k)
    (hValidC : ValidStarCollarData R X v₀ k C)
    (hTriNd : ∀ T ∈ hexPolarTriangles R, List.Nodup [T.1, T.2.1, T.2.2])
    (t : ℝ)
    (inOf : Fin k → Fin k)
    (runs : Fin k → List ℕ)
    (spokeEdge : ℕ → ℕ × ℕ)
    (lam : ℕ → ℝ)
    (hRuns : ∀ j : Fin k, 1 ≤ (runs j).length ∧ (runs j).Nodup ∧
      ∀ u ∈ runs j, u ∈ hexPolarLink R v₀ ∧ u < hexPolarNumVerts R ∧ u ≠ v₀)
    (hRunsDisj : ∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → List.Disjoint (runs j₁) (runs j₂))
    (hStarSec : ∀ j : Fin k,
      let eIn := C.bdyEdges ⟨2 * (inOf j).val, by omega⟩
      let eOut := C.bdyEdges ⟨2 * j.val + 1, by omega⟩
      let u_first := (runs j).getD 0 0
      let u_last := (runs j).getD ((runs j).length - 1) 0
      (∀ r : ℕ, r + 1 < (runs j).length →
        triMemStar R v₀ ((runs j).getD r 0) ((runs j).getD (r + 1) 0) ∨
        triMemStar R v₀ ((runs j).getD (r + 1) 0) ((runs j).getD r 0)) ∧
      ∃ (vInOther vOutOther : ℕ) (γIn γOut : ℝ),
        γIn ∈ Set.Ioo (0 : ℝ) 1 ∧ γOut ∈ Set.Ioo (0 : ℝ) 1 ∧
        plLevelPt X t eIn = (1 - γIn) • (X u_first).1 + γIn • (X vInOther).1 ∧
        plLevelPt X t eOut = (1 - γOut) • (X u_last).1 + γOut • (X vOutOther).1 ∧
        vInOther ≠ v₀ ∧ vOutOther ≠ v₀ ∧
        (∀ j' : Fin k, vInOther ∉ runs j' ∧ vOutOther ∉ runs j') ∧
        ((runs j).length = 1 → vInOther ≠ vOutOther) ∧
        (triMemStar R v₀ vInOther u_first ∨ triMemStar R v₀ u_first vInOther) ∧
        (triMemStar R v₀ u_last vOutOther ∨ triMemStar R v₀ vOutOther u_last))
    (hSpokes : ∀ j : Fin k, ∀ u ∈ runs j,
      lam u ∈ Set.Ioo (0 : ℝ) (C.ρ_in / 4) ∧
      plLevelPt X t (spokeEdge u) = (1 - lam u) • (X v₀).1 + (lam u) • (X u).1)
    (hBallVerts :
      let VStar := (X v₀).1
      let pStar := projXY VStar
      let S_pt := fun u : ℕ => (1 - C.ρ_in / 2) • VStar + (C.ρ_in / 2) • (X u).1
      let Q_in_t := fun j : Fin k => plLevelPt X t (C.bdyEdges ⟨2 * (inOf j).val, by omega⟩)
      let Q_out_t := fun j : Fin k => plLevelPt X t (C.bdyEdges ⟨2 * j.val + 1, by omega⟩)
      let Z_in_t := fun j : Fin k =>
        let u0 := (runs j).getD 0 0
        (1 - C.ρ_in) • VStar +
          ((C.ρ_in - lam u0) / (1 - lam u0)) • Q_in_t j +
          (((1 - C.ρ_in) * lam u0) / (1 - lam u0)) • (X u0).1
      let Z_out_t := fun j : Fin k =>
        let uLast := (runs j).getD ((runs j).length - 1) 0
        (1 - C.ρ_in) • VStar +
          ((C.ρ_in - lam uLast) / (1 - lam uLast)) • Q_out_t j +
          (((1 - C.ρ_in) * lam uLast) / (1 - lam uLast)) • (X uLast).1
      ∀ j : Fin k,
        dist (projXY (Z_in_t j)) pStar ≤ C.r_ext ∧
        dist (projXY (Z_out_t j)) pStar ≤ C.r_ext ∧
        ∀ u ∈ runs j,
          dist (projXY (S_pt u)) pStar ≤ C.r_ext ∧
          dist (projXY (plLevelPt X t (spokeEdge u))) pStar ≤ C.r_ext) :
    let VStar := (X v₀).1
    let pStar := projXY VStar
    let S_pt := fun u : ℕ => (1 - C.ρ_in / 2) • VStar + (C.ρ_in / 2) • (X u).1
    let Q_in_t := fun j : Fin k => plLevelPt X t (C.bdyEdges ⟨2 * (inOf j).val, by omega⟩)
    let Q_out_t := fun j : Fin k => plLevelPt X t (C.bdyEdges ⟨2 * j.val + 1, by omega⟩)
    let W_in_t := fun j : Fin k =>
      let u0 := (runs j).getD 0 0
      (1 - C.ρ_out) • VStar +
        ((C.ρ_out - lam u0) / (1 - lam u0)) • Q_in_t j +
        (((1 - C.ρ_out) * lam u0) / (1 - lam u0)) • (X u0).1
    let Z_in_t := fun j : Fin k =>
      let u0 := (runs j).getD 0 0
      (1 - C.ρ_in) • VStar +
        ((C.ρ_in - lam u0) / (1 - lam u0)) • Q_in_t j +
        (((1 - C.ρ_in) * lam u0) / (1 - lam u0)) • (X u0).1
    let W_out_t := fun j : Fin k =>
      let uLast := (runs j).getD ((runs j).length - 1) 0
      (1 - C.ρ_out) • VStar +
        ((C.ρ_out - lam uLast) / (1 - lam uLast)) • Q_out_t j +
        (((1 - C.ρ_out) * lam uLast) / (1 - lam uLast)) • (X uLast).1
    let Z_out_t := fun j : Fin k =>
      let uLast := (runs j).getD ((runs j).length - 1) 0
      (1 - C.ρ_in) • VStar +
        ((C.ρ_in - lam uLast) / (1 - lam uLast)) • Q_out_t j +
        (((1 - C.ρ_in) * lam uLast) / (1 - lam uLast)) • (X uLast).1
    let spokes_t := fun j : Fin k => (runs j).map (fun u => plLevelPt X t (spokeEdge u))
    let targetChords := fun j : Fin k => (runs j).map S_pt
    ∀ (j' : Fin k) (r : ℕ), r < (spokes_t j').length →
      let m := (spokes_t j').length
      let q_r := (spokes_t j').getD r 0
      let S_r := (targetChords j').getD r 0
      let A_r := if r = 0 then Z_in_t j' else (targetChords j').getD (r - 1) 0
      let B_r := if r + 1 < m then (spokes_t j').getD (r + 1) 0 else Z_out_t j'
      let Δ₁ := convexHull ℝ ({A_r, S_r, q_r} : Set R3)
      let Δ₂ := convexHull ℝ ({S_r, q_r, B_r} : Set R3)
      let full_pre := [Z_in_t j'] ++ (targetChords j').take r ++ (spokes_t j').drop r ++ [Z_out_t j']
      let full_mid := [Z_in_t j'] ++ (targetChords j').take (r + 1) ++ (spokes_t j').drop r ++ [Z_out_t j']
      (∀ z ∈ Δ₁, dist (projXY z) pStar ≤ C.r_ext) ∧
      (∀ z ∈ Δ₂, dist (projXY z) pStar ≤ C.r_ext) ∧
      (∃ N : R3, inner ℝ N (q_r - A_r) = 0 ∧ inner ℝ N (S_r - A_r) ≠ 0) ∧
      S_r ≠ B_r ∧
      (∀ p : Fin k,
        Disjoint (segment ℝ (Q_in_t p) (W_in_t p)) Δ₁ ∧
        Disjoint (segment ℝ (Q_in_t p) (W_in_t p)) Δ₂ ∧
        Disjoint (segment ℝ (W_out_t p) (Q_out_t p)) Δ₁ ∧
        Disjoint (segment ℝ (W_out_t p) (Q_out_t p)) Δ₂) ∧
      (∀ p : Fin k, p ≠ j' →
        Disjoint (segment ℝ (W_in_t p) (Z_in_t p)) Δ₁ ∧
        Disjoint (segment ℝ (W_in_t p) (Z_in_t p)) Δ₂ ∧
        Disjoint (segment ℝ (Z_out_t p) (W_out_t p)) Δ₁ ∧
        Disjoint (segment ℝ (Z_out_t p) (W_out_t p)) Δ₂) ∧
      segment ℝ (W_in_t j') (Z_in_t j') ∩ Δ₁ ⊆ segment ℝ A_r q_r ∧
      Disjoint (segment ℝ (W_in_t j') (Z_in_t j')) Δ₂ ∧
      Disjoint (segment ℝ (Z_out_t j') (W_out_t j')) Δ₁ ∧
      (if r + 1 < m then Disjoint (segment ℝ (Z_out_t j') (W_out_t j')) Δ₂
       else segment ℝ (Z_out_t j') (W_out_t j') ∩ Δ₂ ⊆ {B_r}) ∧
      (∀ p : Fin k, p ≠ j' → ∀ ch_p : List R3,
        (ch_p = spokes_t p ∨ ch_p = targetChords p) →
        let full_p := [Z_in_t p] ++ ch_p ++ [Z_out_t p]
        ∀ a : ℕ, a + 1 < full_p.length →
          Disjoint (segment ℝ (full_p.getD a 0) (full_p.getD (a + 1) 0)) Δ₁ ∧
          Disjoint (segment ℝ (full_p.getD a 0) (full_p.getD (a + 1) 0)) Δ₂) ∧
      (∀ a : ℕ, a < m + 1 →
        segment ℝ (full_pre.getD a 0) (full_pre.getD (a + 1) 0) ∩ Δ₁ ⊆ segment ℝ A_r q_r) ∧
      (∀ a : ℕ, a < m + 2 → a ≠ r + 1 → a ≠ r + 2 →
        if a = r then
          segment ℝ (full_mid.getD a 0) (full_mid.getD (a + 1) 0) ∩ Δ₂ ⊆ {S_r}
        else if a = r + 3 then
          segment ℝ (full_mid.getD a 0) (full_mid.getD (a + 1) 0) ∩ Δ₂ ⊆ {B_r}
        else
          Disjoint (segment ℝ (full_mid.getD a 0) (full_mid.getD (a + 1) 0)) Δ₂) :=
by
  intro VStar pStar S_pt Q_in_t Q_out_t W_in_t Z_in_t W_out_t Z_out_t spokes_t targetChords
  have hBall : ∀ j : Fin k,
      dist (projXY (Z_in_t j)) pStar ≤ C.r_ext ∧
      dist (projXY (Z_out_t j)) pStar ≤ C.r_ext ∧
      ∀ u ∈ runs j,
        dist (projXY (S_pt u)) pStar ≤ C.r_ext ∧
        dist (projXY (plLevelPt X t (spokeEdge u))) pStar ≤ C.r_ext := hBallVerts
  dsimp only [ValidStarCollarData] at hValidC
  rcases hValidC with
    ⟨_hr_ext_pos, hρ_out_pos, hρ_out_lt, hρ_in_pos, hρ_in_lt, hStarDet, hStarFlatXY, _⟩
  have hρ_in_lt_out : C.ρ_in < C.ρ_out := by linarith
  have hρ_out_lt_one : C.ρ_out < 1 := by linarith
  have hρ_in_lt_one : C.ρ_in < 1 := by linarith

  let spokePt : ℕ → R3 := fun u => plLevelPt X t (spokeEdge u)
  let StarTri : ℕ → ℕ → Prop := fun a b => triMemStar R v₀ a b ∨ triMemStar R v₀ b a
  let OnStar : ℕ → ℕ → ℝ → ℝ → ℝ → R3 → Prop := fun a b c₀ c₁ c₂ P =>
    0 ≤ c₀ ∧ 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ c₀ + c₁ + c₂ = 1 ∧
      P = c₀ • VStar + c₁ • (X a).1 + c₂ • (X b).1
  let RayPt : ℕ → R3 → Prop := fun u P =>
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ P = (1 - c) • VStar + c • (X u).1
  let InCollarOn : ℕ → ℕ → R3 → Prop := fun v_in u₀ P =>
    ∃ c₀ c_in c_u : ℝ, 0 ≤ c₀ ∧ 0 < c_in ∧ 0 < c_u ∧ OnStar v_in u₀ c₀ c_in c_u P
  let OutCollarOn : ℕ → ℕ → R3 → Prop := fun u_last v_out P =>
    ∃ c₀ c_u c_out : ℝ, 0 ≤ c₀ ∧ 0 < c_u ∧ 0 < c_out ∧ OnStar u_last v_out c₀ c_u c_out P

  
  have getD_append_left : ∀ (xs ys : List R3) (i : ℕ), i < xs.length →
      (xs ++ ys).getD i 0 = xs.getD i 0 := by
    intro xs ys i hi
    rw [List.getD_eq_getElem (xs ++ ys) 0 (by simp; omega),
        List.getElem_append_left hi,
        List.getD_eq_getElem xs 0 hi]

  have getD_append_right : ∀ (xs ys : List R3) (i : ℕ),
      xs.length ≤ i → i < xs.length + ys.length →
      (xs ++ ys).getD i 0 = ys.getD (i - xs.length) 0 := by
    intro xs ys i hle hlt
    rw [List.getD_eq_getElem (xs ++ ys) 0 (by simp; omega),
        List.getElem_append_right hle,
        List.getD_eq_getElem ys 0 (by omega)]

  have getD_take : ∀ (xs : List R3) (n i : ℕ), i < n → n ≤ xs.length →
      (xs.take n).getD i 0 = xs.getD i 0 := by
    intro xs n i hin hn
    rw [List.getD_eq_getElem (xs.take n) 0 (by simp; omega),
        List.getElem_take,
        List.getD_eq_getElem xs 0 (by omega)]

  have getD_drop : ∀ (xs : List R3) (n i : ℕ), n + i < xs.length →
      (xs.drop n).getD i 0 = xs.getD (n + i) 0 := by
    intro xs n i hlt
    rw [List.getD_eq_getElem (xs.drop n) 0 (by simp; omega),
        List.getElem_drop,
        List.getD_eq_getElem xs 0 hlt]

  have getD_map_nat : ∀ (f : ℕ → R3) (xs : List ℕ) (i : ℕ), i < xs.length →
      (xs.map f).getD i 0 = f (xs.getD i 0) := by
    intro f xs i hi
    rw [List.getD_eq_getElem (xs.map f) 0 (by simp [hi]),
        List.getElem_map,
        List.getD_eq_getElem xs 0 hi]

  have getD_mem_nat : ∀ (xs : List ℕ) (i : ℕ), i < xs.length → xs.getD i 0 ∈ xs := by
    intro xs i hi
    rw [List.getD_eq_getElem xs 0 hi]
    exact List.getElem_mem hi

  have getD_nodup_ne : ∀ (xs : List ℕ), xs.Nodup → ∀ i j : ℕ,
      i < xs.length → j < xs.length → i ≠ j → xs.getD i 0 ≠ xs.getD j 0 := by
    intro xs hnd i j hi hj hne heq
    rw [List.getD_eq_getElem xs 0 hi, List.getD_eq_getElem xs 0 hj] at heq
    exact hne ((hnd.getElem_inj_iff (hi := hi) (hj := hj)).mp heq)

  
  have starTri_six : ∀ {a b : ℕ}, StarTri a b →
      (v₀, a, b) ∈ hexPolarTriangles R ∨
      (a, b, v₀) ∈ hexPolarTriangles R ∨
      (b, v₀, a) ∈ hexPolarTriangles R ∨
      (v₀, b, a) ∈ hexPolarTriangles R ∨
      (b, a, v₀) ∈ hexPolarTriangles R ∨
      (a, v₀, b) ∈ hexPolarTriangles R := by
    intro a b h
    rcases h with (h1 | h2 | h3) | (h4 | h5 | h6)
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6))))

  have starTri_nodup : ∀ {a b : ℕ}, StarTri a b → v₀ ≠ a ∧ v₀ ≠ b ∧ a ≠ b := by
    intro a b hSt
    rcases starTri_six hSt with hT | hT | hT | hT | hT | hT <;>
    · have hnd := hTriNd _ hT
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
      omega

  have det2XY_star_ne_zero : ∀ {a b : ℕ}, StarTri a b → det2XY VStar (X a).1 (X b).1 ≠ 0 := by
    intro a b hSt h0
    rcases starTri_six hSt with hT | hT | hT | hT | hT | hT
    · have hd := hStarDet _ hT (by simp)
      have heq : det2XY (X v₀).1 (X a).1 (X b).1 = det2XY VStar (X a).1 (X b).1 := rfl
      rw [heq, h0] at hd; linarith
    · have hd := hStarDet _ hT (by simp)
      have heq : det2XY (X a).1 (X b).1 (X v₀).1 = det2XY VStar (X a).1 (X b).1 := by
        dsimp only [VStar]; unfold det2XY projXY; ring
      rw [heq, h0] at hd; linarith
    · have hd := hStarDet _ hT (by simp)
      have heq : det2XY (X b).1 (X v₀).1 (X a).1 = det2XY VStar (X a).1 (X b).1 := by
        dsimp only [VStar]; unfold det2XY projXY; ring
      rw [heq, h0] at hd; linarith
    · have hd := hStarDet _ hT (by simp)
      have heq : det2XY (X v₀).1 (X b).1 (X a).1 = -det2XY VStar (X a).1 (X b).1 := by
        dsimp only [VStar]; unfold det2XY projXY; ring
      rw [heq, h0] at hd; linarith
    · have hd := hStarDet _ hT (by simp)
      have heq : det2XY (X b).1 (X a).1 (X v₀).1 = -det2XY VStar (X a).1 (X b).1 := by
        dsimp only [VStar]; unfold det2XY projXY; ring
      rw [heq, h0] at hd; linarith
    · have hd := hStarDet _ hT (by simp)
      have heq : det2XY (X a).1 (X v₀).1 (X b).1 = -det2XY VStar (X a).1 (X b).1 := by
        dsimp only [VStar]; unfold det2XY projXY; ring
      rw [heq, h0] at hd; linarith

  have det2XY_affine_comb : ∀ (V U W : R3) (b₁ c₁ b₂ c₂ b₃ c₃ : ℝ),
      det2XY ((1 - b₁ - c₁) • V + b₁ • U + c₁ • W)
             ((1 - b₂ - c₂) • V + b₂ • U + c₂ • W)
             ((1 - b₃ - c₃) • V + b₃ • U + c₃ • W) =
        ((b₂ - b₁) * (c₃ - c₁) - (c₂ - c₁) * (b₃ - b₁)) * det2XY V U W := by
    intro V U W b₁ c₁ b₂ c₂ b₃ c₃
    unfold det2XY projXY
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

  have onStar_realize : ∀ {a b : ℕ} {c₀ c₁ c₂ : ℝ} {P : R3},
      StarTri a b → OnStar a b c₀ c₁ c₂ P →
      ∃ T ∈ hexPolarTriangles R, v₀ ∈ [T.1, T.2.1, T.2.2] ∧
        ∃ w : ℝ × ℝ × ℝ, IsBarycentric3 w ∧ (plEvalTri X T w).1 = P ∧
          ∀ z : ℕ, plTriWeight T w z =
            (if z = v₀ then c₀ else 0) + (if z = a then c₁ else 0) + (if z = b then c₂ else 0) := by
    rintro a b c₀ c₁ c₂ P hSt ⟨hc₀, hc₁, hc₂, hsum, hP⟩
    rcases starTri_six hSt with hT | hT | hT | hT | hT | hT
    · refine ⟨(v₀, a, b), hT, by simp, (c₀, c₁, c₂), ⟨hc₀, hc₁, hc₂, hsum⟩, ?_, ?_⟩
      · rw [hP]; dsimp only [VStar, plEvalTri]; simp only [Prod.fst_add, Prod.smul_fst]
      · intro z; dsimp only [plTriWeight]
    · refine ⟨(a, b, v₀), hT, by simp, (c₁, c₂, c₀), ⟨hc₁, hc₂, hc₀, by linarith⟩, ?_, ?_⟩
      · rw [hP]; dsimp only [VStar, plEvalTri]; simp only [Prod.fst_add, Prod.smul_fst]; abel
      · intro z; dsimp only [plTriWeight]; ring
    · refine ⟨(b, v₀, a), hT, by simp, (c₂, c₀, c₁), ⟨hc₂, hc₀, hc₁, by linarith⟩, ?_, ?_⟩
      · rw [hP]; dsimp only [VStar, plEvalTri]; simp only [Prod.fst_add, Prod.smul_fst]; abel
      · intro z; dsimp only [plTriWeight]; ring
    · refine ⟨(v₀, b, a), hT, by simp, (c₀, c₂, c₁), ⟨hc₀, hc₂, hc₁, by linarith⟩, ?_, ?_⟩
      · rw [hP]; dsimp only [VStar, plEvalTri]; simp only [Prod.fst_add, Prod.smul_fst]; abel
      · intro z; dsimp only [plTriWeight]; ring
    · refine ⟨(b, a, v₀), hT, by simp, (c₂, c₁, c₀), ⟨hc₂, hc₁, hc₀, by linarith⟩, ?_, ?_⟩
      · rw [hP]; dsimp only [VStar, plEvalTri]; simp only [Prod.fst_add, Prod.smul_fst]; abel
      · intro z; dsimp only [plTriWeight]; ring
    · refine ⟨(a, v₀, b), hT, by simp, (c₁, c₀, c₂), ⟨hc₁, hc₀, hc₂, by linarith⟩, ?_, ?_⟩
      · rw [hP]; dsimp only [VStar, plEvalTri]; simp only [Prod.fst_add, Prod.smul_fst]; abel
      · intro z; dsimp only [plTriWeight]; ring

  have star_weight_eq : ∀ {a₁ b₁ a₂ b₂ : ℕ} {c₀ c₁ c₂ d₀ d₁ d₂ : ℝ} {P Q : R3},
      StarTri a₁ b₁ → OnStar a₁ b₁ c₀ c₁ c₂ P →
      StarTri a₂ b₂ → OnStar a₂ b₂ d₀ d₁ d₂ Q →
      projXY P = projXY Q →
      ∀ z : ℕ,
        (if z = v₀ then c₀ else 0) + (if z = a₁ then c₁ else 0) + (if z = b₁ then c₂ else 0) =
        (if z = v₀ then d₀ else 0) + (if z = a₂ then d₁ else 0) + (if z = b₂ then d₂ else 0) := by
    intro a₁ b₁ a₂ b₂ c₀ c₁ c₂ d₀ d₁ d₂ P Q hSt₁ hP hSt₂ hQ hxy z
    obtain ⟨T₁, hT₁, hv₁, w₁, hw₁, hev₁, hwt₁⟩ := onStar_realize hSt₁ hP
    obtain ⟨T₂, hT₂, hv₂, w₂, hw₂, hev₂, hwt₂⟩ := onStar_realize hSt₂ hQ
    have hproj : projXY (plEvalTri X T₁ w₁).1 = projXY (plEvalTri X T₂ w₂).1 := by
      rw [hev₁, hev₂, hxy]
    have heq := hStarFlatXY T₁ hT₁ hv₁ w₁ hw₁ T₂ hT₂ hv₂ w₂ hw₂ hproj z
    rwa [hwt₁ z, hwt₂ z] at heq

  have star_weight_v0 : ∀ {a₁ b₁ a₂ b₂ : ℕ} {c₀ c₁ c₂ d₀ d₁ d₂ : ℝ} {P Q : R3},
      StarTri a₁ b₁ → OnStar a₁ b₁ c₀ c₁ c₂ P →
      StarTri a₂ b₂ → OnStar a₂ b₂ d₀ d₁ d₂ Q →
      projXY P = projXY Q → c₀ = d₀ := by
    intro a₁ b₁ a₂ b₂ c₀ c₁ c₂ d₀ d₁ d₂ P Q hSt₁ hP hSt₂ hQ hxy
    obtain ⟨hv₀a₁, hv₀b₁, _⟩ := starTri_nodup hSt₁
    obtain ⟨hv₀a₂, hv₀b₂, _⟩ := starTri_nodup hSt₂
    have h := star_weight_eq hSt₁ hP hSt₂ hQ hxy v₀
    simp only [↓reduceIte, hv₀a₁, hv₀b₁, hv₀a₂, hv₀b₂, add_zero] at h
    exact h

  have star_pin_left : ∀ {a₁ b₁ a₂ b₂ : ℕ} {c₀ c₁ c₂ d₀ d₁ d₂ : ℝ} {P Q : R3},
      StarTri a₁ b₁ → OnStar a₁ b₁ c₀ c₁ c₂ P →
      StarTri a₂ b₂ → OnStar a₂ b₂ d₀ d₁ d₂ Q →
      projXY P = projXY Q → a₁ ≠ a₂ → a₁ ≠ b₂ → c₁ = 0 := by
    intro a₁ b₁ a₂ b₂ c₀ c₁ c₂ d₀ d₁ d₂ P Q hSt₁ hP hSt₂ hQ hxy ha₁a₂ ha₁b₂
    obtain ⟨hv₀a₁, _, ha₁b₁⟩ := starTri_nodup hSt₁
    have h := star_weight_eq hSt₁ hP hSt₂ hQ hxy a₁
    simp only [↓reduceIte, hv₀a₁.symm, ha₁b₁, ha₁a₂, ha₁b₂, zero_add, add_zero] at h
    exact h

  have star_pin_right : ∀ {a₁ b₁ a₂ b₂ : ℕ} {c₀ c₁ c₂ d₀ d₁ d₂ : ℝ} {P Q : R3},
      StarTri a₁ b₁ → OnStar a₁ b₁ c₀ c₁ c₂ P →
      StarTri a₂ b₂ → OnStar a₂ b₂ d₀ d₁ d₂ Q →
      projXY P = projXY Q → b₁ ≠ a₂ → b₁ ≠ b₂ → c₂ = 0 := by
    intro a₁ b₁ a₂ b₂ c₀ c₁ c₂ d₀ d₁ d₂ P Q hSt₁ hP hSt₂ hQ hxy hb₁a₂ hb₁b₂
    obtain ⟨_, hv₀b₁, ha₁b₁⟩ := starTri_nodup hSt₁
    have h := star_weight_eq hSt₁ hP hSt₂ hQ hxy b₁
    simp only [↓reduceIte, hv₀b₁.symm, ha₁b₁.symm, hb₁a₂, hb₁b₂, zero_add, add_zero] at h
    exact h

  
  have mem_seg_icc : ∀ {U W x : R3}, x ∈ segment ℝ U W →
      ∃ s ∈ Set.Icc (0 : ℝ) 1, (1 - s) • U + s • W = x := by
    intro U W x hx
    rw [segment_eq_image] at hx
    rcases hx with ⟨s, hs, rfl⟩
    exact ⟨s, hs, by simp [AffineMap.lineMap_apply_module]⟩

  have onStar_seg : ∀ {a b : ℕ} {c₀ c₁ c₂ c₀' c₁' c₂' : ℝ} {U W : R3} {s : ℝ},
      OnStar a b c₀ c₁ c₂ U → OnStar a b c₀' c₁' c₂' W → s ∈ Set.Icc (0 : ℝ) 1 →
      OnStar a b ((1 - s) * c₀ + s * c₀') ((1 - s) * c₁ + s * c₁') ((1 - s) * c₂ + s * c₂')
        ((1 - s) • U + s • W) := by
    rintro a b c₀ c₁ c₂ c₀' c₁' c₂' U W s
      ⟨hc₀, hc₁, hc₂, hsum, hU⟩ ⟨hc₀', hc₁', hc₂', hsum', hW⟩ ⟨hs0, hs1⟩
    have h1s : 0 ≤ 1 - s := by linarith
    refine ⟨by positivity, by positivity, by positivity, by nlinarith, ?_⟩
    rw [hU, hW]
    module

  have mem_convexHull_three : ∀ {P₁ P₂ P₃ z : R3},
      z ∈ convexHull ℝ ({P₁, P₂, P₃} : Set R3) →
      ∃ α₁ α₂ α₃ : ℝ, 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ 0 ≤ α₃ ∧ α₁ + α₂ + α₃ = 1 ∧
        z = α₁ • P₁ + α₂ • P₂ + α₃ • P₃ := by
    intro P₁ P₂ P₃ z hz
    let S : Set R3 := {y : R3 | ∃ α₁ α₂ α₃ : ℝ,
      0 ≤ α₁ ∧ 0 ≤ α₂ ∧ 0 ≤ α₃ ∧ α₁ + α₂ + α₃ = 1 ∧ y = α₁ • P₁ + α₂ • P₂ + α₃ • P₃}
    have hSub : ({P₁, P₂, P₃} : Set R3) ⊆ S := by
      intro y hy
      rcases hy with rfl | rfl | rfl
      · exact ⟨1, 0, 0, by linarith, by linarith, by linarith, by linarith, by simp⟩
      · exact ⟨0, 1, 0, by linarith, by linarith, by linarith, by linarith, by simp⟩
      · exact ⟨0, 0, 1, by linarith, by linarith, by linarith, by linarith, by simp⟩
    have hConv : Convex ℝ S := by
      rintro x ⟨a₁, a₂, a₃, ha₁, ha₂, ha₃, hsum_a, rfl⟩
             y ⟨b₁, b₂, b₃, hb₁, hb₂, hb₃, hsum_b, rfl⟩ u v hu hv huv
      refine ⟨u * a₁ + v * b₁, u * a₂ + v * b₂, u * a₃ + v * b₃,
        by positivity, by positivity, by positivity, by nlinarith, ?_⟩
      module
    exact convexHull_min hSub hConv hz

  have onStar_hull3 : ∀ {a b : ℕ} {p₀ p₁ p₂ q₀ q₁ q₂ r₀ r₁ r₂ α₁ α₂ α₃ : ℝ} {P₁ P₂ P₃ : R3},
      OnStar a b p₀ p₁ p₂ P₁ → OnStar a b q₀ q₁ q₂ P₂ → OnStar a b r₀ r₁ r₂ P₃ →
      0 ≤ α₁ → 0 ≤ α₂ → 0 ≤ α₃ → α₁ + α₂ + α₃ = 1 →
      OnStar a b (α₁ * p₀ + α₂ * q₀ + α₃ * r₀)
                 (α₁ * p₁ + α₂ * q₁ + α₃ * r₁)
                 (α₁ * p₂ + α₂ * q₂ + α₃ * r₂)
                 (α₁ • P₁ + α₂ • P₂ + α₃ • P₃) := by
    rintro a b p₀ p₁ p₂ q₀ q₁ q₂ r₀ r₁ r₂ α₁ α₂ α₃ P₁ P₂ P₃
      ⟨hp₀, hp₁, hp₂, hsp, hP₁⟩ ⟨hq₀, hq₁, hq₂, hsq, hP₂⟩ ⟨hr₀, hr₁, hr₂, hsr, hP₃⟩
      hα₁ hα₂ hα₃ hαsum
    refine ⟨by positivity, by positivity, by positivity, by nlinarith, ?_⟩
    rw [hP₁, hP₂, hP₃]
    module

  
  have collar_in_weights : ∀ {v_in u₀ : ℕ} {ρ lam0 γ : ℝ} {Q : R3},
      0 < lam0 → lam0 < ρ → ρ < 1 → γ ∈ Set.Ioo (0 : ℝ) 1 →
      Q = (1 - γ) • (X u₀).1 + γ • (X v_in).1 →
      let c_in := ((ρ - lam0) / (1 - lam0)) * γ
      let c_u := ((ρ - lam0) / (1 - lam0)) * (1 - γ) + ((1 - ρ) * lam0) / (1 - lam0)
      0 < c_in ∧ 0 < c_u ∧ c_in + c_u = ρ ∧
      OnStar v_in u₀ (1 - ρ) c_in c_u
        ((1 - ρ) • VStar + ((ρ - lam0) / (1 - lam0)) • Q +
          (((1 - ρ) * lam0) / (1 - lam0)) • (X u₀).1) := by
    intro v_in u₀ ρ lam0 γ Q hlam_pos hlam_lt hρ_lt ⟨hγ0, hγ1⟩ hQ c_in c_u
    have h1lam_pos : 0 < 1 - lam0 := by linarith
    have hρlam_pos : 0 < ρ - lam0 := by linarith
    have h1ρ_pos : 0 < 1 - ρ := by linarith
    have h1γ_pos : 0 < 1 - γ := by linarith
    have hcin_pos : 0 < c_in := by dsimp only [c_in]; positivity
    have hcu_pos : 0 < c_u := by dsimp only [c_u]; positivity
    have hsum_ρ : c_in + c_u = ρ := by
      dsimp only [c_in, c_u]
      have hne : 1 - lam0 ≠ 0 := ne_of_gt h1lam_pos
      field_simp [hne]
      ring
    refine ⟨hcin_pos, hcu_pos, hsum_ρ, le_of_lt h1ρ_pos, le_of_lt hcin_pos, le_of_lt hcu_pos,
      by linarith, ?_⟩
    rw [hQ]
    dsimp only [c_in, c_u]
    module

  have collar_out_weights : ∀ {u_last v_out : ℕ} {ρ lamL γ : ℝ} {Q : R3},
      0 < lamL → lamL < ρ → ρ < 1 → γ ∈ Set.Ioo (0 : ℝ) 1 →
      Q = (1 - γ) • (X u_last).1 + γ • (X v_out).1 →
      let c_u := ((ρ - lamL) / (1 - lamL)) * (1 - γ) + ((1 - ρ) * lamL) / (1 - lamL)
      let c_out := ((ρ - lamL) / (1 - lamL)) * γ
      0 < c_u ∧ 0 < c_out ∧ c_u + c_out = ρ ∧
      OnStar u_last v_out (1 - ρ) c_u c_out
        ((1 - ρ) • VStar + ((ρ - lamL) / (1 - lamL)) • Q +
          (((1 - ρ) * lamL) / (1 - lamL)) • (X u_last).1) := by
    intro u_last v_out ρ lamL γ Q hlam_pos hlam_lt hρ_lt ⟨hγ0, hγ1⟩ hQ c_u c_out
    have h1lam_pos : 0 < 1 - lamL := by linarith
    have hρlam_pos : 0 < ρ - lamL := by linarith
    have h1ρ_pos : 0 < 1 - ρ := by linarith
    have h1γ_pos : 0 < 1 - γ := by linarith
    have hcu_pos : 0 < c_u := by dsimp only [c_u]; positivity
    have hcout_pos : 0 < c_out := by dsimp only [c_out]; positivity
    have hsum_ρ : c_u + c_out = ρ := by
      dsimp only [c_u, c_out]
      have hne : 1 - lamL ≠ 0 := ne_of_gt h1lam_pos
      field_simp [hne]
      ring
    refine ⟨hcu_pos, hcout_pos, hsum_ρ, le_of_lt h1ρ_pos, le_of_lt hcu_pos, le_of_lt hcout_pos,
      by linarith, ?_⟩
    rw [hQ]
    dsimp only [c_u, c_out]
    module

  
  have rayPt_S : ∀ u : ℕ, RayPt u (S_pt u) := by
    intro u
    exact ⟨C.ρ_in / 2, by linarith, by linarith, rfl⟩

  have rayPt_spoke : ∀ (j : Fin k) (u : ℕ), u ∈ runs j → RayPt u (spokePt u) := by
    intro j u hu
    obtain ⟨⟨h0, hlt⟩, heq⟩ := hSpokes j u hu
    exact ⟨lam u, h0, by linarith, heq⟩

  have rayPt_onStar_left : ∀ {u b : ℕ} {c : ℝ} {P : R3},
      0 < c → c < 1 → P = (1 - c) • VStar + c • (X u).1 → OnStar u b (1 - c) c 0 P := by
    intro u b c P hc0 hc1 hP
    refine ⟨by linarith, by linarith, le_rfl, by ring, ?_⟩
    rw [hP]; simp

  have rayPt_onStar_right : ∀ {a u : ℕ} {c : ℝ} {P : R3},
      0 < c → c < 1 → P = (1 - c) • VStar + c • (X u).1 → OnStar a u (1 - c) 0 c P := by
    intro a u c P hc0 hc1 hP
    refine ⟨by linarith, le_rfl, by linarith, by ring, ?_⟩
    rw [hP]; simp

  have seg_ray_pin_right : ∀ {u₁ u₂ a_d b_d : ℕ} {P₁ P₂ : R3} {H : Set R3},
      StarTri u₁ u₂ → RayPt u₁ P₁ → RayPt u₂ P₂ →
      StarTri a_d b_d → (∀ z ∈ H, ∃ d₀ d₁ d₂ : ℝ, OnStar a_d b_d d₀ d₁ d₂ z) →
      u₁ ≠ a_d → u₁ ≠ b_d → segment ℝ P₁ P₂ ∩ H ⊆ {P₂} := by
    intro u₁ u₂ a_d b_d P₁ P₂ H hSt ⟨c₁, hc₁0, hc₁1, hP₁⟩ ⟨c₂, hc₂0, hc₂1, hP₂⟩
      hSt_d hH hu₁a hu₁b x ⟨hxSeg, hxH⟩
    obtain ⟨s, hs, hxs⟩ := mem_seg_icc hxSeg
    obtain ⟨d₀, d₁, d₂, hz⟩ := hH x hxH
    have hOnX := onStar_seg (rayPt_onStar_left hc₁0 hc₁1 hP₁)
      (rayPt_onStar_right hc₂0 hc₂1 hP₂) hs
    rw [hxs] at hOnX
    have hpin := star_pin_left hSt hOnX hSt_d hz rfl hu₁a hu₁b
    have hs1 : s = 1 := by nlinarith
    rw [Set.mem_singleton_iff, ← hxs, hs1]
    simp

  have seg_ray_pin_left : ∀ {u₁ u₂ a_d b_d : ℕ} {P₁ P₂ : R3} {H : Set R3},
      StarTri u₁ u₂ → RayPt u₁ P₁ → RayPt u₂ P₂ →
      StarTri a_d b_d → (∀ z ∈ H, ∃ d₀ d₁ d₂ : ℝ, OnStar a_d b_d d₀ d₁ d₂ z) →
      u₂ ≠ a_d → u₂ ≠ b_d → segment ℝ P₁ P₂ ∩ H ⊆ {P₁} := by
    intro u₁ u₂ a_d b_d P₁ P₂ H hSt ⟨c₁, hc₁0, hc₁1, hP₁⟩ ⟨c₂, hc₂0, hc₂1, hP₂⟩
      hSt_d hH hu₂a hu₂b x ⟨hxSeg, hxH⟩
    obtain ⟨s, hs, hxs⟩ := mem_seg_icc hxSeg
    obtain ⟨d₀, d₁, d₂, hz⟩ := hH x hxH
    have hOnX := onStar_seg (rayPt_onStar_left hc₁0 hc₁1 hP₁)
      (rayPt_onStar_right hc₂0 hc₂1 hP₂) hs
    rw [hxs] at hOnX
    have hpin := star_pin_right hSt hOnX hSt_d hz rfl hu₂a hu₂b
    have hs0 : s = 0 := by nlinarith
    rw [Set.mem_singleton_iff, ← hxs, hs0]
    simp

  have seg_ray_disj : ∀ {u₁ u₂ a_d b_d : ℕ} {P₁ P₂ : R3} {H : Set R3},
      StarTri u₁ u₂ → RayPt u₁ P₁ → RayPt u₂ P₂ →
      StarTri a_d b_d → (∀ z ∈ H, ∃ d₀ d₁ d₂ : ℝ, OnStar a_d b_d d₀ d₁ d₂ z) →
      u₁ ≠ a_d → u₁ ≠ b_d → u₂ ≠ a_d → u₂ ≠ b_d → Disjoint (segment ℝ P₁ P₂) H := by
    intro u₁ u₂ a_d b_d P₁ P₂ H hSt ⟨c₁, hc₁0, hc₁1, hP₁⟩ ⟨c₂, hc₂0, hc₂1, hP₂⟩
      hSt_d hH hu₁a hu₁b hu₂a hu₂b
    rw [Set.disjoint_left]
    intro x hxSeg hxH
    obtain ⟨s, hs, hxs⟩ := mem_seg_icc hxSeg
    obtain ⟨d₀, d₁, d₂, hz⟩ := hH x hxH
    have hOnX := onStar_seg (rayPt_onStar_left hc₁0 hc₁1 hP₁)
      (rayPt_onStar_right hc₂0 hc₂1 hP₂) hs
    rw [hxs] at hOnX
    have hpinL := star_pin_left hSt hOnX hSt_d hz rfl hu₁a hu₁b
    have hpinR := star_pin_right hSt hOnX hSt_d hz rfl hu₂a hu₂b
    nlinarith

  have seg_zin_pin_right : ∀ {v_in u₀ a_d b_d : ℕ} {Z_in P₀ : R3} {H : Set R3},
      StarTri v_in u₀ → InCollarOn v_in u₀ Z_in → RayPt u₀ P₀ →
      StarTri a_d b_d → (∀ z ∈ H, ∃ d₀ d₁ d₂ : ℝ, OnStar a_d b_d d₀ d₁ d₂ z) →
      v_in ≠ a_d → v_in ≠ b_d → segment ℝ Z_in P₀ ∩ H ⊆ {P₀} := by
    intro v_in u₀ a_d b_d Z_in P₀ H hSt ⟨c₀, c_in, c_u, _, hcin, _, hOnZ⟩ ⟨cr, hcr0, hcr1, hP₀⟩
      hSt_d hH hvina hvinb x ⟨hxSeg, hxH⟩
    obtain ⟨s, hs, hxs⟩ := mem_seg_icc hxSeg
    obtain ⟨d₀, d₁, d₂, hz⟩ := hH x hxH
    have hOnX := onStar_seg hOnZ (rayPt_onStar_right hcr0 hcr1 hP₀) hs
    rw [hxs] at hOnX
    have hpin := star_pin_left hSt hOnX hSt_d hz rfl hvina hvinb
    have hs1 : s = 1 := by nlinarith
    rw [Set.mem_singleton_iff, ← hxs, hs1]
    simp

  have pos_comb_ne_zero : ∀ {s a b : ℝ}, 0 ≤ s → s ≤ 1 → 0 < a → 0 < b →
      (1 - s) * a + s * b ≠ 0 := by
    intro s a b hs0 hs1 ha hb
    have h1 : 0 ≤ (1 - s) * a := mul_nonneg (by linarith) (le_of_lt ha)
    by_cases hs : s = 0
    · subst hs; linarith
    · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs)
      have h2 : 0 < s * b := mul_pos hs_pos hb
      linarith

  have seg_zin_disj : ∀ {v_in u₀ a_d b_d : ℕ} {Z_in P₀ : R3} {H : Set R3},
      StarTri v_in u₀ → InCollarOn v_in u₀ Z_in → RayPt u₀ P₀ →
      StarTri a_d b_d → (∀ z ∈ H, ∃ d₀ d₁ d₂ : ℝ, OnStar a_d b_d d₀ d₁ d₂ z) →
      u₀ ≠ a_d → u₀ ≠ b_d → Disjoint (segment ℝ Z_in P₀) H := by
    intro v_in u₀ a_d b_d Z_in P₀ H hSt ⟨c₀, c_in, c_u, _, _, hcu, hOnZ⟩ ⟨cr, hcr0, hcr1, hP₀⟩
      hSt_d hH hu₀a hu₀b
    rw [Set.disjoint_left]
    intro x hxSeg hxH
    obtain ⟨s, ⟨hs0, hs1⟩, hxs⟩ := mem_seg_icc hxSeg
    obtain ⟨d₀, d₁, d₂, hz⟩ := hH x hxH
    have hOnX := onStar_seg hOnZ (rayPt_onStar_right hcr0 hcr1 hP₀) ⟨hs0, hs1⟩
    rw [hxs] at hOnX
    have hpin := star_pin_right hSt hOnX hSt_d hz rfl hu₀a hu₀b
    exact pos_comb_ne_zero hs0 hs1 hcu hcr0 hpin

  have seg_zout_pin_left : ∀ {u_last v_out a_d b_d : ℕ} {P_last Z_out : R3} {H : Set R3},
      StarTri u_last v_out → RayPt u_last P_last → OutCollarOn u_last v_out Z_out →
      StarTri a_d b_d → (∀ z ∈ H, ∃ d₀ d₁ d₂ : ℝ, OnStar a_d b_d d₀ d₁ d₂ z) →
      v_out ≠ a_d → v_out ≠ b_d → segment ℝ P_last Z_out ∩ H ⊆ {P_last} := by
    intro u_last v_out a_d b_d P_last Z_out H hSt ⟨cr, hcr0, hcr1, hPl⟩
      ⟨c₀, c_u, c_out, _, _, hcout, hOnZ⟩ hSt_d hH hvouta hvoutb x ⟨hxSeg, hxH⟩
    obtain ⟨s, hs, hxs⟩ := mem_seg_icc hxSeg
    obtain ⟨d₀, d₁, d₂, hz⟩ := hH x hxH
    have hOnX := onStar_seg (rayPt_onStar_left hcr0 hcr1 hPl) hOnZ hs
    rw [hxs] at hOnX
    have hpin := star_pin_right hSt hOnX hSt_d hz rfl hvouta hvoutb
    have hs0 : s = 0 := by nlinarith
    rw [Set.mem_singleton_iff, ← hxs, hs0]
    simp

  have seg_zout_disj : ∀ {u_last v_out a_d b_d : ℕ} {P_last Z_out : R3} {H : Set R3},
      StarTri u_last v_out → RayPt u_last P_last → OutCollarOn u_last v_out Z_out →
      StarTri a_d b_d → (∀ z ∈ H, ∃ d₀ d₁ d₂ : ℝ, OnStar a_d b_d d₀ d₁ d₂ z) →
      u_last ≠ a_d → u_last ≠ b_d → Disjoint (segment ℝ P_last Z_out) H := by
    intro u_last v_out a_d b_d P_last Z_out H hSt ⟨cr, hcr0, hcr1, hPl⟩
      ⟨c₀, c_u, c_out, _, hcu, _, hOnZ⟩ hSt_d hH hula hulb
    rw [Set.disjoint_left]
    intro x hxSeg hxH
    obtain ⟨s, ⟨hs0, hs1⟩, hxs⟩ := mem_seg_icc hxSeg
    obtain ⟨d₀, d₁, d₂, hz⟩ := hH x hxH
    have hOnX := onStar_seg (rayPt_onStar_left hcr0 hcr1 hPl) hOnZ ⟨hs0, hs1⟩
    rw [hxs] at hOnX
    have hpin := star_pin_left hSt hOnX hSt_d hz rfl hula hulb
    exact pos_comb_ne_zero hs0 hs1 hcr0 hcu hpin

  
  let B_ball : Set R3 := {z : R3 | dist (projXY z) pStar ≤ C.r_ext}
  have hConvBall : Convex ℝ B_ball := by
    intro x hx y hy a b ha hb hab
    have hlin : projXY (a • x + b • y) = a • projXY x + b • projXY y := by
      unfold projXY; ext <;> simp
    change dist (projXY (a • x + b • y)) pStar ≤ C.r_ext
    rw [hlin, ← Metric.mem_closedBall]
    exact convex_closedBall pStar C.r_ext (Metric.mem_closedBall.mpr hx)
      (Metric.mem_closedBall.mpr hy) ha hb hab

  
  intro j' r hr
  intro m q_r S_r A_r B_r Δ₁ Δ₂ full_pre full_mid
  obtain ⟨hRunLen, hRunNd, hRunMem⟩ := hRuns j'
  have hm_eq : m = (runs j').length := by
    dsimp only [m, spokes_t]; rw [List.length_map]
  have hlen_spokes : (spokes_t j').length = m := rfl
  have hlen_targets : (targetChords j').length = m := by
    dsimp only [targetChords]; rw [List.length_map, ← hm_eq]
  have hr_run : r < (runs j').length := by omega

  let uAt : ℕ → ℕ := fun b => (runs j').getD b 0
  have huAt_mem : ∀ b < m, uAt b ∈ runs j' := fun b hb =>
    getD_mem_nat (runs j') b (by omega)
  have huAt_ne : ∀ b₁ b₂ : ℕ, b₁ < m → b₂ < m → b₁ ≠ b₂ → uAt b₁ ≠ uAt b₂ :=
    fun b₁ b₂ hb₁ hb₂ hne => getD_nodup_ne (runs j') hRunNd b₁ b₂ (by omega) (by omega) hne
  have hspoke_at : ∀ b < m, (spokes_t j').getD b 0 = spokePt (uAt b) := fun b hb =>
    getD_map_nat spokePt (runs j') b (by omega)
  have htarget_at : ∀ b < m, (targetChords j').getD b 0 = S_pt (uAt b) := fun b hb =>
    getD_map_nat S_pt (runs j') b (by omega)

  obtain ⟨hSecAdj, vIn, vOut, γIn, γOut, hγIn, hγOut, hQIn, hQOut,
    hvIn_ne_v0, hvOut_ne_v0, hOtherNotInRuns, hLen1Ne, hTriIn, hTriOut⟩ := hStarSec j'
  change Q_in_t j' = (1 - γIn) • (X (uAt 0)).1 + γIn • (X vIn).1 at hQIn
  change Q_out_t j' = (1 - γOut) • (X (uAt ((runs j').length - 1))).1 + γOut • (X vOut).1 at hQOut
  change StarTri vIn (uAt 0) at hTriIn
  change StarTri (uAt ((runs j').length - 1)) vOut at hTriOut
  have hm1_eq : (runs j').length - 1 = m - 1 := by omega
  rw [hm1_eq] at hQOut hTriOut

  have hu0_mem : uAt 0 ∈ runs j' := huAt_mem 0 (by omega)
  have huLast_mem : uAt (m - 1) ∈ runs j' := huAt_mem (m - 1) (by omega)
  obtain ⟨⟨hlam0_pos, hlam0_lt⟩, _⟩ := hSpokes j' (uAt 0) hu0_mem
  obtain ⟨⟨hlamL_pos, hlamL_lt⟩, _⟩ := hSpokes j' (uAt (m - 1)) huLast_mem

  
  obtain ⟨hcinW_pos, hcu0W_pos, hsumW_in, hOn_Win_j'⟩ :=
    collar_in_weights hlam0_pos (by linarith) hρ_out_lt_one hγIn hQIn
  obtain ⟨hcinZ_pos, hcu0Z_pos, hsumZ_in, hOn_Zin_j'⟩ :=
    collar_in_weights hlam0_pos (by linarith) hρ_in_lt_one hγIn hQIn
  obtain ⟨hcuLW_pos, hcoutW_pos, hsumW_out, hOn_Wout_j'⟩ :=
    collar_out_weights hlamL_pos (by linarith) hρ_out_lt_one hγOut hQOut
  obtain ⟨hcuLZ_pos, hcoutZ_pos, hsumZ_out, hOn_Zout_j'⟩ :=
    collar_out_weights hlamL_pos (by linarith) hρ_in_lt_one hγOut hQOut
  change OnStar vIn (uAt 0) (1 - C.ρ_out) _ _ (W_in_t j') at hOn_Win_j'
  change OnStar vIn (uAt 0) (1 - C.ρ_in) _ _ (Z_in_t j') at hOn_Zin_j'
  have hZout_def : Z_out_t j' =
      (1 - C.ρ_in) • VStar +
        ((C.ρ_in - lam (uAt (m - 1))) / (1 - lam (uAt (m - 1)))) • Q_out_t j' +
        (((1 - C.ρ_in) * lam (uAt (m - 1))) / (1 - lam (uAt (m - 1)))) • (X (uAt (m - 1))).1 := by
    dsimp only [Z_out_t, uAt]; rw [hm1_eq]
  have hWout_def : W_out_t j' =
      (1 - C.ρ_out) • VStar +
        ((C.ρ_out - lam (uAt (m - 1))) / (1 - lam (uAt (m - 1)))) • Q_out_t j' +
        (((1 - C.ρ_out) * lam (uAt (m - 1))) / (1 - lam (uAt (m - 1)))) • (X (uAt (m - 1))).1 := by
    dsimp only [W_out_t, uAt]; rw [hm1_eq]
  rw [← hWout_def] at hOn_Wout_j'
  rw [← hZout_def] at hOn_Zout_j'

  have hInCol_j' : InCollarOn vIn (uAt 0) (Z_in_t j') :=
    ⟨1 - C.ρ_in, _, _, by linarith, hcinZ_pos, hcu0Z_pos, hOn_Zin_j'⟩
  have hOutCol_j' : OutCollarOn (uAt (m - 1)) vOut (Z_out_t j') :=
    ⟨1 - C.ρ_in, _, _, by linarith, hcuLZ_pos, hcoutZ_pos, hOn_Zout_j'⟩

  
  let a₁ : ℕ := if r = 0 then vIn else uAt (r - 1)
  let b₁ : ℕ := uAt r
  let a₂ : ℕ := uAt r
  let b₂ : ℕ := if r + 1 < m then uAt (r + 1) else vOut

  have hSt_Δ₁ : StarTri a₁ b₁ := by
    dsimp only [a₁, b₁]
    split_ifs with hr0
    · subst hr0; exact hTriIn
    · have hadj := hSecAdj (r - 1) (by omega)
      have hsub : r - 1 + 1 = r := by omega
      rw [hsub] at hadj
      exact hadj

  have hSt_Δ₂ : StarTri a₂ b₂ := by
    dsimp only [a₂, b₂]
    split_ifs with hr1
    · exact hSecAdj r (by omega)
    · have hrm1 : r = m - 1 := by omega
      rw [hrm1]
      exact hTriOut

  have hqr_eq : q_r = spokePt (uAt r) := hspoke_at r hr
  have hSr_eq : S_r = S_pt (uAt r) := htarget_at r hr
  obtain ⟨⟨hlam_r_pos, hlam_r_lt⟩, hspoke_r_eq⟩ := hSpokes j' (uAt r) (huAt_mem r hr)

  have hΔ₁_star : ∀ z ∈ Δ₁, ∃ d₀ d₁ d₂ : ℝ,
      OnStar a₁ b₁ d₀ d₁ d₂ z ∧
      1 - C.ρ_in ≤ d₀ ∧
      (r ≠ 0 → 1 - C.ρ_in < d₀) ∧
      (r = 0 → d₀ ≤ 1 - C.ρ_in → z = Z_in_t j') := by
    intro z hz
    obtain ⟨α₁, α₂, α₃, hα₁, hα₂, hα₃, hαsum, rfl⟩ := mem_convexHull_three hz
    have hOn_S : OnStar a₁ b₁ (1 - C.ρ_in / 2) 0 (C.ρ_in / 2) S_r := by
      rw [hSr_eq]
      exact rayPt_onStar_right (by linarith) (by linarith) rfl
    have hOn_q : OnStar a₁ b₁ (1 - lam (uAt r)) 0 (lam (uAt r)) q_r := by
      rw [hqr_eq]
      exact rayPt_onStar_right hlam_r_pos (by linarith) hspoke_r_eq
    by_cases hr0 : r = 0
    · have ha1_0 : a₁ = vIn := by dsimp only [a₁]; rw [if_pos hr0]
      have hb1_0 : b₁ = uAt 0 := by dsimp only [b₁]; rw [hr0]
      have hAr_0 : A_r = Z_in_t j' := by dsimp only [A_r]; rw [if_pos hr0]
      have hOn_A : OnStar a₁ b₁ (1 - C.ρ_in)
          (((C.ρ_in - lam (uAt 0)) / (1 - lam (uAt 0))) * γIn)
          (((C.ρ_in - lam (uAt 0)) / (1 - lam (uAt 0))) * (1 - γIn) +
            ((1 - C.ρ_in) * lam (uAt 0)) / (1 - lam (uAt 0))) A_r := by
        rw [ha1_0, hb1_0, hAr_0]
        exact hOn_Zin_j'
      refine ⟨_, _, _, onStar_hull3 hOn_A hOn_S hOn_q hα₁ hα₂ hα₃ hαsum,
        by nlinarith, fun hne => False.elim (hne hr0), ?_⟩
      intro _ hdle
      have hα₂0 : α₂ = 0 := by nlinarith
      have hα₃0 : α₃ = 0 := by nlinarith
      have hα₁1 : α₁ = 1 := by linarith
      rw [hα₁1, hα₂0, hα₃0, hAr_0]
      simp
    · have hAr_eq : A_r = S_pt (uAt (r - 1)) := by
        dsimp only [A_r]; rw [if_neg hr0]; exact htarget_at (r - 1) (by omega)
      have hOn_A : OnStar a₁ b₁ (1 - C.ρ_in / 2) (C.ρ_in / 2) 0 A_r := by
        dsimp only [a₁, b₁]; rw [if_neg hr0, hAr_eq]
        exact rayPt_onStar_left (by linarith) (by linarith) rfl
      refine ⟨_, _, _, onStar_hull3 hOn_A hOn_S hOn_q hα₁ hα₂ hα₃ hαsum,
        by nlinarith, fun _ => by nlinarith, fun h0 => False.elim (hr0 h0)⟩

  have hΔ₂_star : ∀ z ∈ Δ₂, ∃ d₀ d₁ d₂ : ℝ,
      OnStar a₂ b₂ d₀ d₁ d₂ z ∧
      1 - C.ρ_in ≤ d₀ ∧
      (r + 1 < m → 1 - C.ρ_in < d₀) ∧
      (¬ (r + 1 < m) → d₀ ≤ 1 - C.ρ_in → z = Z_out_t j') := by
    intro z hz
    obtain ⟨α₁, α₂, α₃, hα₁, hα₂, hα₃, hαsum, rfl⟩ := mem_convexHull_three hz
    have hOn_S : OnStar a₂ b₂ (1 - C.ρ_in / 2) (C.ρ_in / 2) 0 S_r := by
      rw [hSr_eq]
      exact rayPt_onStar_left (by linarith) (by linarith) rfl
    have hOn_q : OnStar a₂ b₂ (1 - lam (uAt r)) (lam (uAt r)) 0 q_r := by
      rw [hqr_eq]
      exact rayPt_onStar_left hlam_r_pos (by linarith) hspoke_r_eq
    by_cases hr1 : r + 1 < m
    · obtain ⟨⟨hlam_r1_pos, hlam_r1_lt⟩, hspoke_r1_eq⟩ :=
        hSpokes j' (uAt (r + 1)) (huAt_mem (r + 1) hr1)
      have hBr_eq : B_r = spokePt (uAt (r + 1)) := by
        dsimp only [B_r]; rw [if_pos hr1]; exact hspoke_at (r + 1) hr1
      have hOn_B : OnStar a₂ b₂ (1 - lam (uAt (r + 1))) 0 (lam (uAt (r + 1))) B_r := by
        dsimp only [a₂, b₂]; rw [if_pos hr1, hBr_eq]
        exact rayPt_onStar_right hlam_r1_pos (by linarith) hspoke_r1_eq
      refine ⟨_, _, _, onStar_hull3 hOn_S hOn_q hOn_B hα₁ hα₂ hα₃ hαsum,
        by nlinarith, fun _ => by nlinarith, fun hnot => False.elim (hnot hr1)⟩
    · have hrm1 : r = m - 1 := by omega
      have hBr_eq : B_r = Z_out_t j' := by dsimp only [B_r]; rw [if_neg hr1]
      have hOn_B : OnStar a₂ b₂ (1 - C.ρ_in)
          (((C.ρ_in - lam (uAt (m - 1))) / (1 - lam (uAt (m - 1)))) * (1 - γOut) +
            ((1 - C.ρ_in) * lam (uAt (m - 1))) / (1 - lam (uAt (m - 1))))
          (((C.ρ_in - lam (uAt (m - 1))) / (1 - lam (uAt (m - 1)))) * γOut) B_r := by
        dsimp only [a₂, b₂]; rw [if_neg hr1, hrm1, hBr_eq]
        exact hOn_Zout_j'
      refine ⟨_, _, _, onStar_hull3 hOn_S hOn_q hOn_B hα₁ hα₂ hα₃ hαsum,
        by nlinarith, fun hlt => False.elim (hr1 hlt), ?_⟩
      intro _ hdle
      have hα₁0 : α₁ = 0 := by nlinarith
      have hα₂0 : α₂ = 0 := by nlinarith
      have hα₃1 : α₃ = 1 := by linarith
      rw [hα₁0, hα₂0, hα₃1, hBr_eq]
      simp

  have hΔ₁_on : ∀ z ∈ Δ₁, ∃ d₀ d₁ d₂ : ℝ, OnStar a₁ b₁ d₀ d₁ d₂ z :=
    fun z hz => let ⟨d₀, d₁, d₂, h1, _⟩ := hΔ₁_star z hz; ⟨d₀, d₁, d₂, h1⟩
  have hΔ₂_on : ∀ z ∈ Δ₂, ∃ d₀ d₁ d₂ : ℝ, OnStar a₂ b₂ d₀ d₁ d₂ z :=
    fun z hz => let ⟨d₀, d₁, d₂, h1, _⟩ := hΔ₂_star z hz; ⟨d₀, d₁, d₂, h1⟩

  
  have other_not_in_ears : ∀ (p : Fin k), p ≠ j' → ∀ w ∈ runs p,
      (w ≠ a₁ ∧ w ≠ b₁) ∧ (w ≠ a₂ ∧ w ≠ b₂) := by
    intro p hp w hw
    have hw_not_j' : w ∉ runs j' := List.disjoint_left.mp (hRunsDisj p j' hp) hw
    have hvin_not_p : vIn ∉ runs p := (hOtherNotInRuns p).1
    have hvout_not_p : vOut ∉ runs p := (hOtherNotInRuns p).2
    have hw_ne_vin : w ≠ vIn := fun heq => hvin_not_p (heq ▸ hw)
    have hw_ne_vout : w ≠ vOut := fun heq => hvout_not_p (heq ▸ hw)
    have hw_ne_ur : w ≠ uAt r := fun heq => hw_not_j' (heq ▸ huAt_mem r hr)
    refine ⟨⟨?_, hw_ne_ur⟩, ⟨hw_ne_ur, ?_⟩⟩
    · dsimp only [a₁]
      split_ifs with hr0
      · exact hw_ne_vin
      · exact fun heq => hw_not_j' (heq ▸ huAt_mem (r - 1) (by omega))
    · dsimp only [b₂]
      split_ifs with hr1
      · exact fun heq => hw_not_j' (heq ▸ huAt_mem (r + 1) hr1)
      · exact hw_ne_vout

  
  have hZin_ne_Zout : Z_in_t j' ≠ Z_out_t j' := by
    intro heq
    have hxy : projXY (Z_in_t j') = projXY (Z_out_t j') := congrArg projXY heq
    by_cases hm1 : m = 1
    · have hlen1 : (runs j').length = 1 := by omega
      have hvin_ne_vout : vIn ≠ vOut := hLen1Ne hlen1
      have hvin_ne_u : vIn ≠ uAt (m - 1) :=
        fun h => (hOtherNotInRuns j').1 (h ▸ huLast_mem)
      have hc0 := star_pin_left hTriIn hOn_Zin_j' hTriOut hOn_Zout_j' hxy hvin_ne_u hvin_ne_vout
      linarith
    · have hu0_ne_ul : uAt 0 ≠ uAt (m - 1) :=
        huAt_ne 0 (m - 1) (by omega) (by omega) (by omega)
      have hu0_ne_vout : uAt 0 ≠ vOut :=
        fun h => (hOtherNotInRuns j').2 (h ▸ hu0_mem)
      have hc0 := star_pin_right hTriIn hOn_Zin_j' hTriOut hOn_Zout_j' hxy hu0_ne_ul hu0_ne_vout
      linarith

  
  obtain ⟨hZin_ball, hZout_ball, hRun_ball⟩ := hBall j'
  have hSr_ball : S_r ∈ B_ball := by
    rw [hSr_eq]; exact (hRun_ball (uAt r) (huAt_mem r hr)).1
  have hqr_ball : q_r ∈ B_ball := by
    rw [hqr_eq]; exact (hRun_ball (uAt r) (huAt_mem r hr)).2
  have hAr_ball : A_r ∈ B_ball := by
    dsimp only [A_r]
    split_ifs with hr0
    · exact hZin_ball
    · rw [htarget_at (r - 1) (by omega)]
      exact (hRun_ball (uAt (r - 1)) (huAt_mem (r - 1) (by omega))).1
  have hBr_ball : B_r ∈ B_ball := by
    dsimp only [B_r]
    split_ifs with hr1
    · rw [hspoke_at (r + 1) hr1]
      exact (hRun_ball (uAt (r + 1)) (huAt_mem (r + 1) hr1)).2
    · exact hZout_ball

  have hBallΔ₁ : ∀ z ∈ Δ₁, dist (projXY z) pStar ≤ C.r_ext := by
    have hSub : ({A_r, S_r, q_r} : Set R3) ⊆ B_ball := by
      intro y hy
      rcases hy with rfl | rfl | rfl
      · exact hAr_ball
      · exact hSr_ball
      · exact hqr_ball
    exact convexHull_min hSub hConvBall

  have hBallΔ₂ : ∀ z ∈ Δ₂, dist (projXY z) pStar ≤ C.r_ext := by
    have hSub : ({S_r, q_r, B_r} : Set R3) ⊆ B_ball := by
      intro y hy
      rcases hy with rfl | rfl | rfl
      · exact hSr_ball
      · exact hqr_ball
      · exact hBr_ball
    exact convexHull_min hSub hConvBall

  
  have hNormal : ∃ N : R3, inner ℝ N (q_r - A_r) = 0 ∧ inner ℝ N (S_r - A_r) ≠ 0 := by
    let N : R3 := BraidClosure.mkR3 (-(q_r 1 - A_r 1)) (q_r 0 - A_r 0) 0
    refine ⟨N, ?_, ?_⟩
    · rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [N, BraidClosure.mkR3]
      ring
    · have hinner : inner ℝ N (S_r - A_r) = -det2XY A_r S_r q_r := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        simp [N, BraidClosure.mkR3, det2XY, projXY]
        ring
      rw [hinner, neg_ne_zero]
      by_cases hr0 : r = 0
      · rcases hOn_Zin_j' with ⟨_, _, _, _, hZeq⟩
        obtain ⟨_, hspoke_0_eq⟩ := hSpokes j' (uAt 0) hu0_mem
        set c_in := ((C.ρ_in - lam (uAt 0)) / (1 - lam (uAt 0))) * γIn
        set c_u := ((C.ρ_in - lam (uAt 0)) / (1 - lam (uAt 0))) * (1 - γIn) +
          ((1 - C.ρ_in) * lam (uAt 0)) / (1 - lam (uAt 0))
        have hAr0 : A_r = Z_in_t j' := by dsimp only [A_r]; rw [if_pos hr0]
        have h1c : 1 - C.ρ_in = 1 - c_in - c_u := by linarith [hsumZ_in]
        have h1 : A_r = (1 - c_in - c_u) • VStar + c_in • (X vIn).1 + c_u • (X (uAt 0)).1 := by
          rw [hAr0, hZeq, h1c]
        have h2 : S_r = (1 - 0 - C.ρ_in / 2) • VStar + (0 : ℝ) • (X vIn).1 +
            (C.ρ_in / 2) • (X (uAt 0)).1 := by
          rw [hSr_eq, hr0]; dsimp only [S_pt]; module
        have h3 : q_r = (1 - 0 - lam (uAt 0)) • VStar + (0 : ℝ) • (X vIn).1 +
            (lam (uAt 0)) • (X (uAt 0)).1 := by
          rw [hqr_eq, hr0]; dsimp only [spokePt]; rw [hspoke_0_eq]; dsimp only [VStar]; module
        have hd_eq : det2XY A_r S_r q_r =
            ((0 - c_in) * (lam (uAt 0) - c_u) - (C.ρ_in / 2 - c_u) * (0 - c_in)) *
              det2XY VStar (X vIn).1 (X (uAt 0)).1 := by
          rw [h1, h2, h3]
          exact det2XY_affine_comb VStar (X vIn).1 (X (uAt 0)).1
            c_in c_u 0 (C.ρ_in / 2) 0 (lam (uAt 0))
        have hfac : (0 - c_in) * (lam (uAt 0) - c_u) - (C.ρ_in / 2 - c_u) * (0 - c_in) =
            c_in * (C.ρ_in / 2 - lam (uAt 0)) := by ring
        rw [hd_eq, hfac]
        exact mul_ne_zero (ne_of_gt (mul_pos hcinZ_pos (by linarith)))
          (det2XY_star_ne_zero hTriIn)
      · have hAr_eq : A_r = S_pt (uAt (r - 1)) := by
          dsimp only [A_r]; rw [if_neg hr0]; exact htarget_at (r - 1) (by omega)
        have h1 : A_r = (1 - C.ρ_in / 2 - 0) • VStar + (C.ρ_in / 2) • (X (uAt (r - 1))).1 +
            (0 : ℝ) • (X (uAt r)).1 := by
          rw [hAr_eq]; dsimp only [S_pt]; module
        have h2 : S_r = (1 - 0 - C.ρ_in / 2) • VStar + (0 : ℝ) • (X (uAt (r - 1))).1 +
            (C.ρ_in / 2) • (X (uAt r)).1 := by
          rw [hSr_eq]; dsimp only [S_pt]; module
        have h3 : q_r = (1 - 0 - lam (uAt r)) • VStar + (0 : ℝ) • (X (uAt (r - 1))).1 +
            (lam (uAt r)) • (X (uAt r)).1 := by
          rw [hqr_eq]; dsimp only [spokePt]; rw [hspoke_r_eq]; dsimp only [VStar]; module
        rw [h1, h2, h3, det2XY_affine_comb]
        have hfac : ((0 - C.ρ_in / 2) * (lam (uAt r) - 0) -
            (C.ρ_in / 2 - 0) * (0 - C.ρ_in / 2)) =
            (C.ρ_in / 2) * (C.ρ_in / 2 - lam (uAt r)) := by ring
        rw [hfac]
        have hSt_adj : StarTri (uAt (r - 1)) (uAt r) := by
          have h := hSecAdj (r - 1) (by omega)
          have hsub : r - 1 + 1 = r := by omega
          rwa [hsub] at h
        exact mul_ne_zero (ne_of_gt (mul_pos (by linarith) (by linarith)))
          (det2XY_star_ne_zero hSt_adj)

  
  have hSrNeBr : S_r ≠ B_r := by
    intro heq
    have hdet0 : det2XY VStar S_r B_r = 0 := by
      rw [heq]; unfold det2XY; ring
    by_cases hr1 : r + 1 < m
    · obtain ⟨⟨hlam_r1_pos, _⟩, hspoke_r1_eq⟩ :=
        hSpokes j' (uAt (r + 1)) (huAt_mem (r + 1) hr1)
      have hBr_eq : B_r = spokePt (uAt (r + 1)) := by
        dsimp only [B_r]; rw [if_pos hr1]; exact hspoke_at (r + 1) hr1
      have h1 : VStar = (1 - (0 : ℝ) - (0 : ℝ)) • VStar + (0 : ℝ) • (X (uAt r)).1 +
          (0 : ℝ) • (X (uAt (r + 1))).1 := by module
      have h2 : S_r = (1 - C.ρ_in / 2 - (0 : ℝ)) • VStar + (C.ρ_in / 2) • (X (uAt r)).1 +
          (0 : ℝ) • (X (uAt (r + 1))).1 := by
        rw [hSr_eq]; dsimp only [S_pt]; module
      have h3 : B_r = (1 - (0 : ℝ) - lam (uAt (r + 1))) • VStar + (0 : ℝ) • (X (uAt r)).1 +
          (lam (uAt (r + 1))) • (X (uAt (r + 1))).1 := by
        rw [hBr_eq]; dsimp only [spokePt]; rw [hspoke_r1_eq]; dsimp only [VStar]; module
      have hdet := (congr (congr (congrArg det2XY h1) h2) h3).trans
        (det2XY_affine_comb VStar (X (uAt r)).1 (X (uAt (r + 1))).1
          0 0 (C.ρ_in / 2) 0 0 (lam (uAt (r + 1))))
      rw [hdet0] at hdet
      have hne : ((C.ρ_in / 2 - 0) * (lam (uAt (r + 1)) - 0) - (0 - 0) * (0 - 0)) *
          det2XY VStar (X (uAt r)).1 (X (uAt (r + 1))).1 ≠ 0 :=
        mul_ne_zero (by nlinarith) (det2XY_star_ne_zero (hSecAdj r (by omega)))
      exact hne hdet.symm
    · have hrm1 : r = m - 1 := by omega
      have hBr_eq : B_r = Z_out_t j' := by dsimp only [B_r]; rw [if_neg hr1]
      rcases hOn_Zout_j' with ⟨_, _, _, _, hZeq⟩
      set c_u := ((C.ρ_in - lam (uAt (m - 1))) / (1 - lam (uAt (m - 1)))) * (1 - γOut) +
        ((1 - C.ρ_in) * lam (uAt (m - 1))) / (1 - lam (uAt (m - 1)))
      set c_out := ((C.ρ_in - lam (uAt (m - 1))) / (1 - lam (uAt (m - 1)))) * γOut
      have h1c : 1 - C.ρ_in = 1 - c_u - c_out := by linarith [hsumZ_out]
      have h1 : VStar = (1 - (0 : ℝ) - (0 : ℝ)) • VStar + (0 : ℝ) • (X (uAt (m - 1))).1 +
          (0 : ℝ) • (X vOut).1 := by module
      have h2 : S_r = (1 - C.ρ_in / 2 - (0 : ℝ)) • VStar + (C.ρ_in / 2) • (X (uAt (m - 1))).1 +
          (0 : ℝ) • (X vOut).1 := by
        rw [hSr_eq, hrm1]; dsimp only [S_pt]; module
      have h3 : B_r = (1 - c_u - c_out) • VStar + c_u • (X (uAt (m - 1))).1 +
          c_out • (X vOut).1 := by
        rw [hBr_eq, hZeq, h1c]
      have hdet := (congr (congr (congrArg det2XY h1) h2) h3).trans
        (det2XY_affine_comb VStar (X (uAt (m - 1))).1 (X vOut).1
          0 0 (C.ρ_in / 2) 0 c_u c_out)
      rw [hdet0] at hdet
      have hne : ((C.ρ_in / 2 - 0) * (c_out - 0) - (0 - 0) * (c_u - 0)) *
          det2XY VStar (X (uAt (m - 1))).1 (X vOut).1 ≠ 0 :=
        mul_ne_zero (by nlinarith) (det2XY_star_ne_zero hTriOut)
      exact hne hdet.symm

  
  have hOuterDisj : ∀ p : Fin k,
      Disjoint (segment ℝ (Q_in_t p) (W_in_t p)) Δ₁ ∧
      Disjoint (segment ℝ (Q_in_t p) (W_in_t p)) Δ₂ ∧
      Disjoint (segment ℝ (W_out_t p) (Q_out_t p)) Δ₁ ∧
      Disjoint (segment ℝ (W_out_t p) (Q_out_t p)) Δ₂ := by
    intro p
    obtain ⟨hp_len, _, _⟩ := hRuns p
    obtain ⟨_, vIn_p, vOut_p, γIn_p, γOut_p, hγIn_p, hγOut_p, hQIn_p, hQOut_p,
      _, _, _, _, hTriIn_p, hTriOut_p⟩ := hStarSec p
    let u0_p := (runs p).getD 0 0
    let uLast_p := (runs p).getD ((runs p).length - 1) 0
    change Q_in_t p = (1 - γIn_p) • (X u0_p).1 + γIn_p • (X vIn_p).1 at hQIn_p
    change Q_out_t p = (1 - γOut_p) • (X uLast_p).1 + γOut_p • (X vOut_p).1 at hQOut_p
    change StarTri vIn_p u0_p at hTriIn_p
    change StarTri uLast_p vOut_p at hTriOut_p
    obtain ⟨⟨hlam0_p_pos, hlam0_p_lt⟩, _⟩ := hSpokes p u0_p (getD_mem_nat (runs p) 0 (by omega))
    obtain ⟨⟨hlamL_p_pos, hlamL_p_lt⟩, _⟩ :=
      hSpokes p uLast_p (getD_mem_nat (runs p) ((runs p).length - 1) (by omega))
    obtain ⟨_, _, _, hOn_Win_p⟩ :=
      collar_in_weights hlam0_p_pos (by linarith) hρ_out_lt_one hγIn_p hQIn_p
    obtain ⟨_, _, _, hOn_Wout_p⟩ :=
      collar_out_weights hlamL_p_pos (by linarith) hρ_out_lt_one hγOut_p hQOut_p
    change OnStar vIn_p u0_p (1 - C.ρ_out) _ _ (W_in_t p) at hOn_Win_p
    change OnStar uLast_p vOut_p (1 - C.ρ_out) _ _ (W_out_t p) at hOn_Wout_p
    have hOn_Qin_p : OnStar vIn_p u0_p 0 γIn_p (1 - γIn_p) (Q_in_t p) := by
      refine ⟨le_rfl, le_of_lt hγIn_p.1, by linarith [hγIn_p.2], by ring, ?_⟩
      rw [hQIn_p]; module
    have hOn_Qout_p : OnStar uLast_p vOut_p 0 (1 - γOut_p) γOut_p (Q_out_t p) := by
      refine ⟨le_rfl, by linarith [hγOut_p.2], le_of_lt hγOut_p.1, by ring, ?_⟩
      rw [hQOut_p]; module
    have outer_in_disj : ∀ {a_d b_d : ℕ} {H : Set R3},
        StarTri a_d b_d →
        (∀ z ∈ H, ∃ d₀ d₁ d₂ : ℝ, OnStar a_d b_d d₀ d₁ d₂ z ∧ 1 - C.ρ_in ≤ d₀) →
        Disjoint (segment ℝ (Q_in_t p) (W_in_t p)) H := by
      intro a_d b_d H hSt_d hH
      rw [Set.disjoint_left]
      intro x hxSeg hxH
      obtain ⟨s, ⟨hs0, hs1⟩, hxs⟩ := mem_seg_icc hxSeg
      obtain ⟨d₀, d₁, d₂, hz, hd₀⟩ := hH x hxH
      have hOnX := onStar_seg hOn_Qin_p hOn_Win_p ⟨hs0, hs1⟩
      rw [hxs] at hOnX
      have hv0 := star_weight_v0 hTriIn_p hOnX hSt_d hz rfl
      nlinarith
    have outer_out_disj : ∀ {a_d b_d : ℕ} {H : Set R3},
        StarTri a_d b_d →
        (∀ z ∈ H, ∃ d₀ d₁ d₂ : ℝ, OnStar a_d b_d d₀ d₁ d₂ z ∧ 1 - C.ρ_in ≤ d₀) →
        Disjoint (segment ℝ (W_out_t p) (Q_out_t p)) H := by
      intro a_d b_d H hSt_d hH
      rw [Set.disjoint_left]
      intro x hxSeg hxH
      obtain ⟨s, ⟨hs0, hs1⟩, hxs⟩ := mem_seg_icc hxSeg
      obtain ⟨d₀, d₁, d₂, hz, hd₀⟩ := hH x hxH
      have hOnX := onStar_seg hOn_Wout_p hOn_Qout_p ⟨hs0, hs1⟩
      rw [hxs] at hOnX
      have hv0 := star_weight_v0 hTriOut_p hOnX hSt_d hz rfl
      nlinarith
    have hH1 : ∀ z ∈ Δ₁, ∃ d₀ d₁ d₂ : ℝ, OnStar a₁ b₁ d₀ d₁ d₂ z ∧ 1 - C.ρ_in ≤ d₀ :=
      fun z hz => let ⟨d₀, d₁, d₂, h1, h2, _⟩ := hΔ₁_star z hz; ⟨d₀, d₁, d₂, h1, h2⟩
    have hH2 : ∀ z ∈ Δ₂, ∃ d₀ d₁ d₂ : ℝ, OnStar a₂ b₂ d₀ d₁ d₂ z ∧ 1 - C.ρ_in ≤ d₀ :=
      fun z hz => let ⟨d₀, d₁, d₂, h1, h2, _⟩ := hΔ₂_star z hz; ⟨d₀, d₁, d₂, h1, h2⟩
    exact ⟨outer_in_disj hSt_Δ₁ hH1, outer_in_disj hSt_Δ₂ hH2,
           outer_out_disj hSt_Δ₁ hH1, outer_out_disj hSt_Δ₂ hH2⟩

  
  have hOtherInnerDisj : ∀ p : Fin k, p ≠ j' →
      Disjoint (segment ℝ (W_in_t p) (Z_in_t p)) Δ₁ ∧
      Disjoint (segment ℝ (W_in_t p) (Z_in_t p)) Δ₂ ∧
      Disjoint (segment ℝ (Z_out_t p) (W_out_t p)) Δ₁ ∧
      Disjoint (segment ℝ (Z_out_t p) (W_out_t p)) Δ₂ := by
    intro p hp
    obtain ⟨hp_len, _, _⟩ := hRuns p
    obtain ⟨_, vIn_p, vOut_p, γIn_p, γOut_p, hγIn_p, hγOut_p, hQIn_p, hQOut_p,
      _, _, _, _, hTriIn_p, hTriOut_p⟩ := hStarSec p
    let u0_p := (runs p).getD 0 0
    let uLast_p := (runs p).getD ((runs p).length - 1) 0
    change Q_in_t p = (1 - γIn_p) • (X u0_p).1 + γIn_p • (X vIn_p).1 at hQIn_p
    change Q_out_t p = (1 - γOut_p) • (X uLast_p).1 + γOut_p • (X vOut_p).1 at hQOut_p
    change StarTri vIn_p u0_p at hTriIn_p
    change StarTri uLast_p vOut_p at hTriOut_p
    have hu0_p_mem : u0_p ∈ runs p := getD_mem_nat (runs p) 0 (by omega)
    have huL_p_mem : uLast_p ∈ runs p :=
      getD_mem_nat (runs p) ((runs p).length - 1) (by omega)
    obtain ⟨⟨hlam0_p_pos, hlam0_p_lt⟩, _⟩ := hSpokes p u0_p hu0_p_mem
    obtain ⟨⟨hlamL_p_pos, hlamL_p_lt⟩, _⟩ := hSpokes p uLast_p huL_p_mem
    obtain ⟨_, hcu0W_p, _, hOn_Win_p⟩ :=
      collar_in_weights hlam0_p_pos (by linarith) hρ_out_lt_one hγIn_p hQIn_p
    obtain ⟨_, hcu0Z_p, _, hOn_Zin_p⟩ :=
      collar_in_weights hlam0_p_pos (by linarith) hρ_in_lt_one hγIn_p hQIn_p
    obtain ⟨hcuLW_p, _, _, hOn_Wout_p⟩ :=
      collar_out_weights hlamL_p_pos (by linarith) hρ_out_lt_one hγOut_p hQOut_p
    obtain ⟨hcuLZ_p, _, _, hOn_Zout_p⟩ :=
      collar_out_weights hlamL_p_pos (by linarith) hρ_in_lt_one hγOut_p hQOut_p
    change OnStar vIn_p u0_p (1 - C.ρ_out) _ _ (W_in_t p) at hOn_Win_p
    change OnStar vIn_p u0_p (1 - C.ρ_in) _ _ (Z_in_t p) at hOn_Zin_p
    change OnStar uLast_p vOut_p (1 - C.ρ_out) _ _ (W_out_t p) at hOn_Wout_p
    change OnStar uLast_p vOut_p (1 - C.ρ_in) _ _ (Z_out_t p) at hOn_Zout_p
    obtain ⟨hu0_d1, hu0_d2⟩ := other_not_in_ears p hp u0_p hu0_p_mem
    obtain ⟨huL_d1, huL_d2⟩ := other_not_in_ears p hp uLast_p huL_p_mem
    have in_leg_disj : ∀ {a_d b_d : ℕ} {H : Set R3},
        StarTri a_d b_d → (∀ z ∈ H, ∃ d₀ d₁ d₂ : ℝ, OnStar a_d b_d d₀ d₁ d₂ z) →
        u0_p ≠ a_d → u0_p ≠ b_d → Disjoint (segment ℝ (W_in_t p) (Z_in_t p)) H := by
      intro a_d b_d H hSt_d hH ha hb
      rw [Set.disjoint_left]
      intro x hxSeg hxH
      obtain ⟨s, ⟨hs0, hs1⟩, hxs⟩ := mem_seg_icc hxSeg
      obtain ⟨d₀, d₁, d₂, hz⟩ := hH x hxH
      have hOnX := onStar_seg hOn_Win_p hOn_Zin_p ⟨hs0, hs1⟩
      rw [hxs] at hOnX
      have hpin := star_pin_right hTriIn_p hOnX hSt_d hz rfl ha hb
      exact pos_comb_ne_zero hs0 hs1 hcu0W_p hcu0Z_p hpin
    have out_leg_disj : ∀ {a_d b_d : ℕ} {H : Set R3},
        StarTri a_d b_d → (∀ z ∈ H, ∃ d₀ d₁ d₂ : ℝ, OnStar a_d b_d d₀ d₁ d₂ z) →
        uLast_p ≠ a_d → uLast_p ≠ b_d → Disjoint (segment ℝ (Z_out_t p) (W_out_t p)) H := by
      intro a_d b_d H hSt_d hH ha hb
      rw [Set.disjoint_left]
      intro x hxSeg hxH
      obtain ⟨s, ⟨hs0, hs1⟩, hxs⟩ := mem_seg_icc hxSeg
      obtain ⟨d₀, d₁, d₂, hz⟩ := hH x hxH
      have hOnX := onStar_seg hOn_Zout_p hOn_Wout_p ⟨hs0, hs1⟩
      rw [hxs] at hOnX
      have hpin := star_pin_left hTriOut_p hOnX hSt_d hz rfl ha hb
      exact pos_comb_ne_zero hs0 hs1 hcuLZ_p hcuLW_p hpin
    exact ⟨in_leg_disj hSt_Δ₁ hΔ₁_on hu0_d1.1 hu0_d1.2,
           in_leg_disj hSt_Δ₂ hΔ₂_on hu0_d2.1 hu0_d2.2,
           out_leg_disj hSt_Δ₁ hΔ₁_on huL_d1.1 huL_d1.2,
           out_leg_disj hSt_Δ₂ hΔ₂_on huL_d2.1 huL_d2.2⟩

  
  have hActInΔ₁ : segment ℝ (W_in_t j') (Z_in_t j') ∩ Δ₁ ⊆ segment ℝ A_r q_r := by
    intro x ⟨hxSeg, hxΔ₁⟩
    obtain ⟨s, ⟨hs0, hs1⟩, hxs⟩ := mem_seg_icc hxSeg
    obtain ⟨d₀, d₁, d₂, hz, hd₀_ge, hd₀_gt, hz_eq⟩ := hΔ₁_star x hxΔ₁
    have hOnX := onStar_seg hOn_Win_j' hOn_Zin_j' ⟨hs0, hs1⟩
    rw [hxs] at hOnX
    have hv0 := star_weight_v0 hTriIn hOnX hSt_Δ₁ hz rfl
    by_cases hr0 : r = 0
    · have hs_eq : s = 1 := by nlinarith
      have hx_eq : x = A_r := by
        rw [← hxs, hs_eq]
        dsimp only [A_r]; rw [if_pos hr0]; simp
      rw [hx_eq]
      exact left_mem_segment ℝ A_r q_r
    · have hgt := hd₀_gt hr0
      nlinarith

  have hActInΔ₂ : Disjoint (segment ℝ (W_in_t j') (Z_in_t j')) Δ₂ := by
    rw [Set.disjoint_left]
    intro x hxSeg hxΔ₂
    obtain ⟨s, ⟨hs0, hs1⟩, hxs⟩ := mem_seg_icc hxSeg
    obtain ⟨d₀, d₁, d₂, hz, hd₀_ge, hd₀_gt, hz_eq⟩ := hΔ₂_star x hxΔ₂
    have hOnX := onStar_seg hOn_Win_j' hOn_Zin_j' ⟨hs0, hs1⟩
    rw [hxs] at hOnX
    have hv0 := star_weight_v0 hTriIn hOnX hSt_Δ₂ hz rfl
    by_cases hr1 : r + 1 < m
    · have hgt := hd₀_gt hr1
      nlinarith
    · have hs_eq : s = 1 := by nlinarith
      have hd_le : d₀ ≤ 1 - C.ρ_in := by nlinarith
      have hx_zout : x = Z_out_t j' := hz_eq hr1 hd_le
      have hx_zin : x = Z_in_t j' := by rw [← hxs, hs_eq]; simp
      exact hZin_ne_Zout (hx_zin.symm.trans hx_zout)

  have hActOutΔ₁ : Disjoint (segment ℝ (Z_out_t j') (W_out_t j')) Δ₁ := by
    rw [Set.disjoint_left]
    intro x hxSeg hxΔ₁
    obtain ⟨s, ⟨hs0, hs1⟩, hxs⟩ := mem_seg_icc hxSeg
    obtain ⟨d₀, d₁, d₂, hz, hd₀_ge, hd₀_gt, hz_eq⟩ := hΔ₁_star x hxΔ₁
    have hOnX := onStar_seg hOn_Zout_j' hOn_Wout_j' ⟨hs0, hs1⟩
    rw [hxs] at hOnX
    have hv0 := star_weight_v0 hTriOut hOnX hSt_Δ₁ hz rfl
    by_cases hr0 : r = 0
    · have hs_eq : s = 0 := by nlinarith
      have hd_le : d₀ ≤ 1 - C.ρ_in := by nlinarith
      have hx_zin : x = Z_in_t j' := hz_eq hr0 hd_le
      have hx_zout : x = Z_out_t j' := by rw [← hxs, hs_eq]; simp
      exact hZin_ne_Zout (hx_zin.symm.trans hx_zout)
    · have hgt := hd₀_gt hr0
      nlinarith

  have hActOutΔ₂ : if r + 1 < m then Disjoint (segment ℝ (Z_out_t j') (W_out_t j')) Δ₂
      else segment ℝ (Z_out_t j') (W_out_t j') ∩ Δ₂ ⊆ {B_r} := by
    split_ifs with hr1
    · rw [Set.disjoint_left]
      intro x hxSeg hxΔ₂
      obtain ⟨s, ⟨hs0, hs1⟩, hxs⟩ := mem_seg_icc hxSeg
      obtain ⟨d₀, d₁, d₂, hz, _, hd₀_gt, _⟩ := hΔ₂_star x hxΔ₂
      have hOnX := onStar_seg hOn_Zout_j' hOn_Wout_j' ⟨hs0, hs1⟩
      rw [hxs] at hOnX
      have hv0 := star_weight_v0 hTriOut hOnX hSt_Δ₂ hz rfl
      have hgt := hd₀_gt hr1
      nlinarith
    · intro x ⟨hxSeg, hxΔ₂⟩
      obtain ⟨s, ⟨hs0, hs1⟩, hxs⟩ := mem_seg_icc hxSeg
      obtain ⟨d₀, d₁, d₂, hz, hd₀_ge, _, _⟩ := hΔ₂_star x hxΔ₂
      have hOnX := onStar_seg hOn_Zout_j' hOn_Wout_j' ⟨hs0, hs1⟩
      rw [hxs] at hOnX
      have hv0 := star_weight_v0 hTriOut hOnX hSt_Δ₂ hz rfl
      have hs_eq : s = 0 := by nlinarith
      rw [Set.mem_singleton_iff, ← hxs, hs_eq]
      dsimp only [B_r]; rw [if_neg hr1]; simp

  
  have hOtherChordsDisj : ∀ p : Fin k, p ≠ j' → ∀ ch_p : List R3,
      (ch_p = spokes_t p ∨ ch_p = targetChords p) →
      let full_p := [Z_in_t p] ++ ch_p ++ [Z_out_t p]
      ∀ a : ℕ, a + 1 < full_p.length →
        Disjoint (segment ℝ (full_p.getD a 0) (full_p.getD (a + 1) 0)) Δ₁ ∧
        Disjoint (segment ℝ (full_p.getD a 0) (full_p.getD (a + 1) 0)) Δ₂ := by
    intro p hp ch_p hch full_p a ha
    obtain ⟨hp_len, _, _⟩ := hRuns p
    obtain ⟨hSecAdj_p, vIn_p, vOut_p, γIn_p, γOut_p, hγIn_p, hγOut_p, hQIn_p, hQOut_p,
      _, _, _, _, hTriIn_p, hTriOut_p⟩ := hStarSec p
    let m_p := (runs p).length
    let u_p := fun b : ℕ => (runs p).getD b 0
    change Q_in_t p = (1 - γIn_p) • (X (u_p 0)).1 + γIn_p • (X vIn_p).1 at hQIn_p
    change Q_out_t p = (1 - γOut_p) • (X (u_p (m_p - 1))).1 + γOut_p • (X vOut_p).1 at hQOut_p
    change StarTri vIn_p (u_p 0) at hTriIn_p
    change StarTri (u_p (m_p - 1)) vOut_p at hTriOut_p
    have hch_len : ch_p.length = m_p := by
      rcases hch with rfl | rfl <;> simp [spokes_t, targetChords, m_p]
    have hch_ray : ∀ b < m_p, RayPt (u_p b) (ch_p.getD b 0) := by
      intro b hb
      have hub_mem : u_p b ∈ runs p := getD_mem_nat (runs p) b hb
      rcases hch with rfl | rfl
      · rw [getD_map_nat spokePt (runs p) b hb]
        exact rayPt_spoke p (u_p b) hub_mem
      · rw [getD_map_nat S_pt (runs p) b hb]
        exact rayPt_S (u_p b)
    have hfull_len : full_p.length = m_p + 2 := by
      dsimp only [full_p]; simp [hch_len]
    have hfp_0 : full_p.getD 0 0 = Z_in_t p := by
      dsimp only [full_p]
      rw [getD_append_left ([Z_in_t p] ++ ch_p) [Z_out_t p] 0 (by simp [hch_len]),
          getD_append_left [Z_in_t p] ch_p 0 (by simp)]
      rfl
    have hfp_mid : ∀ i : ℕ, 1 ≤ i → i ≤ m_p → full_p.getD i 0 = ch_p.getD (i - 1) 0 := by
      intro i hi1 him
      dsimp only [full_p]
      rw [getD_append_left ([Z_in_t p] ++ ch_p) [Z_out_t p] i (by simp [hch_len]; omega),
          getD_append_right [Z_in_t p] ch_p i (by simp; omega) (by simp [hch_len]; omega)]
      rfl
    have hfp_last : full_p.getD (m_p + 1) 0 = Z_out_t p := by
      dsimp only [full_p]
      rw [getD_append_right ([Z_in_t p] ++ ch_p) [Z_out_t p] (m_p + 1)
        (by simp [hch_len]) (by simp [hch_len])]
      have hidx : m_p + 1 - ([Z_in_t p] ++ ch_p).length = 0 := by simp [hch_len]
      rw [hidx]; rfl
    obtain ⟨⟨hlam0_p_pos, hlam0_p_lt⟩, _⟩ :=
      hSpokes p (u_p 0) (getD_mem_nat (runs p) 0 (by omega))
    obtain ⟨⟨hlamL_p_pos, hlamL_p_lt⟩, _⟩ :=
      hSpokes p (u_p (m_p - 1)) (getD_mem_nat (runs p) (m_p - 1) (by omega))
    obtain ⟨hcinZ_p, hcu0Z_p, _, hOn_Zin_p⟩ :=
      collar_in_weights hlam0_p_pos (by linarith) hρ_in_lt_one hγIn_p hQIn_p
    obtain ⟨hcuLZ_p, hcoutZ_p, _, hOn_Zout_p⟩ :=
      collar_out_weights hlamL_p_pos (by linarith) hρ_in_lt_one hγOut_p hQOut_p
    have hInCol_p : InCollarOn vIn_p (u_p 0) (Z_in_t p) :=
      ⟨1 - C.ρ_in, _, _, by linarith, hcinZ_p, hcu0Z_p, hOn_Zin_p⟩
    have hOutCol_p : OutCollarOn (u_p (m_p - 1)) vOut_p (Z_out_t p) :=
      ⟨1 - C.ρ_in, _, _, by linarith, hcuLZ_p, hcoutZ_p, hOn_Zout_p⟩
    by_cases ha0 : a = 0
    · subst ha0
      rw [hfp_0, hfp_mid 1 le_rfl hp_len]
      obtain ⟨hd1, hd2⟩ :=
        other_not_in_ears p hp (u_p 0) (getD_mem_nat (runs p) 0 (by omega))
      exact ⟨seg_zin_disj hTriIn_p hInCol_p (hch_ray 0 (by omega)) hSt_Δ₁ hΔ₁_on hd1.1 hd1.2,
             seg_zin_disj hTriIn_p hInCol_p (hch_ray 0 (by omega)) hSt_Δ₂ hΔ₂_on hd2.1 hd2.2⟩
    · by_cases ha_lt : a < m_p
      · rw [hfp_mid a (by omega) (by omega), hfp_mid (a + 1) (by omega) (by omega)]
        have hsub : a - 1 + 1 = a := by omega
        have hSt_seg : StarTri (u_p (a - 1)) (u_p a) := by
          have h := hSecAdj_p (a - 1) (by omega)
          rwa [hsub] at h
        obtain ⟨hd1_L, hd2_L⟩ :=
          other_not_in_ears p hp (u_p (a - 1)) (getD_mem_nat (runs p) (a - 1) (by omega))
        obtain ⟨hd1_R, hd2_R⟩ :=
          other_not_in_ears p hp (u_p a) (getD_mem_nat (runs p) a ha_lt)
        exact ⟨seg_ray_disj hSt_seg (hch_ray (a - 1) (by omega)) (hch_ray a ha_lt)
                hSt_Δ₁ hΔ₁_on hd1_L.1 hd1_L.2 hd1_R.1 hd1_R.2,
               seg_ray_disj hSt_seg (hch_ray (a - 1) (by omega)) (hch_ray a ha_lt)
                hSt_Δ₂ hΔ₂_on hd2_L.1 hd2_L.2 hd2_R.1 hd2_R.2⟩
      · have ha_eq : a = m_p := by omega
        subst ha_eq
        rw [hfp_mid m_p hp_len le_rfl, hfp_last]
        obtain ⟨hd1, hd2⟩ := other_not_in_ears p hp (u_p (m_p - 1))
          (getD_mem_nat (runs p) (m_p - 1) (by omega))
        exact ⟨seg_zout_disj hTriOut_p (hch_ray (m_p - 1) (by omega)) hOutCol_p
                hSt_Δ₁ hΔ₁_on hd1.1 hd1.2,
               seg_zout_disj hTriOut_p (hch_ray (m_p - 1) (by omega)) hOutCol_p
                hSt_Δ₂ hΔ₂_on hd2.1 hd2.2⟩

  
  have hlen_tr : ((targetChords j').take r).length = r := by
    simp [hlen_targets]; omega
  have hlen_tr1 : ((targetChords j').take (r + 1)).length = r + 1 := by
    simp [hlen_targets]; omega
  have hlen_dr : ((spokes_t j').drop r).length = m - r := by
    simp [hlen_spokes]

  have hpre_0 : full_pre.getD 0 0 = Z_in_t j' := by
    dsimp only [full_pre]
    rw [getD_append_left ([Z_in_t j'] ++ (targetChords j').take r ++ (spokes_t j').drop r)
          [Z_out_t j'] 0 (by simp [hlen_tr, hlen_dr]),
        getD_append_left ([Z_in_t j'] ++ (targetChords j').take r)
          ((spokes_t j').drop r) 0 (by simp [hlen_tr]),
        getD_append_left [Z_in_t j'] ((targetChords j').take r) 0 (by simp)]
    rfl

  have hpre_targ : ∀ i : ℕ, 1 ≤ i → i ≤ r → full_pre.getD i 0 = S_pt (uAt (i - 1)) := by
    intro i hi1 hir
    dsimp only [full_pre]
    rw [getD_append_left ([Z_in_t j'] ++ (targetChords j').take r ++ (spokes_t j').drop r)
          [Z_out_t j'] i (by simp [hlen_tr, hlen_dr]; omega),
        getD_append_left ([Z_in_t j'] ++ (targetChords j').take r)
          ((spokes_t j').drop r) i (by simp [hlen_tr]; omega),
        getD_append_right [Z_in_t j'] ((targetChords j').take r) i
          (by simp; omega) (by simp [hlen_tr]; omega),
        List.length_singleton,
        getD_take (targetChords j') r (i - 1) (by omega) (by omega),
        htarget_at (i - 1) (by omega)]

  have hpre_spoke : ∀ i : ℕ, r + 1 ≤ i → i ≤ m → full_pre.getD i 0 = spokePt (uAt (i - 1)) := by
    intro i hi1 him
    dsimp only [full_pre]
    rw [getD_append_left ([Z_in_t j'] ++ (targetChords j').take r ++ (spokes_t j').drop r)
          [Z_out_t j'] i (by simp [hlen_tr, hlen_dr]; omega),
        getD_append_right ([Z_in_t j'] ++ (targetChords j').take r)
          ((spokes_t j').drop r) i (by simp [hlen_tr]; omega)
          (by simp [hlen_tr, hlen_dr]; omega)]
    have hidx1 : ([Z_in_t j'] ++ (targetChords j').take r).length = r + 1 := by
      simp [hlen_tr]
    rw [hidx1, getD_drop (spokes_t j') r (i - (r + 1)) (by rw [hlen_spokes]; omega)]
    have hidx2 : r + (i - (r + 1)) = i - 1 := by omega
    rw [hidx2, hspoke_at (i - 1) (by omega)]

  have hpre_last : full_pre.getD (m + 1) 0 = Z_out_t j' := by
    dsimp only [full_pre]
    rw [getD_append_right ([Z_in_t j'] ++ (targetChords j').take r ++ (spokes_t j').drop r)
          [Z_out_t j'] (m + 1) (by simp [hlen_tr, hlen_dr]; omega)
          (by simp [hlen_tr, hlen_dr]; omega)]
    have hidx : m + 1 - ([Z_in_t j'] ++ (targetChords j').take r ++ (spokes_t j').drop r).length = 0 := by
      simp [hlen_tr, hlen_dr]; omega
    rw [hidx]; rfl

  have hpre_Ar : full_pre.getD r 0 = A_r := by
    dsimp only [A_r]
    split_ifs with hr0
    · rw [hr0]; exact hpre_0
    · rw [hpre_targ r (by omega) le_rfl, htarget_at (r - 1) (by omega)]

  have hpre_qr : full_pre.getD (r + 1) 0 = q_r := by
    rw [hpre_spoke (r + 1) le_rfl (by omega), hqr_eq]
    rfl

  have hmid_0 : full_mid.getD 0 0 = Z_in_t j' := by
    dsimp only [full_mid]
    rw [getD_append_left ([Z_in_t j'] ++ (targetChords j').take (r + 1) ++ (spokes_t j').drop r)
          [Z_out_t j'] 0 (by simp [hlen_tr1, hlen_dr]),
        getD_append_left ([Z_in_t j'] ++ (targetChords j').take (r + 1))
          ((spokes_t j').drop r) 0 (by simp [hlen_tr1]),
        getD_append_left [Z_in_t j'] ((targetChords j').take (r + 1)) 0 (by simp)]
    rfl

  have hmid_targ : ∀ i : ℕ, 1 ≤ i → i ≤ r + 1 → full_mid.getD i 0 = S_pt (uAt (i - 1)) := by
    intro i hi1 hir
    dsimp only [full_mid]
    rw [getD_append_left ([Z_in_t j'] ++ (targetChords j').take (r + 1) ++ (spokes_t j').drop r)
          [Z_out_t j'] i (by simp [hlen_tr1, hlen_dr]; omega),
        getD_append_left ([Z_in_t j'] ++ (targetChords j').take (r + 1))
          ((spokes_t j').drop r) i (by simp [hlen_tr1]; omega),
        getD_append_right [Z_in_t j'] ((targetChords j').take (r + 1)) i
          (by simp; omega) (by simp [hlen_tr1]; omega),
        List.length_singleton,
        getD_take (targetChords j') (r + 1) (i - 1) (by omega) (by omega),
        htarget_at (i - 1) (by omega)]

  have hmid_spoke : ∀ i : ℕ, r + 2 ≤ i → i ≤ m + 1 → full_mid.getD i 0 = spokePt (uAt (i - 2)) := by
    intro i hi1 him
    dsimp only [full_mid]
    rw [getD_append_left ([Z_in_t j'] ++ (targetChords j').take (r + 1) ++ (spokes_t j').drop r)
          [Z_out_t j'] i (by simp [hlen_tr1, hlen_dr]; omega),
        getD_append_right ([Z_in_t j'] ++ (targetChords j').take (r + 1))
          ((spokes_t j').drop r) i (by simp [hlen_tr1]; omega)
          (by simp [hlen_tr1, hlen_dr]; omega)]
    have hidx1 : ([Z_in_t j'] ++ (targetChords j').take (r + 1)).length = r + 2 := by
      simp [hlen_tr1]
    rw [hidx1, getD_drop (spokes_t j') r (i - (r + 2)) (by rw [hlen_spokes]; omega)]
    have hidx2 : r + (i - (r + 2)) = i - 2 := by omega
    rw [hidx2, hspoke_at (i - 2) (by omega)]

  have hmid_last : full_mid.getD (m + 2) 0 = Z_out_t j' := by
    dsimp only [full_mid]
    rw [getD_append_right ([Z_in_t j'] ++ (targetChords j').take (r + 1) ++ (spokes_t j').drop r)
          [Z_out_t j'] (m + 2) (by simp [hlen_tr1, hlen_dr]; omega)
          (by simp [hlen_tr1, hlen_dr]; omega)]
    have hidx : m + 2 - ([Z_in_t j'] ++ (targetChords j').take (r + 1) ++ (spokes_t j').drop r).length = 0 := by
      simp [hlen_tr1, hlen_dr]; omega
    rw [hidx]; rfl

  
  have hPreΔ₁ : ∀ a : ℕ, a < m + 1 →
      segment ℝ (full_pre.getD a 0) (full_pre.getD (a + 1) 0) ∩ Δ₁ ⊆ segment ℝ A_r q_r := by
    intro a ha
    have disj_sub : ∀ {S : Set R3}, Disjoint S Δ₁ → S ∩ Δ₁ ⊆ segment ℝ A_r q_r := by
      intro S hD x ⟨hxS, hxΔ⟩
      exact False.elim (Set.disjoint_left.mp hD hxS hxΔ)
    by_cases har : a = r
    · subst har
      rw [hpre_Ar, hpre_qr]
      exact Set.inter_subset_left
    · by_cases ha1r : a + 1 = r
      · have hr_pos : 1 ≤ r := by omega
        have ha1_eq : a₁ = uAt (r - 1) := by dsimp only [a₁]; rw [if_neg (by omega)]
        by_cases ha0 : a = 0
        · have hr1 : r = 1 := by omega
          rw [ha0, hpre_0, hpre_targ 1 le_rfl (by omega)]
          have hvin_ne_a1 : vIn ≠ a₁ := by
            rw [ha1_eq]; exact fun h => (hOtherNotInRuns j').1 (h ▸ huAt_mem (r - 1) (by omega))
          have hvin_ne_b1 : vIn ≠ b₁ :=
            fun h => (hOtherNotInRuns j').1 (h ▸ huAt_mem r hr)
          have hsub := seg_zin_pin_right hTriIn hInCol_j' (rayPt_S (uAt 0))
            hSt_Δ₁ hΔ₁_on hvin_ne_a1 hvin_ne_b1
          intro x hx
          have hx_eq : x = S_pt (uAt 0) := Set.mem_singleton_iff.mp (hsub hx)
          have hAr_eq : A_r = S_pt (uAt 0) := by
            dsimp only [A_r]; rw [if_neg (by omega), hr1]; exact htarget_at 0 (by omega)
          rw [hx_eq, ← hAr_eq]
          exact left_mem_segment ℝ A_r q_r
        · rw [hpre_targ a (by omega) (by omega), hpre_targ (a + 1) (by omega) (by omega)]
          have hsub_a : a - 1 + 1 = a := by omega
          have hSt_seg : StarTri (uAt (a - 1)) (uAt a) := by
            have h := hSecAdj (a - 1) (by omega)
            rwa [hsub_a] at h
          have hu_ne_a1 : uAt (a - 1) ≠ a₁ := by
            rw [ha1_eq]; exact huAt_ne (a - 1) (r - 1) (by omega) (by omega) (by omega)
          have hu_ne_b1 : uAt (a - 1) ≠ b₁ :=
            huAt_ne (a - 1) r (by omega) hr (by omega)
          have hsub := seg_ray_pin_right hSt_seg (rayPt_S (uAt (a - 1))) (rayPt_S (uAt a))
            hSt_Δ₁ hΔ₁_on hu_ne_a1 hu_ne_b1
          intro x hx
          have hx_eq : x = S_pt (uAt a) := Set.mem_singleton_iff.mp (hsub hx)
          have hAr_eq : A_r = S_pt (uAt a) := by
            dsimp only [A_r]; rw [if_neg (by omega)]
            have har1 : r - 1 = a := by omega
            rw [har1, htarget_at a (by omega)]
          rw [hx_eq, ← hAr_eq]
          exact left_mem_segment ℝ A_r q_r
      · by_cases har1 : a = r + 1
        · subst har1
          by_cases hr1_lt : r + 1 < m
          · rw [hpre_qr, hpre_spoke (r + 2) (by omega) (by omega)]
            have hidx : r + 2 - 1 = r + 1 := by omega
            rw [hidx, hqr_eq]
            have hu_ne_a1 : uAt (r + 1) ≠ a₁ := by
              dsimp only [a₁]
              split_ifs with hr0
              · exact fun h => (hOtherNotInRuns j').1 (h ▸ huAt_mem (r + 1) hr1_lt)
              · exact huAt_ne (r + 1) (r - 1) hr1_lt (by omega) (by omega)
            have hu_ne_b1 : uAt (r + 1) ≠ b₁ := huAt_ne (r + 1) r hr1_lt hr (by omega)
            have hsub := seg_ray_pin_left (hSecAdj r (by omega))
              (rayPt_spoke j' (uAt r) (huAt_mem r hr))
              (rayPt_spoke j' (uAt (r + 1)) (huAt_mem (r + 1) hr1_lt))
              hSt_Δ₁ hΔ₁_on hu_ne_a1 hu_ne_b1
            intro x hx
            have hx_eq : x = spokePt (uAt r) := Set.mem_singleton_iff.mp (hsub hx)
            rw [hx_eq, ← hqr_eq]
            exact right_mem_segment ℝ A_r q_r
          · have hrm : r + 1 = m := by omega
            have hrm1 : r = m - 1 := by omega
            rw [hpre_qr, hrm, hpre_last, hqr_eq, hrm1]
            have hvout_ne_a1 : vOut ≠ a₁ := by
              dsimp only [a₁]
              split_ifs with hr0
              · have hlen1 : (runs j').length = 1 := by omega
                exact (hLen1Ne hlen1).symm
              · exact fun h => (hOtherNotInRuns j').2 (h ▸ huAt_mem (r - 1) (by omega))
            have hvout_ne_b1 : vOut ≠ b₁ :=
              fun h => (hOtherNotInRuns j').2 (h ▸ huAt_mem r hr)
            have hsub := seg_zout_pin_left hTriOut
              (rayPt_spoke j' (uAt (m - 1)) huLast_mem) hOutCol_j'
              hSt_Δ₁ hΔ₁_on hvout_ne_a1 hvout_ne_b1
            intro x hx
            have hx_eq : x = spokePt (uAt (m - 1)) := Set.mem_singleton_iff.mp (hsub hx)
            rw [hx_eq, ← hrm1, ← hqr_eq]
            exact right_mem_segment ℝ A_r q_r
        · by_cases ha_lt_r : a < r
          · have ha1_eq : a₁ = uAt (r - 1) := by dsimp only [a₁]; rw [if_neg (by omega)]
            by_cases ha0 : a = 0
            · subst ha0
              rw [hpre_0, hpre_targ 1 le_rfl (by omega)]
              have hu0_ne_a1 : uAt 0 ≠ a₁ := by
                rw [ha1_eq]; exact huAt_ne 0 (r - 1) (by omega) (by omega) (by omega)
              have hu0_ne_b1 : uAt 0 ≠ b₁ := huAt_ne 0 r (by omega) hr (by omega)
              exact disj_sub (seg_zin_disj hTriIn hInCol_j' (rayPt_S (uAt 0))
                hSt_Δ₁ hΔ₁_on hu0_ne_a1 hu0_ne_b1)
            · rw [hpre_targ a (by omega) (by omega), hpre_targ (a + 1) (by omega) (by omega)]
              have hsub_a : a - 1 + 1 = a := by omega
              have hSt_seg : StarTri (uAt (a - 1)) (uAt a) := by
                have h := hSecAdj (a - 1) (by omega)
                rwa [hsub_a] at h
              have hL_a1 : uAt (a - 1) ≠ a₁ := by
                rw [ha1_eq]; exact huAt_ne (a - 1) (r - 1) (by omega) (by omega) (by omega)
              have hL_b1 : uAt (a - 1) ≠ b₁ := huAt_ne (a - 1) r (by omega) hr (by omega)
              have hR_a1 : uAt a ≠ a₁ := by
                rw [ha1_eq]; exact huAt_ne a (r - 1) (by omega) (by omega) (by omega)
              have hR_b1 : uAt a ≠ b₁ := huAt_ne a r (by omega) hr (by omega)
              exact disj_sub (seg_ray_disj hSt_seg (rayPt_S (uAt (a - 1))) (rayPt_S (uAt a))
                hSt_Δ₁ hΔ₁_on hL_a1 hL_b1 hR_a1 hR_b1)
          · 
            have ha_gt : r + 1 < a := by omega
            by_cases ha_lt_m : a < m
            · rw [hpre_spoke a (by omega) (by omega), hpre_spoke (a + 1) (by omega) (by omega)]
              have hsub_a : a - 1 + 1 = a := by omega
              have hSt_seg : StarTri (uAt (a - 1)) (uAt a) := by
                have h := hSecAdj (a - 1) (by omega)
                rwa [hsub_a] at h
              have hL_a1 : uAt (a - 1) ≠ a₁ := by
                dsimp only [a₁]
                split_ifs with hr0
                · exact fun h => (hOtherNotInRuns j').1 (h ▸ huAt_mem (a - 1) (by omega))
                · exact huAt_ne (a - 1) (r - 1) (by omega) (by omega) (by omega)
              have hL_b1 : uAt (a - 1) ≠ b₁ := huAt_ne (a - 1) r (by omega) hr (by omega)
              have hR_a1 : uAt a ≠ a₁ := by
                dsimp only [a₁]
                split_ifs with hr0
                · exact fun h => (hOtherNotInRuns j').1 (h ▸ huAt_mem a ha_lt_m)
                · exact huAt_ne a (r - 1) ha_lt_m (by omega) (by omega)
              have hR_b1 : uAt a ≠ b₁ := huAt_ne a r ha_lt_m hr (by omega)
              exact disj_sub (seg_ray_disj hSt_seg
                (rayPt_spoke j' (uAt (a - 1)) (huAt_mem (a - 1) (by omega)))
                (rayPt_spoke j' (uAt a) (huAt_mem a ha_lt_m))
                hSt_Δ₁ hΔ₁_on hL_a1 hL_b1 hR_a1 hR_b1)
            · have ha_eq_m : a = m := by omega
              subst ha_eq_m
              rw [hpre_spoke m (by omega) le_rfl, hpre_last]
              have hL_a1 : uAt (m - 1) ≠ a₁ := by
                dsimp only [a₁]
                split_ifs with hr0
                · exact fun h => (hOtherNotInRuns j').1 (h ▸ huLast_mem)
                · exact huAt_ne (m - 1) (r - 1) (by omega) (by omega) (by omega)
              have hL_b1 : uAt (m - 1) ≠ b₁ := huAt_ne (m - 1) r (by omega) hr (by omega)
              exact disj_sub (seg_zout_disj hTriOut
                (rayPt_spoke j' (uAt (m - 1)) huLast_mem) hOutCol_j'
                hSt_Δ₁ hΔ₁_on hL_a1 hL_b1)

  
  have hMidΔ₂ : ∀ a : ℕ, a < m + 2 → a ≠ r + 1 → a ≠ r + 2 →
      if a = r then
        segment ℝ (full_mid.getD a 0) (full_mid.getD (a + 1) 0) ∩ Δ₂ ⊆ {S_r}
      else if a = r + 3 then
        segment ℝ (full_mid.getD a 0) (full_mid.getD (a + 1) 0) ∩ Δ₂ ⊆ {B_r}
      else
        Disjoint (segment ℝ (full_mid.getD a 0) (full_mid.getD (a + 1) 0)) Δ₂ := by
    intro a ha ha_ne1 ha_ne2
    split_ifs with har har3
    · rw [har]
      by_cases hr0 : r = 0
      · have h0 : full_mid.getD r 0 = Z_in_t j' := by rw [hr0, hmid_0]
        have h1 : full_mid.getD (r + 1) 0 = S_pt (uAt 0) := by
          rw [hr0]; exact hmid_targ 1 le_rfl (by omega)
        have hS0 : S_r = S_pt (uAt 0) := by rw [hSr_eq, hr0]
        rw [h0, h1, hS0]
        have hvin_ne_a2 : vIn ≠ a₂ :=
          fun h => (hOtherNotInRuns j').1 (h ▸ huAt_mem r hr)
        have hvin_ne_b2 : vIn ≠ b₂ := by
          dsimp only [b₂]
          split_ifs with hr1
          · exact fun h => (hOtherNotInRuns j').1 (h ▸ huAt_mem (r + 1) hr1)
          · have hlen1 : (runs j').length = 1 := by omega
            exact hLen1Ne hlen1
        exact seg_zin_pin_right hTriIn hInCol_j' (rayPt_S (uAt 0))
          hSt_Δ₂ hΔ₂_on hvin_ne_a2 hvin_ne_b2
      · rw [hmid_targ r (by omega) (by omega), hmid_targ (r + 1) (by omega) le_rfl, hSr_eq]
        have hidx : r + 1 - 1 = r := by omega
        rw [hidx]
        have hsub_r : r - 1 + 1 = r := by omega
        have hSt_seg : StarTri (uAt (r - 1)) (uAt r) := by
          have h := hSecAdj (r - 1) (by omega)
          rwa [hsub_r] at h
        have hu_ne_a2 : uAt (r - 1) ≠ a₂ := huAt_ne (r - 1) r (by omega) hr (by omega)
        have hu_ne_b2 : uAt (r - 1) ≠ b₂ := by
          dsimp only [b₂]
          split_ifs with hr1
          · exact huAt_ne (r - 1) (r + 1) (by omega) hr1 (by omega)
          · exact fun h => (hOtherNotInRuns j').2 (h ▸ huAt_mem (r - 1) (by omega))
        exact seg_ray_pin_right hSt_seg (rayPt_S (uAt (r - 1))) (rayPt_S (uAt r))
          hSt_Δ₂ hΔ₂_on hu_ne_a2 hu_ne_b2
    · subst har3
      have hr1_lt : r + 1 < m := by omega
      have hb2_eq : b₂ = uAt (r + 1) := by dsimp only [b₂]; rw [if_pos hr1_lt]
      have hBr_eq : B_r = spokePt (uAt (r + 1)) := by
        dsimp only [B_r]; rw [if_pos hr1_lt]; exact hspoke_at (r + 1) hr1_lt
      have hmid_r3 : full_mid.getD (r + 3) 0 = spokePt (uAt (r + 1)) := by
        rw [hmid_spoke (r + 3) (by omega) (by omega)]
        rfl
      rw [hmid_r3, hBr_eq]
      by_cases hr2_lt : r + 2 < m
      · have hmid_r4 : full_mid.getD (r + 3 + 1) 0 = spokePt (uAt (r + 2)) := by
          rw [hmid_spoke (r + 3 + 1) (by omega) (by omega)]
          rfl
        rw [hmid_r4]
        have hu_ne_a2 : uAt (r + 2) ≠ a₂ := huAt_ne (r + 2) r hr2_lt hr (by omega)
        have hu_ne_b2 : uAt (r + 2) ≠ b₂ := by
          rw [hb2_eq]; exact huAt_ne (r + 2) (r + 1) hr2_lt hr1_lt (by omega)
        exact seg_ray_pin_left (hSecAdj (r + 1) (by omega))
          (rayPt_spoke j' (uAt (r + 1)) (huAt_mem (r + 1) hr1_lt))
          (rayPt_spoke j' (uAt (r + 2)) (huAt_mem (r + 2) hr2_lt))
          hSt_Δ₂ hΔ₂_on hu_ne_a2 hu_ne_b2
      · have hrm2 : r + 2 = m := by omega
        have hrm1 : r + 1 = m - 1 := by omega
        have hmid_r4 : full_mid.getD (r + 3 + 1) 0 = Z_out_t j' := by
          have h4 : r + 3 + 1 = m + 2 := by omega
          rw [h4, hmid_last]
        rw [hmid_r4, hrm1]
        have hvout_ne_a2 : vOut ≠ a₂ :=
          fun h => (hOtherNotInRuns j').2 (h ▸ huAt_mem r hr)
        have hvout_ne_b2 : vOut ≠ b₂ := by
          rw [hb2_eq]; exact fun h => (hOtherNotInRuns j').2 (h ▸ huAt_mem (r + 1) hr1_lt)
        exact seg_zout_pin_left hTriOut (rayPt_spoke j' (uAt (m - 1)) huLast_mem) hOutCol_j'
          hSt_Δ₂ hΔ₂_on hvout_ne_a2 hvout_ne_b2
    · by_cases ha_lt_r : a < r
      · by_cases ha0 : a = 0
        · subst ha0
          rw [hmid_0, hmid_targ 1 le_rfl (by omega)]
          have hu0_ne_a2 : uAt 0 ≠ a₂ := huAt_ne 0 r (by omega) hr (by omega)
          have hu0_ne_b2 : uAt 0 ≠ b₂ := by
            dsimp only [b₂]
            split_ifs with hr1
            · exact huAt_ne 0 (r + 1) (by omega) hr1 (by omega)
            · exact fun h => (hOtherNotInRuns j').2 (h ▸ hu0_mem)
          exact seg_zin_disj hTriIn hInCol_j' (rayPt_S (uAt 0))
            hSt_Δ₂ hΔ₂_on hu0_ne_a2 hu0_ne_b2
        · rw [hmid_targ a (by omega) (by omega), hmid_targ (a + 1) (by omega) (by omega)]
          have hsub_a : a - 1 + 1 = a := by omega
          have hSt_seg : StarTri (uAt (a - 1)) (uAt a) := by
            have h := hSecAdj (a - 1) (by omega)
            rwa [hsub_a] at h
          have hL_a2 : uAt (a - 1) ≠ a₂ := huAt_ne (a - 1) r (by omega) hr (by omega)
          have hL_b2 : uAt (a - 1) ≠ b₂ := by
            dsimp only [b₂]
            split_ifs with hr1
            · exact huAt_ne (a - 1) (r + 1) (by omega) hr1 (by omega)
            · exact fun h => (hOtherNotInRuns j').2 (h ▸ huAt_mem (a - 1) (by omega))
          have hR_a2 : uAt a ≠ a₂ := huAt_ne a r (by omega) hr (by omega)
          have hR_b2 : uAt a ≠ b₂ := by
            dsimp only [b₂]
            split_ifs with hr1
            · exact huAt_ne a (r + 1) (by omega) hr1 (by omega)
            · exact fun h => (hOtherNotInRuns j').2 (h ▸ huAt_mem a (by omega))
          exact seg_ray_disj hSt_seg (rayPt_S (uAt (a - 1))) (rayPt_S (uAt a))
            hSt_Δ₂ hΔ₂_on hL_a2 hL_b2 hR_a2 hR_b2
      · 
        have ha_gt : r + 3 < a := by omega
        have hr1_lt : r + 1 < m := by omega
        have hb2_eq : b₂ = uAt (r + 1) := by dsimp only [b₂]; rw [if_pos hr1_lt]
        by_cases ha_lt_m1 : a < m + 1
        · rw [hmid_spoke a (by omega) (by omega), hmid_spoke (a + 1) (by omega) (by omega)]
          have hidx : a + 1 - 2 = a - 2 + 1 := by omega
          rw [hidx]
          have hSt_seg : StarTri (uAt (a - 2)) (uAt (a - 2 + 1)) :=
            hSecAdj (a - 2) (by omega)
          have hL_a2 : uAt (a - 2) ≠ a₂ := huAt_ne (a - 2) r (by omega) hr (by omega)
          have hL_b2 : uAt (a - 2) ≠ b₂ := by
            rw [hb2_eq]; exact huAt_ne (a - 2) (r + 1) (by omega) hr1_lt (by omega)
          have hR_a2 : uAt (a - 2 + 1) ≠ a₂ := huAt_ne (a - 2 + 1) r (by omega) hr (by omega)
          have hR_b2 : uAt (a - 2 + 1) ≠ b₂ := by
            rw [hb2_eq]; exact huAt_ne (a - 2 + 1) (r + 1) (by omega) hr1_lt (by omega)
          exact seg_ray_disj hSt_seg
            (rayPt_spoke j' (uAt (a - 2)) (huAt_mem (a - 2) (by omega)))
            (rayPt_spoke j' (uAt (a - 2 + 1)) (huAt_mem (a - 2 + 1) (by omega)))
            hSt_Δ₂ hΔ₂_on hL_a2 hL_b2 hR_a2 hR_b2
        · have ha_eq : a = m + 1 := by omega
          subst ha_eq
          rw [hmid_spoke (m + 1) (by omega) le_rfl, hmid_last]
          have hidx : m + 1 - 2 = m - 1 := by omega
          rw [hidx]
          have hL_a2 : uAt (m - 1) ≠ a₂ := huAt_ne (m - 1) r (by omega) hr (by omega)
          have hL_b2 : uAt (m - 1) ≠ b₂ := by
            rw [hb2_eq]; exact huAt_ne (m - 1) (r + 1) (by omega) hr1_lt (by omega)
          exact seg_zout_disj hTriOut (rayPt_spoke j' (uAt (m - 1)) huLast_mem) hOutCol_j'
            hSt_Δ₂ hΔ₂_on hL_a2 hL_b2

  exact ⟨hBallΔ₁, hBallΔ₂, hNormal, hSrNeBr, hOuterDisj, hOtherInnerDisj,
    hActInΔ₁, hActInΔ₂, hActOutΔ₁, hActOutΔ₂, hOtherChordsDisj, hPreΔ₁, hMidΔ₂⟩


theorem abstract_collar_frame_chord_isotopy (k : ℕ) (j0 : Fin k)
    (hImgEq : ∀ V : List R3, 3 ≤ V.length → plPolyImage V = plEdgeUnion V)
    (hMoves : PLLinkMoveToolkit)
    (Q_in W_in Z_in Q_out W_out Z_out : Fin k → R3)
    (extPts spokes targetChords : Fin k → List R3)
    (bgPolys : List (List R3))
    (inOf inOfInv nextIn : Fin k → Fin k)
    (orbs : List (List (Fin k)))
    (hInInv : ∀ j : Fin k, inOf (inOfInv j) = j ∧ inOfInv (inOf j) = j)
    (hOrbs : ∀ L ∈ orbs, 1 ≤ L.length ∧ L.Nodup ∧
      ∀ idx < L.length, inOf (L.getD ((idx + 1) % L.length) j0) = nextIn (L.getD idx j0))
    (hPart : ∀ j : Fin k, ∃! c : Fin orbs.length, j ∈ orbs[c.val]'c.isLt)
    (hExtEnds : ∀ j : Fin k, 2 ≤ (extPts j).length ∧
      (extPts j).getD 0 0 = Q_out j ∧
      (extPts j).getD ((extPts j).length - 1) 0 = Q_in (inOfInv (nextIn j)))
    (hChordLen : ∀ j : Fin k, 1 ≤ (spokes j).length ∧ (targetChords j).length = (spokes j).length)
    (hBgLen : ∀ P ∈ bgPolys, 3 ≤ P.length)
    (hEmbInit :
      let strand := fun j : Fin k =>
        [Z_out j, W_out j] ++ extPts j ++ [W_in (inOfInv (nextIn j)), Z_in (inOfInv (nextIn j))]
      IsEmbeddedPolygonalLink (assembleCollarFrame j0 strand spokes bgPolys orbs))
    (hStepGeom : ∀ (j' : Fin k) (r : ℕ), r < (spokes j').length →
      let m := (spokes j').length
      let q_r := (spokes j').getD r 0
      let S_r := (targetChords j').getD r 0
      let A_r := if r = 0 then Z_in j' else (targetChords j').getD (r - 1) 0
      let B_r := if r + 1 < m then (spokes j').getD (r + 1) 0 else Z_out j'
      let Δ₁ := convexHull ℝ ({A_r, S_r, q_r} : Set R3)
      let Δ₂ := convexHull ℝ ({S_r, q_r, B_r} : Set R3)
      let full_pre := [Z_in j'] ++ (targetChords j').take r ++ (spokes j').drop r ++ [Z_out j']
      let full_mid := [Z_in j'] ++ (targetChords j').take (r + 1) ++ (spokes j').drop r ++ [Z_out j']
      (∃ N : R3, inner ℝ N (q_r - A_r) = 0 ∧ inner ℝ N (S_r - A_r) ≠ 0) ∧
      S_r ≠ B_r ∧
      (∀ p : Fin k, ∀ idx : ℕ, idx + 1 < (extPts p).length →
        Disjoint (segment ℝ ((extPts p).getD idx 0) ((extPts p).getD (idx + 1) 0)) Δ₁ ∧
        Disjoint (segment ℝ ((extPts p).getD idx 0) ((extPts p).getD (idx + 1) 0)) Δ₂) ∧
      (∀ P ∈ bgPolys, ∀ idx < P.length,
        Disjoint (segment ℝ (P.getD idx 0) (P.getD ((idx + 1) % P.length) 0)) Δ₁ ∧
        Disjoint (segment ℝ (P.getD idx 0) (P.getD ((idx + 1) % P.length) 0)) Δ₂) ∧
      (∀ p : Fin k,
        Disjoint (segment ℝ (Q_in p) (W_in p)) Δ₁ ∧
        Disjoint (segment ℝ (Q_in p) (W_in p)) Δ₂ ∧
        Disjoint (segment ℝ (W_out p) (Q_out p)) Δ₁ ∧
        Disjoint (segment ℝ (W_out p) (Q_out p)) Δ₂) ∧
      (∀ p : Fin k, p ≠ j' →
        Disjoint (segment ℝ (W_in p) (Z_in p)) Δ₁ ∧
        Disjoint (segment ℝ (W_in p) (Z_in p)) Δ₂ ∧
        Disjoint (segment ℝ (Z_out p) (W_out p)) Δ₁ ∧
        Disjoint (segment ℝ (Z_out p) (W_out p)) Δ₂) ∧
      segment ℝ (W_in j') (Z_in j') ∩ Δ₁ ⊆ segment ℝ A_r q_r ∧
      Disjoint (segment ℝ (W_in j') (Z_in j')) Δ₂ ∧
      Disjoint (segment ℝ (Z_out j') (W_out j')) Δ₁ ∧
      (if r + 1 < m then Disjoint (segment ℝ (Z_out j') (W_out j')) Δ₂
       else segment ℝ (Z_out j') (W_out j') ∩ Δ₂ ⊆ {B_r}) ∧
      (∀ p : Fin k, p ≠ j' → ∀ ch_p : List R3,
        (ch_p = spokes p ∨ ch_p = targetChords p) →
        let full_p := [Z_in p] ++ ch_p ++ [Z_out p]
        ∀ a : ℕ, a + 1 < full_p.length →
          Disjoint (segment ℝ (full_p.getD a 0) (full_p.getD (a + 1) 0)) Δ₁ ∧
          Disjoint (segment ℝ (full_p.getD a 0) (full_p.getD (a + 1) 0)) Δ₂) ∧
      (∀ a : ℕ, a < m + 1 →
        segment ℝ (full_pre.getD a 0) (full_pre.getD (a + 1) 0) ∩ Δ₁ ⊆ segment ℝ A_r q_r) ∧
      (∀ a : ℕ, a < m + 2 → a ≠ r + 1 → a ≠ r + 2 →
        if a = r then
          segment ℝ (full_mid.getD a 0) (full_mid.getD (a + 1) 0) ∩ Δ₂ ⊆ {S_r}
        else if a = r + 3 then
          segment ℝ (full_mid.getD a 0) (full_mid.getD (a + 1) 0) ∩ Δ₂ ⊆ {B_r}
        else
          Disjoint (segment ℝ (full_mid.getD a 0) (full_mid.getD (a + 1) 0)) Δ₂)) :
    let strand := fun j : Fin k =>
      [Z_out j, W_out j] ++ extPts j ++ [W_in (inOfInv (nextIn j)), Z_in (inOfInv (nextIn j))]
    PLLinkIsotopic
      (assembleCollarFrame j0 strand spokes bgPolys orbs)
      (assembleCollarFrame j0 strand targetChords bgPolys orbs) :=
by
  intro strand
  obtain ⟨_hIsoSymm, hIsoTrans, _hIsoLen, _hIsoEmb,
    hShiftSwap, hShiftLift, _hSubdiv, hEarExpand, hEarContract⟩ := hMoves

  
  have getElem_eq_getD : ∀ {α : Type} (A : List α) (x0 : α) (i : ℕ) (hi : i < A.length),
      A[i]'hi = A.getD i x0 :=
    fun A x0 i hi => (List.getD_eq_getElem A x0 hi).symm

  have getD_append_left : ∀ {α : Type} (A B : List α) (x0 : α) (i : ℕ),
      i < A.length → (A ++ B).getD i x0 = A.getD i x0 := by
    intro α A B x0 i hi
    have hi' : i < (A ++ B).length := by simp; omega
    rw [List.getD_eq_getElem _ x0 hi', List.getD_eq_getElem _ x0 hi, List.getElem_append_left hi]

  have getD_append_add : ∀ {α : Type} (A B : List α) (x0 : α) (d : ℕ),
      d < B.length → (A ++ B).getD (A.length + d) x0 = B.getD d x0 := by
    intro α A B x0 d hd
    have hlt : A.length + d < (A ++ B).length := by simp; omega
    have hge : A.length ≤ A.length + d := Nat.le_add_right _ _
    rw [List.getD_eq_getElem _ x0 hlt, List.getD_eq_getElem _ x0 hd,
        List.getElem_append_right hge]
    simp

  have flatMap_congr : ∀ {α β : Type} {L : List α} {f g : α → List β},
      (∀ x ∈ L, f x = g x) → L.flatMap f = L.flatMap g := by
    intro α β L f g h
    induction L with
    | nil => rfl
    | cons hd tl ih =>
        simp only [List.flatMap_cons]
        rw [h hd List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem hd hx))]

  have flatMap_range_add : ∀ {α : Type} (a b : ℕ) (f : ℕ → List α),
      (List.range (a + b)).flatMap f =
        (List.range a).flatMap f ++ (List.range b).flatMap (fun d => f (a + d)) := by
    intro α a b f
    induction b with
    | zero => simp
    | succ b ih =>
        rw [Nat.add_succ, List.range_succ, List.range_succ,
            List.flatMap_append, List.flatMap_append, ih, List.append_assoc]
        simp

  
  let SegDisj : Set R3 → List R3 → Prop :=
    fun Δ U => ∀ b : ℕ, b + 1 < U.length → Disjoint (segment ℝ (U.getD b 0) (U.getD (b + 1) 0)) Δ

  have seg_pair : ∀ (Δ : Set R3) (x y : R3),
      Disjoint (segment ℝ x y) Δ → SegDisj Δ [x, y] := by
    intro Δ x y h b hb
    have hb0 : b = 0 := by simp at hb; omega
    subst hb0
    simpa using h

  have seg_prepend : ∀ (Δ : Set R3) (w : R3) (U : List R3),
      1 ≤ U.length →
      Disjoint (segment ℝ w (U.getD 0 0)) Δ →
      SegDisj Δ U →
      SegDisj Δ ([w] ++ U) := by
    intro Δ w U _hU hw hSeg b hb
    have hb_lt : b < U.length := by simp at hb; omega
    by_cases hb0 : b = 0
    · subst hb0
      have h0 : ([w] ++ U).getD 0 0 = w := by simp
      have h1 : ([w] ++ U).getD 1 0 = U.getD 0 0 := by simp
      rw [h0, h1]
      exact hw
    · have hd_lt : (b - 1) + 1 < U.length := by omega
      have hb_eq1 : b = [w].length + (b - 1) := by simp; omega
      have hb_eq2 : b + 1 = [w].length + ((b - 1) + 1) := by simp; omega
      have h0 : ([w] ++ U).getD b 0 = U.getD (b - 1) 0 := by
        conv_lhs => rw [hb_eq1]
        exact getD_append_add [w] U 0 (b - 1) (by omega)
      have h1 : ([w] ++ U).getD (b + 1) 0 = U.getD ((b - 1) + 1) 0 := by
        conv_lhs => rw [hb_eq2]
        exact getD_append_add [w] U 0 ((b - 1) + 1) hd_lt
      rw [h0, h1]
      exact hSeg (b - 1) hd_lt

  have seg_append : ∀ (Δ : Set R3) (U : List R3) (z : R3),
      1 ≤ U.length →
      SegDisj Δ U →
      Disjoint (segment ℝ (U.getD (U.length - 1) 0) z) Δ →
      SegDisj Δ (U ++ [z]) := by
    intro Δ U z _hU hSeg hz b hb
    have hb_lt : b < U.length := by simp at hb; omega
    by_cases hb1 : b + 1 < U.length
    · rw [getD_append_left U [z] 0 b hb_lt, getD_append_left U [z] 0 (b + 1) hb1]
      exact hSeg b hb1
    · have hb_eq : b = U.length - 1 := by omega
      have hb1_eq : b + 1 = U.length + 0 := by omega
      have h0 : (U ++ [z]).getD b 0 = U.getD (U.length - 1) 0 := by
        rw [getD_append_left U [z] 0 b hb_lt, hb_eq]
      have h1 : (U ++ [z]).getD (b + 1) 0 = z := by
        rw [hb1_eq, getD_append_add U [z] 0 0 (by simp)]
        simp
      rw [h0, h1]
      exact hz

  have seg_glue : ∀ (Δ : Set R3) (A : List R3) (x : R3) (B : List R3),
      SegDisj Δ (A ++ [x]) →
      SegDisj Δ ([x] ++ B) →
      SegDisj Δ (A ++ [x] ++ B) := by
    intro Δ A x B hA hB b hb
    by_cases hlt : b < A.length
    · have hbA1 : b < (A ++ [x]).length := by simp; omega
      have hbA2 : b + 1 < (A ++ [x]).length := by simp; omega
      rw [getD_append_left (A ++ [x]) B 0 b hbA1, getD_append_left (A ++ [x]) B 0 (b + 1) hbA2]
      exact hA b hbA2
    · have hlenW : (A ++ [x] ++ B).length = A.length + 1 + B.length := by simp; omega
      let d := b - A.length
      have hd1 : d < ([x] ++ B).length := by simp [d]; omega
      have hd2 : d + 1 < ([x] ++ B).length := by simp [d]; omega
      have hb1 : b = A.length + d := by omega
      have hb2 : b + 1 = A.length + (d + 1) := by omega
      have hassoc : A ++ [x] ++ B = A ++ ([x] ++ B) := List.append_assoc A [x] B
      have h0 : (A ++ [x] ++ B).getD b 0 = ([x] ++ B).getD d 0 := by
        rw [hassoc, hb1, getD_append_add A ([x] ++ B) 0 d hd1]
      have h1 : (A ++ [x] ++ B).getD (b + 1) 0 = ([x] ++ B).getD (d + 1) 0 := by
        rw [hassoc, hb2, getD_append_add A ([x] ++ B) 0 (d + 1) hd2]
      rw [h0, h1]
      exact hB d hd2

  have closed_poly_disj : ∀ (Δ : Set R3) (V : List R3),
      3 ≤ V.length →
      SegDisj Δ (V ++ [V.getD 0 0]) →
      Disjoint (plPolyImage V) Δ := by
    intro Δ V hV hSeg
    rw [hImgEq V hV]
    unfold plEdgeUnion
    rw [Set.disjoint_left]
    intro y hyU hyΔ
    rw [Set.mem_iUnion] at hyU
    rcases hyU with ⟨i, hySeg⟩
    have hi1 : i.val + 1 < (V ++ [V.getD 0 0]).length := by simp
    have hU_eq : V[i.val]'i.isLt = (V ++ [V.getD 0 0]).getD i.val 0 := by
      rw [getElem_eq_getD V 0 i.val i.isLt, getD_append_left V [V.getD 0 0] 0 i.val i.isLt]
    have hW_eq : V[(i.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
        (V ++ [V.getD 0 0]).getD (i.val + 1) 0 := by
      rw [getElem_eq_getD V 0 ((i.val + 1) % V.length) _]
      by_cases hlt : i.val + 1 < V.length
      · rw [Nat.mod_eq_of_lt hlt, getD_append_left V [V.getD 0 0] 0 (i.val + 1) hlt]
      · have heq : i.val + 1 = V.length := by omega
        have hv_eq0 : V.length = V.length + 0 := by omega
        rw [heq, Nat.mod_self]
        conv_rhs => rw [hv_eq0, getD_append_add V [V.getD 0 0] 0 0 (by simp)]
        simp
    rw [hU_eq, hW_eq] at hySeg
    exact Set.disjoint_left.mp (hSeg i.val hi1) hySeg hyΔ

  
  have single_ear_expand :
      ∀ (polys : List (List R3)) (c : Fin polys.length)
        (M_outer : List R3) (j' : Fin k) (r : ℕ),
        2 ≤ M_outer.length →
        M_outer.getD 0 0 = W_out j' →
        M_outer.getD (M_outer.length - 1) 0 = W_in j' →
        r < (spokes j').length →
        IsEmbeddedPolygonalLink polys →
        polys[c.val]'c.isLt =
          M_outer ++ ([Z_in j'] ++ (targetChords j').take r ++ (spokes j').drop r ++ [Z_out j']) →
        (let q_r := (spokes j').getD r 0
         let S_r := (targetChords j').getD r 0
         let A_r := if r = 0 then Z_in j' else (targetChords j').getD (r - 1) 0
         let Δ₁ := convexHull ℝ ({A_r, S_r, q_r} : Set R3)
         let full_pre := [Z_in j'] ++ (targetChords j').take r ++ (spokes j').drop r ++ [Z_out j']
         (∃ N : R3, inner ℝ N (q_r - A_r) = 0 ∧ inner ℝ N (S_r - A_r) ≠ 0) ∧
         (∀ i : Fin polys.length, i ≠ c → Disjoint (plPolyImage (polys[i.val]'i.isLt)) Δ₁) ∧
         SegDisj Δ₁ M_outer ∧
         segment ℝ (W_in j') (Z_in j') ∩ Δ₁ ⊆ segment ℝ A_r q_r ∧
         Disjoint (segment ℝ (Z_out j') (W_out j')) Δ₁ ∧
         (∀ a : ℕ, a < (spokes j').length + 1 →
           segment ℝ (full_pre.getD a 0) (full_pre.getD (a + 1) 0) ∩ Δ₁ ⊆ segment ℝ A_r q_r)) →
        let full_mid :=
          [Z_in j'] ++ (targetChords j').take (r + 1) ++ (spokes j').drop r ++ [Z_out j']
        IsEmbeddedPolygonalLink (polys.set c.val (M_outer ++ full_mid)) ∧
          PLLinkIsotopic polys (polys.set c.val (M_outer ++ full_mid)) := by
    intro polys c M_outer j' r hM_len hM0 hMLast hr hEmb hComp hGeom₁
    dsimp only at hGeom₁ ⊢
    rcases hGeom₁ with ⟨⟨N, hN0, hN1⟩, hOtherDisj, hOuterDisj, hInInter, hOutDisj, hPreInter⟩
    set m := (spokes j').length
    have hTargetLen : (targetChords j').length = m := (hChordLen j').2
    set K := M_outer.length
    set q_r := (spokes j').getD r 0
    set S_r := (targetChords j').getD r 0
    set A_r := if r = 0 then Z_in j' else (targetChords j').getD (r - 1) 0
    set Δ₁ := convexHull ℝ ({A_r, S_r, q_r} : Set R3)
    set full_pre := [Z_in j'] ++ (targetChords j').take r ++ (spokes j').drop r ++ [Z_out j']
    set full_mid := [Z_in j'] ++ (targetChords j').take (r + 1) ++ (spokes j').drop r ++ [Z_out j']
    let preF : List R3 := if r = 0 then [] else [Z_in j'] ++ (targetChords j').take (r - 1)
    let sufF : List R3 := (spokes j').drop (r + 1) ++ [Z_out j']
    have h_preF_eq : [Z_in j'] ++ (targetChords j').take r = preF ++ [A_r] := by
      by_cases hr0 : r = 0
      · subst hr0; simp [preF, A_r]
      · have hr1_lt : r - 1 < (targetChords j').length := by omega
        have hr_succ : r = (r - 1) + 1 := by omega
        have htake : (targetChords j').take r =
            (targetChords j').take (r - 1) ++ [A_r] := by
          conv_lhs => rw [hr_succ]
          rw [List.take_succ_eq_append_getElem hr1_lt]
          dsimp only [A_r]
          rw [ite_eq_right_iff.mpr (fun h => False.elim (hr0 h)),
              List.getD_eq_getElem _ 0 hr1_lt]
        dsimp only [preF]
        rw [ite_eq_right_iff.mpr (fun h => False.elim (hr0 h)), htake, List.append_assoc]
    have h_drop_r : (spokes j').drop r = [q_r] ++ (spokes j').drop (r + 1) := by
      rw [List.drop_eq_getElem_cons hr]
      dsimp only [q_r]
      rw [List.getD_eq_getElem _ 0 hr]
      rfl
    have hr_tgt : r < (targetChords j').length := by omega
    have h_take_r1 : (targetChords j').take (r + 1) = (targetChords j').take r ++ [S_r] := by
      rw [List.take_succ_eq_append_getElem hr_tgt]
      dsimp only [S_r]
      rw [List.getD_eq_getElem _ 0 hr_tgt]
    have h_full_pre_split : full_pre = preF ++ [A_r, q_r] ++ sufF := by
      dsimp only [full_pre, sufF]
      rw [h_preF_eq, h_drop_r]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    have h_full_mid_split : full_mid = preF ++ [A_r, S_r, q_r] ++ sufF := by
      dsimp only [full_mid, sufF]
      rw [h_take_r1, ← List.append_assoc [Z_in j'], h_preF_eq, h_drop_r]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    let L₁ : List R3 := M_outer ++ preF
    let L₂ : List R3 := sufF
    have h_preF_len : preF.length = r := by
      by_cases hr0 : r = 0
      · subst hr0; simp [preF]
      · simp [preF, hr0, List.length_take, hTargetLen]; omega
    have h_sufF_len : sufF.length = m - r := by
      simp [sufF, List.length_drop]; omega
    have h_L1_len : L₁.length = K + r := by simp [L₁, K, h_preF_len]
    have h_full_pre_len : full_pre.length = m + 2 := by
      rw [h_full_pre_split]; simp [h_preF_len, h_sufF_len]; omega
    have hComp_L : polys[c.val]'c.isLt = L₁ ++ [A_r, q_r] ++ L₂ := by
      rw [hComp, h_full_pre_split]
      simp only [L₁, L₂, List.append_assoc]
    have hMid_L : M_outer ++ full_mid = L₁ ++ [A_r, S_r, q_r] ++ L₂ := by
      rw [h_full_mid_split]
      simp only [L₁, L₂, List.append_assoc]
    let P := polys[c.val]'c.isLt
    have hP_eq : P = M_outer ++ full_pre := hComp
    have hP_eq_L : P = L₁ ++ [A_r, q_r] ++ L₂ := hComp_L
    have hP_len : P.length = K + m + 2 := by
      rw [hP_eq]; simp [K, h_full_pre_len]; omega
    have hInterEq : plPolyImage P ∩ Δ₁ = segment ℝ A_r q_r := by
      rw [hImgEq P (by omega)]
      apply Set.Subset.antisymm
      · unfold plEdgeUnion
        rw [Set.iUnion_inter]
        apply Set.iUnion_subset
        intro e
        let ev : ℕ := e.val
        have he_lt : ev < K + m + 2 := by have : ev < P.length := e.isLt; omega
        have hU_getD : P[e.val]'e.isLt = (M_outer ++ full_pre).getD ev 0 := by
          change P[ev]'e.isLt = _
          rw [getElem_eq_getD P 0 ev e.isLt, hP_eq]
        have hW_getD : P[(e.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt e.isLt)) =
            (M_outer ++ full_pre).getD ((ev + 1) % (K + m + 2)) 0 := by
          have hmod_lt : (ev + 1) % P.length < P.length := Nat.mod_lt _ (Nat.zero_lt_of_lt e.isLt)
          change P[(ev + 1) % P.length]'hmod_lt = _
          rw [getElem_eq_getD P 0 ((ev + 1) % P.length) hmod_lt]
          conv_lhs => rw [hP_len, hP_eq]
        rw [hU_getD, hW_getD]
        by_cases hz1 : ev + 1 < K
        · have hm1 : (ev + 1) % (K + m + 2) = ev + 1 := Nat.mod_eq_of_lt (by omega)
          rw [hm1, getD_append_left M_outer full_pre 0 ev (by omega),
              getD_append_left M_outer full_pre 0 (ev + 1) hz1]
          rw [Set.disjoint_iff_inter_eq_empty.mp (hOuterDisj ev hz1)]
          exact Set.empty_subset _
        · by_cases hz2 : ev = K - 1
          · have hm2 : (ev + 1) % (K + m + 2) = K + 0 := by
              have : ev + 1 = K := by omega
              rw [this, Nat.mod_eq_of_lt (by omega)]; omega
            have hU2 : (M_outer ++ full_pre).getD ev 0 = W_in j' := by
              rw [getD_append_left M_outer full_pre 0 ev (by omega), hz2, hMLast]
            have hW2 : (M_outer ++ full_pre).getD ((ev + 1) % (K + m + 2)) 0 = Z_in j' := by
              rw [hm2, getD_append_add M_outer full_pre 0 0 (by omega)]
              simp [full_pre]
            rw [hU2, hW2]
            exact hInInter
          · by_cases hz3 : ev < K + m + 1
            · let a := ev - K
              have ha_lt : a < m + 1 := by omega
              have he_a : ev = K + a := by omega
              have hm3 : (ev + 1) % (K + m + 2) = K + (a + 1) := by
                have : ev + 1 = K + (a + 1) := by omega
                rw [this]; exact Nat.mod_eq_of_lt (by omega)
              rw [hm3, getD_append_add M_outer full_pre 0 (a + 1) (by omega),
                  he_a, getD_append_add M_outer full_pre 0 a (by omega)]
              exact hPreInter a ha_lt
            · have hz4 : ev = K + (m + 1) := by omega
              have hm4 : (ev + 1) % (K + m + 2) = 0 := by
                have : ev + 1 = K + m + 2 := by omega
                rw [this, Nat.mod_self]
              have hU4 : (M_outer ++ full_pre).getD ev 0 = Z_out j' := by
                rw [hz4, getD_append_add M_outer full_pre 0 (m + 1) (by omega)]
                have hpref_len : ([Z_in j'] ++ (targetChords j').take r ++ (spokes j').drop r).length = m + 1 := by
                  simp [List.length_take, List.length_drop, hTargetLen]; omega
                have hm1_eq : m + 1 = ([Z_in j'] ++ (targetChords j').take r ++ (spokes j').drop r).length + 0 := by
                  omega
                dsimp only [full_pre]
                rw [hm1_eq, getD_append_add _ [Z_out j'] 0 0 (by simp)]
                simp
              have hW4 : (M_outer ++ full_pre).getD ((ev + 1) % (K + m + 2)) 0 = W_out j' := by
                rw [hm4, getD_append_left M_outer full_pre 0 0 (by omega), hM0]
              rw [hU4, hW4, Set.disjoint_iff_inter_eq_empty.mp hOutDisj]
              exact Set.empty_subset _
      · refine Set.subset_inter ?_ (segment_subset_convexHull (by simp) (by simp))
        unfold plEdgeUnion
        let e₀ : Fin P.length := ⟨K + r, by omega⟩
        apply Set.subset_iUnion_of_subset e₀
        have he0_lt : K + r < P.length := by omega
        have hm0_lt : (K + r + 1) % P.length < P.length := Nat.mod_lt _ (Nat.zero_lt_of_lt he0_lt)
        have hU0 : P[e₀.val]'e₀.isLt = A_r := by
          change P[K + r]'he0_lt = A_r
          rw [getElem_eq_getD P 0 (K + r) he0_lt, hP_eq_L, List.append_assoc]
          have : K + r = L₁.length + 0 := by omega
          rw [this, getD_append_add L₁ ([A_r, q_r] ++ L₂) 0 0 (by simp)]
          simp
        have hW0 : P[(e₀.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt e₀.isLt)) = q_r := by
          change P[(K + r + 1) % P.length]'hm0_lt = q_r
          rw [getElem_eq_getD P 0 ((K + r + 1) % P.length) hm0_lt]
          have hm0 : (K + r + 1) % P.length = K + r + 1 := by
            rw [hP_len]; exact Nat.mod_eq_of_lt (by omega)
          rw [hm0, hP_eq_L, List.append_assoc]
          have : K + r + 1 = L₁.length + 1 := by omega
          rw [this, getD_append_add L₁ ([A_r, q_r] ++ L₂) 0 1 (by simp)]
          simp
        rw [hU0, hW0]
    rw [hMid_L]
    exact hEarExpand polys c L₁ L₂ A_r S_r q_r N hEmb hComp_L hN0 hN1 hInterEq hOtherDisj

  
  have single_ear_contract :
      ∀ (polys_mid : List (List R3)) (c : Fin polys_mid.length)
        (M_outer : List R3) (j' : Fin k) (r : ℕ),
        2 ≤ M_outer.length →
        M_outer.getD 0 0 = W_out j' →
        M_outer.getD (M_outer.length - 1) 0 = W_in j' →
        r < (spokes j').length →
        IsEmbeddedPolygonalLink polys_mid →
        polys_mid[c.val]'c.isLt =
          M_outer ++ ([Z_in j'] ++ (targetChords j').take (r + 1) ++ (spokes j').drop r ++ [Z_out j']) →
        (let m := (spokes j').length
         let q_r := (spokes j').getD r 0
         let S_r := (targetChords j').getD r 0
         let B_r := if r + 1 < m then (spokes j').getD (r + 1) 0 else Z_out j'
         let Δ₂ := convexHull ℝ ({S_r, q_r, B_r} : Set R3)
         let full_mid := [Z_in j'] ++ (targetChords j').take (r + 1) ++ (spokes j').drop r ++ [Z_out j']
         S_r ≠ B_r ∧
         (∀ i : Fin polys_mid.length, i ≠ c → Disjoint (plPolyImage (polys_mid[i.val]'i.isLt)) Δ₂) ∧
         SegDisj Δ₂ M_outer ∧
         Disjoint (segment ℝ (W_in j') (Z_in j')) Δ₂ ∧
         (if r + 1 < m then Disjoint (segment ℝ (Z_out j') (W_out j')) Δ₂
          else segment ℝ (Z_out j') (W_out j') ∩ Δ₂ ⊆ {B_r}) ∧
         (∀ a : ℕ, a < m + 2 → a ≠ r + 1 → a ≠ r + 2 →
           if a = r then
             segment ℝ (full_mid.getD a 0) (full_mid.getD (a + 1) 0) ∩ Δ₂ ⊆ {S_r}
           else if a = r + 3 then
             segment ℝ (full_mid.getD a 0) (full_mid.getD (a + 1) 0) ∩ Δ₂ ⊆ {B_r}
           else
             Disjoint (segment ℝ (full_mid.getD a 0) (full_mid.getD (a + 1) 0)) Δ₂)) →
        let full_post :=
          [Z_in j'] ++ (targetChords j').take (r + 1) ++ (spokes j').drop (r + 1) ++ [Z_out j']
        IsEmbeddedPolygonalLink (polys_mid.set c.val (M_outer ++ full_post)) ∧
          PLLinkIsotopic polys_mid (polys_mid.set c.val (M_outer ++ full_post)) := by
    intro polys_mid c M_outer j' r hM_len hM0 hMLast hr hEmb hComp hGeom₂
    dsimp only at hGeom₂ ⊢
    rcases hGeom₂ with ⟨hSrNeBr, hOtherDisj, hOuterDisj, hInDisj, hOutInter, hMidInter⟩
    set m := (spokes j').length
    have hTargetLen : (targetChords j').length = m := (hChordLen j').2
    set K := M_outer.length
    set q_r := (spokes j').getD r 0
    set S_r := (targetChords j').getD r 0
    set B_r := if r + 1 < m then (spokes j').getD (r + 1) 0 else Z_out j'
    set Δ₂ := convexHull ℝ ({S_r, q_r, B_r} : Set R3)
    set full_mid := [Z_in j'] ++ (targetChords j').take (r + 1) ++ (spokes j').drop r ++ [Z_out j']
    set full_post := [Z_in j'] ++ (targetChords j').take (r + 1) ++ (spokes j').drop (r + 1) ++ [Z_out j']
    let preF' : List R3 := [Z_in j'] ++ (targetChords j').take r
    let sufF' : List R3 := if r + 1 < m then (spokes j').drop (r + 2) ++ [Z_out j'] else []
    have hr_tgt : r < (targetChords j').length := by omega
    have h_take_r1 : [Z_in j'] ++ (targetChords j').take (r + 1) = preF' ++ [S_r] := by
      dsimp only [preF', S_r]
      rw [List.take_succ_eq_append_getElem hr_tgt, List.getD_eq_getElem _ 0 hr_tgt, List.append_assoc]
    have h_drop_r : (spokes j').drop r = [q_r] ++ (spokes j').drop (r + 1) := by
      rw [List.drop_eq_getElem_cons hr]
      dsimp only [q_r]
      rw [List.getD_eq_getElem _ 0 hr]
      rfl
    have h_drop_r1 : (spokes j').drop (r + 1) ++ [Z_out j'] = [B_r] ++ sufF' := by
      by_cases hlt : r + 1 < m
      · dsimp only [B_r, sufF']
        rw [ite_eq_left_iff.mpr (fun h => False.elim (h hlt)),
            ite_eq_left_iff.mpr (fun h => False.elim (h hlt)),
            List.drop_eq_getElem_cons hlt, List.getD_eq_getElem _ 0 hlt]
        rfl
      · have hle : (spokes j').length ≤ r + 1 := by omega
        dsimp only [B_r, sufF']
        rw [ite_eq_right_iff.mpr (fun h => False.elim (hlt h)),
            ite_eq_right_iff.mpr (fun h => False.elim (hlt h)),
            List.drop_of_length_le hle]
        rfl
    have h_full_mid_split : full_mid = preF' ++ [S_r, q_r, B_r] ++ sufF' := by
      dsimp only [full_mid]
      rw [h_take_r1, h_drop_r, List.append_assoc _ ([q_r] ++ _) [Z_out j'],
          List.append_assoc [q_r] _ [Z_out j'], h_drop_r1]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    have h_full_post_split : full_post = preF' ++ [S_r, B_r] ++ sufF' := by
      dsimp only [full_post]
      rw [h_take_r1, List.append_assoc (preF' ++ [S_r]) _ [Z_out j'], h_drop_r1]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    let L₁' : List R3 := M_outer ++ preF'
    let L₂' : List R3 := sufF'
    have h_preF'_len : preF'.length = r + 1 := by
      simp [preF', List.length_take, hTargetLen]; omega
    have h_sufF'_len : sufF'.length = m - r - 1 := by
      by_cases hlt : r + 1 < m
      · simp [sufF', hlt, List.length_drop]; omega
      · simp [sufF', hlt]; omega
    have h_L1'_len : L₁'.length = K + r + 1 := by simp [L₁', K, h_preF'_len]; omega
    have h_full_mid_len : full_mid.length = m + 3 := by
      rw [h_full_mid_split]; simp [h_preF'_len, h_sufF'_len]; omega
    have hComp_L' : polys_mid[c.val]'c.isLt = L₁' ++ [S_r, q_r, B_r] ++ L₂' := by
      rw [hComp, h_full_mid_split]
      simp only [L₁', L₂', List.append_assoc]
    have hPost_L' : M_outer ++ full_post = L₁' ++ [S_r, B_r] ++ L₂' := by
      rw [h_full_post_split]
      simp only [L₁', L₂', List.append_assoc]
    let P := polys_mid[c.val]'c.isLt
    have hP_eq : P = M_outer ++ full_mid := hComp
    have hP_len : P.length = K + m + 3 := by
      rw [hP_eq]; simp [K, h_full_mid_len]; omega
    have h_nondeg_len : 1 ≤ L₁'.length + L₂'.length := by omega
    rw [hPost_L']
    refine hEarContract polys_mid c L₁' L₂' S_r q_r B_r hEmb hComp_L' h_nondeg_len hSrNeBr ?_ hOtherDisj
    intro idx hne1 hne2
    dsimp only
    let iv : ℕ := idx.val
    have hiv_P : iv < P.length := idx.isLt
    have h_prev_idx : (L₁'.length + P.length - 1) % P.length = K + r := by
      rw [h_L1'_len, hP_len]
      have hsum : (K + r + 1) + (K + m + 3) - 1 = (K + m + 3) + (K + r) := by omega
      rw [hsum, Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (by omega)
    have h_next_idx : L₁'.length + 2 = K + r + 3 := by omega
    change (if iv = (L₁'.length + P.length - 1) % P.length then
        segment ℝ (P[iv]'hiv_P) (P[(iv + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hiv_P))) ∩ Δ₂ ⊆ {S_r}
      else if iv = L₁'.length + 2 then
        segment ℝ (P[iv]'hiv_P) (P[(iv + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hiv_P))) ∩ Δ₂ ⊆ {B_r}
      else
        Disjoint (segment ℝ (P[iv]'hiv_P) (P[(iv + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hiv_P)))) Δ₂)
    rw [h_prev_idx, h_next_idx]
    have hidx_lt : iv < K + m + 3 := by omega
    have hne1' : iv ≠ K + r + 1 := by change iv ≠ L₁'.length at hne1; omega
    have hne2' : iv ≠ K + r + 2 := by change iv ≠ L₁'.length + 1 at hne2; omega
    have hU_getD : P[iv]'hiv_P = (M_outer ++ full_mid).getD iv 0 := by
      rw [getElem_eq_getD P 0 iv hiv_P, hP_eq]
    have hW_getD : P[(iv + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hiv_P)) =
        (M_outer ++ full_mid).getD ((iv + 1) % (K + m + 3)) 0 := by
      rw [getElem_eq_getD P 0 _ _]
      conv_lhs => rw [hP_len, hP_eq]
    split_ifs with h_eq_prev h_eq_next
    · 
      have hm_prev : (iv + 1) % (K + m + 3) = K + (r + 1) := by
        rw [h_eq_prev]
        have : K + r + 1 = K + (r + 1) := by omega
        rw [this]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hU_getD, hW_getD, hm_prev, getD_append_add M_outer full_mid 0 (r + 1) (by omega),
          h_eq_prev, getD_append_add M_outer full_mid 0 r (by omega)]
      have h := hMidInter r (by omega) (by omega) (by omega)
      simpa using h
    · 
      by_cases h_lt : r + 1 < m
      · have heq3 : iv = K + (r + 3) := by omega
        have hm_next : (iv + 1) % (K + m + 3) = K + (r + 4) := by
          have : iv + 1 = K + (r + 4) := by omega
          rw [this]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hU_getD, hW_getD, hm_next, getD_append_add M_outer full_mid 0 (r + 4) (by omega),
            heq3, getD_append_add M_outer full_mid 0 (r + 3) (by omega)]
        have h := hMidInter (r + 3) (by omega) (by omega) (by omega)
        have hne_r : r + 3 ≠ r := by omega
        simpa [hne_r] using h
      · have heq_end : iv = K + (m + 2) := by omega
        have hm_wrap : (iv + 1) % (K + m + 3) = 0 := by
          have : iv + 1 = K + m + 3 := by omega
          rw [this, Nat.mod_self]
        have hU_end : (M_outer ++ full_mid).getD iv 0 = Z_out j' := by
          rw [heq_end, getD_append_add M_outer full_mid 0 (m + 2) (by omega)]
          have hpref_len :
              ([Z_in j'] ++ (targetChords j').take (r + 1) ++ (spokes j').drop r).length = m + 2 := by
            simp [List.length_take, List.length_drop, hTargetLen]; omega
          have hm2_eq :
              m + 2 = ([Z_in j'] ++ (targetChords j').take (r + 1) ++ (spokes j').drop r).length + 0 := by
            omega
          dsimp only [full_mid]
          rw [hm2_eq, getD_append_add _ [Z_out j'] 0 0 (by simp)]
          simp
        have hW_end : (M_outer ++ full_mid).getD ((iv + 1) % (K + m + 3)) 0 = W_out j' := by
          rw [hm_wrap, getD_append_left M_outer full_mid 0 0 (by omega), hM0]
        rw [hU_getD, hW_getD, hU_end, hW_end]
        simpa [h_lt] using hOutInter
    · 
      rw [hU_getD, hW_getD]
      by_cases hz1 : iv + 1 < K
      · have hm1 : (iv + 1) % (K + m + 3) = iv + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hm1, getD_append_left M_outer full_mid 0 iv (by omega),
            getD_append_left M_outer full_mid 0 (iv + 1) hz1]
        exact hOuterDisj iv hz1
      · by_cases hz2 : iv = K - 1
        · have hm2 : (iv + 1) % (K + m + 3) = K + 0 := by
            have : iv + 1 = K := by omega
            rw [this, Nat.mod_eq_of_lt (by omega)]; omega
          have hU2 : (M_outer ++ full_mid).getD iv 0 = W_in j' := by
            rw [getD_append_left M_outer full_mid 0 iv (by omega), hz2, hMLast]
          have hW2 : (M_outer ++ full_mid).getD ((iv + 1) % (K + m + 3)) 0 = Z_in j' := by
            rw [hm2, getD_append_add M_outer full_mid 0 0 (by omega)]
            simp [full_mid]
          rw [hU2, hW2]
          exact hInDisj
        · by_cases hz3 : iv < K + m + 2
          · let a := iv - K
            have ha_lt : a < m + 2 := by omega
            have hidx_a : iv = K + a := by omega
            have hm3 : (iv + 1) % (K + m + 3) = K + (a + 1) := by
              have : iv + 1 = K + (a + 1) := by omega
              rw [this]
              exact Nat.mod_eq_of_lt (by omega)
            rw [hm3, getD_append_add M_outer full_mid 0 (a + 1) (by omega),
                hidx_a, getD_append_add M_outer full_mid 0 a (by omega)]
            have ha_ne0 : a ≠ r := by omega
            have ha_ne1 : a ≠ r + 1 := by omega
            have ha_ne2 : a ≠ r + 2 := by omega
            have ha_ne3 : a ≠ r + 3 := by omega
            have h := hMidInter a ha_lt ha_ne1 ha_ne2
            simpa [ha_ne0, ha_ne3] using h
          · have hz4 : iv = K + (m + 2) := by omega
            have h_lt : r + 1 < m := by omega
            have hm4 : (iv + 1) % (K + m + 3) = 0 := by
              have : iv + 1 = K + m + 3 := by omega
              rw [this, Nat.mod_self]
            have hU4 : (M_outer ++ full_mid).getD iv 0 = Z_out j' := by
              rw [hz4, getD_append_add M_outer full_mid 0 (m + 2) (by omega)]
              have hpref_len :
                  ([Z_in j'] ++ (targetChords j').take (r + 1) ++ (spokes j').drop r).length = m + 2 := by
                simp [List.length_take, List.length_drop, hTargetLen]; omega
              have hm2_eq :
                  m + 2 = ([Z_in j'] ++ (targetChords j').take (r + 1) ++ (spokes j').drop r).length + 0 := by
                omega
              dsimp only [full_mid]
              rw [hm2_eq, getD_append_add _ [Z_out j'] 0 0 (by simp)]
              simp
            have hW4 : (M_outer ++ full_mid).getD ((iv + 1) % (K + m + 3)) 0 = W_out j' := by
              rw [hm4, getD_append_left M_outer full_mid 0 0 (by omega), hM0]
            rw [hU4, hW4]
            simpa [h_lt] using hOutInter

  
  have frame_get_orb : ∀ (chF : Fin k → List R3) (idx : ℕ)
      (h : idx < (assembleCollarFrame j0 strand chF bgPolys orbs).length)
      (h_orb : idx < orbs.length),
      (assembleCollarFrame j0 strand chF bgPolys orbs)[idx]'h =
        assembleCollarOrbit j0 strand chF (orbs[idx]'h_orb) := by
    intro chF idx h h_orb
    unfold assembleCollarFrame at h ⊢
    rw [List.getElem_append_left (by simp [h_orb]), List.getElem_map]

  have frame_get_bg : ∀ (chF : Fin k → List R3) (idx : ℕ)
      (h : idx < (assembleCollarFrame j0 strand chF bgPolys orbs).length)
      (h_not_orb : ¬ idx < orbs.length)
      (hbg : idx - orbs.length < bgPolys.length),
      (assembleCollarFrame j0 strand chF bgPolys orbs)[idx]'h =
        bgPolys[idx - orbs.length]'hbg := by
    intro chF idx h h_not_orb hbg
    unfold assembleCollarFrame at h ⊢
    rw [List.getElem_append_right (by simp; omega)]
    simp

  
  have active_window_and_disj :
      ∀ (chFn : Fin k → List R3) (j' : Fin k),
        (∀ p : Fin k, 1 ≤ (chFn p).length) →
        let P_init := assembleCollarFrame j0 strand chFn bgPolys orbs
        ∃ (c : Fin orbs.length) (M_outer : List R3),
          c.val < P_init.length ∧
          2 ≤ M_outer.length ∧
          M_outer.getD 0 0 = W_out j' ∧
          M_outer.getD (M_outer.length - 1) 0 = W_in j' ∧
          (∀ ch : List R3,
            let F_upd := assembleCollarFrame j0 strand (Function.update chFn j' ch) bgPolys orbs
            let P_rot := P_init.set c.val (M_outer ++ ([Z_in j'] ++ ch ++ [Z_out j']))
            (IsEmbeddedPolygonalLink F_upd →
              IsEmbeddedPolygonalLink P_rot ∧ PLLinkIsotopic F_upd P_rot) ∧
            (IsEmbeddedPolygonalLink P_rot →
              IsEmbeddedPolygonalLink F_upd ∧ PLLinkIsotopic P_rot F_upd)) ∧
          (∀ Δ : Set R3,
            (∀ p : Fin k, ∀ idx : ℕ, idx + 1 < (extPts p).length →
              Disjoint (segment ℝ ((extPts p).getD idx 0) ((extPts p).getD (idx + 1) 0)) Δ) →
            (∀ P ∈ bgPolys, ∀ idx < P.length,
              Disjoint (segment ℝ (P.getD idx 0) (P.getD ((idx + 1) % P.length) 0)) Δ) →
            (∀ p : Fin k,
              Disjoint (segment ℝ (Q_in p) (W_in p)) Δ ∧
              Disjoint (segment ℝ (W_out p) (Q_out p)) Δ) →
            (∀ p : Fin k, p ≠ j' →
              Disjoint (segment ℝ (W_in p) (Z_in p)) Δ ∧
              Disjoint (segment ℝ (Z_out p) (W_out p)) Δ) →
            (∀ p : Fin k, p ≠ j' →
              let full_p := [Z_in p] ++ chFn p ++ [Z_out p]
              ∀ a : ℕ, a + 1 < full_p.length →
                Disjoint (segment ℝ (full_p.getD a 0) (full_p.getD (a + 1) 0)) Δ) →
            (∀ i : Fin P_init.length, i.val ≠ c.val →
              Disjoint (plPolyImage (P_init[i.val]'i.isLt)) Δ) ∧
            SegDisj Δ M_outer) := by
    intro chFn j' hChLen
    dsimp only
    set P_init := assembleCollarFrame j0 strand chFn bgPolys orbs
    obtain ⟨c, hc_mem, hc_uniq⟩ := hPart j'
    dsimp only at hc_mem hc_uniq
    let L : List (Fin k) := orbs[c.val]'c.isLt
    let r_L : ℕ := L.length
    obtain ⟨hr_pos, hNd, hStepL⟩ := hOrbs L (List.getElem_mem c.isLt)
    have hLen_init : P_init.length = orbs.length + bgPolys.length := by
      simp [P_init, assembleCollarFrame]
    have hc_lt_init : c.val < P_init.length := by omega
    obtain ⟨s, hs, hLs⟩ := List.mem_iff_getElem.mp hc_mem
    change s < r_L at hs
    change L[s]'hs = j' at hLs
    let v : ℕ → Fin k := fun t => L.getD ((s + t) % r_L) j0
    have hv0 : v 0 = j' := by
      dsimp [v]
      rw [Nat.mod_eq_of_lt hs, List.getD_eq_getElem L j0 hs, hLs]
    have hvr : v r_L = j' := by
      dsimp [v]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hs, List.getD_eq_getElem L j0 hs, hLs]
    have hv_ne : ∀ t < r_L - 1, v (t + 1) ≠ j' := by
      intro t ht heq
      dsimp [v] at heq
      have hmod_lt : (s + (t + 1)) % r_L < r_L := Nat.mod_lt _ hr_pos
      rw [List.getD_eq_getElem L j0 hmod_lt, ← hLs] at heq
      have hinj := (hNd.getElem_inj_iff (i := (s + (t + 1)) % r_L) (hi := hmod_lt)
        (j := s) (hj := hs)).mp heq
      by_cases hsum : s + (t + 1) < r_L
      · rw [Nat.mod_eq_of_lt hsum] at hinj
        omega
      · have hsub_lt : s + (t + 1) - r_L < s := by omega
        have hdecomp : s + (t + 1) = r_L + (s + (t + 1) - r_L) := by omega
        rw [hdecomp, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hinj
        omega
    have hv_next : ∀ t : ℕ, inOfInv (nextIn (v t)) = v (t + 1) := by
      intro t
      let u := (s + t) % r_L
      have hu : u < r_L := Nat.mod_lt _ hr_pos
      have hstep := congrArg inOfInv (hStepL u hu)
      rw [(hInInv _).2] at hstep
      have hmod : (u + 1) % r_L = (s + (t + 1)) % r_L := by
        dsimp [u]
        rw [Nat.mod_add_mod, Nat.add_assoc]
      dsimp [v]
      rw [← hmod]
      exact hstep.symm
    let bridge : ℕ → List R3 := fun t =>
      [W_out (v t)] ++ extPts (v t) ++ [W_in (v (t + 1)), Z_in (v (t + 1))] ++
      chFn (v (t + 1)) ++ [Z_out (v (t + 1))]
    let lastPiece : List R3 :=
      [W_out (v (r_L - 1))] ++ extPts (v (r_L - 1)) ++ [W_in j']
    let M_outer : List R3 := (List.range (r_L - 1)).flatMap bridge ++ lastPiece
    have h_last_len : 4 ≤ lastPiece.length := by
      have := (hExtEnds (v (r_L - 1))).1
      simp [lastPiece]; omega
    have hM_len : 2 ≤ M_outer.length := by
      simp [M_outer]; omega
    have hM0 : M_outer.getD 0 0 = W_out j' := by
      by_cases hr1 : r_L = 1
      · have hM_eq : M_outer = lastPiece := by simp [M_outer, hr1]
        have hv0' : v (r_L - 1) = j' := by rw [hr1]; exact hv0
        rw [hM_eq]
        simp [lastPiece, hv0']
      · have hr_ge2 : 1 + (r_L - 2) = r_L - 1 := by omega
        have hrange : (List.range (r_L - 1)).flatMap bridge =
            bridge 0 ++ (List.range (r_L - 2)).flatMap (fun d => bridge (1 + d)) := by
          rw [← hr_ge2]
          simpa using flatMap_range_add 1 (r_L - 2) bridge
        have hbr0_len : 0 < (bridge 0).length := by simp [bridge]
        dsimp only [M_outer]
        rw [hrange, List.append_assoc, getD_append_left (bridge 0) _ 0 0 hbr0_len]
        simp [bridge, hv0]
    have hMLast : M_outer.getD (M_outer.length - 1) 0 = W_in j' := by
      let preM := (List.range (r_L - 1)).flatMap bridge ++ ([W_out (v (r_L - 1))] ++ extPts (v (r_L - 1)))
      have hM_assoc : M_outer = preM ++ [W_in j'] := by
        simp [M_outer, lastPiece, preM, List.append_assoc]
      have hidx_eq : M_outer.length - 1 = preM.length + 0 := by
        rw [hM_assoc]; simp
      rw [hidx_eq, hM_assoc, getD_append_add preM [W_in j'] 0 0 (by simp)]
      simp
    refine ⟨c, M_outer, hc_lt_init, hM_len, hM0, hMLast, ?_, ?_⟩
    · 
      intro ch
      set chFn' := Function.update chFn j' ch
      set F_upd := assembleCollarFrame j0 strand chFn' bgPolys orbs
      set P_rot := P_init.set c.val (M_outer ++ ([Z_in j'] ++ ch ++ [Z_out j']))
      have hLen_F : F_upd.length = orbs.length + bgPolys.length := by
        simp [F_upd, assembleCollarFrame]
      have hLen_rot : P_rot.length = P_init.length := List.length_set
      have hNonActEq : ∀ idx : ℕ, (hF : idx < F_upd.length) → (hR : idx < P_rot.length) →
          idx ≠ c.val → F_upd[idx]'hF = P_rot[idx]'hR := by
        intro idx hF hR hne
        have hI : idx < P_init.length := by omega
        have hRot_i : P_rot[idx]'hR = P_init[idx]'hI := by
          dsimp [P_rot]
          rw [List.getElem_set_of_ne (Ne.symm hne)]
        rw [hRot_i]
        by_cases h_orb : idx < orbs.length
        · have hF_orb : F_upd[idx]'hF = assembleCollarOrbit j0 strand chFn' (orbs[idx]'h_orb) :=
            frame_get_orb chFn' idx hF h_orb
          have hI_orb : P_init[idx]'hI = assembleCollarOrbit j0 strand chFn (orbs[idx]'h_orb) :=
            frame_get_orb chFn idx hI h_orb
          rw [hF_orb, hI_orb]
          have hj'_not_mem : j' ∉ orbs[idx]'h_orb := by
            intro hmem
            have heq_c : (⟨idx, h_orb⟩ : Fin orbs.length) = c := hc_uniq ⟨idx, h_orb⟩ hmem
            exact hne (congrArg Fin.val heq_c)
          let L' := orbs[idx]'h_orb
          have hr'_pos : 1 ≤ L'.length := (hOrbs L' (List.getElem_mem h_orb)).1
          unfold assembleCollarOrbit
          apply flatMap_congr
          intro a _ha
          have ha_next : (a + 1) % L'.length < L'.length := Nat.mod_lt _ hr'_pos
          have h_elem_mem : L'.getD ((a + 1) % L'.length) j0 ∈ L' := by
            rw [List.getD_eq_getElem L' j0 ha_next]
            exact List.getElem_mem ha_next
          have h_elem_ne : L'.getD ((a + 1) % L'.length) j0 ≠ j' :=
            fun h => hj'_not_mem (h ▸ h_elem_mem)
          change strand (L'.getD a j0) ++ chFn' (L'.getD ((a + 1) % L'.length) j0) =
            strand (L'.getD a j0) ++ chFn (L'.getD ((a + 1) % L'.length) j0)
          dsimp only [chFn']
          rw [Function.update_of_ne h_elem_ne]
        · have hbg_lt : idx - orbs.length < bgPolys.length := by omega
          rw [frame_get_bg chFn' idx hF h_orb hbg_lt, frame_get_bg chFn idx hI h_orb hbg_lt]
      
      let origBlk : ℕ → List R3 := fun idx =>
        strand (L.getD idx j0) ++ chFn' (L.getD ((idx + 1) % r_L) j0)
      let rotBlk : ℕ → List R3 := fun t =>
        strand (v t) ++ chFn' (v (t + 1))
      let X : List R3 := (List.range s).flatMap origBlk
      let Y : List R3 := (List.range (r_L - s)).flatMap (fun d => origBlk (s + d))
      have hFc_eq : F_upd[c.val]'(by omega) = X ++ Y := by
        have h1 : F_upd[c.val]'(by omega) = assembleCollarOrbit j0 strand chFn' L :=
          frame_get_orb chFn' c.val (by change c.val < F_upd.length; omega) c.isLt
        rw [h1]
        unfold assembleCollarOrbit
        change (List.range r_L).flatMap origBlk = X ++ Y
        have hr_split : r_L = s + (r_L - s) := by omega
        conv_lhs => rw [hr_split]
        exact flatMap_range_add s (r_L - s) origBlk
      have hYX_rot : Y ++ X = (List.range r_L).flatMap rotBlk := by
        have hr_split2 : r_L = (r_L - s) + s := by omega
        conv_rhs => rw [hr_split2]
        rw [flatMap_range_add (r_L - s) s rotBlk]
        congr 1
        · apply flatMap_congr
          intro d hd
          rw [List.mem_range] at hd
          have hsd : s + d < r_L := by omega
          have hvd : v d = L.getD (s + d) j0 := by
            dsimp [v]; rw [Nat.mod_eq_of_lt hsd]
          have hvd1 : v (d + 1) = L.getD ((s + d + 1) % r_L) j0 := by
            dsimp [v]; rw [Nat.add_assoc]
          dsimp [origBlk, rotBlk]
          rw [hvd, hvd1]
        · apply flatMap_congr
          intro a ha
          rw [List.mem_range] at ha
          have ha_lt : a < r_L := by omega
          have hsum1 : s + (r_L - s + a) = r_L + a := by omega
          have hsum2 : s + (r_L - s + a + 1) = r_L + (a + 1) := by omega
          have hva : v (r_L - s + a) = L.getD a j0 := by
            dsimp [v]; rw [hsum1, Nat.add_mod_left, Nat.mod_eq_of_lt ha_lt]
          have hva1 : v (r_L - s + a + 1) = L.getD ((a + 1) % r_L) j0 := by
            dsimp [v]; rw [hsum2, Nat.add_mod_left]
          dsimp [origBlk, rotBlk]
          rw [hva, hva1]
      have h_tele : ∀ d : ℕ, d ≤ r_L - 1 →
          (List.range d).flatMap rotBlk ++ [Z_out (v d)] =
            [Z_out j'] ++ (List.range d).flatMap bridge := by
        intro d
        induction d with
        | zero =>
            intro _
            simp [hv0]
        | succ d ih =>
            intro hd1
            have hd_lt : d < r_L - 1 := by omega
            have hne_d1 : v (d + 1) ≠ j' := hv_ne d hd_lt
            have hblk_d : rotBlk d ++ [Z_out (v (d + 1))] = [Z_out (v d)] ++ bridge d := by
              dsimp [rotBlk, strand, bridge, chFn']
              rw [hv_next d, Function.update_of_ne hne_d1]
            rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
                List.append_assoc _ (rotBlk d) _, hblk_d,
                ← List.append_assoc _ [Z_out (v d)] (bridge d), ih (by omega),
                List.append_assoc, List.flatMap_append, List.flatMap_singleton]
      have hYX_tail : Y ++ X = [Z_out j'] ++ (M_outer ++ ([Z_in j'] ++ ch)) := by
        rw [hYX_rot]
        have hr_succ : r_L = (r_L - 1) + 1 := by omega
        conv_lhs => rw [hr_succ]
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
        have hlast_blk : rotBlk (r_L - 1) =
            [Z_out (v (r_L - 1))] ++ (lastPiece ++ ([Z_in j'] ++ ch)) := by
          have hr1_eq : r_L - 1 + 1 = r_L := by omega
          dsimp [rotBlk, strand, lastPiece, chFn']
          rw [hv_next (r_L - 1), hr1_eq, hvr, Function.update_self]
          simp only [List.append_assoc, List.cons_append, List.nil_append]
        rw [hlast_blk, ← List.append_assoc _ [Z_out (v (r_L - 1))] _,
            h_tele (r_L - 1) le_rfl]
        simp only [M_outer, List.append_assoc]
      let U_tail : List R3 := M_outer ++ ([Z_in j'] ++ ch)
      have hProt_c : P_rot[c.val]'(by omega) = U_tail ++ [Z_out j'] := by
        dsimp [P_rot, U_tail]
        rw [List.getElem_set_self]
        simp only [List.append_assoc, List.cons_append]
      have hShiftFwd : Relation.ReflTransGen CyclicShiftStep
          (F_upd[c.val]'(by omega)) (P_rot[c.val]'(by omega)) := by
        rw [hFc_eq, hProt_c]
        have h1 : Relation.ReflTransGen CyclicShiftStep (X ++ Y) ([Z_out j'] ++ U_tail) := by
          rw [← hYX_tail]
          exact hShiftSwap X Y
        exact Relation.ReflTransGen.trans h1 (hShiftSwap [Z_out j'] U_tail)
      have hShiftBwd : Relation.ReflTransGen CyclicShiftStep
          (P_rot[c.val]'(by omega)) (F_upd[c.val]'(by omega)) := by
        rw [hFc_eq, hProt_c]
        have h1 : Relation.ReflTransGen CyclicShiftStep (U_tail ++ [Z_out j']) (Y ++ X) := by
          rw [hYX_tail]
          exact hShiftSwap U_tail [Z_out j']
        exact Relation.ReflTransGen.trans h1 (hShiftSwap Y X)
      constructor
      · intro hEmbF
        refine hShiftLift F_upd P_rot hEmbF (by omega) ?_
        intro i hiR
        by_cases hic : i.val = c.val
        · have hF_i : F_upd[i.val]'i.isLt = F_upd[c.val]'(by omega) := by congr 1
          have hR_i : P_rot[i.val]'hiR = P_rot[c.val]'(by omega) := by congr 1
          rw [hF_i, hR_i]
          exact hShiftFwd
        · rw [hNonActEq i.val i.isLt hiR hic]
      · intro hEmbR
        refine hShiftLift P_rot F_upd hEmbR (by omega) ?_
        intro i hiF
        by_cases hic : i.val = c.val
        · have hR_i : P_rot[i.val]'i.isLt = P_rot[c.val]'(by omega) := by congr 1
          have hF_i : F_upd[i.val]'hiF = F_upd[c.val]'(by omega) := by congr 1
          rw [hR_i, hF_i]
          exact hShiftBwd
        · rw [← hNonActEq i.val hiF i.isLt hic]
    · 
      intro Δ hExtΔ hBgΔ hQWΔ hWZΔ hFullΔ
      have hExtPiece : ∀ p : Fin k,
          SegDisj Δ ([W_out p] ++ extPts p ++ [W_in (inOfInv (nextIn p))]) := by
        intro p
        obtain ⟨hext_len, hext0, hextLast⟩ := hExtEnds p
        have hseg_ext : SegDisj Δ (extPts p) := hExtΔ p
        have h1 : SegDisj Δ ([W_out p] ++ extPts p) := by
          apply seg_prepend Δ (W_out p) (extPts p) (by omega) _ hseg_ext
          rw [hext0]
          exact (hQWΔ p).2
        have hlen1 : 1 ≤ ([W_out p] ++ extPts p).length := by simp
        have hlast1 :
            ([W_out p] ++ extPts p).getD (([W_out p] ++ extPts p).length - 1) 0 =
              Q_in (inOfInv (nextIn p)) := by
          have heq : ([W_out p] ++ extPts p).length - 1 = [W_out p].length + ((extPts p).length - 1) := by
            simp; omega
          rw [heq, getD_append_add [W_out p] (extPts p) 0 ((extPts p).length - 1) (by omega)]
          exact hextLast
        apply seg_append Δ ([W_out p] ++ extPts p) (W_in (inOfInv (nextIn p))) hlen1 h1
        rw [hlast1]
        exact (hQWΔ (inOfInv (nextIn p))).1
      have hBridgeStep : ∀ p : Fin k,
          let q := inOfInv (nextIn p)
          q ≠ j' →
          SegDisj Δ (([W_out p] ++ extPts p ++ [W_in q, Z_in q] ++ chFn q ++ [Z_out q]) ++ [W_out q]) := by
        intro p q hq_ne
        have hp1 : SegDisj Δ ([W_out p] ++ extPts p ++ [W_in q]) := hExtPiece p
        have hp2 : SegDisj Δ ([W_in q] ++ [Z_in q]) := seg_pair Δ _ _ (hWZΔ q hq_ne).1
        have hp12 : SegDisj Δ ([W_out p] ++ extPts p ++ [W_in q] ++ [Z_in q]) :=
          seg_glue Δ ([W_out p] ++ extPts p) (W_in q) [Z_in q] hp1 hp2
        have hp3 : SegDisj Δ ([Z_in q] ++ (chFn q ++ [Z_out q])) := by
          have : [Z_in q] ++ (chFn q ++ [Z_out q]) = [Z_in q] ++ chFn q ++ [Z_out q] := by
            simp only [List.append_assoc]
          rw [this]
          exact hFullΔ q hq_ne
        have hp123 : SegDisj Δ (([W_out p] ++ extPts p ++ [W_in q]) ++ [Z_in q] ++ (chFn q ++ [Z_out q])) :=
          seg_glue Δ ([W_out p] ++ extPts p ++ [W_in q]) (Z_in q) (chFn q ++ [Z_out q]) hp12 hp3
        have hp123' : SegDisj Δ (([W_out p] ++ extPts p ++ [W_in q, Z_in q] ++ chFn q) ++ [Z_out q]) := by
          simpa [List.append_assoc] using hp123
        have hp4 : SegDisj Δ ([Z_out q] ++ [W_out q]) := seg_pair Δ _ _ (hWZΔ q hq_ne).2
        have hp1234 := seg_glue Δ ([W_out p] ++ extPts p ++ [W_in q, Z_in q] ++ chFn q) (Z_out q) [W_out q] hp123' hp4
        simpa [List.append_assoc] using hp1234
      have hOuterPrefix : ∀ d : ℕ, d ≤ r_L - 1 →
          SegDisj Δ ((List.range d).flatMap bridge ++ [W_out (v d)]) := by
        intro d
        induction d with
        | zero =>
            intro _ b hb
            simp at hb
        | succ d ih =>
            intro hd1
            have hd_lt : d < r_L - 1 := by omega
            have hstep_d : SegDisj Δ (bridge d ++ [W_out (v (d + 1))]) := by
              have h := hBridgeStep (v d) (by rw [hv_next d]; exact hv_ne d hd_lt)
              simpa [bridge, hv_next d, List.append_assoc] using h
            let brTail := extPts (v d) ++ [W_in (v (d + 1)), Z_in (v (d + 1))] ++
              chFn (v (d + 1)) ++ [Z_out (v (d + 1))] ++ [W_out (v (d + 1))]
            have hbr_eq : bridge d ++ [W_out (v (d + 1))] = [W_out (v d)] ++ brTail := by
              simp [bridge, brTail, List.append_assoc]
            rw [hbr_eq] at hstep_d
            have hglued := seg_glue Δ ((List.range d).flatMap bridge) (W_out (v d)) brTail
              (ih (by omega)) hstep_d
            rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
            simpa [bridge, brTail, List.append_assoc] using hglued
      have hM_outer_disj : SegDisj Δ M_outer := by
        have hpref := hOuterPrefix (r_L - 1) le_rfl
        have hlast : SegDisj Δ ([W_out (v (r_L - 1))] ++ (extPts (v (r_L - 1)) ++ [W_in j'])) := by
          have h := hExtPiece (v (r_L - 1))
          have hvn : inOfInv (nextIn (v (r_L - 1))) = j' := by
            rw [hv_next (r_L - 1), show r_L - 1 + 1 = r_L by omega, hvr]
          rw [hvn] at h
          simpa [List.append_assoc] using h
        have hglued := seg_glue Δ ((List.range (r_L - 1)).flatMap bridge) (W_out (v (r_L - 1)))
          (extPts (v (r_L - 1)) ++ [W_in j']) hpref hlast
        simpa [M_outer, lastPiece, List.append_assoc] using hglued
      refine ⟨?_, hM_outer_disj⟩
      intro i hi_ne
      let iv : ℕ := i.val
      have hiv_lt : iv < P_init.length := i.isLt
      change Disjoint (plPolyImage (P_init[iv]'hiv_lt)) Δ
      by_cases h_orb : iv < orbs.length
      · have hPi_eq : P_init[iv]'hiv_lt = assembleCollarOrbit j0 strand chFn (orbs[iv]'h_orb) :=
          frame_get_orb chFn iv hiv_lt h_orb
        rw [hPi_eq]
        let L' := orbs[iv]'h_orb
        let r' := L'.length
        obtain ⟨hr'_pos, _hNd', hStepL'⟩ := hOrbs L' (List.getElem_mem h_orb)
        have hj'_not_L' : j' ∉ L' := by
          intro hmem
          have heq_c : (⟨iv, h_orb⟩ : Fin orbs.length) = c := hc_uniq ⟨iv, h_orb⟩ hmem
          exact hi_ne (congrArg Fin.val heq_c)
        let u : ℕ → Fin k := fun t => L'.getD (t % r') j0
        have hu_ne : ∀ t : ℕ, u t ≠ j' := by
          intro t heq
          have hmod : t % r' < r' := Nat.mod_lt _ hr'_pos
          have hmem : u t ∈ L' := by
            dsimp [u]; rw [List.getD_eq_getElem L' j0 hmod]; exact List.getElem_mem hmod
          exact hj'_not_L' (heq ▸ hmem)
        have hu_next : ∀ t : ℕ, inOfInv (nextIn (u t)) = u (t + 1) := by
          intro t
          have hmod : t % r' < r' := Nat.mod_lt _ hr'_pos
          have hst := congrArg inOfInv (hStepL' (t % r') hmod)
          rw [(hInInv _).2] at hst
          have hm : (t % r' + 1) % r' = (t + 1) % r' := Nat.mod_add_mod t r' 1
          dsimp [u]; rw [← hm]; exact hst.symm
        let orbBlk : ℕ → List R3 := fun idx =>
          strand (L'.getD idx j0) ++ chFn (L'.getD ((idx + 1) % r') j0)
        have hOrbStep : ∀ t : ℕ, t < r' →
            SegDisj Δ ([Z_out (u t)] ++
              ([W_out (u t)] ++ extPts (u t) ++ [W_in (u (t + 1)), Z_in (u (t + 1))] ++
               chFn (u (t + 1)) ++ [Z_out (u (t + 1))])) := by
          intro t _
          have ha1 : SegDisj Δ ([Z_out (u t)] ++ [W_out (u t)]) :=
            seg_pair Δ _ _ (hWZΔ (u t) (hu_ne t)).2
          have ha2 : SegDisj Δ ([W_out (u t)] ++ (extPts (u t) ++ [W_in (u (t + 1))])) := by
            have h := hExtPiece (u t)
            rw [hu_next t] at h
            simpa [List.append_assoc] using h
          have ha12 := seg_glue Δ [Z_out (u t)] (W_out (u t)) (extPts (u t) ++ [W_in (u (t + 1))]) ha1 ha2
          have ha12' : SegDisj Δ (([Z_out (u t), W_out (u t)] ++ extPts (u t)) ++ [W_in (u (t + 1))]) := by
            simpa [List.append_assoc] using ha12
          have ha3 : SegDisj Δ ([W_in (u (t + 1))] ++ [Z_in (u (t + 1))]) :=
            seg_pair Δ _ _ (hWZΔ (u (t + 1)) (hu_ne (t + 1))).1
          have ha123 := seg_glue Δ ([Z_out (u t), W_out (u t)] ++ extPts (u t))
            (W_in (u (t + 1))) [Z_in (u (t + 1))] ha12' ha3
          have ha4 : SegDisj Δ ([Z_in (u (t + 1))] ++ (chFn (u (t + 1)) ++ [Z_out (u (t + 1))])) := by
            have heq_assoc :
                [Z_in (u (t + 1))] ++ (chFn (u (t + 1)) ++ [Z_out (u (t + 1))]) =
                  [Z_in (u (t + 1))] ++ chFn (u (t + 1)) ++ [Z_out (u (t + 1))] := by
              simp only [List.append_assoc]
            rw [heq_assoc]
            exact hFullΔ (u (t + 1)) (hu_ne (t + 1))
          have ha1234 := seg_glue Δ ([Z_out (u t), W_out (u t)] ++ extPts (u t) ++ [W_in (u (t + 1))])
            (Z_in (u (t + 1))) (chFn (u (t + 1)) ++ [Z_out (u (t + 1))]) ha123 ha4
          simpa [List.append_assoc] using ha1234
        have hOrbInd : ∀ d : ℕ, d ≤ r' →
            SegDisj Δ ((List.range d).flatMap orbBlk ++ [Z_out (u d)]) := by
          intro d
          induction d with
          | zero =>
              intro _ b hb
              simp at hb
          | succ d ih =>
              intro hd1
              have hd_lt : d < r' := by omega
              have hud_eq : L'.getD d j0 = u d := by
                dsimp [u]; rw [Nat.mod_eq_of_lt hd_lt]
              have hblk_eq : orbBlk d ++ [Z_out (u (d + 1))] =
                  [Z_out (u d)] ++
                  ([W_out (u d)] ++ extPts (u d) ++ [W_in (u (d + 1)), Z_in (u (d + 1))] ++
                   chFn (u (d + 1)) ++ [Z_out (u (d + 1))]) := by
                dsimp [orbBlk, strand, u]
                rw [hud_eq, hu_next d]
              have hglued := seg_glue Δ ((List.range d).flatMap orbBlk) (Z_out (u d))
                ([W_out (u d)] ++ extPts (u d) ++ [W_in (u (d + 1)), Z_in (u (d + 1))] ++
                 chFn (u (d + 1)) ++ [Z_out (u (d + 1))])
                (ih (by omega)) (hOrbStep d hd_lt)
              rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
                  List.append_assoc _ (orbBlk d) _, hblk_eq]
              simpa [List.append_assoc] using hglued
        let V := assembleCollarOrbit j0 strand chFn L'
        have hr'_split : r' = 1 + (r' - 1) := by omega
        have hV_split : V = orbBlk 0 ++ (List.range (r' - 1)).flatMap (fun d => orbBlk (1 + d)) := by
          dsimp [V, assembleCollarOrbit]
          change (List.range r').flatMap orbBlk = _
          conv_lhs => rw [hr'_split]
          simpa using flatMap_range_add 1 (r' - 1) orbBlk
        have hblk0_len : 7 ≤ (orbBlk 0).length := by
          have h1 := (hExtEnds (L'.getD 0 j0)).1
          have h2 := hChLen (L'.getD ((0 + 1) % r') j0)
          simp only [orbBlk, strand, List.length_append, List.length_cons, List.length_nil]
          omega
        have hV_len : 3 ≤ V.length := by
          rw [hV_split]; simp; omega
        have hV0 : V.getD 0 0 = Z_out (u 0) := by
          rw [hV_split, getD_append_left (orbBlk 0) _ 0 0 (by omega)]
          have hu0_eq : L'.getD 0 j0 = u 0 := by simp [u]
          dsimp [orbBlk, strand]
          rw [hu0_eq]
          simp
        have hur' : u r' = u 0 := by dsimp [u]; simp
        have hV_closed : SegDisj Δ (V ++ [V.getD 0 0]) := by
          rw [hV0, ← hur']
          exact hOrbInd r' le_rfl
        exact closed_poly_disj Δ V hV_len hV_closed
      · 
        have hbg_lt : iv - orbs.length < bgPolys.length := by omega
        have hPi_bg : P_init[iv]'hiv_lt = bgPolys[iv - orbs.length]'hbg_lt :=
          frame_get_bg chFn iv hiv_lt h_orb hbg_lt
        rw [hPi_bg]
        let P := bgPolys[iv - orbs.length]'hbg_lt
        have hP_mem : P ∈ bgPolys := List.getElem_mem hbg_lt
        have hP_len : 3 ≤ P.length := hBgLen P hP_mem
        rw [hImgEq P hP_len]
        unfold plEdgeUnion
        rw [Set.disjoint_left]
        intro y hyU hyΔ
        rw [Set.mem_iUnion] at hyU
        rcases hyU with ⟨e, hySeg⟩
        rw [getElem_eq_getD P 0 e.val e.isLt,
            getElem_eq_getD P 0 ((e.val + 1) % P.length) _] at hySeg
        exact Set.disjoint_left.mp (hBgΔ P hP_mem e.val e.isLt) hySeg hyΔ

  
  let curChords : ℕ → Fin k → List R3 :=
    fun n p => if p.val < n then targetChords p else spokes p
  let F_at : ℕ → List (List R3) :=
    fun n => assembleCollarFrame j0 strand (curChords n) bgPolys orbs

  have hCurChoice : ∀ (n : ℕ) (p : Fin k),
      curChords n p = spokes p ∨ curChords n p = targetChords p := by
    intro n p
    dsimp [curChords]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl

  have hCurLen : ∀ (n : ℕ) (p : Fin k), 1 ≤ (curChords n p).length := by
    intro n p
    rcases hCurChoice n p with h | h <;> rw [h]
    · exact (hChordLen p).1
    · rw [(hChordLen p).2]; exact (hChordLen p).1

  have hCur0 : curChords 0 = spokes := by
    funext p
    simp [curChords]

  have hOuter : ∀ n : ℕ, n ≤ k →
      IsEmbeddedPolygonalLink (F_at n) ∧ PLLinkIsotopic (F_at 0) (F_at n) := by
    intro n
    induction n with
    | zero =>
        intro _
        refine ⟨?_, Relation.ReflTransGen.refl⟩
        dsimp [F_at]
        rw [hCur0]
        exact hEmbInit
    | succ n ih =>
        intro hn1
        have hn : n < k := Nat.lt_of_succ_le hn1
        obtain ⟨hEmb_n, hIso_n⟩ := ih (Nat.le_of_lt hn)
        let j' : Fin k := ⟨n, hn⟩
        let chFn := curChords n
        let P_init := F_at n
        obtain ⟨c, M_outer, hc_lt, hM_len, hM0, hMLast, hRot, hDisjExt⟩ :=
          active_window_and_disj chFn j' (hCurLen n)
        have hc_lt' : c.val < P_init.length := hc_lt
        have h_chFn_j' : chFn j' = spokes j' := by
          dsimp [chFn, curChords, j']
          exact ite_eq_right_iff.mpr (fun h => False.elim (lt_irrefl n h))
        have h_upd_spokes : Function.update chFn j' (spokes j') = chFn := by
          rw [← h_chFn_j', Function.update_eq_self]
        obtain ⟨hEmb_rot0, hIso_rot0⟩ := (hRot (spokes j')).1 (by
          rw [h_upd_spokes]
          exact hEmb_n)
        let m := (spokes j').length
        let full_at : ℕ → List R3 := fun r =>
          [Z_in j'] ++ (targetChords j').take r ++ (spokes j').drop r ++ [Z_out j']
        let P_step : ℕ → List (List R3) := fun r =>
          P_init.set c.val (M_outer ++ full_at r)
        have hStep0_eq : P_step 0 =
            P_init.set c.val (M_outer ++ ([Z_in j'] ++ spokes j' ++ [Z_out j'])) := by
          dsimp [P_step, full_at]
          simp
        have hInner : ∀ r : ℕ, r ≤ m →
            IsEmbeddedPolygonalLink (P_step r) ∧ PLLinkIsotopic (P_step 0) (P_step r) := by
          intro r
          induction r with
          | zero =>
              intro _
              refine ⟨?_, Relation.ReflTransGen.refl⟩
              rw [hStep0_eq]
              exact hEmb_rot0
          | succ r ih_r =>
              intro hr1
              have hr : r < m := Nat.lt_of_succ_le hr1
              obtain ⟨hEmb_r, hIso_r⟩ := ih_r (Nat.le_of_lt hr)
              obtain ⟨hNormal, hSrNeBr, hExtBoth, hBgBoth, hQWBoth, hWZBoth,
                hInΔ₁, hInΔ₂, hOutΔ₁, hOutΔ₂, hFullBoth, hPreΔ₁, hMidΔ₂⟩ :=
                hStepGeom j' r hr
              set q_r := (spokes j').getD r 0
              set S_r := (targetChords j').getD r 0
              set A_r := if r = 0 then Z_in j' else (targetChords j').getD (r - 1) 0
              set B_r := if r + 1 < m then (spokes j').getD (r + 1) 0 else Z_out j'
              set Δ₁ := convexHull ℝ ({A_r, S_r, q_r} : Set R3)
              set Δ₂ := convexHull ℝ ({S_r, q_r, B_r} : Set R3)
              obtain ⟨hOther₁_init, hOuter₁⟩ := hDisjExt Δ₁
                (fun p idx hidx => (hExtBoth p idx hidx).1)
                (fun P hP idx hidx => (hBgBoth P hP idx hidx).1)
                (fun p => ⟨(hQWBoth p).1, (hQWBoth p).2.2.1⟩)
                (fun p hp => ⟨(hWZBoth p hp).1, (hWZBoth p hp).2.2.1⟩)
                (fun p hp a ha => (hFullBoth p hp (chFn p) (hCurChoice n p) a ha).1)
              obtain ⟨hOther₂_init, hOuter₂⟩ := hDisjExt Δ₂
                (fun p idx hidx => (hExtBoth p idx hidx).2)
                (fun P hP idx hidx => (hBgBoth P hP idx hidx).2)
                (fun p => ⟨(hQWBoth p).2.1, (hQWBoth p).2.2.2⟩)
                (fun p hp => ⟨(hWZBoth p hp).2.1, (hWZBoth p hp).2.2.2⟩)
                (fun p hp a ha => (hFullBoth p hp (chFn p) (hCurChoice n p) a ha).2)
              
              let c_r : Fin (P_step r).length := ⟨c.val, by dsimp [P_step]; rw [List.length_set]; exact hc_lt'⟩
              have hComp_r : (P_step r)[c_r.val]'c_r.isLt = M_outer ++ full_at r := by
                dsimp [P_step, c_r]
                rw [List.getElem_set_self]
              have hOther₁_r : ∀ i : Fin (P_step r).length, i ≠ c_r →
                  Disjoint (plPolyImage ((P_step r)[i.val]'i.isLt)) Δ₁ := by
                intro i hi
                have hi_ne : i.val ≠ c.val := fun h => hi (Fin.ext h)
                have hi_init : i.val < P_init.length := by
                  have hlen_eq : (P_step r).length = P_init.length := List.length_set
                  exact hlen_eq ▸ i.isLt
                have hget : (P_step r)[i.val]'i.isLt = P_init[i.val]'hi_init := by
                  dsimp [P_step]
                  rw [List.getElem_set_of_ne (Ne.symm hi_ne)]
                rw [hget]
                exact hOther₁_init ⟨i.val, hi_init⟩ hi_ne
              obtain ⟨hEmb_mid_raw, hIso_exp_raw⟩ := single_ear_expand (P_step r) c_r M_outer j' r
                hM_len hM0 hMLast hr hEmb_r hComp_r
                ⟨hNormal, hOther₁_r, hOuter₁, hInΔ₁, hOutΔ₁, hPreΔ₁⟩
              let full_mid := [Z_in j'] ++ (targetChords j').take (r + 1) ++ (spokes j').drop r ++ [Z_out j']
              let P_mid := P_init.set c.val (M_outer ++ full_mid)
              have hP_mid_eq : (P_step r).set c_r.val (M_outer ++ full_mid) = P_mid := by
                dsimp [P_step, P_mid, c_r]
                rw [List.set_set]
              rw [hP_mid_eq] at hEmb_mid_raw hIso_exp_raw
              
              let c_mid : Fin P_mid.length := ⟨c.val, by dsimp [P_mid]; rw [List.length_set]; exact hc_lt'⟩
              have hComp_mid : P_mid[c_mid.val]'c_mid.isLt = M_outer ++ full_mid := by
                dsimp [P_mid, c_mid]
                rw [List.getElem_set_self]
              have hOther₂_mid : ∀ i : Fin P_mid.length, i ≠ c_mid →
                  Disjoint (plPolyImage (P_mid[i.val]'i.isLt)) Δ₂ := by
                intro i hi
                have hi_ne : i.val ≠ c.val := fun h => hi (Fin.ext h)
                have hi_init : i.val < P_init.length := by
                  have hlen_eq : P_mid.length = P_init.length := List.length_set
                  exact hlen_eq ▸ i.isLt
                have hget : P_mid[i.val]'i.isLt = P_init[i.val]'hi_init := by
                  dsimp [P_mid]
                  rw [List.getElem_set_of_ne (Ne.symm hi_ne)]
                rw [hget]
                exact hOther₂_init ⟨i.val, hi_init⟩ hi_ne
              obtain ⟨hEmb_post_raw, hIso_con_raw⟩ := single_ear_contract P_mid c_mid M_outer j' r
                hM_len hM0 hMLast hr hEmb_mid_raw hComp_mid
                ⟨hSrNeBr, hOther₂_mid, hOuter₂, hInΔ₂, hOutΔ₂, hMidΔ₂⟩
              have hP_post_eq : P_mid.set c_mid.val (M_outer ++ full_at (r + 1)) = P_step (r + 1) := by
                dsimp [P_mid, P_step, c_mid]
                rw [List.set_set]
              rw [hP_post_eq] at hEmb_post_raw hIso_con_raw
              exact ⟨hEmb_post_raw, hIsoTrans (hIsoTrans hIso_r hIso_exp_raw) hIso_con_raw⟩
        obtain ⟨hEmb_m, hIso_m⟩ := hInner m le_rfl
        have hStep_m_eq : P_step m =
            P_init.set c.val (M_outer ++ ([Z_in j'] ++ targetChords j' ++ [Z_out j'])) := by
          have ht_le : (targetChords j').length ≤ m := by rw [(hChordLen j').2]
          dsimp [P_step, full_at]
          rw [List.take_of_length_le ht_le, List.drop_of_length_le le_rfl]
          simp
        rw [hStep_m_eq] at hEmb_m hIso_m
        rw [hStep0_eq] at hIso_m
        obtain ⟨hEmb_upd, hIso_back⟩ := (hRot (targetChords j')).2 hEmb_m
        have h_upd_target : Function.update chFn j' (targetChords j') = curChords (n + 1) := by
          funext p
          by_cases hp : p = j'
          · subst hp
            simp [Function.update_self, curChords, j']
          · have hp_val : p.val ≠ n := fun h => hp (Fin.ext h)
            rw [Function.update_of_ne hp]
            dsimp [chFn, curChords]
            by_cases hlt : p.val < n
            · have hlt1 : p.val < n + 1 := by omega
              simp [hlt, hlt1]
            · have hnlt1 : ¬ (p.val < n + 1) := by omega
              simp [hlt, hnlt1]
        rw [h_upd_target] at hEmb_upd hIso_back
        change IsEmbeddedPolygonalLink (F_at (n + 1)) at hEmb_upd
        change PLLinkIsotopic _ (F_at (n + 1)) at hIso_back
        have hIso_rot0' : PLLinkIsotopic (F_at n)
            (P_init.set c.val (M_outer ++ ([Z_in j'] ++ spokes j' ++ [Z_out j']))) := by
          rwa [h_upd_spokes] at hIso_rot0
        exact ⟨hEmb_upd, hIsoTrans (hIsoTrans (hIsoTrans hIso_n hIso_rot0') hIso_m) hIso_back⟩

  have hFinal := (hOuter k le_rfl).2
  have hCur_k : curChords k = targetChords := by
    funext p
    simp [curChords, p.isLt]
  dsimp [F_at] at hFinal
  rwa [hCur0, hCur_k] at hFinal


theorem one_sided_collar_spoke_slide_isotopy (R : ℕ) (X : ℕ → R3 × ℝ) (v₀ k : ℕ)
    (C : StarCollarData R X v₀ k)
    (hValidC : ValidStarCollarData R X v₀ k C)
    (hImgEq : ∀ V : List R3, 3 ≤ V.length → plPolyImage V = plEdgeUnion V)
    (hSimpleIff : ∀ V : List R3, IsSimplePoly V ↔ SegmentSimple V)
    (hTriNd : ∀ T ∈ hexPolarTriangles R, List.Nodup [T.1, T.2.1, T.2.2])
    (hMoves : PLLinkMoveToolkit)
    (t δ_pert : ℝ)
    (inOf : Fin k → Fin k)
    (runs : Fin k → List ℕ)
    (spokeEdge : ℕ → ℕ × ℕ)
    (lam : ℕ → ℝ)
    (orbs : List (List (Fin k)))
    (hδ_pert : 0 < δ_pert)
    (hInBij : Function.Bijective inOf)
    (hSlideHyp :
      let hk_pos := Nat.pos_of_ne_zero (by cases C.hk <;> omega)
      let j0 : Fin k := ⟨0, hk_pos⟩
      let VStar := (X v₀).1
      let Q_star := fun s : Fin (2 * k) => plLevelPt X (X v₀).2 (C.bdyEdges s)
      let W_pt := fun s : Fin (2 * k) => (1 - C.ρ_out) • VStar + C.ρ_out • Q_star s
      let Z_pt := fun s : Fin (2 * k) => (1 - C.ρ_in) • VStar + C.ρ_in • Q_star s
      let S_pt := fun u : ℕ => (1 - C.ρ_in / 2) • VStar + (C.ρ_in / 2) • (X u).1
      let uncurlStrand := fun j : Fin k =>
        [Z_pt ⟨2 * j.val + 1, by omega⟩, W_pt ⟨2 * j.val + 1, by omega⟩] ++
        (C.extChains j).map (plLevelPt X (X v₀).2) ++
        [W_pt ⟨2 * (C.nextIn j).val, by omega⟩, Z_pt ⟨2 * (C.nextIn j).val, by omega⟩]
      let bgBase := C.bgCycles.map (fun cyc => cyc.map (plLevelPt X (X v₀).2))
      let P_raw_mod :=
        (orbs.map (fun L => L.flatMap (fun j =>
          ((runs j).map (fun u => plLevelPt X t (spokeEdge u))) ++
          (C.extChains j).map (plLevelPt X t)))) ++
        C.bgCycles.map (fun cyc => cyc.map (plLevelPt X t))
      let P_target := assembleCollarFrame j0 uncurlStrand (fun j => (runs j).map S_pt) bgBase orbs
      (∀ L ∈ orbs, 1 ≤ L.length ∧ L.Nodup ∧
        ∀ idx < L.length, inOf (L.getD ((idx + 1) % L.length) j0) = C.nextIn (L.getD idx j0)) ∧
      (∀ j : Fin k, ∃! c : Fin orbs.length, j ∈ orbs[c.val]'c.isLt) ∧
      (∀ j : Fin k, 1 ≤ (runs j).length ∧ (runs j).Nodup ∧
        ∀ u ∈ runs j, u ∈ hexPolarLink R v₀ ∧ u < hexPolarNumVerts R ∧ u ≠ v₀) ∧
      (∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → List.Disjoint (runs j₁) (runs j₂)) ∧
      (∀ j : Fin k,
        let eIn := C.bdyEdges ⟨2 * (inOf j).val, by omega⟩
        let eOut := C.bdyEdges ⟨2 * j.val + 1, by omega⟩
        let u_first := (runs j).getD 0 0
        let u_last := (runs j).getD ((runs j).length - 1) 0
        (∀ r : ℕ, r + 1 < (runs j).length →
          triMemStar R v₀ ((runs j).getD r 0) ((runs j).getD (r + 1) 0) ∨
          triMemStar R v₀ ((runs j).getD (r + 1) 0) ((runs j).getD r 0)) ∧
        ∃ (vInOther vOutOther : ℕ) (γIn γOut : ℝ),
          γIn ∈ Set.Ioo (0 : ℝ) 1 ∧ γOut ∈ Set.Ioo (0 : ℝ) 1 ∧
          plLevelPt X t eIn = (1 - γIn) • (X u_first).1 + γIn • (X vInOther).1 ∧
          plLevelPt X t eOut = (1 - γOut) • (X u_last).1 + γOut • (X vOutOther).1 ∧
          vInOther ≠ v₀ ∧ vOutOther ≠ v₀ ∧
          (∀ j' : Fin k, vInOther ∉ runs j' ∧ vOutOther ∉ runs j') ∧
          ((runs j).length = 1 → vInOther ≠ vOutOther) ∧
          (triMemStar R v₀ vInOther u_first ∨ triMemStar R v₀ u_first vInOther) ∧
          (triMemStar R v₀ u_last vOutOther ∨ triMemStar R v₀ vOutOther u_last)) ∧
      (∀ j : Fin k, ∀ idx : ℕ, idx < (C.extChains j).length →
        ‖plLevelPt X t ((C.extChains j).getD idx (0, 0)) -
            plLevelPt X (X v₀).2 ((C.extChains j).getD idx (0, 0))‖ <
          min (C.r_ext / 8) (δ_pert / 4)) ∧
      (∀ cyc ∈ C.bgCycles, ∀ idx < cyc.length,
        ‖plLevelPt X t (cyc.getD idx (0, 0)) -
            plLevelPt X (X v₀).2 (cyc.getD idx (0, 0))‖ <
          min (C.r_ext / 8) (δ_pert / 4)) ∧
      (∀ j : Fin k, ∀ u ∈ runs j,
        lam u ∈ Set.Ioo (0 : ℝ) (C.ρ_in / 4) ∧
        plLevelPt X t (spokeEdge u) = (1 - lam u) • VStar + (lam u) • (X u).1 ∧
        4 * lam u * (‖(X u).1 - VStar‖ +
          ‖Q_star ⟨2 * (inOf j).val, by omega⟩ - VStar‖ +
          ‖Q_star ⟨2 * j.val + 1, by omega⟩ - VStar‖ + 1) <
          min (C.r_ext / 8) (δ_pert / 4)) ∧
      IsEmbeddedPolygonalLink P_raw_mod ∧
      (∀ polys' : List (List R3),
        polys'.length = P_target.length →
        (∀ c < P_target.length, (polys'.getD c []).length = (P_target.getD c []).length) →
        (∀ c < P_target.length, ∀ idx < (P_target.getD c []).length,
          ‖(polys'.getD c []).getD idx 0 - (P_target.getD c []).getD idx 0‖ < δ_pert) →
        IsEmbeddedPolygonalLink polys' ∧ PLLinkIsotopic P_target polys')) :
    let hk_pos := Nat.pos_of_ne_zero (by cases C.hk <;> omega)
    let j0 : Fin k := ⟨0, hk_pos⟩
    let VStar := (X v₀).1
    let Q_star := fun s : Fin (2 * k) => plLevelPt X (X v₀).2 (C.bdyEdges s)
    let W_pt := fun s : Fin (2 * k) => (1 - C.ρ_out) • VStar + C.ρ_out • Q_star s
    let Z_pt := fun s : Fin (2 * k) => (1 - C.ρ_in) • VStar + C.ρ_in • Q_star s
    let S_pt := fun u : ℕ => (1 - C.ρ_in / 2) • VStar + (C.ρ_in / 2) • (X u).1
    let uncurlStrand := fun j : Fin k =>
      [Z_pt ⟨2 * j.val + 1, by omega⟩, W_pt ⟨2 * j.val + 1, by omega⟩] ++
      (C.extChains j).map (plLevelPt X (X v₀).2) ++
      [W_pt ⟨2 * (C.nextIn j).val, by omega⟩, Z_pt ⟨2 * (C.nextIn j).val, by omega⟩]
    let bgBase := C.bgCycles.map (fun cyc => cyc.map (plLevelPt X (X v₀).2))
    PLLinkIsotopic
      ((orbs.map (fun L => L.flatMap (fun j =>
          ((runs j).map (fun u => plLevelPt X t (spokeEdge u))) ++
          (C.extChains j).map (plLevelPt X t)))) ++
        C.bgCycles.map (fun cyc => cyc.map (plLevelPt X t)))
      (assembleCollarFrame j0 uncurlStrand (fun j => (runs j).map S_pt) bgBase orbs) :=
by
  intro hk_pos j0 VStar Q_star W_pt Z_pt S_pt uncurlStrand bgBase
  rcases hSlideHyp with
    ⟨hOrbs, hPart, hRuns, hRunsDisj, hStarSec, hExtShift, hBgShift, hSpokesFull, hEmbRaw, hPertBall⟩
  obtain ⟨inOfInv, hInInv, hExtEnds, hBgLen, hEmbP₂, hIsoRawP₂, hIsoP₃Target,
    hBallVerts, hExtOut, hBgOut⟩ :=
    collar_presubdiv_isotopy_and_bounds R X v₀ k C hValidC hMoves t δ_pert
      inOf runs spokeEdge lam orbs hδ_pert hInBij
      ⟨hOrbs, fun j => ⟨(hRuns j).1, fun u hu => ((hRuns j).2.2 u hu).1⟩,
       hExtShift, hBgShift, hSpokesFull, hEmbRaw, hPertBall⟩
  have hLocalGeom := star_passage_ear_hull_geometry R X v₀ k C hValidC hTriNd t
    inOf runs spokeEdge lam hRuns hRunsDisj hStarSec
    (fun j u hu => ⟨(hSpokesFull j u hu).1, (hSpokesFull j u hu).2.1⟩)
    hBallVerts
  let pStar := projXY VStar
  let Q_in_t := fun j : Fin k => plLevelPt X t (C.bdyEdges ⟨2 * (inOf j).val, by omega⟩)
  let Q_out_t := fun j : Fin k => plLevelPt X t (C.bdyEdges ⟨2 * j.val + 1, by omega⟩)
  let W_in_t := fun j : Fin k =>
    let u0 := (runs j).getD 0 0
    (1 - C.ρ_out) • VStar +
      ((C.ρ_out - lam u0) / (1 - lam u0)) • Q_in_t j +
      (((1 - C.ρ_out) * lam u0) / (1 - lam u0)) • (X u0).1
  let Z_in_t := fun j : Fin k =>
    let u0 := (runs j).getD 0 0
    (1 - C.ρ_in) • VStar +
      ((C.ρ_in - lam u0) / (1 - lam u0)) • Q_in_t j +
      (((1 - C.ρ_in) * lam u0) / (1 - lam u0)) • (X u0).1
  let W_out_t := fun j : Fin k =>
    let uLast := (runs j).getD ((runs j).length - 1) 0
    (1 - C.ρ_out) • VStar +
      ((C.ρ_out - lam uLast) / (1 - lam uLast)) • Q_out_t j +
      (((1 - C.ρ_out) * lam uLast) / (1 - lam uLast)) • (X uLast).1
  let Z_out_t := fun j : Fin k =>
    let uLast := (runs j).getD ((runs j).length - 1) 0
    (1 - C.ρ_in) • VStar +
      ((C.ρ_in - lam uLast) / (1 - lam uLast)) • Q_out_t j +
      (((1 - C.ρ_in) * lam uLast) / (1 - lam uLast)) • (X uLast).1
  let ext_t := fun j : Fin k => (C.extChains j).map (plLevelPt X t)
  let spokes_t := fun j : Fin k => (runs j).map (fun u => plLevelPt X t (spokeEdge u))
  let targetChords := fun j : Fin k => (runs j).map S_pt
  let bg_t := C.bgCycles.map (fun cyc => cyc.map (plLevelPt X t))
  have hChordLen : ∀ j : Fin k, 1 ≤ (spokes_t j).length ∧ (targetChords j).length = (spokes_t j).length := by
    intro j
    refine ⟨?_, ?_⟩
    · dsimp only [spokes_t]
      rw [List.length_map]
      exact (hRuns j).1
    · dsimp only [targetChords, spokes_t]
      rw [List.length_map, List.length_map]
  have hIsoP₂P₃ := abstract_collar_frame_chord_isotopy k j0 hImgEq hMoves
    Q_in_t W_in_t Z_in_t Q_out_t W_out_t Z_out_t ext_t spokes_t targetChords bg_t
    inOf inOfInv C.nextIn orbs
    hInInv hOrbs hPart hExtEnds hChordLen hBgLen hEmbP₂
    (by
      intro j' r hr
      obtain ⟨hBallΔ₁, hBallΔ₂, hNormal, hSrNeBr, hOuterDisj, hOtherInnerDisj,
        hActInΔ₁, hActInΔ₂, hActOutΔ₁, hActOutΔ₂, hOtherChordsDisj, hPreΔ₁, hMidΔ₂⟩ :=
        hLocalGeom j' r hr
      refine ⟨hNormal, hSrNeBr, ?_, ?_, hOuterDisj, hOtherInnerDisj,
        hActInΔ₁, hActInΔ₂, hActOutΔ₁, hActOutΔ₂, hOtherChordsDisj, hPreΔ₁, hMidΔ₂⟩
      · intro p idx hidx
        refine ⟨Set.disjoint_left.mpr ?_, Set.disjoint_left.mpr ?_⟩
        · intro y hySeg hyΔ₁
          exact lt_irrefl _ (lt_of_le_of_lt (hBallΔ₁ y hyΔ₁) (hExtOut p idx hidx y hySeg))
        · intro y hySeg hyΔ₂
          exact lt_irrefl _ (lt_of_le_of_lt (hBallΔ₂ y hyΔ₂) (hExtOut p idx hidx y hySeg))
      · intro P hP idx hidx
        refine ⟨Set.disjoint_left.mpr ?_, Set.disjoint_left.mpr ?_⟩
        · intro y hySeg hyΔ₁
          exact lt_irrefl _ (lt_of_le_of_lt (hBallΔ₁ y hyΔ₁) (hBgOut P hP idx hidx y hySeg))
        · intro y hySeg hyΔ₂
          exact lt_irrefl _ (lt_of_le_of_lt (hBallΔ₂ y hyΔ₂) (hBgOut P hP idx hidx y hySeg)))
  exact hMoves.2.1 (hMoves.2.1 hIsoRawP₂ hIsoP₂P₃) hIsoP₃Target


theorem star_collar_window_and_slice_equiv (D : PlanarDiagram) (R : ℕ) (X : ℕ → R3 × ℝ)
    (hPL : IsLocallyFlatPLSliceDisk D R X)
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
          (∀ c < polys.length, ∀ idx < (polys.getD c []).length,
            ‖(polys'.getD c []).getD idx 0 - (polys.getD c []).getD idx 0‖ < δ_pert) →
          IsEmbeddedPolygonalLink polys' ∧ PLLinkIsotopic polys polys')
    (hMoves : PLLinkMoveToolkit)
    (v₀ : ℕ) (hv₀ : v₀ < hexPolarNumIntVerts R)
    (δ_win : ℝ) (hδ_pos : 0 < δ_win) (hδ_lt : δ_win < (X v₀).2)
    (h_sep : ∀ u < hexPolarNumIntVerts R, u ≠ v₀ → δ_win < |(X u).2 - (X v₀).2|)
    (h_hi : ∃ v_hi < hexPolarNumIntVerts R, (X v₀).2 < (X v_hi).2)
    (k : ℕ) (C : StarCollarData R X v₀ k)
    (hValidC : ValidStarCollarData R X v₀ k C)
    (hExtEdgeVerts :
      (∀ j : Fin k, ∀ idx < (C.extChains j).length,
        let e := (C.extChains j).getD idx (0, 0)
        e.1 < hexPolarNumVerts R ∧ e.2 < hexPolarNumVerts R ∧
        v₀ ∉ [e.1, e.2] ∧ (X v₀).2 < (X e.1).2 ∧ (X e.2).2 < (X v₀).2) ∧
      (∀ cyc ∈ C.bgCycles, ∀ e ∈ cyc,
        e.1 < hexPolarNumVerts R ∧ e.2 < hexPolarNumVerts R ∧
        v₀ ∉ [e.1, e.2] ∧ (X v₀).2 < (X e.1).2 ∧ (X e.2).2 < (X v₀).2))
    (hSliceAlign :
      let hk_pos := Nat.pos_of_ne_zero (by cases C.hk <;> omega)
      ∀ (orb_m orb_p : List (List (Fin k))),
        ValidOrbitPair C orb_m orb_p →
        let cycs_m_mod : List (List (ℕ × ℕ)) :=
          (orb_m.map (fun L => L.flatMap (fun j =>
            ((C.lowRuns j).map (fun u => (v₀, u))) ++ C.extChains j))) ++ C.bgCycles
        let scs_m_mod : List ℕ :=
          (orb_m.map (fun L => C.inSurf_m (L.getD 0 ⟨0, hk_pos⟩))) ++ C.bgScs_m
        let step1 := fun β : ℕ =>
          if C.inSurf_m ⟨0, hk_pos⟩ = C.inSurf_m ⟨1 % k, Nat.mod_lt _ hk_pos⟩ then β
          else mergeSurfIdx (C.inSurf_m ⟨0, hk_pos⟩) (C.inSurf_m ⟨1 % k, Nat.mod_lt _ hk_pos⟩) β
        let q_mid :=
          if C.inSurf_m ⟨0, hk_pos⟩ = C.inSurf_m ⟨1 % k, Nat.mod_lt _ hk_pos⟩ then C.q_m
          else C.q_m - 1
        let step2 := fun β : ℕ =>
          if k = 2 then step1 β
          else
            let b0 := step1 (C.inSurf_m ⟨0, hk_pos⟩)
            let b2 := step1 (C.inSurf_m ⟨2 % k, Nat.mod_lt _ hk_pos⟩)
            if b0 = b2 then step1 β else mergeSurfIdx b0 b2 (step1 β)
        let q_end :=
          if k = 2 then q_mid
          else
            let b0 := step1 (C.inSurf_m ⟨0, hk_pos⟩)
            let b2 := step1 (C.inSurf_m ⟨2 % k, Nat.mod_lt _ hk_pos⟩)
            if b0 = b2 then q_mid else q_mid - 1
        let cycs_p_mod : List (List (ℕ × ℕ)) :=
          (orb_p.map (fun L => L.flatMap (fun j_in =>
            let j_hi : Fin k := ⟨(j_in.val + k - 1) % k, Nat.mod_lt _ hk_pos⟩
            ((C.highRuns j_hi).reverse.map (fun w => (w, v₀))) ++ C.extChains j_hi))) ++ C.bgCycles
        let scs_p_mod : List ℕ :=
          (orb_p.map (fun L => step2 (C.inSurf_m (L.getD 0 ⟨0, hk_pos⟩)))) ++ C.bgScs_m.map step2
        ∀ η ∈ Set.Ioo (0 : ℝ) δ_win,
          let tm := (X v₀).2 - η
          let tp := (X v₀).2 + η
          rawSliceNumSecond R X tm = C.q_m ∧
          rawSliceNumSecond R X tp = q_end ∧
          (∃ σ_m : Equiv.Perm (Fin (rawSliceEdgeCycles R X tm).length),
            ∃ hlen_m : (rawSliceEdgeCycles R X tm).length = cycs_m_mod.length,
            scs_m_mod = List.ofFn (fun i : Fin (rawSliceEdgeCycles R X tm).length =>
              (rawSliceSurfComps R X tm).getD (σ_m i).val 0) ∧
            ∀ i : Fin (rawSliceEdgeCycles R X tm).length,
              Relation.ReflTransGen CyclicShiftStep
                (((rawSliceEdgeCycles R X tm)[(σ_m i).val]'(σ_m i).isLt).map (plLevelPt X tm))
                ((cycs_m_mod[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen_m)).map (plLevelPt X tm))) ∧
          (∃ (σ_p : Equiv.Perm (Fin (rawSliceEdgeCycles R X tp).length)) (τ_p : ℕ → ℕ),
            ∃ hlen_p : (rawSliceEdgeCycles R X tp).length = cycs_p_mod.length,
            τ_p 0 = 0 ∧
            Set.BijOn τ_p (Set.Icc 1 q_end) (Set.Icc 1 q_end) ∧
            scs_p_mod = List.ofFn (fun i : Fin (rawSliceEdgeCycles R X tp).length =>
              τ_p ((rawSliceSurfComps R X tp).getD (σ_p i).val 0)) ∧
            ∀ i : Fin (rawSliceEdgeCycles R X tp).length,
              Relation.ReflTransGen CyclicShiftStep
                (((rawSliceEdgeCycles R X tp)[(σ_p i).val]'(σ_p i).isLt).map (plLevelPt X tp))
                ((cycs_p_mod[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen_p)).map (plLevelPt X tp))))
    (orb_m orb_p : List (List (Fin k)))
    (hOrb : ValidOrbitPair C orb_m orb_p) :
    ∃ (η δ_pert : ℝ) (lam_m lam_p : ℕ → ℝ),
      η ∈ Set.Ioo (0 : ℝ) δ_win ∧
      0 < δ_pert ∧
      let tm := (X v₀).2 - η
      let tp := (X v₀).2 + η
      let hk_pos := Nat.pos_of_ne_zero (by cases C.hk <;> omega)
      let j0 := (⟨0, hk_pos⟩ : Fin k)
      let VStar := (X v₀).1
      let Q_star := fun s : Fin (2 * k) => plLevelPt X (X v₀).2 (C.bdyEdges s)
      let W_pt := fun s : Fin (2 * k) => (1 - C.ρ_out) • VStar + C.ρ_out • Q_star s
      let Z_pt := fun s : Fin (2 * k) => (1 - C.ρ_in) • VStar + C.ρ_in • Q_star s
      let S_pt := fun u : ℕ => (1 - C.ρ_in / 2) • VStar + (C.ρ_in / 2) • (X u).1
      let uncurlStrand := fun j : Fin k =>
        [Z_pt ⟨2 * j.val + 1, by omega⟩, W_pt ⟨2 * j.val + 1, by omega⟩] ++
        (C.extChains j).map (plLevelPt X (X v₀).2) ++
        [W_pt ⟨2 * (C.nextIn j).val, by omega⟩, Z_pt ⟨2 * (C.nextIn j).val, by omega⟩]
      let bgBase := C.bgCycles.map (fun cyc => cyc.map (plLevelPt X (X v₀).2))
      let inOf_p : Fin k → Fin k := fun j => ⟨(j.val + 1) % k, Nat.mod_lt _ hk_pos⟩
      let runs_p : Fin k → List ℕ := fun j => (C.highRuns j).reverse
      let orb_p_hi := orb_p.map (fun L => L.map (fun j_in =>
        (⟨(j_in.val + k - 1) % k, Nat.mod_lt _ hk_pos⟩ : Fin k)))
      let P_m_raw :=
        (orb_m.map (fun L => L.flatMap (fun j =>
          ((C.lowRuns j).map (fun u => plLevelPt X tm (v₀, u))) ++
          (C.extChains j).map (plLevelPt X tm)))) ++
        C.bgCycles.map (fun cyc => cyc.map (plLevelPt X tm))
      let P_p_raw :=
        (orb_p_hi.map (fun L => L.flatMap (fun j =>
          ((runs_p j).map (fun w => plLevelPt X tp (w, v₀))) ++
          (C.extChains j).map (plLevelPt X tp)))) ++
        C.bgCycles.map (fun cyc => cyc.map (plLevelPt X tp))
      let P_m_uncurl := assembleCollarFrame j0 uncurlStrand (fun j => (C.lowRuns j).map S_pt) bgBase orb_m
      let P_p_uncurl := assembleCollarFrame j0 uncurlStrand (fun j => (runs_p j).map S_pt) bgBase orb_p_hi
      let step1 := fun β : ℕ =>
        if C.inSurf_m ⟨0, hk_pos⟩ = C.inSurf_m ⟨1 % k, Nat.mod_lt _ hk_pos⟩ then β
        else mergeSurfIdx (C.inSurf_m ⟨0, hk_pos⟩) (C.inSurf_m ⟨1 % k, Nat.mod_lt _ hk_pos⟩) β
      let q_mid :=
        if C.inSurf_m ⟨0, hk_pos⟩ = C.inSurf_m ⟨1 % k, Nat.mod_lt _ hk_pos⟩ then C.q_m
        else C.q_m - 1
      let step2 := fun β : ℕ =>
        if k = 2 then step1 β
        else
          let b0 := step1 (C.inSurf_m ⟨0, hk_pos⟩)
          let b2 := step1 (C.inSurf_m ⟨2 % k, Nat.mod_lt _ hk_pos⟩)
          if b0 = b2 then step1 β else mergeSurfIdx b0 b2 (step1 β)
      let q_end :=
        if k = 2 then q_mid
        else
          let b0 := step1 (C.inSurf_m ⟨0, hk_pos⟩)
          let b2 := step1 (C.inSurf_m ⟨2 % k, Nat.mod_lt _ hk_pos⟩)
          if b0 = b2 then q_mid else q_mid - 1
      let scs_m := (orb_m.map (fun L => C.inSurf_m (L.getD 0 j0))) ++ C.bgScs_m
      let scs_p := (orb_p.map (fun L => step2 (C.inSurf_m (L.getD 0 j0)))) ++ C.bgScs_m.map step2
      rawSliceNumSecond R X tm = C.q_m ∧
      rawSliceNumSecond R X tp = q_end ∧
      IsValidSurfLabeling P_m_uncurl scs_m C.q_m ∧
      PermutedLinkEquiv
        (rawSlicePolys R X tm) (rawSliceSurfComps R X tm) (rawSliceNumSecond R X tm)
        P_m_raw scs_m (rawSliceNumSecond R X tm) ∧
      PermutedLinkEquiv
        (rawSlicePolys R X tp) (rawSliceSurfComps R X tp) (rawSliceNumSecond R X tp)
        P_p_raw scs_p (rawSliceNumSecond R X tp) ∧
      Function.Bijective inOf_p ∧
      ((∀ L ∈ orb_m, 1 ≤ L.length ∧ L.Nodup ∧
          ∀ idx < L.length, L.getD ((idx + 1) % L.length) j0 = C.nextIn (L.getD idx j0)) ∧
        (∀ j : Fin k, ∃! c : Fin orb_m.length, j ∈ orb_m[c.val]'c.isLt) ∧
        (∀ j : Fin k, 1 ≤ (C.lowRuns j).length ∧ (C.lowRuns j).Nodup ∧
          ∀ u ∈ C.lowRuns j, u ∈ hexPolarLink R v₀ ∧ u < hexPolarNumVerts R ∧ u ≠ v₀) ∧
        (∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → List.Disjoint (C.lowRuns j₁) (C.lowRuns j₂)) ∧
        (∀ j : Fin k,
          let eIn := C.bdyEdges ⟨2 * j.val, by omega⟩
          let eOut := C.bdyEdges ⟨2 * j.val + 1, by omega⟩
          let u_first := (C.lowRuns j).getD 0 0
          let u_last := (C.lowRuns j).getD ((C.lowRuns j).length - 1) 0
          (∀ r : ℕ, r + 1 < (C.lowRuns j).length →
            triMemStar R v₀ ((C.lowRuns j).getD r 0) ((C.lowRuns j).getD (r + 1) 0) ∨
            triMemStar R v₀ ((C.lowRuns j).getD (r + 1) 0) ((C.lowRuns j).getD r 0)) ∧
          ∃ (vInOther vOutOther : ℕ) (γIn γOut : ℝ),
            γIn ∈ Set.Ioo (0 : ℝ) 1 ∧ γOut ∈ Set.Ioo (0 : ℝ) 1 ∧
            plLevelPt X tm eIn = (1 - γIn) • (X u_first).1 + γIn • (X vInOther).1 ∧
            plLevelPt X tm eOut = (1 - γOut) • (X u_last).1 + γOut • (X vOutOther).1 ∧
            vInOther ≠ v₀ ∧ vOutOther ≠ v₀ ∧
            (∀ j' : Fin k, vInOther ∉ C.lowRuns j' ∧ vOutOther ∉ C.lowRuns j') ∧
            ((C.lowRuns j).length = 1 → vInOther ≠ vOutOther) ∧
            (triMemStar R v₀ vInOther u_first ∨ triMemStar R v₀ u_first vInOther) ∧
            (triMemStar R v₀ u_last vOutOther ∨ triMemStar R v₀ vOutOther u_last)) ∧
        (∀ j : Fin k, ∀ idx : ℕ, idx < (C.extChains j).length →
          ‖plLevelPt X tm ((C.extChains j).getD idx (0, 0)) -
              plLevelPt X (X v₀).2 ((C.extChains j).getD idx (0, 0))‖ <
            min (C.r_ext / 8) (δ_pert / 4)) ∧
        (∀ cyc ∈ C.bgCycles, ∀ idx < cyc.length,
          ‖plLevelPt X tm (cyc.getD idx (0, 0)) -
              plLevelPt X (X v₀).2 (cyc.getD idx (0, 0))‖ <
            min (C.r_ext / 8) (δ_pert / 4)) ∧
        (∀ j : Fin k, ∀ u ∈ C.lowRuns j,
          lam_m u ∈ Set.Ioo (0 : ℝ) (C.ρ_in / 4) ∧
          plLevelPt X tm (v₀, u) = (1 - lam_m u) • VStar + (lam_m u) • (X u).1 ∧
          4 * lam_m u * (‖(X u).1 - VStar‖ +
            ‖Q_star ⟨2 * j.val, by omega⟩ - VStar‖ +
            ‖Q_star ⟨2 * j.val + 1, by omega⟩ - VStar‖ + 1) <
            min (C.r_ext / 8) (δ_pert / 4)) ∧
        IsEmbeddedPolygonalLink P_m_raw ∧
        (∀ polys' : List (List R3),
          polys'.length = P_m_uncurl.length →
          (∀ c < P_m_uncurl.length, (polys'.getD c []).length = (P_m_uncurl.getD c []).length) →
          (∀ c < P_m_uncurl.length, ∀ idx < (P_m_uncurl.getD c []).length,
            ‖(polys'.getD c []).getD idx 0 - (P_m_uncurl.getD c []).getD idx 0‖ < δ_pert) →
          IsEmbeddedPolygonalLink polys' ∧ PLLinkIsotopic P_m_uncurl polys')) ∧
      ((∀ L ∈ orb_p_hi, 1 ≤ L.length ∧ L.Nodup ∧
          ∀ idx < L.length, inOf_p (L.getD ((idx + 1) % L.length) j0) = C.nextIn (L.getD idx j0)) ∧
        (∀ j : Fin k, ∃! c : Fin orb_p_hi.length, j ∈ orb_p_hi[c.val]'c.isLt) ∧
        (∀ j : Fin k, 1 ≤ (runs_p j).length ∧ (runs_p j).Nodup ∧
          ∀ w ∈ runs_p j, w ∈ hexPolarLink R v₀ ∧ w < hexPolarNumVerts R ∧ w ≠ v₀) ∧
        (∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → List.Disjoint (runs_p j₁) (runs_p j₂)) ∧
        (∀ j : Fin k,
          let eIn := C.bdyEdges ⟨2 * (inOf_p j).val, by omega⟩
          let eOut := C.bdyEdges ⟨2 * j.val + 1, by omega⟩
          let u_first := (runs_p j).getD 0 0
          let u_last := (runs_p j).getD ((runs_p j).length - 1) 0
          (∀ r : ℕ, r + 1 < (runs_p j).length →
            triMemStar R v₀ ((runs_p j).getD r 0) ((runs_p j).getD (r + 1) 0) ∨
            triMemStar R v₀ ((runs_p j).getD (r + 1) 0) ((runs_p j).getD r 0)) ∧
          ∃ (vInOther vOutOther : ℕ) (γIn γOut : ℝ),
            γIn ∈ Set.Ioo (0 : ℝ) 1 ∧ γOut ∈ Set.Ioo (0 : ℝ) 1 ∧
            plLevelPt X tp eIn = (1 - γIn) • (X u_first).1 + γIn • (X vInOther).1 ∧
            plLevelPt X tp eOut = (1 - γOut) • (X u_last).1 + γOut • (X vOutOther).1 ∧
            vInOther ≠ v₀ ∧ vOutOther ≠ v₀ ∧
            (∀ j' : Fin k, vInOther ∉ runs_p j' ∧ vOutOther ∉ runs_p j') ∧
            ((runs_p j).length = 1 → vInOther ≠ vOutOther) ∧
            (triMemStar R v₀ vInOther u_first ∨ triMemStar R v₀ u_first vInOther) ∧
            (triMemStar R v₀ u_last vOutOther ∨ triMemStar R v₀ vOutOther u_last)) ∧
        (∀ j : Fin k, ∀ idx : ℕ, idx < (C.extChains j).length →
          ‖plLevelPt X tp ((C.extChains j).getD idx (0, 0)) -
              plLevelPt X (X v₀).2 ((C.extChains j).getD idx (0, 0))‖ <
            min (C.r_ext / 8) (δ_pert / 4)) ∧
        (∀ cyc ∈ C.bgCycles, ∀ idx < cyc.length,
          ‖plLevelPt X tp (cyc.getD idx (0, 0)) -
              plLevelPt X (X v₀).2 (cyc.getD idx (0, 0))‖ <
            min (C.r_ext / 8) (δ_pert / 4)) ∧
        (∀ j : Fin k, ∀ w ∈ runs_p j,
          lam_p w ∈ Set.Ioo (0 : ℝ) (C.ρ_in / 4) ∧
          plLevelPt X tp (w, v₀) = (1 - lam_p w) • VStar + (lam_p w) • (X w).1 ∧
          4 * lam_p w * (‖(X w).1 - VStar‖ +
            ‖Q_star ⟨2 * (inOf_p j).val, by omega⟩ - VStar‖ +
            ‖Q_star ⟨2 * j.val + 1, by omega⟩ - VStar‖ + 1) <
            min (C.r_ext / 8) (δ_pert / 4)) ∧
        IsEmbeddedPolygonalLink P_p_raw ∧
        (∀ polys' : List (List R3),
          polys'.length = P_p_uncurl.length →
          (∀ c < P_p_uncurl.length, (polys'.getD c []).length = (P_p_uncurl.getD c []).length) →
          (∀ c < P_p_uncurl.length, ∀ idx < (P_p_uncurl.getD c []).length,
            ‖(polys'.getD c []).getD idx 0 - (P_p_uncurl.getD c []).getD idx 0‖ < δ_pert) →
          IsEmbeddedPolygonalLink polys' ∧ PLLinkIsotopic P_p_uncurl polys')) :=
by
  let _ := hv₀
  let _ := hExtEdgeVerts
  let hk_pos : 0 < k := Nat.pos_of_ne_zero (by cases C.hk <;> omega)
  let j0 : Fin k := ⟨0, hk_pos⟩
  let tStar : ℝ := (X v₀).2
  let VStar : R3 := (X v₀).1
  let Q_star : Fin (2 * k) → R3 := fun s => plLevelPt X tStar (C.bdyEdges s)
  let W_pt : Fin (2 * k) → R3 := fun s => (1 - C.ρ_out) • VStar + C.ρ_out • Q_star s
  let Z_pt : Fin (2 * k) → R3 := fun s => (1 - C.ρ_in) • VStar + C.ρ_in • Q_star s
  let S_pt : ℕ → R3 := fun u => (1 - C.ρ_in / 2) • VStar + (C.ρ_in / 2) • (X u).1
  let uncurlStrand : Fin k → List R3 := fun j =>
    [Z_pt ⟨2 * j.val + 1, by omega⟩, W_pt ⟨2 * j.val + 1, by omega⟩] ++
    (C.extChains j).map (plLevelPt X tStar) ++
    [W_pt ⟨2 * (C.nextIn j).val, by omega⟩, Z_pt ⟨2 * (C.nextIn j).val, by omega⟩]
  let bgBase : List (List R3) := C.bgCycles.map (fun cyc => cyc.map (plLevelPt X tStar))
  let inOf_p : Fin k → Fin k := fun j => ⟨(j.val + 1) % k, Nat.mod_lt _ hk_pos⟩
  let pred_p : Fin k → Fin k := fun j_in => ⟨(j_in.val + k - 1) % k, Nat.mod_lt _ hk_pos⟩
  let runs_p : Fin k → List ℕ := fun j => (C.highRuns j).reverse
  let orb_p_hi : List (List (Fin k)) := orb_p.map (fun L => L.map pred_p)
  let P_m_uncurl : List (List R3) :=
    assembleCollarFrame j0 uncurlStrand (fun j => (C.lowRuns j).map S_pt) bgBase orb_m
  let P_p_uncurl : List (List R3) :=
    assembleCollarFrame j0 uncurlStrand (fun j => (runs_p j).map S_pt) bgBase orb_p_hi

  rcases hValidC with ⟨hr_ext_pos, _hρ_out_pos, _hρ_out_lt, hρ_in_pos, _hρ_in_lt,
    _hStarDet, _hStarFlatXY, hBdyInj, hBdyProps, hRunProps, hRunDisj, hRunStar,
    _hExtEnds, hBgScsLen, _hBgLen, _hInSurfInv, _hScaleBdy, _hScaleLink, _hScaleExt, _hScaleBg,
    hEmbFrames⟩
  have ⟨hOrbM₁, hOrbM₂, hOrbP₁, hOrbP₂⟩ := hOrb

  have getElem_congr_idx : ∀ {α : Type} (L : List α) {a b : ℕ} (hab : a = b)
      (ha : a < L.length) (hb : b < L.length), L[a]'ha = L[b]'hb := by
    intro _ _ _ _ hab _ _
    subst hab
    rfl

  
  have h_mod_inv : ∀ x : ℕ, x < k →
      ((x + k - 1) % k + 1) % k = x ∧ ((x + 1) % k + k - 1) % k = x := by
    intro x hx
    rcases C.hk with h | h <;> (rw [h] at hx ⊢; omega)

  have h_in_pred : ∀ x : Fin k, inOf_p (pred_p x) = x := by
    intro ⟨x, hx⟩
    exact Fin.ext (h_mod_inv x hx).1

  have h_pred_in : ∀ x : Fin k, pred_p (inOf_p x) = x := by
    intro ⟨x, hx⟩
    exact Fin.ext (h_mod_inv x hx).2

  have hBij_p : Function.Bijective inOf_p :=
    ⟨Function.LeftInverse.injective h_pred_in, Function.RightInverse.surjective h_in_pred⟩

  have hPred_inj : Function.Injective pred_p :=
    Function.LeftInverse.injective h_in_pred

  have hOrbPHi₁ : ∀ L_hi ∈ orb_p_hi, 1 ≤ L_hi.length ∧ L_hi.Nodup ∧
      ∀ idx < L_hi.length, inOf_p (L_hi.getD ((idx + 1) % L_hi.length) j0) = C.nextIn (L_hi.getD idx j0) := by
    intro L_hi hL_hi
    rw [List.mem_map] at hL_hi
    rcases hL_hi with ⟨L, hL, rfl⟩
    obtain ⟨hL_len, hL_nd, hL_step⟩ := hOrbP₁ L hL
    refine ⟨by simp [hL_len], hL_nd.map hPred_inj, ?_⟩
    intro idx hidx
    rw [List.length_map] at hidx ⊢
    have hm_lt : (idx + 1) % L.length < L.length := Nat.mod_lt _ (by omega)
    have hidx_map : idx < (L.map pred_p).length := by rw [List.length_map]; exact hidx
    have hm_map : (idx + 1) % L.length < (L.map pred_p).length := by rw [List.length_map]; exact hm_lt
    rw [List.getD_eq_getElem _ j0 hm_map, List.getElem_map,
        List.getD_eq_getElem _ j0 hidx_map, List.getElem_map,
        h_in_pred]
    have hstep := hL_step idx hidx
    rw [List.getD_eq_getElem _ j0 hm_lt] at hstep
    rw [hstep]
    congr 1
    apply Fin.ext
    dsimp only [pred_p]
    rw [List.getD_eq_getElem _ j0 hidx]

  have hOrbPHi₂ : ∀ j : Fin k, ∃! c : Fin orb_p_hi.length, j ∈ orb_p_hi[c.val]'c.isLt := by
    intro j
    have hlen_hi : orb_p_hi.length = orb_p.length := List.length_map _
    have hmem_iff : ∀ c : Fin orb_p.length,
        j ∈ orb_p_hi[c.val]'(hlen_hi.symm ▸ c.isLt) ↔ inOf_p j ∈ orb_p[c.val]'c.isLt := by
      intro c
      dsimp only [orb_p_hi]
      rw [List.getElem_map, List.mem_map]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rwa [h_in_pred]
      · intro hin
        exact ⟨inOf_p j, hin, h_pred_in j⟩
    obtain ⟨c₀, hc₀_mem, hc₀_uniq⟩ := hOrbP₂ (inOf_p j)
    refine ⟨⟨c₀.val, hlen_hi.symm ▸ c₀.isLt⟩, (hmem_iff c₀).mpr hc₀_mem, ?_⟩
    intro c hc_mem
    have hc_lt : c.val < orb_p.length := hlen_hi ▸ c.isLt
    have hc_in : inOf_p j ∈ orb_p[c.val]'hc_lt := (hmem_iff ⟨c.val, hc_lt⟩).mp hc_mem
    have heq := hc₀_uniq ⟨c.val, hc_lt⟩ hc_in
    have hv : c.val = c₀.val := congrArg Fin.val heq
    exact Fin.ext hv

  have hRunsP_basic : ∀ j : Fin k, 1 ≤ (runs_p j).length ∧ (runs_p j).Nodup ∧
      ∀ w ∈ runs_p j, w ∈ hexPolarLink R v₀ ∧ w < hexPolarNumVerts R ∧ w ≠ v₀ := by
    intro j
    refine ⟨by simp [runs_p, (hRunProps j).2.1], List.nodup_reverse.mpr (hRunStar j).2.1, ?_⟩
    intro w hw
    have hw' : w ∈ C.highRuns j := List.mem_reverse.mp hw
    obtain ⟨h1, h2, h3, _⟩ := (hRunProps j).2.2.2.2 w hw'
    exact ⟨h1, h2, h3⟩

  have hRunsP_disj : ∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → List.Disjoint (runs_p j₁) (runs_p j₂) := by
    intro j₁ j₂ hne x hx₁ hx₂
    exact (hRunDisj j₁ j₂ hne).2 (List.mem_reverse.mp hx₁) (List.mem_reverse.mp hx₂)

  have hLowSingleNe : ∀ j : Fin k,
      (C.lowRuns j).length = 1 →
      (C.bdyEdges ⟨2 * j.val, by omega⟩).1 ≠ (C.bdyEdges ⟨2 * j.val + 1, by omega⟩).1 := by
    intro j hlen1 heq1
    have hRS := hRunStar j
    dsimp only at hRS
    have heq2 : (C.bdyEdges ⟨2 * j.val, by omega⟩).2 =
        (C.bdyEdges ⟨2 * j.val + 1, by omega⟩).2 := by
      have h0 := hRS.2.2.1
      have hlast := hRS.2.2.2.1
      rw [hlen1] at hlast
      exact h0.symm.trans hlast
    have hidx := congrArg Fin.val (hBdyInj (Prod.ext heq1 heq2))
    dsimp only at hidx
    omega

  have hHighEndsAndTri : ∀ j : Fin k,
      let eIn := C.bdyEdges ⟨2 * (inOf_p j).val, by omega⟩
      let eOut := C.bdyEdges ⟨2 * j.val + 1, by omega⟩
      let u_first := (runs_p j).getD 0 0
      let u_last := (runs_p j).getD ((runs_p j).length - 1) 0
      u_first = eIn.1 ∧
      u_last = eOut.1 ∧
      ((runs_p j).length = 1 → eIn.2 ≠ eOut.2) ∧
      (∀ r : ℕ, r + 1 < (runs_p j).length →
        triMemStar R v₀ ((runs_p j).getD r 0) ((runs_p j).getD (r + 1) 0) ∨
        triMemStar R v₀ ((runs_p j).getD (r + 1) 0) ((runs_p j).getD r 0)) ∧
      (triMemStar R v₀ eIn.2 u_first ∨ triMemStar R v₀ u_first eIn.2) ∧
      (triMemStar R v₀ u_last eOut.2 ∨ triMemStar R v₀ eOut.2 u_last) := by
    intro j
    dsimp only [runs_p]
    set H := C.highRuns j
    have hm_ge1 : 1 ≤ H.length := (hRunProps j).2.1
    have hRS := hRunStar j
    dsimp only at hRS
    have h0_rev : 0 < H.reverse.length := by rw [List.length_reverse]; omega
    have hm1_lt : H.length - 1 < H.length := by omega
    have hm1_rev : H.reverse.length - 1 < H.reverse.length := by rw [List.length_reverse]; omega
    have hu_first : H.reverse.getD 0 0 = (C.bdyEdges ⟨2 * (inOf_p j).val, by omega⟩).1 := by
      rw [List.getD_eq_getElem _ 0 h0_rev, List.getElem_reverse h0_rev]
      have hidx_eq : H.length - 1 - 0 = H.length - 1 := by omega
      have hcongr := getElem_congr_idx H hidx_eq (by omega) hm1_lt
      rw [hcongr, ← List.getD_eq_getElem H 0 hm1_lt]
      exact hRS.2.2.2.2.2.1
    have hu_last : H.reverse.getD (H.reverse.length - 1) 0 =
        (C.bdyEdges ⟨2 * j.val + 1, by omega⟩).1 := by
      rw [List.getD_eq_getElem _ 0 hm1_rev, List.getElem_reverse hm1_rev]
      have hidx_eq : H.length - 1 - (H.reverse.length - 1) = 0 := by rw [List.length_reverse]; omega
      have h0_lt : 0 < H.length := by omega
      have hcongr := getElem_congr_idx H hidx_eq (by rw [List.length_reverse]; omega) h0_lt
      rw [hcongr, ← List.getD_eq_getElem H 0 h0_lt]
      exact hRS.2.2.2.2.1
    refine ⟨hu_first, hu_last, ?_, ?_, ?_, ?_⟩
    · intro hlen1 heq2
      have heq1 : (C.bdyEdges ⟨2 * (inOf_p j).val, by omega⟩).1 =
          (C.bdyEdges ⟨2 * j.val + 1, by omega⟩).1 := by
        rw [← hu_first, ← hu_last, hlen1]
      have hidx := congrArg Fin.val (hBdyInj (Prod.ext heq1 heq2))
      dsimp only at hidx
      omega
    · intro r hr
      right
      have hr_H : r + 1 < H.length := by rwa [List.length_reverse] at hr
      let s := H.length - 2 - r
      have hs_lt : s + 1 < H.length := by omega
      have hs_lt0 : s < H.length := by omega
      have hr_rev : r < H.reverse.length := by omega
      have hr1_rev : r + 1 < H.reverse.length := hr
      have hget_r : H.reverse.getD r 0 = H.getD (s + 1) 0 := by
        rw [List.getD_eq_getElem _ 0 hr_rev, List.getElem_reverse hr_rev]
        have heq : H.length - 1 - r = s + 1 := by omega
        have hcongr := getElem_congr_idx H heq (by omega) hs_lt
        rw [hcongr, ← List.getD_eq_getElem H 0 hs_lt]
      have hget_r1 : H.reverse.getD (r + 1) 0 = H.getD s 0 := by
        rw [List.getD_eq_getElem _ 0 hr1_rev, List.getElem_reverse hr1_rev]
        have heq : H.length - 1 - (r + 1) = s := by omega
        have hcongr := getElem_congr_idx H heq (by omega) hs_lt0
        rw [hcongr, ← List.getD_eq_getElem H 0 hs_lt0]
      rw [hget_r, hget_r1]
      exact hRS.2.2.2.2.2.2.2.2.2.2 s hs_lt
    · right
      rw [hu_first, ← hRS.2.2.2.2.2.1]
      exact hRS.2.2.2.2.2.2.2.2.1
    · right
      rw [hu_last, ← hRS.2.2.2.1]
      exact hRS.2.2.2.2.2.2.2.1

  
  have hEmb_m_uncurl : IsEmbeddedPolygonalLink P_m_uncurl :=
    hEmbFrames orb_m (fun j => (C.lowRuns j).map S_pt) id
      Function.bijective_id hOrbM₁ hOrbM₂ (Or.inl (fun _ => ⟨rfl, rfl⟩))

  have hEmb_p_uncurl : IsEmbeddedPolygonalLink P_p_uncurl :=
    hEmbFrames orb_p_hi (fun j => (runs_p j).map S_pt) inOf_p
      hBij_p hOrbPHi₁ hOrbPHi₂ (Or.inr (Or.inl (fun _ => ⟨rfl, rfl⟩)))

  obtain ⟨δ_m, hδ_m_pos, hBall_m⟩ := hPert P_m_uncurl hEmb_m_uncurl
  obtain ⟨δ_p, hδ_p_pos, hBall_p⟩ := hPert P_p_uncurl hEmb_p_uncurl
  obtain ⟨δ_pert, hδ_pert_pos, hδ_pert_le_m, hδ_pert_le_p⟩ :
      ∃ δ_pert : ℝ, 0 < δ_pert ∧ δ_pert ≤ δ_m ∧ δ_pert ≤ δ_p :=
    ⟨min δ_m δ_p, lt_min hδ_m_pos hδ_p_pos, min_le_left _ _, min_le_right _ _⟩

  
  have hBdy_zero : ∀ w : ℕ, hexPolarNumIntVerts R ≤ w → w < hexPolarNumVerts R → (X w).2 = 0 :=
    hPL.1.2.2.1
  have h_sep_all : ∀ u < hexPolarNumVerts R, u ≠ v₀ → δ_win < |(X u).2 - tStar| := by
    intro u hu hne
    by_cases hint : u < hexPolarNumIntVerts R
    · exact h_sep u hint hne
    · have h0 : (X u).2 = 0 := hBdy_zero u (Nat.le_of_not_lt hint) hu
      have htStar_pos : 0 < tStar := lt_trans hδ_pos hδ_lt
      rw [h0, zero_sub, abs_neg, abs_of_pos htStar_pos]
      exact hδ_lt

  
  let edgeSlope : ℕ × ℕ → R3 :=
    fun e => ((1 : ℝ) / ((X e.1).2 - (X e.2).2)) • ((X e.1).1 - (X e.2).1)

  have hLevelNorm : ∀ (u₁ u₂ : ℝ) (e : ℕ × ℕ),
      ‖plLevelPt X u₁ e - plLevelPt X u₂ e‖ = |u₁ - u₂| * ‖edgeSlope e‖ := by
    intro u₁ u₂ e
    have hdiff : plLevelPt X u₁ e - plLevelPt X u₂ e = (u₁ - u₂) • edgeSlope e := by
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
    rw [hdiff, norm_smul, Real.norm_eq_abs]

  have list_le_sum_of_mem : ∀ {α : Type} (f : α → ℝ), (∀ x, 0 ≤ f x) →
      ∀ (L : List α) {a : α}, a ∈ L → f a ≤ (L.map f).sum := by
    intro α f hf L a ha
    have hsum_nn : ∀ M : List α, 0 ≤ (M.map f).sum := by
      intro M
      induction M with
      | nil => simp
      | cons hd tl ih => simp only [List.map_cons, List.sum_cons]; exact add_nonneg (hf hd) ih
    induction L with
    | nil => cases ha
    | cons hd tl ih =>
        simp only [List.mem_cons] at ha
        simp only [List.map_cons, List.sum_cons]
        rcases ha with rfl | htl
        · linarith [hsum_nn tl]
        · linarith [ih htl, hf hd]

  let allExtEdges : List (ℕ × ℕ) :=
    (List.finRange k).flatMap C.extChains ++ C.bgCycles.flatMap id

  obtain ⟨M_ext, hM_ext_pos, hSlope_le⟩ :
      ∃ M_ext : ℝ, 0 < M_ext ∧ ∀ e ∈ allExtEdges, ‖edgeSlope e‖ ≤ M_ext := by
    have hnn : ∀ L : List (ℕ × ℕ), 0 ≤ (L.map (fun e => ‖edgeSlope e‖)).sum := by
      intro L
      induction L with
      | nil => simp
      | cons hd tl ih =>
          simp only [List.map_cons, List.sum_cons]
          exact add_nonneg (norm_nonneg _) ih
    refine ⟨1 + (allExtEdges.map (fun e => ‖edgeSlope e‖)).sum, by linarith [hnn allExtEdges], ?_⟩
    intro e he
    have hle := list_le_sum_of_mem (fun x => ‖edgeSlope x‖) (fun _ => norm_nonneg _) allExtEdges he
    linarith

  obtain ⟨B_spoke, hB_spoke_pos, hSpokeFactor_le⟩ :
      ∃ B_spoke : ℝ, 0 < B_spoke ∧
        ∀ v ∈ hexPolarLink R v₀, ∀ s₁ s₂ : Fin (2 * k),
          ‖(X v).1 - VStar‖ + ‖Q_star s₁ - VStar‖ + ‖Q_star s₂ - VStar‖ + 1 ≤ B_spoke := by
    let S_link := ((hexPolarLink R v₀).map (fun v => ‖(X v).1 - VStar‖)).sum
    let S_Q := ((List.finRange (2 * k)).map (fun s => ‖Q_star s - VStar‖)).sum
    have hnn_link : 0 ≤ S_link := by
      dsimp only [S_link]
      induction (hexPolarLink R v₀) with
      | nil => simp
      | cons hd tl ih =>
          simp only [List.map_cons, List.sum_cons]
          exact add_nonneg (norm_nonneg _) ih
    have hnn_Q : 0 ≤ S_Q := by
      dsimp only [S_Q]
      induction (List.finRange (2 * k)) with
      | nil => simp
      | cons hd tl ih =>
          simp only [List.map_cons, List.sum_cons]
          exact add_nonneg (norm_nonneg _) ih
    refine ⟨S_link + 2 * S_Q + 1, by linarith, ?_⟩
    intro v hv s₁ s₂
    have hv_le : ‖(X v).1 - VStar‖ ≤ S_link :=
      list_le_sum_of_mem (fun u => ‖(X u).1 - VStar‖) (fun _ => norm_nonneg _) _ hv
    have hs₁_le : ‖Q_star s₁ - VStar‖ ≤ S_Q :=
      list_le_sum_of_mem (fun s => ‖Q_star s - VStar‖) (fun _ => norm_nonneg _) _ (List.mem_finRange s₁)
    have hs₂_le : ‖Q_star s₂ - VStar‖ ≤ S_Q :=
      list_le_sum_of_mem (fun s => ‖Q_star s - VStar‖) (fun _ => norm_nonneg _) _ (List.mem_finRange s₂)
    linarith

  obtain ⟨ε_tol, hε_pos, hε_eq⟩ :
      ∃ ε_tol : ℝ, 0 < ε_tol ∧ ε_tol = min (C.r_ext / 8) (δ_pert / 4) :=
    ⟨min (C.r_ext / 8) (δ_pert / 4), lt_min (by linarith) (by linarith), rfl⟩

  obtain ⟨η, hη_pos, hη_lt_δ, hSpokeRatio_ρ, hExtProd_le, hSpokeRatio_ε⟩ :
      ∃ η : ℝ, 0 < η ∧ η < δ_win ∧
        η / δ_win ≤ C.ρ_in / 8 ∧
        η * M_ext ≤ ε_tol / 2 ∧
        (η / δ_win) * B_spoke ≤ ε_tol / 8 := by
    let η₀ : ℝ :=
      min (δ_win / 2)
        (min (δ_win * C.ρ_in / 8)
          (min (ε_tol / (2 * M_ext))
            (ε_tol * δ_win / (8 * B_spoke))))
    have hη₀_pos : 0 < η₀ :=
      lt_min (by linarith)
        (lt_min (div_pos (mul_pos hδ_pos hρ_in_pos) (by norm_num))
          (lt_min (div_pos hε_pos (by linarith))
            (div_pos (mul_pos hε_pos hδ_pos) (by linarith))))
    have hle1 : η₀ ≤ δ_win / 2 := min_le_left _ _
    have hle2 : η₀ ≤ δ_win * C.ρ_in / 8 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hle3 : η₀ ≤ ε_tol / (2 * M_ext) :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have hle4 : η₀ ≤ ε_tol * δ_win / (8 * B_spoke) :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    refine ⟨η₀, hη₀_pos, lt_of_le_of_lt hle1 (by linarith), ?_, ?_, ?_⟩
    · have h1 : η₀ / δ_win ≤ (δ_win * C.ρ_in / 8) / δ_win := by
        simp only [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right hle2 (inv_nonneg.mpr (le_of_lt hδ_pos))
      have h2 : (δ_win * C.ρ_in / 8) / δ_win = C.ρ_in / 8 := by field_simp [ne_of_gt hδ_pos]
      linarith
    · have h1 : η₀ * M_ext ≤ (ε_tol / (2 * M_ext)) * M_ext :=
        mul_le_mul_of_nonneg_right hle3 (le_of_lt hM_ext_pos)
      have h2 : (ε_tol / (2 * M_ext)) * M_ext = ε_tol / 2 := by field_simp [ne_of_gt hM_ext_pos]
      linarith
    · have h1 : η₀ / δ_win ≤ (ε_tol * δ_win / (8 * B_spoke)) / δ_win := by
        simp only [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right hle4 (inv_nonneg.mpr (le_of_lt hδ_pos))
      have h2 : (η₀ / δ_win) * B_spoke ≤ ((ε_tol * δ_win / (8 * B_spoke)) / δ_win) * B_spoke :=
        mul_le_mul_of_nonneg_right h1 (le_of_lt hB_spoke_pos)
      have h3 : ((ε_tol * δ_win / (8 * B_spoke)) / δ_win) * B_spoke = ε_tol / 8 := by
        field_simp [ne_of_gt hδ_pos, ne_of_gt hB_spoke_pos]
      linarith

  have hη_mem : η ∈ Set.Ioo (0 : ℝ) δ_win := ⟨hη_pos, hη_lt_δ⟩

  let tm : ℝ := tStar - η
  let tp : ℝ := tStar + η
  let lam_m : ℕ → ℝ := fun u => η / (tStar - (X u).2)
  let lam_p : ℕ → ℝ := fun w => η / ((X w).2 - tStar)

  have hExtShiftBound : ∀ e ∈ allExtEdges,
      ‖plLevelPt X tm e - plLevelPt X tStar e‖ < min (C.r_ext / 8) (δ_pert / 4) ∧
      ‖plLevelPt X tp e - plLevelPt X tStar e‖ < min (C.r_ext / 8) (δ_pert / 4) := by
    intro e he
    have hSlope : ‖edgeSlope e‖ ≤ M_ext := hSlope_le e he
    have hprod_lt : η * ‖edgeSlope e‖ < min (C.r_ext / 8) (δ_pert / 4) := by
      have h1 : η * ‖edgeSlope e‖ ≤ η * M_ext :=
        mul_le_mul_of_nonneg_left hSlope (le_of_lt hη_pos)
      rw [← hε_eq]
      linarith
    have htm_abs : |tm - tStar| = η := by
      dsimp only [tm]
      rw [sub_sub_cancel_left, abs_neg, abs_of_pos hη_pos]
    have htp_abs : |tp - tStar| = η := by
      dsimp only [tp]
      rw [add_sub_cancel_left, abs_of_pos hη_pos]
    constructor
    · rw [hLevelNorm tm tStar e, htm_abs]; exact hprod_lt
    · rw [hLevelNorm tp tStar e, htp_abs]; exact hprod_lt

  have hBdyConv : ∀ s : Fin (2 * k),
      let e := C.bdyEdges s
      ∃ (γ_m γ_p : ℝ),
        γ_m ∈ Set.Ioo (0 : ℝ) 1 ∧
        γ_p ∈ Set.Ioo (0 : ℝ) 1 ∧
        plLevelPt X tm e = (1 - γ_m) • (X e.2).1 + γ_m • (X e.1).1 ∧
        plLevelPt X tp e = (1 - γ_p) • (X e.1).1 + γ_p • (X e.2).1 := by
    intro s
    set e := C.bdyEdges s
    obtain ⟨he1_lt, he2_lt, he1_ne, he2_ne, he1_gt, he2_lt_t⟩ := hBdyProps s
    have hsep1 : δ_win < (X e.1).2 - tStar := by
      have h := h_sep_all e.1 he1_lt he1_ne
      rwa [abs_of_pos (by linarith)] at h
    have hsep2 : δ_win < tStar - (X e.2).2 := by
      have h := h_sep_all e.2 he2_lt he2_ne
      rw [abs_sub_comm, abs_of_pos (by linarith)] at h
      exact h
    have hDe_pos : 0 < (X e.1).2 - (X e.2).2 := by linarith
    let α_m : ℝ := (tm - (X e.2).2) / ((X e.1).2 - (X e.2).2)
    let α_p : ℝ := (tp - (X e.2).2) / ((X e.1).2 - (X e.2).2)
    have hα_m_pos : 0 < α_m := div_pos (by dsimp [tm]; linarith) hDe_pos
    have hα_m_lt1 : α_m < 1 := (div_lt_one hDe_pos).mpr (by dsimp [tm]; linarith)
    have hα_p_pos : 0 < α_p := div_pos (by dsimp [tp]; linarith) hDe_pos
    have hα_p_lt1 : α_p < 1 := (div_lt_one hDe_pos).mpr (by dsimp [tp]; linarith)
    refine ⟨α_m, 1 - α_p, ⟨hα_m_pos, hα_m_lt1⟩, ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · unfold plLevelPt
      exact add_comm _ _
    · unfold plLevelPt
      rw [sub_sub_cancel]

  
  obtain ⟨v_hi, hv_hi_lt, hv_hi_gt⟩ := h_hi
  have hv_hi_sep : δ_win < (X v_hi).2 - tStar := by
    have hne : v_hi ≠ v₀ := fun heq => by subst heq; exact lt_irrefl _ hv_hi_gt
    have h := h_sep v_hi hv_hi_lt hne
    rwa [abs_of_pos (by linarith)] at h

  have htm_pos : 0 < tm := by dsimp [tm]; linarith
  have htp_pos : 0 < tp := by dsimp [tp]; linarith
  have htm_reg : ∀ v < hexPolarNumIntVerts R, tm ≠ (X v).2 := by
    intro v hv heq
    by_cases hv0 : v = v₀
    · subst hv0; dsimp [tm, tStar] at heq; linarith
    · have h := h_sep v hv hv0
      have habs : |(X v).2 - (X v₀).2| = η := by
        dsimp [tm, tStar] at heq
        rw [← heq]
        have : (X v₀).2 - η - (X v₀).2 = -η := by ring
        rw [this, abs_neg, abs_of_pos hη_pos]
      linarith
  have htp_reg : ∀ v < hexPolarNumIntVerts R, tp ≠ (X v).2 := by
    intro v hv heq
    by_cases hv0 : v = v₀
    · subst hv0; dsimp [tp, tStar] at heq; linarith
    · have h := h_sep v hv hv0
      have habs : |(X v).2 - (X v₀).2| = η := by
        dsimp [tp, tStar] at heq
        rw [← heq]
        have : (X v₀).2 + η - (X v₀).2 = η := by ring
        rw [this, abs_of_pos hη_pos]
      linarith

  obtain ⟨hEmb_slice_m, hSurf_slice_m⟩ :=
    hRegSlice tm htm_pos htm_reg ⟨v_hi, hv_hi_lt, by dsimp [tm, tStar]; linarith⟩
  obtain ⟨hEmb_slice_p, hSurf_slice_p⟩ :=
    hRegSlice tp htp_pos htp_reg ⟨v_hi, hv_hi_lt, by dsimp [tp, tStar]; linarith⟩

  have hLiftEquiv : ∀ (t : ℝ) (cycs_mod : List (List (ℕ × ℕ)))
      (P_raw : List (List R3)) (scs : List ℕ) (q : ℕ),
      IsEmbeddedPolygonalLink (rawSlicePolys R X t) →
      IsValidSurfLabeling (rawSlicePolys R X t) (rawSliceSurfComps R X t) q →
      cycs_mod.map (fun cyc => cyc.map (plLevelPt X t)) = P_raw →
      ∀ (σ : Equiv.Perm (Fin (rawSliceEdgeCycles R X t).length))
        (hlen : (rawSliceEdgeCycles R X t).length = cycs_mod.length)
        (τ : ℕ → ℕ),
        τ 0 = 0 →
        Set.BijOn τ (Set.Icc 1 q) (Set.Icc 1 q) →
        scs = List.ofFn (fun i : Fin (rawSliceEdgeCycles R X t).length =>
          τ ((rawSliceSurfComps R X t).getD (σ i).val 0)) →
        (∀ i : Fin (rawSliceEdgeCycles R X t).length,
          Relation.ReflTransGen CyclicShiftStep
            (((rawSliceEdgeCycles R X t)[(σ i).val]'(σ i).isLt).map (plLevelPt X t))
            ((cycs_mod[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen)).map (plLevelPt X t))) →
        IsEmbeddedPolygonalLink P_raw ∧
        PermutedLinkEquiv (rawSlicePolys R X t) (rawSliceSurfComps R X t) q P_raw scs q ∧
        (τ = id → ∀ P_other : List (List R3), P_other.length = scs.length →
          IsValidSurfLabeling P_other scs q) := by
    intro t cycs_mod P_raw scs q hEmb_raw hSurf_raw hP_eq σ hlen τ hτ0 hτBij hscs hRot
    let rawPolys := rawSlicePolys R X t
    let rawScs := rawSliceSurfComps R X t
    let rawCycs := rawSliceEdgeCycles R X t
    have hLen_raw : rawPolys.length = rawCycs.length := List.length_map _
    let σ' : Equiv.Perm (Fin rawPolys.length) :=
      (finCongr hLen_raw).trans (σ.trans (finCongr hLen_raw).symm)
    let P_perm : List (List R3) :=
      List.ofFn (fun i : Fin rawPolys.length => rawPolys[(σ' i).val]'(σ' i).isLt)
    have hEmb_perm : IsEmbeddedPolygonalLink P_perm := by
      rcases hEmb_raw with ⟨h1, hSimple, hDisj⟩
      refine ⟨by simp [P_perm, rawPolys, h1], ?_, ?_⟩
      · intro P hP
        rw [List.mem_iff_getElem] at hP
        rcases hP with ⟨i, hi, rfl⟩
        simp only [P_perm, List.getElem_ofFn]
        exact hSimple _ (List.getElem_mem _)
      · intro a b hab
        have ha : a.val < rawPolys.length := by simpa [P_perm] using a.isLt
        have hb : b.val < rawPolys.length := by simpa [P_perm] using b.isLt
        have hσ_ne : σ' ⟨a.val, ha⟩ ≠ σ' ⟨b.val, hb⟩ := by
          intro heq
          have hv : a.val = b.val :=
            congrArg (fun x : Fin rawPolys.length => x.val) (σ'.injective heq)
          exact hab (Fin.ext hv)
        simpa [P_perm] using hDisj (σ' ⟨a.val, ha⟩) (σ' ⟨b.val, hb⟩) hσ_ne
    have hLen_P_raw : P_raw.length = P_perm.length := by
      rw [← hP_eq, List.length_map, ← hlen]
      simp [P_perm, hLen_raw, rawCycs]
    have hShift : ∀ i : Fin P_perm.length, ∀ hiB : i.val < P_raw.length,
        Relation.ReflTransGen CyclicShiftStep (P_perm[i.val]'i.isLt) (P_raw[i.val]'hiB) := by
      intro i hiB
      have hi_raw : i.val < rawPolys.length := by simpa [P_perm] using i.isLt
      have hi_cyc : i.val < rawCycs.length := by omega
      let i_cyc : Fin rawCycs.length := ⟨i.val, hi_cyc⟩
      have hσ'_val : (σ' ⟨i.val, hi_raw⟩).val = (σ i_cyc).val := by simp [σ', i_cyc]
      have hσ_raw : (σ i_cyc).val < rawPolys.length := by
        have := (σ i_cyc).isLt
        omega
      have hA_eq : P_perm[i.val]'i.isLt =
          (rawCycs[(σ i_cyc).val]'(σ i_cyc).isLt).map (plLevelPt X t) := by
        simp only [P_perm, List.getElem_ofFn]
        have h1 : rawPolys[(σ' ⟨i.val, hi_raw⟩).val]'(σ' ⟨i.val, hi_raw⟩).isLt =
            rawPolys[(σ i_cyc).val]'hσ_raw :=
          getElem_congr_idx rawPolys hσ'_val _ hσ_raw
        rw [h1]
        simp [rawPolys, rawCycs, rawSlicePolys]
      have hB_eq : P_raw[i.val]'hiB =
          (cycs_mod[i.val]'(Nat.lt_of_lt_of_eq hi_cyc hlen)).map (plLevelPt X t) := by
        subst hP_eq
        simp
      rw [hA_eq, hB_eq]
      exact hRot i_cyc
    obtain ⟨hEmb_P, hIso_perm⟩ := hMoves.2.2.2.2.2.1 P_perm P_raw hEmb_perm hLen_P_raw hShift
    have hscs' : scs = List.ofFn (fun i : Fin rawPolys.length => τ (rawScs.getD (σ' i).val 0)) := by
      rw [hscs]
      apply List.ext_getElem (by simp [hLen_raw, rawCycs])
      intro idx h1 h2
      simp only [List.getElem_ofFn, σ']
      rfl
    refine ⟨hEmb_P, ⟨rfl, σ', τ, hτ0, hτBij, hIso_perm, hscs'⟩, ?_⟩
    intro hτ_id P_other hLen_other
    subst hτ_id
    have hRawScs_len : rawScs.length = rawCycs.length := hSurf_raw.1.trans hLen_raw
    refine ⟨hLen_other.symm, ?_, ?_⟩
    · intro α hα
      rw [hscs, List.mem_iff_getElem] at hα
      rcases hα with ⟨idx, hidx, rfl⟩
      simp only [List.getElem_ofFn, id_eq]
      have hidx_cyc : idx < rawCycs.length := by simpa [rawCycs] using hidx
      have hσ_lt : (σ ⟨idx, hidx_cyc⟩).val < rawScs.length :=
        Nat.lt_of_lt_of_eq (σ ⟨idx, hidx_cyc⟩).isLt hRawScs_len.symm
      change rawScs.getD (σ ⟨idx, hidx_cyc⟩).val 0 ≤ q
      rw [List.getD_eq_getElem _ 0 hσ_lt]
      exact hSurf_raw.2.1 _ (List.getElem_mem hσ_lt)
    · intro α hα_le
      have hα_in : α ∈ rawScs := hSurf_raw.2.2 α hα_le
      rw [List.mem_iff_getElem] at hα_in
      rcases hα_in with ⟨m, hm, rfl⟩
      let i_pre : Fin rawCycs.length := σ.symm ⟨m, Nat.lt_of_lt_of_eq hm hRawScs_len⟩
      have hi_scs : i_pre.val < scs.length := by rw [hscs, List.length_ofFn]; exact i_pre.isLt
      have heq_scs : scs[i_pre.val]'hi_scs = rawScs[m]'hm := by
        simp only [hscs, List.getElem_ofFn, id_eq]
        change rawScs.getD (σ i_pre).val 0 = rawScs[m]'hm
        have hσ_eq : (σ i_pre).val = m := by
          dsimp [i_pre]
          rw [σ.apply_symm_apply]
        rw [hσ_eq, List.getD_eq_getElem _ 0 hm]
      rw [← heq_scs]
      exact List.getElem_mem hi_scs

  obtain ⟨hq_m, hq_p, ⟨σ_m, hlen_m, hscs_m, hRot_m⟩, ⟨σ_p, τ_p, hlen_p, hτ_p0, hτ_pBij, hscs_p, hRot_p⟩⟩ :=
    hSliceAlign orb_m orb_p hOrb η hη_mem

  let cycs_m_mod : List (List (ℕ × ℕ)) :=
    (orb_m.map (fun L => L.flatMap (fun j =>
      ((C.lowRuns j).map (fun u => (v₀, u))) ++ C.extChains j))) ++ C.bgCycles
  let cycs_p_mod : List (List (ℕ × ℕ)) :=
    (orb_p.map (fun L => L.flatMap (fun j_in =>
      let j_hi : Fin k := ⟨(j_in.val + k - 1) % k, Nat.mod_lt _ hk_pos⟩
      ((C.highRuns j_hi).reverse.map (fun w => (w, v₀))) ++ C.extChains j_hi))) ++ C.bgCycles
  let P_m_raw : List (List R3) :=
    (orb_m.map (fun L => L.flatMap (fun j =>
      ((C.lowRuns j).map (fun u => plLevelPt X tm (v₀, u))) ++
      (C.extChains j).map (plLevelPt X tm)))) ++
    C.bgCycles.map (fun cyc => cyc.map (plLevelPt X tm))
  let P_p_raw : List (List R3) :=
    (orb_p_hi.map (fun L => L.flatMap (fun j =>
      ((runs_p j).map (fun w => plLevelPt X tp (w, v₀))) ++
      (C.extChains j).map (plLevelPt X tp)))) ++
    C.bgCycles.map (fun cyc => cyc.map (plLevelPt X tp))
  let step1 := fun β : ℕ =>
    if C.inSurf_m ⟨0, hk_pos⟩ = C.inSurf_m ⟨1 % k, Nat.mod_lt _ hk_pos⟩ then β
    else mergeSurfIdx (C.inSurf_m ⟨0, hk_pos⟩) (C.inSurf_m ⟨1 % k, Nat.mod_lt _ hk_pos⟩) β
  let step2 := fun β : ℕ =>
    if k = 2 then step1 β
    else
      let b0 := step1 (C.inSurf_m ⟨0, hk_pos⟩)
      let b2 := step1 (C.inSurf_m ⟨2 % k, Nat.mod_lt _ hk_pos⟩)
      if b0 = b2 then step1 β else mergeSurfIdx b0 b2 (step1 β)
  let scs_m : List ℕ := (orb_m.map (fun L => C.inSurf_m (L.getD 0 j0))) ++ C.bgScs_m
  let scs_p : List ℕ := (orb_p.map (fun L => step2 (C.inSurf_m (L.getD 0 j0)))) ++ C.bgScs_m.map step2

  have hPm_map_eq : cycs_m_mod.map (fun cyc => cyc.map (plLevelPt X tm)) = P_m_raw := by
    dsimp only [cycs_m_mod, P_m_raw]
    rw [List.map_append, List.map_map]
    congr 1
    apply List.map_congr_left
    intro L _
    simp only [Function.comp, List.map_flatMap, List.map_append, List.map_map]
    rfl

  have hPp_map_eq : cycs_p_mod.map (fun cyc => cyc.map (plLevelPt X tp)) = P_p_raw := by
    dsimp only [cycs_p_mod, P_p_raw, orb_p_hi, runs_p, pred_p]
    rw [List.map_append, List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro L _
    simp only [Function.comp, List.map_flatMap, List.flatMap_map, List.map_append, List.map_map]
    rfl

  obtain ⟨hEmb_Pm_raw, hEq_m, hSurf_m_fn⟩ :=
    hLiftEquiv tm cycs_m_mod P_m_raw scs_m (rawSliceNumSecond R X tm)
      hEmb_slice_m hSurf_slice_m hPm_map_eq σ_m hlen_m id rfl (Set.bijOn_id _) hscs_m hRot_m

  have hSurf_m_uncurl : IsValidSurfLabeling P_m_uncurl scs_m C.q_m := by
    rw [← hq_m]
    apply hSurf_m_fn rfl P_m_uncurl
    dsimp only [P_m_uncurl, assembleCollarFrame, bgBase, scs_m]
    simp [hBgScsLen]

  have hτ_pBij' : Set.BijOn τ_p (Set.Icc 1 (rawSliceNumSecond R X tp))
      (Set.Icc 1 (rawSliceNumSecond R X tp)) := by
    rwa [hq_p]

  obtain ⟨hEmb_Pp_raw, hEq_p, _⟩ :=
    hLiftEquiv tp cycs_p_mod P_p_raw scs_p (rawSliceNumSecond R X tp)
      hEmb_slice_p hSurf_slice_p hPp_map_eq σ_p hlen_p τ_p hτ_p0 hτ_pBij' hscs_p hRot_p

  refine ⟨η, δ_pert, lam_m, lam_p, hη_mem, hδ_pert_pos,
    hq_m, hq_p, hSurf_m_uncurl, hEq_m, hEq_p, hBij_p, ?_, ?_⟩
  · 
    refine ⟨hOrbM₁, hOrbM₂, ?_, ?_, ?_, ?_, ?_, ?_, hEmb_Pm_raw, ?_⟩
    · intro j
      refine ⟨(hRunProps j).1, (hRunStar j).1, ?_⟩
      intro u hu
      obtain ⟨h1, h2, h3, _⟩ := (hRunProps j).2.2.2.1 u hu
      exact ⟨h1, h2, h3⟩
    · exact fun j₁ j₂ hne => (hRunDisj j₁ j₂ hne).1
    · intro j
      have hRS := hRunStar j
      dsimp only at hRS ⊢
      refine ⟨fun r hr => Or.inl (hRS.2.2.2.2.2.2.2.2.2.1 r hr), ?_⟩
      set sIn : Fin (2 * k) := ⟨2 * j.val, by omega⟩
      set sOut : Fin (2 * k) := ⟨2 * j.val + 1, by omega⟩
      obtain ⟨γIn, _, hγIn_mem, _, hPtIn, _⟩ := hBdyConv sIn
      obtain ⟨γOut, _, hγOut_mem, _, hPtOut, _⟩ := hBdyConv sOut
      refine ⟨(C.bdyEdges sIn).1, (C.bdyEdges sOut).1, γIn, γOut, hγIn_mem, hγOut_mem, ?_, ?_,
        (hBdyProps sIn).2.2.1, (hBdyProps sOut).2.2.1, ?_, hLowSingleNe j,
        Or.inl hRS.2.2.2.2.2.2.1, Or.inl hRS.2.2.2.2.2.2.2.1⟩
      · rw [hRS.2.2.1]; exact hPtIn
      · rw [hRS.2.2.2.1]; exact hPtOut
      · intro j'
        constructor
        · intro hmem
          have hlo := ((hRunProps j').2.2.2.1 _ hmem).2.2.2
          have hhi := (hBdyProps sIn).2.2.2.2.1
          linarith
        · intro hmem
          have hlo := ((hRunProps j').2.2.2.1 _ hmem).2.2.2
          have hhi := (hBdyProps sOut).2.2.2.2.1
          linarith
    · intro j idx hidx
      rw [List.getD_eq_getElem _ (0, 0) hidx]
      have he_mem : (C.extChains j)[idx]'hidx ∈ allExtEdges :=
        List.mem_append_left _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, List.getElem_mem hidx⟩)
      exact (hExtShiftBound _ he_mem).1
    · intro cyc hcyc idx hidx
      rw [List.getD_eq_getElem _ (0, 0) hidx]
      have he_mem : cyc[idx]'hidx ∈ allExtEdges :=
        List.mem_append_right _ (List.mem_flatMap.mpr ⟨cyc, hcyc, List.getElem_mem hidx⟩)
      exact (hExtShiftBound _ he_mem).1
    · intro j u hu
      obtain ⟨hu_link, hu_lt, hu_ne, hu_lo⟩ := (hRunProps j).2.2.2.1 u hu
      have hDu_gt : δ_win < tStar - (X u).2 := by
        have h := h_sep_all u hu_lt hu_ne
        rw [abs_sub_comm, abs_of_pos (by linarith)] at h
        exact h
      have hDu_pos : 0 < tStar - (X u).2 := lt_trans hδ_pos hDu_gt
      have hlam_pos : 0 < lam_m u := div_pos hη_pos hDu_pos
      have hlam_lt_δ : lam_m u < η / δ_win := div_lt_div_of_pos_left hη_pos hδ_pos hDu_gt
      refine ⟨⟨hlam_pos, by linarith⟩, ?_, ?_⟩
      · unfold plLevelPt
        dsimp only [tm, lam_m, tStar, VStar]
        have hD_ne : (X v₀).2 - (X u).2 ≠ 0 := ne_of_gt hDu_pos
        have hα_eq : ((X v₀).2 - η - (X u).2) / ((X v₀).2 - (X u).2) =
            1 - η / ((X v₀).2 - (X u).2) := by
          field_simp [hD_ne]
          ring
        have h1mα : 1 - (1 - η / ((X v₀).2 - (X u).2)) = η / ((X v₀).2 - (X u).2) := by ring
        rw [hα_eq, h1mα]
      · set F := ‖(X u).1 - VStar‖ +
          ‖Q_star ⟨2 * j.val, by omega⟩ - VStar‖ +
          ‖Q_star ⟨2 * j.val + 1, by omega⟩ - VStar‖ + 1
        have hF_le : F ≤ B_spoke :=
          hSpokeFactor_le u hu_link ⟨2 * j.val, by omega⟩ ⟨2 * j.val + 1, by omega⟩
        have h1 : lam_m u * F ≤ lam_m u * B_spoke :=
          mul_le_mul_of_nonneg_left hF_le (le_of_lt hlam_pos)
        have h2 : lam_m u * B_spoke < (η / δ_win) * B_spoke :=
          mul_lt_mul_of_pos_right hlam_lt_δ hB_spoke_pos
        rw [← hε_eq]
        linarith
    · intro polys' hlen hclen hdist
      exact hBall_m polys' hlen hclen
        (fun c hc idx hidx => lt_of_lt_of_le (hdist c hc idx hidx) hδ_pert_le_m)
  · 
    refine ⟨hOrbPHi₁, hOrbPHi₂, hRunsP_basic, hRunsP_disj, ?_, ?_, ?_, ?_, hEmb_Pp_raw, ?_⟩
    · intro j
      obtain ⟨hu_first, hu_last, hSingleNe, hConsec, hTriIn, hTriOut⟩ := hHighEndsAndTri j
      dsimp only at hu_first hu_last hSingleNe hConsec hTriIn hTriOut ⊢
      refine ⟨hConsec, ?_⟩
      set sIn : Fin (2 * k) := ⟨2 * (inOf_p j).val, by omega⟩
      set sOut : Fin (2 * k) := ⟨2 * j.val + 1, by omega⟩
      obtain ⟨_, γIn, _, hγIn_mem, _, hPtIn⟩ := hBdyConv sIn
      obtain ⟨_, γOut, _, hγOut_mem, _, hPtOut⟩ := hBdyConv sOut
      refine ⟨(C.bdyEdges sIn).2, (C.bdyEdges sOut).2, γIn, γOut, hγIn_mem, hγOut_mem, ?_, ?_,
        (hBdyProps sIn).2.2.2.1, (hBdyProps sOut).2.2.2.1, ?_, hSingleNe, hTriIn, hTriOut⟩
      · rw [hu_first]; exact hPtIn
      · rw [hu_last]; exact hPtOut
      · intro j'
        constructor
        · intro hmem
          have hmem' : (C.bdyEdges sIn).2 ∈ C.highRuns j' := List.mem_reverse.mp hmem
          have hhi := ((hRunProps j').2.2.2.2 _ hmem').2.2.2
          have hlo := (hBdyProps sIn).2.2.2.2.2
          linarith
        · intro hmem
          have hmem' : (C.bdyEdges sOut).2 ∈ C.highRuns j' := List.mem_reverse.mp hmem
          have hhi := ((hRunProps j').2.2.2.2 _ hmem').2.2.2
          have hlo := (hBdyProps sOut).2.2.2.2.2
          linarith
    · intro j idx hidx
      rw [List.getD_eq_getElem _ (0, 0) hidx]
      have he_mem : (C.extChains j)[idx]'hidx ∈ allExtEdges :=
        List.mem_append_left _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, List.getElem_mem hidx⟩)
      exact (hExtShiftBound _ he_mem).2
    · intro cyc hcyc idx hidx
      rw [List.getD_eq_getElem _ (0, 0) hidx]
      have he_mem : cyc[idx]'hidx ∈ allExtEdges :=
        List.mem_append_right _ (List.mem_flatMap.mpr ⟨cyc, hcyc, List.getElem_mem hidx⟩)
      exact (hExtShiftBound _ he_mem).2
    · intro j w hw
      have hw' : w ∈ C.highRuns j := List.mem_reverse.mp hw
      obtain ⟨hw_link, hw_lt, hw_ne, hw_hi⟩ := (hRunProps j).2.2.2.2 w hw'
      have hDw_gt : δ_win < (X w).2 - tStar := by
        have h := h_sep_all w hw_lt hw_ne
        rwa [abs_of_pos (by linarith)] at h
      have hDw_pos : 0 < (X w).2 - tStar := lt_trans hδ_pos hDw_gt
      have hlam_pos : 0 < lam_p w := div_pos hη_pos hDw_pos
      have hlam_lt_δ : lam_p w < η / δ_win := div_lt_div_of_pos_left hη_pos hδ_pos hDw_gt
      refine ⟨⟨hlam_pos, by linarith⟩, ?_, ?_⟩
      · unfold plLevelPt
        dsimp only [tp, lam_p, tStar, VStar]
        rw [add_sub_cancel_left]
        exact add_comm _ _
      · set F := ‖(X w).1 - VStar‖ +
          ‖Q_star ⟨2 * (inOf_p j).val, by omega⟩ - VStar‖ +
          ‖Q_star ⟨2 * j.val + 1, by omega⟩ - VStar‖ + 1
        have hF_le : F ≤ B_spoke :=
          hSpokeFactor_le w hw_link ⟨2 * (inOf_p j).val, by omega⟩ ⟨2 * j.val + 1, by omega⟩
        have h1 : lam_p w * F ≤ lam_p w * B_spoke :=
          mul_le_mul_of_nonneg_left hF_le (le_of_lt hlam_pos)
        have h2 : lam_p w * B_spoke < (η / δ_win) * B_spoke :=
          mul_lt_mul_of_pos_right hlam_lt_δ hB_spoke_pos
        rw [← hε_eq]
        linarith
    · intro polys' hlen hclen hdist
      exact hBall_p polys' hlen hclen
        (fun c hc idx hidx => lt_of_lt_of_le (hdist c hc idx hidx) hδ_pert_le_p)


theorem star_collar_geometry_and_spoke_isotopy (D : PlanarDiagram) (R : ℕ) (X : ℕ → R3 × ℝ)
    (hPL : IsLocallyFlatPLSliceDisk D R X)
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
    (hMoves : PLLinkMoveToolkit)
    (v₀ : ℕ) (hv₀ : v₀ < hexPolarNumIntVerts R)
    (δ_win : ℝ) (hδ_pos : 0 < δ_win) (hδ_lt : δ_win < (X v₀).2)
    (h_sep : ∀ u < hexPolarNumIntVerts R, u ≠ v₀ → δ_win < |(X u).2 - (X v₀).2|)
    (h_hi : ∃ v_hi < hexPolarNumIntVerts R, (X v₀).2 < (X v_hi).2)
    (k : ℕ) (hComb : SaddleVertexSliceSpec R X v₀ k δ_win) :
    ∃ C : StarCollarData R X v₀ k,
      ValidStarCollarData R X v₀ k C ∧
      ∀ (orb_m orb_p : List (List (Fin k))),
        ValidOrbitPair C orb_m orb_p →
        ∃ η ∈ Set.Ioo (0 : ℝ) δ_win,
          let tm := (X v₀).2 - η
          let tp := (X v₀).2 + η
          let hk_pos := Nat.pos_of_ne_zero (by cases C.hk <;> omega)
          let j0 := (⟨0, hk_pos⟩ : Fin k)
          let VStar := (X v₀).1
          let Q_star := fun s : Fin (2 * k) => plLevelPt X (X v₀).2 (C.bdyEdges s)
          let W_pt := fun s : Fin (2 * k) => (1 - C.ρ_out) • VStar + C.ρ_out • Q_star s
          let Z_pt := fun s : Fin (2 * k) => (1 - C.ρ_in) • VStar + C.ρ_in • Q_star s
          let S_pt := fun u : ℕ => (1 - C.ρ_in / 2) • VStar + (C.ρ_in / 2) • (X u).1
          let uncurlStrand := fun j : Fin k =>
            [Z_pt ⟨2 * j.val + 1, by omega⟩, W_pt ⟨2 * j.val + 1, by omega⟩] ++
            (C.extChains j).map (plLevelPt X (X v₀).2) ++
            [W_pt ⟨2 * (C.nextIn j).val, by omega⟩, Z_pt ⟨2 * (C.nextIn j).val, by omega⟩]
          let bgBase := C.bgCycles.map (fun cyc => cyc.map (plLevelPt X (X v₀).2))
          let orb_p_hi := orb_p.map (fun L => L.map (fun j_in =>
            (⟨(j_in.val + k - 1) % k, Nat.mod_lt _ hk_pos⟩ : Fin k)))
          let step1 := fun β : ℕ =>
            if C.inSurf_m ⟨0, hk_pos⟩ = C.inSurf_m ⟨1 % k, Nat.mod_lt _ hk_pos⟩ then β
            else mergeSurfIdx (C.inSurf_m ⟨0, hk_pos⟩) (C.inSurf_m ⟨1 % k, Nat.mod_lt _ hk_pos⟩) β
          let q_mid :=
            if C.inSurf_m ⟨0, hk_pos⟩ = C.inSurf_m ⟨1 % k, Nat.mod_lt _ hk_pos⟩ then C.q_m
            else C.q_m - 1
          let step2 := fun β : ℕ =>
            if k = 2 then step1 β
            else
              let b0 := step1 (C.inSurf_m ⟨0, hk_pos⟩)
              let b2 := step1 (C.inSurf_m ⟨2 % k, Nat.mod_lt _ hk_pos⟩)
              if b0 = b2 then step1 β else mergeSurfIdx b0 b2 (step1 β)
          let q_end :=
            if k = 2 then q_mid
            else
              let b0 := step1 (C.inSurf_m ⟨0, hk_pos⟩)
              let b2 := step1 (C.inSurf_m ⟨2 % k, Nat.mod_lt _ hk_pos⟩)
              if b0 = b2 then q_mid else q_mid - 1
          let scs_m := (orb_m.map (fun L => C.inSurf_m (L.getD 0 j0))) ++ C.bgScs_m
          let scs_p := (orb_p.map (fun L => step2 (C.inSurf_m (L.getD 0 j0)))) ++ C.bgScs_m.map step2
          rawSliceNumSecond R X tm = C.q_m ∧
          rawSliceNumSecond R X tp = q_end ∧
          IsValidSurfLabeling
            (assembleCollarFrame j0 uncurlStrand (fun j => (C.lowRuns j).map S_pt) bgBase orb_m)
            scs_m C.q_m ∧
          PermutedLinkEquiv
            (rawSlicePolys R X tm) (rawSliceSurfComps R X tm) (rawSliceNumSecond R X tm)
            (assembleCollarFrame j0 uncurlStrand (fun j => (C.lowRuns j).map S_pt) bgBase orb_m)
            scs_m (rawSliceNumSecond R X tm) ∧
          PermutedLinkEquiv
            (rawSlicePolys R X tp) (rawSliceSurfComps R X tp) (rawSliceNumSecond R X tp)
            (assembleCollarFrame j0 uncurlStrand (fun j_hi => ((C.highRuns j_hi).reverse).map S_pt) bgBase orb_p_hi)
            scs_p (rawSliceNumSecond R X tp) :=
by
  rcases hComb with ⟨hk, h2k, bdyEdges, lowRuns, highRuns, nextIn, extChains, bgCycles,
    q_m, inSurf_m, bgScs_m, hBdyInj, hBdyProps, hRunProps, hRunDisj, hRunStar,
    hExtProps, hBgScsLen, hBgProps, hExtInj, hExtBgDisj, hBgPairDisj, hInSurfInv, hSliceComb⟩
  rcases hPL.1 with ⟨hR, _, _, _, _, hInj4, hStarCrit, _⟩
  have hc_ne2 : plSignChanges R X v₀ ≠ 2 := by
    rcases hk with rfl | rfl <;> omega
  obtain ⟨⟨sv, hsv, hStarDet⟩, hStarFlatXY, hNonStarAvoid⟩ := hStarCrit v₀ hv₀ hc_ne2
  have hTriNd : ∀ T ∈ hexPolarTriangles R, List.Nodup [T.1, T.2.1, T.2.2] :=
    fun T hT => ((hex_polar_ring_and_triangle_bounds R hR).2.2.2 T hT).2.2.2.1
  obtain ⟨hImgEq, hSimpleIff, _⟩ := pl_simple_and_tail_tri_embedded
  obtain ⟨r_ext, ρ_out, ρ_in, hr_ext_pos, hρ_out_pos, hρ_out_lt, hρ_in_pos, hρ_in_lt,
    hScaleBdy, hScaleLink, hScaleExt, hScaleBg⟩ :=
    star_collar_two_scale_radii R X v₀ k hk bdyEdges nextIn extChains bgCycles
      hTriNd hNonStarAvoid
      (fun j =>
        let hj := hExtProps j
        ⟨hj.1, hj.2.1, hj.2.2.1,
         fun idx hidx => ⟨(hj.2.2.2.1 idx hidx).2.2.2.1, (hj.2.2.2.1 idx hidx).2.2.2.2.1⟩,
         hj.2.2.2.2⟩)
      (fun cyc hcyc =>
        let hc := hBgProps cyc hcyc
        ⟨hc.1,
         fun e he => ⟨(hc.2.2.1 e he).2.2.2.1, (hc.2.2.1 e he).2.2.2.2.1⟩,
         hc.2.2.2⟩)
  let C : StarCollarData R X v₀ k := {
    hk := hk
    sv := sv
    hsv := hsv
    bdyEdges := bdyEdges
    lowRuns := lowRuns
    highRuns := highRuns
    nextIn := nextIn
    extChains := extChains
    bgCycles := bgCycles
    q_m := q_m
    inSurf_m := inSurf_m
    bgScs_m := bgScs_m
    r_ext := r_ext
    ρ_out := ρ_out
    ρ_in := ρ_in
  }
  have hEmbFrames := uncurled_collar_frames_embedded R X v₀ k C hImgEq hSimpleIff hTriNd hInj4
    ⟨hr_ext_pos, hρ_out_pos, hρ_out_lt, hρ_in_pos, hρ_in_lt,
     hStarDet, hStarFlatXY, hBdyInj,
     fun s => (hBdyProps s).2.2,
     fun j =>
       let hj := hRunProps j
       ⟨hj.1, hj.2.1, hj.2.2.1,
        fun u hu => ⟨(hj.2.2.2.1 u hu).1, (hj.2.2.2.1 u hu).2.2⟩,
        fun w hw => ⟨(hj.2.2.2.2 w hw).1, (hj.2.2.2.2 w hw).2.2⟩⟩,
     hRunDisj, hRunStar,
     fun j =>
       let hj := hExtProps j
       ⟨hj.1, hj.2.1, hj.2.2.1, fun idx hidx => (hj.2.2.2.1 idx hidx).2.2, hj.2.2.2.2⟩,
     fun cyc hcyc =>
       let hc := hBgProps cyc hcyc
       ⟨hc.1, hc.2.1, fun e he => (hc.2.2.1 e he).2.2, hc.2.2.2⟩,
     hExtInj, hExtBgDisj, hBgPairDisj,
     fun s => ⟨(hScaleBdy s).1, (hScaleBdy s).2.2⟩,
     hScaleLink, hScaleExt, hScaleBg⟩
  have hValidC : ValidStarCollarData R X v₀ k C :=
    ⟨hr_ext_pos, hρ_out_pos, hρ_out_lt, hρ_in_pos, hρ_in_lt,
     hStarDet, hStarFlatXY, hBdyInj, hBdyProps, hRunProps, hRunDisj, hRunStar,
     fun j => ⟨(hExtProps j).1, (hExtProps j).2.1, (hExtProps j).2.2.1⟩,
     hBgScsLen,
     fun cyc hcyc => (hBgProps cyc hcyc).1,
     hInSurfInv, hScaleBdy, hScaleLink, hScaleExt, hScaleBg, hEmbFrames⟩
  refine ⟨C, hValidC, ?_⟩
  intro orb_m orb_p hOrb
  have hExtEdgeVerts :
      (∀ j : Fin k, ∀ idx < (C.extChains j).length,
        let e := (C.extChains j).getD idx (0, 0)
        e.1 < hexPolarNumVerts R ∧ e.2 < hexPolarNumVerts R ∧
        v₀ ∉ [e.1, e.2] ∧ (X v₀).2 < (X e.1).2 ∧ (X e.2).2 < (X v₀).2) ∧
      (∀ cyc ∈ C.bgCycles, ∀ e ∈ cyc,
        e.1 < hexPolarNumVerts R ∧ e.2 < hexPolarNumVerts R ∧
        v₀ ∉ [e.1, e.2] ∧ (X v₀).2 < (X e.1).2 ∧ (X e.2).2 < (X v₀).2) :=
    ⟨fun j idx hidx =>
       let h := (hExtProps j).2.2.2.1 idx hidx
       ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩,
     fun cyc hcyc e he =>
       let h := (hBgProps cyc hcyc).2.2.1 e he
       ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩⟩
  obtain ⟨η, δ_pert, lam_m, lam_p, hη, hδ_pert, hq_m, hq_p, hSurf_m,
    hEq_m_raw, hEq_p_raw, hBij_p, hSlide_m, hSlide_p⟩ :=
    star_collar_window_and_slice_equiv D R X hPL hRegSlice hPert hMoves
      v₀ hv₀ δ_win hδ_pos hδ_lt h_sep h_hi k C hValidC hExtEdgeVerts
      (fun om op hVO => hSliceComb om op hVO.1 hVO.2.1 hVO.2.2.1 hVO.2.2.2)
      orb_m orb_p hOrb
  have hIdBij : Function.Bijective (id : Fin k → Fin k) :=
    ⟨fun _ _ h => h, fun x => ⟨x, rfl⟩⟩
  have hIso_m := one_sided_collar_spoke_slide_isotopy R X v₀ k C hValidC
    hImgEq hSimpleIff hTriNd hMoves
    ((X v₀).2 - η) δ_pert id C.lowRuns (fun u => (v₀, u)) lam_m orb_m
    hδ_pert hIdBij hSlide_m
  have hk_pos : 0 < k := by rcases hk with h | h <;> omega
  let inOf_p : Fin k → Fin k := fun j => ⟨(j.val + 1) % k, Nat.mod_lt _ hk_pos⟩
  let runs_p : Fin k → List ℕ := fun j => (C.highRuns j).reverse
  let orb_p_hi := orb_p.map (fun L => L.map (fun j_in =>
    (⟨(j_in.val + k - 1) % k, Nat.mod_lt _ hk_pos⟩ : Fin k)))
  have hIso_p := one_sided_collar_spoke_slide_isotopy R X v₀ k C hValidC
    hImgEq hSimpleIff hTriNd hMoves
    ((X v₀).2 + η) δ_pert inOf_p runs_p (fun w => (w, v₀)) lam_p orb_p_hi
    hδ_pert hBij_p hSlide_p
  refine ⟨η, hη, hq_m, hq_p, hSurf_m, ?_, ?_⟩
  · rcases hEq_m_raw with ⟨hq_rfl, σ_m, τ_m, hτ0, hτbij, hIso0, hscs0⟩
    exact ⟨hq_rfl, σ_m, τ_m, hτ0, hτbij, hMoves.2.1 hIso0 hIso_m, hscs0⟩
  · rcases hEq_p_raw with ⟨hq_rfl, σ_p, τ_p, hτ0, hτbij, hIso0, hscs0⟩
    exact ⟨hq_rfl, σ_p, τ_p, hτ0, hτbij, hMoves.2.1 hIso0 hIso_p, hscs0⟩

