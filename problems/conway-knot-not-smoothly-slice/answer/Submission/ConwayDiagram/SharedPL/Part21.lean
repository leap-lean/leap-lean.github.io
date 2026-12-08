import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part06
import Submission.ConwayDiagram.SharedPL.Part19
import Submission.ConwayDiagram.SharedPL.Part20

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem half_slab_indexed_tet_complex_and_slices : ∀ (K₀ Γ₀ : List (ℝ × ℝ)) (ε₁ s : ℝ)
      (σ₂ : ℤ) (centStart : ℕ) (intDom intTgt : List (ℝ × ℝ))
      (idxTris : List (ℕ × ℕ × ℕ)) (φ₀ φ₀_inv : ℝ × ℝ → ℝ × ℝ)
      (M_s : ℕ) (ownerK : Fin M_s → Fin K₀.length)
      (firstIdx lastIdx : Fin K₀.length → Fin M_s)
      (vDom vTgt : Fin M_s → ℝ × ℝ) (ν_par : Fin K₀.length → ℝ)
      (fanIntV fanIntC : Fin centStart → List ℕ)
      (fanBdryV fanBdryC : Fin K₀.length → List ℕ)
      (centStart_pk : Fin K₀.length → ℕ)
      (intDom_pk intTgt_pk : Fin K₀.length → List (ℝ × ℝ))
      (idxTris_pk : Fin K₀.length → List (ℕ × ℕ × ℕ))
      (φ_pk φ_inv_pk : Fin K₀.length → ℝ × ℝ → ℝ × ℝ),
      IsSimplePoly2D K₀ →
      IsSimplePoly2D Γ₀ →
      (hLen : K₀.length = Γ₀.length) →
      s ∈ Set.Ioc (0 : ℝ) ε₁ →
      IsPairedPolyWitness K₀ Γ₀ σ₂ centStart intDom intTgt idxTris φ₀ φ₀_inv →
      WedgeHalfSlabSpec K₀ Γ₀ ε₁ M_s ownerK firstIdx lastIdx vDom vTgt ν_par →
      (∀ w : Fin centStart,
        let fanV := fanIntV w
        let fanC := fanIntC w
        ∃ hlen : fanV.length = fanC.length,
          3 ≤ fanC.length ∧ fanV.Nodup ∧ fanC.Nodup ∧
          ∀ c a b : ℕ, ((c, a, b) ∈ idxTris ∧ (a = w.val ∨ b = w.val)) ↔
            ∃ j : Fin fanC.length,
              let x := fanV[j.val]'(Nat.lt_of_lt_of_eq j.isLt hlen.symm)
              let y := fanV[(j.val + 1) % fanC.length]'(Nat.lt_of_lt_of_eq
                (Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) hlen.symm)
              let cj := fanC[j.val]'j.isLt
              (c = cj ∧ a = w.val ∧ b = x) ∨ (c = cj ∧ a = y ∧ b = w.val)) →
      (∀ k : Fin K₀.length,
        let R := intDom.length
        let M := K₀.length
        let fanV := fanBdryV k
        let fanC := fanBdryC k
        ∃ hlen : fanV.length = fanC.length + 1,
          1 ≤ fanC.length ∧ fanV.Nodup ∧ fanC.Nodup ∧
          fanV[0]'(Nat.lt_of_lt_of_eq (Nat.zero_lt_succ _) hlen.symm) =
            R + (k.val + 1) % M ∧
          fanV[fanC.length]'(Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) hlen.symm) =
            R + (k.val + M - 1) % M ∧
          ∀ c a b : ℕ, ((c, a, b) ∈ idxTris ∧ (a = R + k.val ∨ b = R + k.val)) ↔
            ∃ j : Fin fanC.length,
              let x := fanV[j.val]'(Nat.lt_of_lt_of_eq (Nat.lt_succ_of_lt j.isLt) hlen.symm)
              let y := fanV[j.val + 1]'(Nat.lt_of_lt_of_eq (Nat.succ_lt_succ j.isLt) hlen.symm)
              let cj := fanC[j.val]'j.isLt
              (c = cj ∧ a = R + k.val ∧ b = x) ∨ (c = cj ∧ a = y ∧ b = R + k.val)) →
      (∀ k : Fin K₀.length, (1 / 2 : ℝ) < 1 + s * ν_par k) →
      (let firstTgt : Fin Γ₀.length → Fin M_s :=
         fun k => firstIdx ⟨k.val, Nat.lt_of_lt_of_eq k.isLt hLen.symm⟩
       let lastTgt : Fin Γ₀.length → Fin M_s :=
         fun k => lastIdx ⟨k.val, Nat.lt_of_lt_of_eq k.isLt hLen.symm⟩
       (∀ t ∈ idxTris,
         let c := t.1; let u := t.2.1; let v := t.2.2
         let cd := evalIdxVert2D intDom K₀ c
         let ud := evalIdxVert2D intDom K₀ u
         let vd := evalIdxVert2D intDom K₀ v
         let mud := starMidPt2D intDom K₀ c u
         let mvd := starMidPt2D intDom K₀ c v
         let duvd := starEdgeThird2D intDom K₀ M_s firstIdx lastIdx vDom s u v
         let dvud := starEdgeThird2D intDom K₀ M_s firstIdx lastIdx vDom s v u
         let ct := evalIdxVert2D intTgt Γ₀ c
         let ut := evalIdxVert2D intTgt Γ₀ u
         let vt := evalIdxVert2D intTgt Γ₀ v
         let mut_ := starMidPt2D intTgt Γ₀ c u
         let mvt := starMidPt2D intTgt Γ₀ c v
         let duvt := starEdgeThird2D intTgt Γ₀ M_s firstTgt lastTgt vTgt s u v
         let dvut := starEdgeThird2D intTgt Γ₀ M_s firstTgt lastTgt vTgt s v u
         0 < det2D (mud - cd) (duvd - cd) ∧
         0 < det2D (ud - cd) (duvd - mud) ∧
         0 < det2D (dvud - cd) (mvd - cd) ∧
         0 < det2D (vd - cd) (mvd - dvud) ∧
         0 < det2D (duvd - cd) (dvud - cd) ∧
         0 < det2D (ud - cd) (dvud - duvd) ∧
         0 < det2D (vd - cd) (dvud - duvd) ∧
         0 < (σ₂ : ℝ) * det2D (mut_ - ct) (duvt - ct) ∧
         0 < (σ₂ : ℝ) * det2D (ut - ct) (duvt - mut_) ∧
         0 < (σ₂ : ℝ) * det2D (dvut - ct) (mvt - ct) ∧
         0 < (σ₂ : ℝ) * det2D (vt - ct) (mvt - dvut) ∧
         0 < (σ₂ : ℝ) * det2D (duvt - ct) (dvut - ct) ∧
         0 < (σ₂ : ℝ) * det2D (ut - ct) (dvut - duvt) ∧
         0 < (σ₂ : ℝ) * det2D (vt - ct) (dvut - duvt)) →
       (∀ k : Fin K₀.length,
         let k_tgt : Fin Γ₀.length := ⟨k.val, Nat.lt_of_lt_of_eq k.isLt hLen⟩
         let Pk := wedgeStarPocket2D intDom K₀ M_s firstIdx lastIdx vDom
           (fanBdryV k) (fanBdryC k) k s
         let Pk' := wedgeStarPocket2D intTgt Γ₀ M_s firstTgt lastTgt vTgt
           (fanBdryV k) (fanBdryC k) k_tgt s
         IsPairedPolyWitness Pk Pk' σ₂ (centStart_pk k) (intDom_pk k) (intTgt_pk k)
           (idxTris_pk k) (φ_pk k) (φ_inv_pk k)) →
       ∃ (N₀ N₁ : ℕ) (V0_dom V0_tgt : Fin N₀ → ℝ × ℝ) (V1_dom V1_tgt : Fin N₁ → ℝ × ℝ)
         (tetsI : List (Fin N₀ × Fin N₀ × Fin N₀ × Fin N₁))
         (tetsII : List (Fin N₀ × Fin N₀ × Fin N₁ × Fin N₁))
         (tetsIII : List (Fin N₀ × Fin N₁ × Fin N₁ × Fin N₁)),
         tetsI ≠ [] ∧
         (∀ q ∈ tetsI,
           0 < det2D (V0_dom q.2.1 - V0_dom q.1) (V0_dom q.2.2.1 - V0_dom q.1) ∧
           0 < (σ₂ : ℝ) * det2D (V0_tgt q.2.1 - V0_tgt q.1) (V0_tgt q.2.2.1 - V0_tgt q.1)) ∧
         (∀ q ∈ tetsII,
           0 < det2D (V0_dom q.2.1 - V0_dom q.1) (V1_dom q.2.2.1 - V1_dom q.2.2.2) ∧
           0 < (σ₂ : ℝ) * det2D (V0_tgt q.2.1 - V0_tgt q.1) (V1_tgt q.2.2.1 - V1_tgt q.2.2.2)) ∧
         (∀ q ∈ tetsIII,
           0 < det2D (V1_dom q.2.2.1 - V1_dom q.2.1) (V1_dom q.2.2.2 - V1_dom q.2.1) ∧
           0 < (σ₂ : ℝ) * det2D (V1_tgt q.2.2.1 - V1_tgt q.2.1) (V1_tgt q.2.2.2 - V1_tgt q.2.1)) ∧
         (∀ u₀ : Fin N₀, φ₀ (V0_dom u₀) = V0_tgt u₀ ∧ V0_dom u₀ ∈ jordanDisk2D K₀) ∧
         (∀ d ∈ idxTris.map (evalIdxTri2D intDom K₀),
           ∃ q ∈ tetsI, (V0_dom q.1, V0_dom q.2.1, V0_dom q.2.2.1) = d) ∧
         (∀ q ∈ tetsI,
           ∃ t ∈ idxTris,
             (V0_dom q.1, V0_dom q.2.1, V0_dom q.2.2.1) = evalIdxTri2D intDom K₀ t ∧
             (V0_tgt q.1, V0_tgt q.2.1, V0_tgt q.2.2.1) = evalIdxTri2D intTgt Γ₀ t) ∧
         (∀ q ∈ tetsII,
           ∃ t ∈ idxTris,
             let d := evalIdxTri2D intDom K₀ t
             let u := evalIdxTri2D intTgt Γ₀ t
             (V0_dom q.1 = d.1 ∧ V0_tgt q.1 = u.1) ∧
             ((V0_dom q.2.1 = d.2.1 ∧ V0_tgt q.2.1 = u.2.1) ∨
              (V0_dom q.2.1 = d.2.2 ∧ V0_tgt q.2.1 = u.2.2))) ∧
         (∀ q ∈ tetsII, ∃ q' ∈ tetsIII, q.2.2.1 = q'.2.2.2 ∧ q.2.2.2 = q'.2.2.1) ∧
         (∀ m : Fin M_s,
           let mp1 : Fin M_s := ⟨(m.val + 1) % M_s, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
           let qm_s := K₀[(ownerK m).val]'(ownerK m).isLt + s • vDom m
           let qmp1_s := K₀[(ownerK mp1).val]'(ownerK mp1).isLt + s • vDom mp1
           let gm_s := Γ₀.getD (ownerK m).val (0, 0) + s • vTgt m
           let gmp1_s := Γ₀.getD (ownerK mp1).val (0, 0) + s • vTgt mp1
           if ownerK m = ownerK mp1 then
             ∃ q ∈ tetsIII,
               V0_dom q.1 = K₀[(ownerK m).val]'(ownerK m).isLt ∧
               V0_tgt q.1 = Γ₀.getD (ownerK m).val (0, 0) ∧
               V1_dom q.2.2.1 = qm_s ∧ V1_tgt q.2.2.1 = gm_s ∧
               V1_dom q.2.2.2 = qmp1_s ∧ V1_tgt q.2.2.2 = gmp1_s
           else
             ∃ (k : Fin K₀.length) (diagA : Bool),
               m = lastIdx k ∧
               mp1 = firstIdx ⟨(k.val + 1) % K₀.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩ ∧
               let kp1 : Fin K₀.length := ⟨(k.val + 1) % K₀.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
               let A₀ := K₀[k.val]'k.isLt
               let B₀ := K₀[kp1.val]'kp1.isLt
               let A₀' := Γ₀.getD k.val (0, 0)
               let B₀' := Γ₀.getD kp1.val (0, 0)
               let P_pos := (2 / 3 : ℝ) • qm_s + (1 / 3 : ℝ) • qmp1_s
               let P_neg := (1 / 3 : ℝ) • qm_s + (2 / 3 : ℝ) • qmp1_s
               let P_pos' := (2 / 3 : ℝ) • gm_s + (1 / 3 : ℝ) • gmp1_s
               let P_neg' := (1 / 3 : ℝ) • gm_s + (2 / 3 : ℝ) • gmp1_s
               (∃ q ∈ tetsIII,
                 V0_dom q.1 = A₀ ∧ V0_tgt q.1 = A₀' ∧
                 V1_dom q.2.2.1 = qm_s ∧ V1_tgt q.2.2.1 = gm_s ∧
                 V1_dom q.2.2.2 = P_pos ∧ V1_tgt q.2.2.2 = P_pos') ∧
               (∃ q ∈ tetsIII,
                 V0_dom q.1 = B₀ ∧ V0_tgt q.1 = B₀' ∧
                 V1_dom q.2.2.1 = P_neg ∧ V1_tgt q.2.2.1 = P_neg' ∧
                 V1_dom q.2.2.2 = qmp1_s ∧ V1_tgt q.2.2.2 = gmp1_s) ∧
               (if diagA then
                 (∃ q ∈ tetsII,
                   V0_dom q.1 = A₀ ∧ V0_tgt q.1 = A₀' ∧
                   V1_dom q.2.2.1 = P_neg ∧ V1_tgt q.2.2.1 = P_neg' ∧
                   V1_dom q.2.2.2 = P_pos ∧ V1_tgt q.2.2.2 = P_pos') ∧
                 (∃ q ∈ tetsI,
                   V0_dom q.2.1 = A₀ ∧ V0_tgt q.2.1 = A₀' ∧
                   V0_dom q.2.2.1 = B₀ ∧ V0_tgt q.2.2.1 = B₀' ∧
                   V1_dom q.2.2.2 = P_neg ∧ V1_tgt q.2.2.2 = P_neg')
                else
                 (∃ q ∈ tetsI,
                   V0_dom q.2.1 = A₀ ∧ V0_tgt q.2.1 = A₀' ∧
                   V0_dom q.2.2.1 = B₀ ∧ V0_tgt q.2.2.1 = B₀' ∧
                   V1_dom q.2.2.2 = P_pos ∧ V1_tgt q.2.2.2 = P_pos') ∧
                 (∃ q ∈ tetsII,
                   V0_dom q.2.1 = B₀ ∧ V0_tgt q.2.1 = B₀' ∧
                   V1_dom q.2.2.1 = P_neg ∧ V1_tgt q.2.2.1 = P_neg' ∧
                   V1_dom q.2.2.2 = P_pos ∧ V1_tgt q.2.2.2 = P_pos'))) ∧
         (let rawTopTris : List (Fin N₁ × Fin N₁ × Fin N₁) :=
            tetsIII.map (fun q => (q.2.1, q.2.2.1, q.2.2.2))
          ∃ (subPts1 : ℕ → List ℝ) (bdryIdx1 : ℕ → Fin N₁)
            (intEdges1 : List (Fin N₁ × Fin N₁)),
            (∀ m : ℕ, m < M_s → List.IsChain (· < ·) ((0 : ℝ) :: (subPts1 m ++ [1]))) ∧
            (∀ w₁ : Fin N₁, ∃ τ ∈ rawTopTris, w₁ = τ.1 ∨ w₁ = τ.2.1 ∨ w₁ = τ.2.2) ∧
            (let Ks1_sub := subdivPoly2D (List.ofFn (fun m : Fin M_s =>
               K₀[(ownerK m).val]'(ownerK m).isLt + s • vDom m)) subPts1
             let Γs1_sub := subdivPoly2D (List.ofFn (fun m : Fin M_s =>
               Γ₀.getD (ownerK m).val (0, 0) + s • vTgt m)) subPts1
             (∀ r : Fin Ks1_sub.length, V1_dom (bdryIdx1 r.val) = Ks1_sub[r.val]'r.isLt) ∧
             (∀ r : Fin Γs1_sub.length, V1_tgt (bdryIdx1 r.val) = Γs1_sub[r.val]'r.isLt) ∧
             let dirEdges1 := rawTopTris.flatMap (fun τ =>
               [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)])
             let bdryEdges1 := (List.range Ks1_sub.length).map (fun r =>
               (bdryIdx1 r, bdryIdx1 ((r + 1) % Ks1_sub.length)))
             dirEdges1.Nodup ∧
             dirEdges1.Perm (bdryEdges1 ++ intEdges1 ++ intEdges1.map Prod.swap))) ∧
         (∀ t ∈ Set.Ioo (0 : ℝ) 1,
           let rawSliceTris : List ((Fin N₀ × Fin N₁) × (Fin N₀ × Fin N₁) × (Fin N₀ × Fin N₁)) :=
             (tetsI.map (fun q => ((q.1, q.2.2.2), (q.2.1, q.2.2.2), (q.2.2.1, q.2.2.2)))) ++
             (tetsII.flatMap (fun q =>
               [((q.1, q.2.2.2), (q.2.1, q.2.2.2), (q.2.1, q.2.2.1)),
                ((q.1, q.2.2.2), (q.2.1, q.2.2.1), (q.1, q.2.2.1))])) ++
             (tetsIII.map (fun q => ((q.1, q.2.1), (q.1, q.2.2.1), (q.1, q.2.2.2))))
           ∃ (K_sl : ℕ) (pairOf : Fin K_sl → Fin N₀ × Fin N₁)
             (subPts_t : ℕ → List ℝ) (bdryIdx_t : ℕ → Fin K_sl)
             (sliceTris : List (Fin K_sl × Fin K_sl × Fin K_sl))
             (intEdges_t : List (Fin K_sl × Fin K_sl)),
             Function.Injective pairOf ∧
             sliceTris.map (fun τ => (pairOf τ.1, pairOf τ.2.1, pairOf τ.2.2)) = rawSliceTris ∧
             (∀ m : ℕ, m < M_s → List.IsChain (· < ·) ((0 : ℝ) :: (subPts_t m ++ [1]))) ∧
             (∀ α : Fin K_sl, ∃ τ ∈ sliceTris, α = τ.1 ∨ α = τ.2.1 ∨ α = τ.2.2) ∧
             (let V_sl_dom : Fin K_sl → ℝ × ℝ := fun α =>
                (1 - t) • V0_dom (pairOf α).1 + t • V1_dom (pairOf α).2
              let V_sl_tgt : Fin K_sl → ℝ × ℝ := fun α =>
                (1 - t) • V0_tgt (pairOf α).1 + t • V1_tgt (pairOf α).2
              let Kst_sub := subdivPoly2D (List.ofFn (fun m : Fin M_s =>
                K₀[(ownerK m).val]'(ownerK m).isLt + (s * t) • vDom m)) subPts_t
              let Γst_sub := subdivPoly2D (List.ofFn (fun m : Fin M_s =>
                Γ₀.getD (ownerK m).val (0, 0) + (s * t) • vTgt m)) subPts_t
              (∀ r : Fin Kst_sub.length, V_sl_dom (bdryIdx_t r.val) = Kst_sub[r.val]'r.isLt) ∧
              (∀ r : Fin Γst_sub.length, V_sl_tgt (bdryIdx_t r.val) = Γst_sub[r.val]'r.isLt) ∧
              let dirEdges_t := sliceTris.flatMap (fun τ =>
                [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)])
              let bdryEdges_t := (List.range Kst_sub.length).map (fun r =>
                (bdryIdx_t r, bdryIdx_t ((r + 1) % Kst_sub.length)))
              dirEdges_t.Nodup ∧
              dirEdges_t.Perm (bdryEdges_t ++ intEdges_t ++ intEdges_t.map Prod.swap)))) :=
by
  intro K₀ Γ₀ ε₁ s σ₂ centStart intDom intTgt idxTris φ₀ φ₀_inv
    M_s ownerK firstIdx lastIdx vDom vTgt ν_par
    fanIntV fanIntC fanBdryV fanBdryC
    centStart_pk intDom_pk intTgt_pk idxTris_pk φ_pk φ_inv_pk
    hSimpK hSimpΓ hLen hs hWit0 hWedge hFanInt hFanBdry hScalePos
    firstTgt lastTgt hDet14 hPocketWit

  have hM0_ge3 : 3 ≤ K₀.length := hSimpK.1
  obtain ⟨_, hCentLtR, hIntTgtLen, hIdxNe, hIdxNodup, hIdxBounds,
    _, _, _, _, _, _, _, _, hBdryTwin0, hIntTwin0, _⟩ := id hWit0
  obtain ⟨_, _, hM0_le_Ms, _, _, hBlockChar, _⟩ := id hWedge

  let R := intDom.length
  let M₀ := K₀.length
  let R_pk : Fin M₀ → ℕ := fun k => (intDom_pk k).length
  let evalDom := hsEvalTop M₀ intDom K₀ M_s ownerK firstIdx lastIdx vDom intDom_pk s
  let evalTgt := hsEvalTop M₀ intTgt Γ₀ M_s ownerK firstTgt lastTgt vTgt intTgt_pk s
  let rI := hsRawTetsI R M₀ M_s idxTris
  let rII := hsRawTetsII R M₀ M_s idxTris
  let rIII := hsRawTetsIII R M₀ M_s centStart idxTris firstIdx lastIdx
    fanIntV fanIntC fanBdryV fanBdryC R_pk idxTris_pk
  let activeV0 : List ℕ := (idxTris.flatMap (fun t => [t.1, t.2.1, t.2.2])).dedup
  let activeV1 : List (HSTopKey M₀ M_s) :=
    (rIII.flatMap (fun q => [q.2.1, q.2.2.1, q.2.2.2])).dedup
  let N₀ := activeV0.length
  let N₁ := activeV1.length

  obtain ⟨t₀, ht₀⟩ := List.exists_mem_of_ne_nil idxTris hIdxNe
  have hN0_pos : 0 < N₀ := by
    apply List.length_pos_of_mem (a := t₀.1)
    exact List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨t₀, ht₀, by simp⟩)
  have hN1_pos : 0 < N₁ := by
    apply List.length_pos_of_mem (a := HSTopKey.cent t₀.1)
    refine List.mem_dedup.mpr (List.mem_flatMap.mpr
      ⟨(t₀.1, HSTopKey.cent t₀.1, HSTopKey.mid t₀.1 t₀.2.1, HSTopKey.edgeD t₀.2.1 t₀.2.2), ?_,
       by simp⟩)
    dsimp only [rIII, hsRawTetsIII]
    exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨t₀, ht₀, by simp⟩))

  let V0_dom : Fin N₀ → ℝ × ℝ := fun i => evalIdxVert2D intDom K₀ (activeV0[i.val]'i.isLt)
  let V0_tgt : Fin N₀ → ℝ × ℝ := fun i => evalIdxVert2D intTgt Γ₀ (activeV0[i.val]'i.isLt)
  let V1_dom : Fin N₁ → ℝ × ℝ := fun j => evalDom (activeV1[j.val]'j.isLt)
  let V1_tgt : Fin N₁ → ℝ × ℝ := fun j => evalTgt (activeV1[j.val]'j.isLt)
  let idxV0 : ℕ → Fin N₀ := fun v =>
    if h : activeV0.idxOf v < N₀ then ⟨activeV0.idxOf v, h⟩ else ⟨0, hN0_pos⟩
  let idxV1 : HSTopKey M₀ M_s → Fin N₁ := fun k =>
    if h : activeV1.idxOf k < N₁ then ⟨activeV1.idxOf k, h⟩ else ⟨0, hN1_pos⟩
  let tetsI : List (Fin N₀ × Fin N₀ × Fin N₀ × Fin N₁) :=
    rI.map (fun q => (idxV0 q.1, idxV0 q.2.1, idxV0 q.2.2.1, idxV1 q.2.2.2))
  let tetsII : List (Fin N₀ × Fin N₀ × Fin N₁ × Fin N₁) :=
    rII.map (fun q => (idxV0 q.1, idxV0 q.2.1, idxV1 q.2.2.1, idxV1 q.2.2.2))
  let tetsIII : List (Fin N₀ × Fin N₁ × Fin N₁ × Fin N₁) :=
    rIII.map (fun q => (idxV0 q.1, idxV1 q.2.1, idxV1 q.2.2.1, idxV1 q.2.2.2))

  have hNodupMapOn : ∀ {α β : Type} {l : List α} {f : α → β},
      l.Nodup → (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → (l.map f).Nodup := by
    intro α β l f hl hf
    induction l with
    | nil => simp
    | cons a tl ih =>
      rw [List.nodup_cons] at hl
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hl.2 (fun x hx y hy hxy =>
        hf x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hxy)⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
      have hay : a = y := hf a List.mem_cons_self y (List.mem_cons_of_mem _ hy) hfy.symm
      exact hl.1 (hay ▸ hy)

  have hIdxV0_get : ∀ {v : ℕ}, v ∈ activeV0 →
      activeV0[(idxV0 v).val]'(idxV0 v).isLt = v := by
    intro v hv
    have hlt : activeV0.idxOf v < N₀ := List.idxOf_lt_length_of_mem hv
    have hfin : idxV0 v = ⟨activeV0.idxOf v, hlt⟩ := by
      dsimp only [idxV0]; simp only [hlt, ↓reduceDIte]
    simp only [hfin, List.getElem_idxOf]
  have hV0_dom : ∀ {v : ℕ}, v ∈ activeV0 →
      V0_dom (idxV0 v) = evalIdxVert2D intDom K₀ v := by
    intro v hv; dsimp only [V0_dom]; rw [hIdxV0_get hv]
  have hV0_tgt : ∀ {v : ℕ}, v ∈ activeV0 →
      V0_tgt (idxV0 v) = evalIdxVert2D intTgt Γ₀ v := by
    intro v hv; dsimp only [V0_tgt]; rw [hIdxV0_get hv]
  have hIdxV0_inj : ∀ {v₁ v₂ : ℕ}, v₁ ∈ activeV0 → v₂ ∈ activeV0 →
      idxV0 v₁ = idxV0 v₂ → v₁ = v₂ := by
    intro v₁ v₂ hv₁ hv₂ heq
    rw [← hIdxV0_get hv₁, ← hIdxV0_get hv₂]
    simp only [heq]

  have hIdxV1_get : ∀ {k : HSTopKey M₀ M_s}, k ∈ activeV1 →
      activeV1[(idxV1 k).val]'(idxV1 k).isLt = k := by
    intro k hk
    have hlt : activeV1.idxOf k < N₁ := List.idxOf_lt_length_of_mem hk
    have hfin : idxV1 k = ⟨activeV1.idxOf k, hlt⟩ := by
      dsimp only [idxV1]; simp only [hlt, ↓reduceDIte]
    simp only [hfin, List.getElem_idxOf]
  have hV1_dom : ∀ {k : HSTopKey M₀ M_s}, k ∈ activeV1 →
      V1_dom (idxV1 k) = evalDom k := by
    intro k hk; dsimp only [V1_dom]; rw [hIdxV1_get hk]
  have hV1_tgt : ∀ {k : HSTopKey M₀ M_s}, k ∈ activeV1 →
      V1_tgt (idxV1 k) = evalTgt k := by
    intro k hk; dsimp only [V1_tgt]; rw [hIdxV1_get hk]
  have hIdxV1_inj : ∀ {k₁ k₂ : HSTopKey M₀ M_s}, k₁ ∈ activeV1 → k₂ ∈ activeV1 →
      idxV1 k₁ = idxV1 k₂ → k₁ = k₂ := by
    intro k₁ k₂ hk₁ hk₂ heq
    rw [← hIdxV1_get hk₁, ← hIdxV1_get hk₂]
    simp only [heq]
  have hActV1_nodup : activeV1.Nodup := List.nodup_dedup _
  have hIdxV1_left : ∀ j : Fin N₁, idxV1 (activeV1[j.val]'j.isLt) = j := by
    intro j
    have hmem : activeV1[j.val]'j.isLt ∈ activeV1 := List.getElem_mem j.isLt
    exact Fin.ext ((hActV1_nodup.getElem_inj_iff).mp (hIdxV1_get hmem))

  have hEvalBdryDom : ∀ k : Fin K₀.length,
      evalIdxVert2D intDom K₀ (R + k.val) = K₀[k.val]'k.isLt := by
    intro k
    have hnot : ¬ (R + k.val < intDom.length) := by dsimp [R]; omega
    have hsub : R + k.val - intDom.length = k.val := by dsimp [R]; omega
    simp [evalIdxVert2D, hnot, hsub, k.isLt]
  have hEvalBdryTgt : ∀ k : Fin K₀.length,
      evalIdxVert2D intTgt Γ₀ (R + k.val) = Γ₀.getD k.val (0, 0) := by
    intro k
    have hnot : ¬ (R + k.val < intTgt.length) := by rw [hIntTgtLen]; dsimp [R]; omega
    have hsub : R + k.val - intTgt.length = k.val := by rw [hIntTgtLen]; dsimp [R]; omega
    simp [evalIdxVert2D, hnot, hsub]
  have hEvalWedgeDom : ∀ m' : Fin M_s,
      evalDom (HSTopKey.wedge m') = K₀[(ownerK m').val]'(ownerK m').isLt + s • vDom m' := by
    intro m'
    dsimp only [evalDom, hsEvalTop]
    simp [(ownerK m').isLt]
  have hEvalWedgeTgt : ∀ m' : Fin M_s,
      evalTgt (HSTopKey.wedge m') = Γ₀.getD (ownerK m').val (0, 0) + s • vTgt m' := by
    intro m'; rfl

  obtain ⟨hS3_act0, hSpkOut, hSpkIn, hSpkExPrev, hSpkExNext, hNoAnti, hCentUniq, _⟩ :=
    paired_witness_spoke_chord_and_edge_twins K₀ Γ₀ σ₂ centStart intDom intTgt
      idxTris φ₀ φ₀_inv hM0_ge3 hLen hWit0

  obtain ⟨hBlockTrans, hEdgeThirdBdry, hSub1_ex, hSubt_ex⟩ :=
    wedge_subdiv_bdry_chains_and_eval K₀ Γ₀ intDom intTgt ε₁ s M_s ownerK
      firstIdx lastIdx vDom vTgt ν_par intDom_pk intTgt_pk hLen hIntTgtLen.symm
      hWedge hScalePos

  obtain ⟨hPkMapEq, hrI_ne, hDetI_raw, hDetII_raw, hDetIII_raw,
    hBaseCov_raw, hBaseIn_raw, hBaseII_raw, hRev_raw, hPanels_raw⟩ :=
    half_slab_top_key_geom_dets_and_panels K₀ Γ₀ ε₁ s σ₂ centStart intDom intTgt
      idxTris φ₀ φ₀_inv M_s ownerK firstIdx lastIdx vDom vTgt ν_par
      fanIntV fanIntC fanBdryV fanBdryC centStart_pk intDom_pk intTgt_pk
      idxTris_pk φ_pk φ_inv_pk hSimpK hSimpΓ hLen hs hWit0 hWedge hFanInt hFanBdry
      hDet14 hPocketWit

  have hPocketComb : ∀ k : Fin M₀,
      let M_pk := (hsPkBdryKeys R M₀ M_s firstIdx lastIdx fanBdryV fanBdryC k).length
      let dir_pk := (idxTris_pk k).flatMap (fun tk =>
        [(tk.1, tk.2.1), (tk.2.1, tk.2.2), (tk.2.2, tk.1)])
      let bdry_pk := (List.range M_pk).map (fun r => (R_pk k + r, R_pk k + (r + 1) % M_pk))
      idxTris_pk k ≠ [] ∧
      (∀ tk ∈ idxTris_pk k,
        tk.1 < R_pk k ∧ tk.2.1 < R_pk k + M_pk ∧ tk.2.2 < R_pk k + M_pk ∧ tk.2.1 ≠ tk.2.2) ∧
      dir_pk.Nodup ∧
      (∀ e ∈ dir_pk, e.1 ≠ e.2) ∧
      (∀ e ∈ bdry_pk, e ∈ dir_pk ∧ Prod.swap e ∉ dir_pk) ∧
      (∀ e ∈ dir_pk, e ∉ bdry_pk → Prod.swap e ∈ dir_pk) := by
    intro k M_pk dir_pk bdry_pk
    let k_tgt : Fin Γ₀.length := ⟨k.val, Nat.lt_of_lt_of_eq k.isLt hLen⟩
    let Pk := wedgeStarPocket2D intDom K₀ M_s firstIdx lastIdx vDom (fanBdryV k) (fanBdryC k) k s
    let Pk' := wedgeStarPocket2D intTgt Γ₀ M_s firstTgt lastTgt vTgt
      (fanBdryV k) (fanBdryC k) k_tgt s
    have hPk_eq := (hPkMapEq k).1
    have hPk'_eq := (hPkMapEq k).2
    have hPk_len : Pk.length = M_pk := by
      dsimp only [Pk, M_pk]
      rw [← hPk_eq, List.length_map]
    have hPk'_len : Pk'.length = M_pk := by
      dsimp only [Pk', k_tgt, M_pk]
      rw [← hPk'_eq, List.length_map]
    have hMpk_ge3 : 3 ≤ M_pk := by
      obtain ⟨_, h1len, _⟩ := hFanBdry k
      cases hfr : List.finRange (fanBdryC k).length with
      | nil =>
        have h0 := congrArg List.length hfr
        simp only [List.length_finRange, List.length_nil] at h0
        omega
      | cons j₀ rest =>
        dsimp only [M_pk, hsPkBdryKeys]
        simp only [hfr, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
        omega
    have hPk_ge3 : 3 ≤ Pk.length := by rw [hPk_len]; exact hMpk_ge3
    have hPk_len_eq : Pk.length = Pk'.length := by rw [hPk_len, hPk'_len]
    have hWitPk := hPocketWit k
    obtain ⟨_, hCentPkLt, _, hIdxPkNe, _, hIdxPkBounds, _⟩ := id hWitPk
    have hCentPkLt' : centStart_pk k < (intDom_pk k).length := hCentPkLt
    obtain ⟨_, _, _, _, _, _, _, hDirPkNodup, _, hDirPkNe, hBdryPkIn, hDirPkTwin⟩ :=
      paired_witness_spoke_chord_and_edge_twins Pk Pk' σ₂ (centStart_pk k)
        (intDom_pk k) (intTgt_pk k) (idxTris_pk k) (φ_pk k) (φ_inv_pk k)
        hPk_ge3 hPk_len_eq hWitPk
    have hBdryEq : (List.range Pk.length).map
        (fun r => ((intDom_pk k).length + r, (intDom_pk k).length + (r + 1) % Pk.length)) =
        bdry_pk := by
      dsimp only [bdry_pk, R_pk]
      rw [hPk_len]
    rw [hBdryEq] at hBdryPkIn hDirPkTwin
    refine ⟨hIdxPkNe, ?_, hDirPkNodup, hDirPkNe, hBdryPkIn, hDirPkTwin⟩
    intro tk htk
    obtain ⟨_, h1, h2, h3, hne⟩ := hIdxPkBounds tk htk
    have h2' : tk.2.1 < R_pk k + M_pk := by
      rw [← hPk_len]; dsimp only [R_pk]
      rcases h2 with h2a | h2b
      · exact Nat.lt_of_lt_of_le (Nat.lt_trans h2a hCentPkLt') (Nat.le_add_right _ _)
      · exact h2b.2
    have h3' : tk.2.2 < R_pk k + M_pk := by
      rw [← hPk_len]; dsimp only [R_pk]
      rcases h3 with h3a | h3b
      · exact Nat.lt_of_lt_of_le (Nat.lt_trans h3a hCentPkLt') (Nat.le_add_right _ _)
      · exact h3b.2
    exact ⟨h1, h2', h3', hne⟩

  obtain ⟨hActI, hActII, hActIII, hActBdry1, hActBdryPairs,
    hBdry1Nodup, hBdry1Ge3, hTopNodup, hTopNe, hTopTwinPack,
    hrIINodup, hBdryPairsNodup, hBdryPairsGe3,
    hf001Nodup, hf011Nodup, hf001Ne, hf011Ne, hrIITopNe, hrIITierNe,
    hSliceTwinPack⟩ :=
    half_slab_top_key_lid_and_face_twins R M₀ M_s centStart idxTris ownerK
      firstIdx lastIdx fanIntV fanIntC fanBdryV fanBdryC R_pk idxTris_pk
      hM0_ge3 hM0_le_Ms hCentLtR hIdxNe hIdxNodup hIdxBounds hBdryTwin0 hIntTwin0
      hSpkOut hSpkIn hSpkExPrev hSpkExNext hNoAnti hCentUniq
      hFanInt hFanBdry hBlockChar hBlockTrans hPocketComb

  obtain ⟨hPermEngine1, hPermEngineSl⟩ := typed_tet_top_and_slice_perm_engine

  refine ⟨N₀, N₁, V0_dom, V0_tgt, V1_dom, V1_tgt, tetsI, tetsII, tetsIII,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩

  · 
    intro hnil
    exact hrI_ne (List.map_eq_nil_iff.mp hnil)

  · 
    intro q hq
    rcases List.mem_map.mp hq with ⟨r, hr, rfl⟩
    obtain ⟨ha1, ha2, ha3, _⟩ := hActI r hr
    rw [hV0_dom ha1, hV0_dom ha2, hV0_dom ha3, hV0_tgt ha1, hV0_tgt ha2, hV0_tgt ha3]
    exact hDetI_raw r hr

  · 
    intro q hq
    rcases List.mem_map.mp hq with ⟨r, hr, rfl⟩
    obtain ⟨ha1, ha2, ha3, ha4⟩ := hActII r hr
    rw [hV0_dom ha1, hV0_dom ha2, hV1_dom ha3, hV1_dom ha4,
        hV0_tgt ha1, hV0_tgt ha2, hV1_tgt ha3, hV1_tgt ha4]
    exact hDetII_raw r hr

  · 
    intro q hq
    rcases List.mem_map.mp hq with ⟨r, hr, rfl⟩
    obtain ⟨_, ha2, ha3, ha4⟩ := hActIII r hr
    rw [hV1_dom ha2, hV1_dom ha3, hV1_dom ha4,
        hV1_tgt ha2, hV1_tgt ha3, hV1_tgt ha4]
    exact hDetIII_raw r hr

  · 
    intro u₀
    have hmem : activeV0[u₀.val]'u₀.isLt ∈ activeV0 := List.getElem_mem u₀.isLt
    exact (hS3_act0 _ hmem).2

  · 
    intro d hd
    rcases List.mem_map.mp hd with ⟨t, ht, rfl⟩
    obtain ⟨r, hr, hr1, hr2, hr3⟩ := hBaseCov_raw t ht
    obtain ⟨ha1, ha2, ha3, _⟩ := hActI r hr
    refine ⟨(idxV0 r.1, idxV0 r.2.1, idxV0 r.2.2.1, idxV1 r.2.2.2),
      List.mem_map_of_mem hr, ?_⟩
    dsimp only [evalIdxTri2D]
    rw [hV0_dom ha1, hV0_dom ha2, hV0_dom ha3, hr1, hr2, hr3]

  · 
    intro q hq
    rcases List.mem_map.mp hq with ⟨r, hr, rfl⟩
    obtain ⟨ha1, ha2, ha3, _⟩ := hActI r hr
    refine ⟨(r.1, r.2.1, r.2.2.1), hBaseIn_raw r hr, ?_, ?_⟩
    · dsimp only [evalIdxTri2D]; rw [hV0_dom ha1, hV0_dom ha2, hV0_dom ha3]
    · dsimp only [evalIdxTri2D]; rw [hV0_tgt ha1, hV0_tgt ha2, hV0_tgt ha3]

  · 
    intro q hq
    rcases List.mem_map.mp hq with ⟨r, hr, rfl⟩
    obtain ⟨ha1, ha2, _, _⟩ := hActII r hr
    obtain ⟨t, ht, hr1, hr2⟩ := hBaseII_raw r hr
    refine ⟨t, ht, ?_⟩
    dsimp only [evalIdxTri2D]
    rw [hV0_dom ha1, hV0_tgt ha1, hV0_dom ha2, hV0_tgt ha2, hr1]
    refine ⟨⟨rfl, rfl⟩, ?_⟩
    rcases hr2 with h21 | h22
    · left; rw [h21]; exact ⟨rfl, rfl⟩
    · right; rw [h22]; exact ⟨rfl, rfl⟩

  · 
    intro q hq
    rcases List.mem_map.mp hq with ⟨r, hr, rfl⟩
    obtain ⟨r', hr', he1, he2⟩ := hRev_raw r hr
    refine ⟨(idxV0 r'.1, idxV1 r'.2.1, idxV1 r'.2.2.1, idxV1 r'.2.2.2),
      List.mem_map_of_mem hr', ?_, ?_⟩
    · dsimp only; rw [he1]
    · dsimp only; rw [he2]

  · 
    intro m
    let mp1 : Fin M_s := ⟨(m.val + 1) % M_s, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
    have hPanel_m := hPanels_raw m
    dsimp only at hPanel_m ⊢
    split_ifs with hOwnEq
    · simp only [hOwnEq, ↓reduceIte] at hPanel_m
      obtain ⟨r, hr, hr1, hr3, hr4⟩ := hPanel_m
      obtain ⟨ha1, _, ha3, ha4⟩ := hActIII r hr
      refine ⟨(idxV0 r.1, idxV1 r.2.1, idxV1 r.2.2.1, idxV1 r.2.2.2),
        List.mem_map_of_mem hr, ?_⟩
      dsimp only
      rw [hV0_dom ha1, hV0_tgt ha1, hV1_dom ha3, hV1_tgt ha3, hV1_dom ha4, hV1_tgt ha4,
          hr1, hr3, hr4, hEvalWedgeDom m, hEvalWedgeTgt m, hEvalWedgeDom mp1, hEvalWedgeTgt mp1,
          hOwnEq, hEvalBdryDom (ownerK mp1), hEvalBdryTgt (ownerK mp1)]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · simp only [hOwnEq, ↓reduceIte] at hPanel_m
      let k : Fin K₀.length := ownerK m
      let kp1 : Fin K₀.length :=
        ⟨(k.val + 1) % K₀.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
      obtain ⟨hm_eq, hmp1_eq⟩ := (hBlockTrans m).2 hOwnEq
      have hm_eq' : m = lastIdx k := hm_eq
      have hmp1_eq' : mp1 = firstIdx kp1 := hmp1_eq
      have hOwnMp1 : ownerK mp1 = kp1 := by
        rw [hmp1_eq']
        exact ((hBlockChar kp1).2 (firstIdx kp1)).mpr ⟨le_rfl, (hBlockChar kp1).1⟩
      obtain ⟨hEd_pos_d, hEd_pos_t, hEd_neg_d, hEd_neg_t⟩ := hEdgeThirdBdry k
      have hEd_pos_d' :
          evalDom (HSTopKey.edgeD (intDom.length + (ownerK m).val)
            (intDom.length + ((ownerK m).val + 1) % K₀.length)) =
          (2 / 3 : ℝ) • (K₀[(ownerK m).val]'(ownerK m).isLt + s • vDom m) +
          (1 / 3 : ℝ) • (K₀[(ownerK mp1).val]'(ownerK mp1).isLt + s • vDom mp1) := by
        have h := hEd_pos_d
        dsimp only [evalDom, k, kp1] at h ⊢
        rw [← hm_eq', ← hmp1_eq'] at h
        simpa only [hOwnMp1] using h
      have hEd_pos_t' :
          evalTgt (HSTopKey.edgeD (intDom.length + (ownerK m).val)
            (intDom.length + ((ownerK m).val + 1) % K₀.length)) =
          (2 / 3 : ℝ) • (Γ₀.getD (ownerK m).val (0, 0) + s • vTgt m) +
          (1 / 3 : ℝ) • (Γ₀.getD (ownerK mp1).val (0, 0) + s • vTgt mp1) := by
        have h := hEd_pos_t
        dsimp only [evalTgt, firstTgt, lastTgt, k, kp1] at h ⊢
        rw [← hm_eq', ← hmp1_eq'] at h
        simpa only [hOwnMp1] using h
      have hEd_neg_d' :
          evalDom (HSTopKey.edgeD (intDom.length + ((ownerK m).val + 1) % K₀.length)
            (intDom.length + (ownerK m).val)) =
          (1 / 3 : ℝ) • (K₀[(ownerK m).val]'(ownerK m).isLt + s • vDom m) +
          (2 / 3 : ℝ) • (K₀[(ownerK mp1).val]'(ownerK mp1).isLt + s • vDom mp1) := by
        have h := hEd_neg_d
        dsimp only [evalDom, k, kp1] at h ⊢
        rw [← hm_eq', ← hmp1_eq'] at h
        simpa only [hOwnMp1] using h
      have hEd_neg_t' :
          evalTgt (HSTopKey.edgeD (intDom.length + ((ownerK m).val + 1) % K₀.length)
            (intDom.length + (ownerK m).val)) =
          (1 / 3 : ℝ) • (Γ₀.getD (ownerK m).val (0, 0) + s • vTgt m) +
          (2 / 3 : ℝ) • (Γ₀.getD (ownerK mp1).val (0, 0) + s • vTgt mp1) := by
        have h := hEd_neg_t
        dsimp only [evalTgt, firstTgt, lastTgt, k, kp1] at h ⊢
        rw [← hm_eq', ← hmp1_eq'] at h
        simpa only [hOwnMp1] using h
      obtain ⟨⟨r1, hr1_in, hr1_1, hr1_3, hr1_4⟩,
              ⟨r2, hr2_in, hr2_1, hr2_3, hr2_4⟩,
              ⟨r3, hr3_in, hr3_2, hr3_3, hr3_4⟩,
              ⟨r4, hr4_in, hr4_2, hr4_3, hr4_4⟩⟩ := hPanel_m
      refine ⟨k, false, hm_eq, hmp1_eq, ?_, ?_, ?_⟩
      · obtain ⟨ha1, _, ha3, ha4⟩ := hActIII r1 hr1_in
        refine ⟨(idxV0 r1.1, idxV1 r1.2.1, idxV1 r1.2.2.1, idxV1 r1.2.2.2),
          List.mem_map_of_mem hr1_in, ?_⟩
        dsimp only
        rw [hV0_dom ha1, hV0_tgt ha1, hV1_dom ha3, hV1_tgt ha3, hV1_dom ha4, hV1_tgt ha4,
            hr1_1, hr1_3, hr1_4, hEvalBdryDom k, hEvalBdryTgt k,
            hEvalWedgeDom m, hEvalWedgeTgt m, hEd_pos_d', hEd_pos_t']
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      · obtain ⟨ha1, _, ha3, ha4⟩ := hActIII r2 hr2_in
        refine ⟨(idxV0 r2.1, idxV1 r2.2.1, idxV1 r2.2.2.1, idxV1 r2.2.2.2),
          List.mem_map_of_mem hr2_in, ?_⟩
        dsimp only
        rw [hV0_dom ha1, hV0_tgt ha1, hV1_dom ha3, hV1_tgt ha3, hV1_dom ha4, hV1_tgt ha4,
            hr2_1, hr2_3, hr2_4, hEvalBdryDom kp1, hEvalBdryTgt kp1,
            hEd_neg_d', hEd_neg_t', hEvalWedgeDom mp1, hEvalWedgeTgt mp1]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        constructor
        · obtain ⟨_, ha2, ha3, ha4⟩ := hActI r3 hr3_in
          refine ⟨(idxV0 r3.1, idxV0 r3.2.1, idxV0 r3.2.2.1, idxV1 r3.2.2.2),
            List.mem_map_of_mem hr3_in, ?_⟩
          dsimp only
          rw [hV0_dom ha2, hV0_tgt ha2, hV0_dom ha3, hV0_tgt ha3, hV1_dom ha4, hV1_tgt ha4,
              hr3_2, hr3_3, hr3_4, hEvalBdryDom k, hEvalBdryTgt k,
              hEvalBdryDom kp1, hEvalBdryTgt kp1, hEd_pos_d', hEd_pos_t']
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · obtain ⟨_, ha2, ha3, ha4⟩ := hActII r4 hr4_in
          refine ⟨(idxV0 r4.1, idxV0 r4.2.1, idxV1 r4.2.2.1, idxV1 r4.2.2.2),
            List.mem_map_of_mem hr4_in, ?_⟩
          dsimp only
          rw [hV0_dom ha2, hV0_tgt ha2, hV1_dom ha3, hV1_tgt ha3, hV1_dom ha4, hV1_tgt ha4,
              hr4_2, hr4_3, hr4_4, hEvalBdryDom kp1, hEvalBdryTgt kp1,
              hEd_neg_d', hEd_neg_t', hEd_pos_d', hEd_pos_t']
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

  · 
    let bdry1 := hsBdryKeys1 R M₀ M_s ownerK
    let rawTopEdges := rIII.flatMap (fun q =>
      [(q.2.1, q.2.2.1), (q.2.2.1, q.2.2.2), (q.2.2.2, q.2.1)])
    let rawBdryEdges1 := (List.finRange bdry1.length).map (fun r =>
      (bdry1[r.val]'r.isLt,
       bdry1[(r.val + 1) % bdry1.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))))
    obtain ⟨hBdry1SubTop, hTopTwinChar⟩ := hTopTwinPack
    obtain ⟨subPts1, hChain1, hKs1_eq, hΓs1_eq⟩ := hSub1_ex
    let bdryIdx1 : ℕ → Fin N₁ := fun r => idxV1 (bdry1.getD r (HSTopKey.cent 0))
    let rawTopTris : List (Fin N₁ × Fin N₁ × Fin N₁) :=
      tetsIII.map (fun q => (q.2.1, q.2.2.1, q.2.2.2))
    let Ks1_sub := subdivPoly2D (List.ofFn (fun m : Fin M_s =>
      K₀[(ownerK m).val]'(ownerK m).isLt + s • vDom m)) subPts1
    let Γs1_sub := subdivPoly2D (List.ofFn (fun m : Fin M_s =>
      Γ₀.getD (ownerK m).val (0, 0) + s • vTgt m)) subPts1
    have hKs1_len : Ks1_sub.length = bdry1.length := by
      dsimp only [Ks1_sub, bdry1]; rw [hKs1_eq, List.length_map]
    have hΓs1_len : Γs1_sub.length = bdry1.length := by
      dsimp only [Γs1_sub, bdry1]; rw [hΓs1_eq, List.length_map]
    let mapE1 : HSTopKey M₀ M_s × HSTopKey M₀ M_s → Fin N₁ × Fin N₁ :=
      fun e => (idxV1 e.1, idxV1 e.2)
    have hTopAct : ∀ e ∈ rawTopEdges, e.1 ∈ activeV1 ∧ e.2 ∈ activeV1 := by
      intro e he
      rcases List.mem_flatMap.mp he with ⟨r, hr, he_in⟩
      obtain ⟨_, ha2, ha3, ha4⟩ := hActIII r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he_in
      rcases he_in with rfl | rfl | rfl
      · exact ⟨ha2, ha3⟩
      · exact ⟨ha3, ha4⟩
      · exact ⟨ha4, ha2⟩
    have hMapE1_inj : ∀ {e₁ e₂ : HSTopKey M₀ M_s × HSTopKey M₀ M_s},
        (e₁.1 ∈ activeV1 ∧ e₁.2 ∈ activeV1) →
        (e₂.1 ∈ activeV1 ∧ e₂.2 ∈ activeV1) →
        mapE1 e₁ = mapE1 e₂ → e₁ = e₂ := by
      intro e₁ e₂ h1 h2 heq
      exact Prod.ext (hIdxV1_inj h1.1 h2.1 (congrArg Prod.fst heq))
        (hIdxV1_inj h1.2 h2.2 (congrArg Prod.snd heq))
    let dirEdges1 := rawTopTris.flatMap (fun τ => [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)])
    let bdryEdges1 := (List.range Ks1_sub.length).map (fun r =>
      (bdryIdx1 r, bdryIdx1 ((r + 1) % Ks1_sub.length)))
    have hDir1_eq : dirEdges1 = rawTopEdges.map mapE1 := by
      dsimp only [dirEdges1, rawTopEdges, rawTopTris, tetsIII, mapE1]
      simp only [List.map_map, List.flatMap_map, List.map_flatMap]
      rfl
    have hBdry1_eq : bdryEdges1 = rawBdryEdges1.map mapE1 := by
      apply List.ext_getElem
      · simp [bdryEdges1, rawBdryEdges1, hKs1_len]
      · intro i hi1 hi2
        have hi : i < bdry1.length := by simpa [bdryEdges1, hKs1_len] using hi1
        have hmod : (i + 1) % bdry1.length < bdry1.length :=
          Nat.mod_lt _ (Nat.zero_lt_of_lt hi)
        simp [bdryEdges1, rawBdryEdges1, bdryIdx1, mapE1, hKs1_len, hi, hmod]
    have hRawBdry1Nodup : rawBdryEdges1.Nodup := by
      rw [List.Nodup, List.pairwise_iff_getElem]
      intro i j hi hj hij hEq
      have hi' : i < bdry1.length := by simpa [rawBdryEdges1] using hi
      have hj' : j < bdry1.length := by simpa [rawBdryEdges1] using hj
      have h1 : bdry1[i]'hi' = bdry1[j]'hj' := by
        simpa [rawBdryEdges1] using congrArg Prod.fst hEq
      exact False.elim (Nat.ne_of_lt hij (hBdry1Nodup.getElem_inj_iff.mp h1))
    have hDir1Nodup : dirEdges1.Nodup := by
      rw [hDir1_eq]
      exact hNodupMapOn hTopNodup (fun x hx y hy hxy =>
        hMapE1_inj (hTopAct x hx) (hTopAct y hy) hxy)
    have hBdry1EdgesNodup : bdryEdges1.Nodup := by
      rw [hBdry1_eq]
      exact hNodupMapOn hRawBdry1Nodup (fun x hx y hy hxy =>
        hMapE1_inj (hTopAct x (hBdry1SubTop x hx)) (hTopAct y (hBdry1SubTop y hy)) hxy)
    have hDir1Ne : ∀ e' ∈ dirEdges1, e'.1 ≠ e'.2 := by
      intro e' he'
      rw [hDir1_eq] at he'
      rcases List.mem_map.mp he' with ⟨e, he, rfl⟩
      intro hEq
      exact hTopNe e he (hIdxV1_inj (hTopAct e he).1 (hTopAct e he).2 hEq)
    have hBdry1InDir1 : ∀ e' ∈ bdryEdges1, e' ∈ dirEdges1 := by
      intro e' he'
      rw [hBdry1_eq] at he'
      rw [hDir1_eq]
      rcases List.mem_map.mp he' with ⟨e, he, rfl⟩
      exact List.mem_map_of_mem (hBdry1SubTop e he)
    have hDir1Twin : ∀ e' ∈ dirEdges1, (e' ∈ bdryEdges1 ↔ Prod.swap e' ∉ dirEdges1) := by
      intro e' he'
      rw [hDir1_eq] at he'
      rcases List.mem_map.mp he' with ⟨e, he, rfl⟩
      have heAct := hTopAct e he
      have hMemBdry : mapE1 e ∈ bdryEdges1 ↔ e ∈ rawBdryEdges1 := by
        rw [hBdry1_eq]
        constructor
        · intro hm
          rcases List.mem_map.mp hm with ⟨x, hx, hxe⟩
          exact (hMapE1_inj (hTopAct x (hBdry1SubTop x hx)) heAct hxe) ▸ hx
        · exact List.mem_map_of_mem
      have hMemSwap : Prod.swap (mapE1 e) ∈ dirEdges1 ↔ Prod.swap e ∈ rawTopEdges := by
        rw [show Prod.swap (mapE1 e) = mapE1 (Prod.swap e) from rfl, hDir1_eq]
        constructor
        · intro hm
          rcases List.mem_map.mp hm with ⟨x, hx, hxe⟩
          exact (hMapE1_inj (hTopAct x hx) ⟨heAct.2, heAct.1⟩ hxe) ▸ hx
        · exact List.mem_map_of_mem
      rw [hMemBdry, not_iff_not.mpr hMemSwap]
      exact hTopTwinChar e he
    obtain ⟨intEdges1, hPerm1⟩ :=
      hPermEngine1 N₁ Ks1_sub.length rawTopTris bdryIdx1
        hDir1Nodup hBdry1EdgesNodup hDir1Ne hBdry1InDir1 hDir1Twin
    refine ⟨subPts1, bdryIdx1, intEdges1, hChain1, ?_, ?_, ?_, hDir1Nodup, hPerm1⟩
    · intro w₁
      have hk_mem : activeV1[w₁.val]'w₁.isLt ∈ activeV1 := List.getElem_mem w₁.isLt
      rcases List.mem_flatMap.mp (List.mem_dedup.mp hk_mem) with ⟨r, hr, hr_mem⟩
      refine ⟨(idxV1 r.2.1, idxV1 r.2.2.1, idxV1 r.2.2.2), ?_, ?_⟩
      · dsimp only [rawTopTris, tetsIII]
        rw [List.map_map]
        exact List.mem_map_of_mem hr
      · rw [← hIdxV1_left w₁]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr_mem
        rcases hr_mem with h1 | h2 | h3
        · left; rw [h1]
        · right; left; rw [h2]
        · right; right; rw [h3]
    · intro r
      have hr : r.val < bdry1.length := hKs1_len ▸ r.isLt
      have hact : bdry1[r.val]'hr ∈ activeV1 := hActBdry1 _ (List.getElem_mem hr)
      have hget : bdry1.getD r.val (HSTopKey.cent 0) = bdry1[r.val]'hr := by simp [hr]
      dsimp only [bdryIdx1]
      rw [hget, hV1_dom hact]
      simp only [hKs1_eq, List.getElem_map]
      rfl
    · intro r
      have hr : r.val < bdry1.length := hΓs1_len ▸ r.isLt
      have hact : bdry1[r.val]'hr ∈ activeV1 := hActBdry1 _ (List.getElem_mem hr)
      have hget : bdry1.getD r.val (HSTopKey.cent 0) = bdry1[r.val]'hr := by simp [hr]
      dsimp only [bdryIdx1]
      rw [hget, hV1_tgt hact]
      simp only [hΓs1_eq, List.getElem_map]
      rfl

  · 
    intro t ht
    let bdryPairs := hsRawBdryPairs R M₀ M_s ownerK
    let f001_raw := hsFaces001 rI rII
    let f011_raw := hsFaces011 rII rIII
    let rawBdryPairEdges := (List.finRange bdryPairs.length).map (fun r =>
      (bdryPairs[r.val]'r.isLt,
       bdryPairs[(r.val + 1) % bdryPairs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))))
    obtain ⟨hBdrySlInFaces, hf001Twin, hf011Twin⟩ := hSliceTwinPack

    let mapPair : ℕ × HSTopKey M₀ M_s → Fin N₀ × Fin N₁ := fun p => (idxV0 p.1, idxV1 p.2)
    let mapF001 : ℕ × ℕ × HSTopKey M₀ M_s → Fin N₀ × Fin N₀ × Fin N₁ :=
      fun f => (idxV0 f.1, idxV0 f.2.1, idxV1 f.2.2)
    let mapF011 : ℕ × HSTopKey M₀ M_s × HSTopKey M₀ M_s → Fin N₀ × Fin N₁ × Fin N₁ :=
      fun g => (idxV0 g.1, idxV1 g.2.1, idxV1 g.2.2)
    let rawBdryPairsFin : List (Fin N₀ × Fin N₁) := bdryPairs.map mapPair

    have hActF001 : ∀ f ∈ f001_raw,
        f.1 ∈ activeV0 ∧ f.2.1 ∈ activeV0 ∧ f.2.2 ∈ activeV1 := by
      intro f hf
      dsimp only [f001_raw, hsFaces001] at hf
      rcases List.mem_append.mp hf with hfI | hfII
      · rcases List.mem_flatMap.mp hfI with ⟨q, hq, hqf⟩
        obtain ⟨ha1, ha2, ha3, ha4⟩ := hActI q hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hqf
        rcases hqf with rfl | rfl | rfl
        · exact ⟨ha1, ha2, ha4⟩
        · exact ⟨ha2, ha3, ha4⟩
        · exact ⟨ha3, ha1, ha4⟩
      · rcases List.mem_flatMap.mp hfII with ⟨q, hq, hqf⟩
        obtain ⟨ha1, ha2, ha3, ha4⟩ := hActII q hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hqf
        rcases hqf with rfl | rfl
        · exact ⟨ha1, ha2, ha4⟩
        · exact ⟨ha2, ha1, ha3⟩

    have hActF011 : ∀ g ∈ f011_raw,
        g.1 ∈ activeV0 ∧ g.2.1 ∈ activeV1 ∧ g.2.2 ∈ activeV1 := by
      intro g hg
      dsimp only [f011_raw, hsFaces011] at hg
      rcases List.mem_append.mp hg with hgII | hgIII
      · rcases List.mem_flatMap.mp hgII with ⟨q, hq, hqg⟩
        obtain ⟨ha1, ha2, ha3, ha4⟩ := hActII q hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hqg
        rcases hqg with rfl | rfl
        · exact ⟨ha2, ha4, ha3⟩
        · exact ⟨ha1, ha3, ha4⟩
      · rcases List.mem_flatMap.mp hgIII with ⟨q, hq, hqg⟩
        obtain ⟨ha1, ha2, ha3, ha4⟩ := hActIII q hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hqg
        rcases hqg with rfl | rfl | rfl
        · exact ⟨ha1, ha2, ha3⟩
        · exact ⟨ha1, ha3, ha4⟩
        · exact ⟨ha1, ha4, ha2⟩

    have hMapPair_inj : ∀ {p₁ p₂ : ℕ × HSTopKey M₀ M_s},
        (p₁.1 ∈ activeV0 ∧ p₁.2 ∈ activeV1) →
        (p₂.1 ∈ activeV0 ∧ p₂.2 ∈ activeV1) →
        mapPair p₁ = mapPair p₂ → p₁ = p₂ := by
      intro p₁ p₂ h1 h2 heq
      exact Prod.ext (hIdxV0_inj h1.1 h2.1 (congrArg Prod.fst heq))
        (hIdxV1_inj h1.2 h2.2 (congrArg Prod.snd heq))

    have hMapF001_inj : ∀ {f₁ f₂ : ℕ × ℕ × HSTopKey M₀ M_s},
        (f₁.1 ∈ activeV0 ∧ f₁.2.1 ∈ activeV0 ∧ f₁.2.2 ∈ activeV1) →
        (f₂.1 ∈ activeV0 ∧ f₂.2.1 ∈ activeV0 ∧ f₂.2.2 ∈ activeV1) →
        mapF001 f₁ = mapF001 f₂ → f₁ = f₂ := by
      intro f₁ f₂ h1 h2 heq
      exact Prod.ext (hIdxV0_inj h1.1 h2.1 (congrArg Prod.fst heq))
        (Prod.ext (hIdxV0_inj h1.2.1 h2.2.1 (congrArg (fun x => x.2.1) heq))
          (hIdxV1_inj h1.2.2 h2.2.2 (congrArg (fun x => x.2.2) heq)))

    have hMapF011_inj : ∀ {g₁ g₂ : ℕ × HSTopKey M₀ M_s × HSTopKey M₀ M_s},
        (g₁.1 ∈ activeV0 ∧ g₁.2.1 ∈ activeV1 ∧ g₁.2.2 ∈ activeV1) →
        (g₂.1 ∈ activeV0 ∧ g₂.2.1 ∈ activeV1 ∧ g₂.2.2 ∈ activeV1) →
        mapF011 g₁ = mapF011 g₂ → g₁ = g₂ := by
      intro g₁ g₂ h1 h2 heq
      exact Prod.ext (hIdxV0_inj h1.1 h2.1 (congrArg Prod.fst heq))
        (Prod.ext (hIdxV1_inj h1.2.1 h2.2.1 (congrArg (fun x => x.2.1) heq))
          (hIdxV1_inj h1.2.2 h2.2.2 (congrArg (fun x => x.2.2) heq)))

    have hf001_eq : hsFaces001 tetsI tetsII = f001_raw.map mapF001 := by
      dsimp only [hsFaces001, f001_raw, tetsI, tetsII, mapF001]
      simp only [List.map_append, List.flatMap_map, List.map_flatMap]
      rfl
    have hf011_eq : hsFaces011 tetsII tetsIII = f011_raw.map mapF011 := by
      dsimp only [hsFaces011, f011_raw, tetsII, tetsIII, mapF011]
      simp only [List.map_append, List.flatMap_map, List.map_flatMap]
      rfl

    have htetsI_ne : tetsI ≠ [] := fun hnil => hrI_ne (List.map_eq_nil_iff.mp hnil)
    have htetsII_nodup : tetsII.Nodup := by
      dsimp only [tetsII]
      refine hNodupMapOn hrIINodup (fun x hx y hy hxy => ?_)
      obtain ⟨hx1, hx2, hx3, hx4⟩ := hActII x hx
      obtain ⟨hy1, hy2, hy3, hy4⟩ := hActII y hy
      exact Prod.ext (hIdxV0_inj hx1 hy1 (congrArg Prod.fst hxy))
        (Prod.ext (hIdxV0_inj hx2 hy2 (congrArg (fun z => z.2.1) hxy))
          (Prod.ext (hIdxV1_inj hx3 hy3 (congrArg (fun z => z.2.2.1) hxy))
            (hIdxV1_inj hx4 hy4 (congrArg (fun z => z.2.2.2) hxy))))
    have hBdryPairsFinNodup : rawBdryPairsFin.Nodup :=
      hNodupMapOn hBdryPairsNodup (fun x hx y hy hxy =>
        hMapPair_inj (hActBdryPairs x hx) (hActBdryPairs y hy) hxy)
    have hBdryPairsFinGe3 : 3 ≤ rawBdryPairsFin.length := by
      dsimp only [rawBdryPairsFin]; rw [List.length_map]; exact hBdryPairsGe3
    have hf001FinNodup : (hsFaces001 tetsI tetsII).Nodup := by
      rw [hf001_eq]
      exact hNodupMapOn hf001Nodup (fun x hx y hy hxy =>
        hMapF001_inj (hActF001 x hx) (hActF001 y hy) hxy)
    have hf011FinNodup : (hsFaces011 tetsII tetsIII).Nodup := by
      rw [hf011_eq]
      exact hNodupMapOn hf011Nodup (fun x hx y hy hxy =>
        hMapF011_inj (hActF011 x hx) (hActF011 y hy) hxy)
    have hf001FinNe : ∀ f' ∈ hsFaces001 tetsI tetsII, f'.1 ≠ f'.2.1 := by
      intro f' hf'
      rw [hf001_eq] at hf'
      rcases List.mem_map.mp hf' with ⟨f, hf, rfl⟩
      intro hEq
      exact hf001Ne f hf (hIdxV0_inj (hActF001 f hf).1 (hActF001 f hf).2.1 hEq)
    have hf011FinNe : ∀ g' ∈ hsFaces011 tetsII tetsIII, g'.2.1 ≠ g'.2.2 := by
      intro g' hg'
      rw [hf011_eq] at hg'
      rcases List.mem_map.mp hg' with ⟨g, hg, rfl⟩
      intro hEq
      exact hf011Ne g hg (hIdxV1_inj (hActF011 g hg).2.1 (hActF011 g hg).2.2 hEq)
    have htetsIITopNe : ∀ q' ∈ tetsII, q'.2.2.1 ≠ q'.2.2.2 := by
      intro q' hq'
      rcases List.mem_map.mp hq' with ⟨q, hq, rfl⟩
      intro hEq
      exact hrIITopNe q hq (hIdxV1_inj (hActII q hq).2.2.1 (hActII q hq).2.2.2 hEq)
    have htetsIITierNe : ∀ q₁' ∈ tetsII, ∀ q₂' ∈ tetsII, q₁'.1 ≠ q₂'.2.1 := by
      intro q₁' hq₁' q₂' hq₂'
      rcases List.mem_map.mp hq₁' with ⟨q₁, hq₁, rfl⟩
      rcases List.mem_map.mp hq₂' with ⟨q₂, hq₂, rfl⟩
      intro hEq
      exact hrIITierNe q₁ hq₁ q₂ hq₂ (hIdxV0_inj (hActII q₁ hq₁).1 (hActII q₂ hq₂).2.1 hEq)

    let rawBdryEdgesFin := (List.finRange rawBdryPairsFin.length).map (fun r =>
      (rawBdryPairsFin[r.val]'r.isLt,
       rawBdryPairsFin[(r.val + 1) % rawBdryPairsFin.length]'(Nat.mod_lt _
         (Nat.zero_lt_of_lt r.isLt))))
    have hRawBdryEdgesFin_eq :
        rawBdryEdgesFin = rawBdryPairEdges.map (fun e => (mapPair e.1, mapPair e.2)) := by
      apply List.ext_getElem
      · simp [rawBdryEdgesFin, rawBdryPairEdges, rawBdryPairsFin]
      · intro i hi1 hi2
        simp [rawBdryEdgesFin, rawBdryPairEdges, rawBdryPairsFin]
    have hActRawBdryEdge : ∀ e ∈ rawBdryPairEdges,
        (e.1.1 ∈ activeV0 ∧ e.1.2 ∈ activeV1) ∧ (e.2.1 ∈ activeV0 ∧ e.2.2 ∈ activeV1) := by
      intro e he
      rcases List.mem_map.mp he with ⟨r, _, rfl⟩
      exact ⟨hActBdryPairs _ (List.getElem_mem r.isLt),
        hActBdryPairs _ (List.getElem_mem (Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)))⟩

    have hBdryFinInFaces : ∀ e' ∈ rawBdryEdgesFin,
        (∃ f' ∈ hsFaces001 tetsI tetsII, e' = ((f'.1, f'.2.2), (f'.2.1, f'.2.2))) ∨
        (∃ g' ∈ hsFaces011 tetsII tetsIII, e' = ((g'.1, g'.2.1), (g'.1, g'.2.2))) := by
      intro e' he'
      rw [hRawBdryEdgesFin_eq] at he'
      rcases List.mem_map.mp he' with ⟨e, he, rfl⟩
      rcases hBdrySlInFaces e he with ⟨f, hf, rfl⟩ | ⟨g, hg, rfl⟩
      · left
        refine ⟨mapF001 f, ?_, rfl⟩
        rw [hf001_eq]; exact List.mem_map_of_mem hf
      · right
        refine ⟨mapF011 g, ?_, rfl⟩
        rw [hf011_eq]; exact List.mem_map_of_mem hg

    have hf001FinTwin : ∀ f' ∈ hsFaces001 tetsI tetsII,
        (((f'.1, f'.2.2), (f'.2.1, f'.2.2)) ∈ rawBdryEdgesFin ↔
          (f'.2.1, f'.1, f'.2.2) ∉ hsFaces001 tetsI tetsII) := by
      intro f' hf'
      rw [hf001_eq] at hf'
      rcases List.mem_map.mp hf' with ⟨f, hf, rfl⟩
      have hfAct := hActF001 f hf
      have hLhs : ((idxV0 f.1, idxV1 f.2.2), (idxV0 f.2.1, idxV1 f.2.2)) ∈ rawBdryEdgesFin ↔
          ((f.1, f.2.2), (f.2.1, f.2.2)) ∈ rawBdryPairEdges := by
        rw [hRawBdryEdgesFin_eq]
        constructor
        · intro hm
          rcases List.mem_map.mp hm with ⟨e, he, hee⟩
          obtain ⟨he1, he2⟩ := hActRawBdryEdge e he
          have hp1 := hMapPair_inj (p₁ := e.1) (p₂ := (f.1, f.2.2)) he1 ⟨hfAct.1, hfAct.2.2⟩
            (congrArg Prod.fst hee)
          have hp2 := hMapPair_inj (p₁ := e.2) (p₂ := (f.2.1, f.2.2)) he2 ⟨hfAct.2.1, hfAct.2.2⟩
            (congrArg Prod.snd hee)
          have he_eq : e = ((f.1, f.2.2), (f.2.1, f.2.2)) := Prod.ext hp1 hp2
          rw [← he_eq]
          exact he
        · exact fun hm => List.mem_map_of_mem hm
      have hRhs : (idxV0 f.2.1, idxV0 f.1, idxV1 f.2.2) ∈ hsFaces001 tetsI tetsII ↔
          (f.2.1, f.1, f.2.2) ∈ f001_raw := by
        rw [show (idxV0 f.2.1, idxV0 f.1, idxV1 f.2.2) = mapF001 (f.2.1, f.1, f.2.2) from rfl,
            hf001_eq]
        constructor
        · intro hm
          rcases List.mem_map.mp hm with ⟨x, hx, hxf⟩
          have hxf' := hMapF001_inj (f₁ := x) (f₂ := (f.2.1, f.1, f.2.2))
            (hActF001 x hx) ⟨hfAct.2.1, hfAct.1, hfAct.2.2⟩ hxf
          rw [← hxf']
          exact hx
        · exact List.mem_map_of_mem
      rw [hLhs, not_iff_not.mpr hRhs]
      exact hf001Twin f hf

    have hf011FinTwin : ∀ g' ∈ hsFaces011 tetsII tetsIII,
        (((g'.1, g'.2.1), (g'.1, g'.2.2)) ∈ rawBdryEdgesFin ↔
          (g'.1, g'.2.2, g'.2.1) ∉ hsFaces011 tetsII tetsIII) := by
      intro g' hg'
      rw [hf011_eq] at hg'
      rcases List.mem_map.mp hg' with ⟨g, hg, rfl⟩
      have hgAct := hActF011 g hg
      have hLhs : ((idxV0 g.1, idxV1 g.2.1), (idxV0 g.1, idxV1 g.2.2)) ∈ rawBdryEdgesFin ↔
          ((g.1, g.2.1), (g.1, g.2.2)) ∈ rawBdryPairEdges := by
        rw [hRawBdryEdgesFin_eq]
        constructor
        · intro hm
          rcases List.mem_map.mp hm with ⟨e, he, hee⟩
          obtain ⟨he1, he2⟩ := hActRawBdryEdge e he
          have hp1 := hMapPair_inj (p₁ := e.1) (p₂ := (g.1, g.2.1)) he1 ⟨hgAct.1, hgAct.2.1⟩
            (congrArg Prod.fst hee)
          have hp2 := hMapPair_inj (p₁ := e.2) (p₂ := (g.1, g.2.2)) he2 ⟨hgAct.1, hgAct.2.2⟩
            (congrArg Prod.snd hee)
          have he_eq : e = ((g.1, g.2.1), (g.1, g.2.2)) := Prod.ext hp1 hp2
          rw [← he_eq]
          exact he
        · exact fun hm => List.mem_map_of_mem hm
      have hRhs : (idxV0 g.1, idxV1 g.2.2, idxV1 g.2.1) ∈ hsFaces011 tetsII tetsIII ↔
          (g.1, g.2.2, g.2.1) ∈ f011_raw := by
        rw [show (idxV0 g.1, idxV1 g.2.2, idxV1 g.2.1) = mapF011 (g.1, g.2.2, g.2.1) from rfl,
            hf011_eq]
        constructor
        · intro hm
          rcases List.mem_map.mp hm with ⟨x, hx, hxg⟩
          have hxg' := hMapF011_inj (g₁ := x) (g₂ := (g.1, g.2.2, g.2.1))
            (hActF011 x hx) ⟨hgAct.1, hgAct.2.2, hgAct.2.1⟩ hxg
          rw [← hxg']
          exact hx
        · exact List.mem_map_of_mem
      rw [hLhs, not_iff_not.mpr hRhs]
      exact hf011Twin g hg

    obtain ⟨K_sl, pairOf, bdryIdx_sl, sliceTris, intEdges_sl,
      hPairInj, hSliceMapEq, hSlInc, hBdrySlPair, hDirSlNodup, hDirSlPerm⟩ :=
      hPermEngineSl N₀ N₁ tetsI tetsII tetsIII rawBdryPairsFin
        htetsI_ne htetsII_nodup hBdryPairsFinNodup hBdryPairsFinGe3
        hf001FinNodup hf011FinNodup hf001FinNe hf011FinNe
        htetsIITopNe htetsIITierNe hBdryFinInFaces hf001FinTwin hf011FinTwin

    obtain ⟨subPts_t, hChaint, hKst_eq, hΓst_eq⟩ := hSubt_ex t ht
    let Kst_sub := subdivPoly2D (List.ofFn (fun m : Fin M_s =>
      K₀[(ownerK m).val]'(ownerK m).isLt + (s * t) • vDom m)) subPts_t
    let Γst_sub := subdivPoly2D (List.ofFn (fun m : Fin M_s =>
      Γ₀.getD (ownerK m).val (0, 0) + (s * t) • vTgt m)) subPts_t
    have hKst_len : Kst_sub.length = rawBdryPairsFin.length := by
      dsimp only [Kst_sub, rawBdryPairsFin, bdryPairs]
      rw [hKst_eq, List.length_map, List.length_map]
    have hΓst_len : Γst_sub.length = rawBdryPairsFin.length := by
      dsimp only [Γst_sub, rawBdryPairsFin, bdryPairs]
      rw [hΓst_eq, List.length_map, List.length_map]

    refine ⟨K_sl, pairOf, subPts_t, bdryIdx_sl, sliceTris, intEdges_sl,
      hPairInj, hSliceMapEq, hChaint, hSlInc, ?_, ?_, hDirSlNodup, ?_⟩
    · intro r
      have hrFin : r.val < rawBdryPairsFin.length := hKst_len ▸ r.isLt
      have hrRaw : r.val < bdryPairs.length := by
        simpa [rawBdryPairsFin] using hrFin
      have hPairEq : pairOf (bdryIdx_sl r.val) = mapPair (bdryPairs[r.val]'hrRaw) := by
        simpa [rawBdryPairsFin] using hBdrySlPair ⟨r.val, hrFin⟩
      obtain ⟨ha0, ha1⟩ := hActBdryPairs _ (List.getElem_mem hrRaw)
      dsimp only
      rw [hPairEq]
      dsimp only [mapPair]
      rw [hV0_dom ha0, hV1_dom ha1]
      simp only [hKst_eq, bdryPairs, List.getElem_map]
      rfl
    · intro r
      have hrFin : r.val < rawBdryPairsFin.length := hΓst_len ▸ r.isLt
      have hrRaw : r.val < bdryPairs.length := by
        simpa [rawBdryPairsFin] using hrFin
      have hPairEq : pairOf (bdryIdx_sl r.val) = mapPair (bdryPairs[r.val]'hrRaw) := by
        simpa [rawBdryPairsFin] using hBdrySlPair ⟨r.val, hrFin⟩
      obtain ⟨ha0, ha1⟩ := hActBdryPairs _ (List.getElem_mem hrRaw)
      dsimp only
      rw [hPairEq]
      dsimp only [mapPair]
      rw [hV0_tgt ha0, hV1_tgt ha1]
      simp only [hΓst_eq, bdryPairs, List.getElem_map]
      rfl
    · change (List.flatMap (fun τ => [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)]) sliceTris).Perm
        ((List.range Kst_sub.length).map (fun r =>
          (bdryIdx_sl r, bdryIdx_sl ((r + 1) % Kst_sub.length))) ++
          intEdges_sl ++ intEdges_sl.map Prod.swap)
      rw [hKst_len]
      exact hDirSlPerm


theorem corner_coned_half_slab_prism_cap : ∀ (hPair2D : PairedPolyHomeoProp)
      (K₀ Γ₀ : List (ℝ × ℝ)) (ε₁ : ℝ)
      (M_pos : ℕ) (owner_pos : Fin M_pos → Fin K₀.length)
      (first_pos last_pos : Fin K₀.length → Fin M_pos)
      (vDom_pos vTgt_pos : Fin M_pos → ℝ × ℝ) (ν_pos : Fin K₀.length → ℝ)
      (M_neg : ℕ) (owner_neg : Fin M_neg → Fin K₀.length)
      (first_neg last_neg : Fin K₀.length → Fin M_neg)
      (vDom_neg vTgt_neg : Fin M_neg → ℝ × ℝ) (ν_neg : Fin K₀.length → ℝ),
      IsSimplePoly2D K₀ →
      IsSimplePoly2D Γ₀ →
      K₀.length = Γ₀.length →
      (∀ x : ℝ × ℝ, x ∉ polyEdgeSet2D K₀ → wRay K₀ x = 0 ∨ wRay K₀ x = 1) →
      jordanDisk2D K₀ ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} →
      WedgeHalfSlabSpec K₀ Γ₀ ε₁ M_pos owner_pos first_pos last_pos
        vDom_pos vTgt_pos ν_pos →
      WedgeHalfSlabSpec K₀ Γ₀ ε₁ M_neg owner_neg first_neg last_neg
        vDom_neg vTgt_neg ν_neg →
      ∃ ε_prism ∈ Set.Ioc (0 : ℝ) ε₁,
        ∀ ε ∈ Set.Ioc (0 : ℝ) ε_prism, ∀ (z₀_tgt slope_tgt : ℝ), slope_tgt ≠ 0 →
          (let K_slice : ℝ → List (ℝ × ℝ) := fun z =>
             if 0 ≤ z then
               List.ofFn (fun m : Fin M_pos =>
                 K₀[(owner_pos m).val]'(owner_pos m).isLt + (ε * z) • vDom_pos m)
             else
               List.ofFn (fun m : Fin M_neg =>
                 K₀[(owner_neg m).val]'(owner_neg m).isLt + (-ε * z) • vDom_neg m)
           let Γ_slice : ℝ → List (ℝ × ℝ) := fun z =>
             if 0 ≤ z then
               List.ofFn (fun m : Fin M_pos =>
                 Γ₀.getD (owner_pos m).val (0, 0) + (ε * z) • vTgt_pos m)
             else
               List.ofFn (fun m : Fin M_neg =>
                 Γ₀.getD (owner_neg m).val (0, 0) + (-ε * z) • vTgt_neg m)
           let D_hole : Set R3 :=
             {x : R3 | x ∈ closedCube3 1 ∧ (x 0, x 1) ∈ jordanDisk2D (K_slice (x 2))}
           ∃ (cells_hole : List PolyCell3) (Ψ_cap : R3 → R3),
             IsPolyCellPartition D_hole cells_hole ∧
             IsPiecewiseAffineMapOn D_hole Ψ_cap ∧
             Set.InjOn Ψ_cap D_hole ∧
             (∀ x ∈ D_hole,
               ((Ψ_cap x) 0, (Ψ_cap x) 1) ∈ jordanDisk2D (Γ_slice (x 2)) ∧
               (Ψ_cap x) 2 = z₀_tgt + slope_tgt * (x 2)) ∧
             (∀ z ∈ Set.Icc (0 : ℝ) 1, ∀ m : Fin M_pos, ∀ α ∈ Set.Icc (0 : ℝ) 1,
               let mp1 : Fin M_pos :=
                 ⟨(m.val + 1) % M_pos, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
               let q₀ := K₀[(owner_pos m).val]'(owner_pos m).isLt + (ε * z) • vDom_pos m
               let q₁ := K₀[(owner_pos mp1).val]'(owner_pos mp1).isLt + (ε * z) • vDom_pos mp1
               let g₀ := Γ₀.getD (owner_pos m).val (0, 0) + (ε * z) • vTgt_pos m
               let g₁ := Γ₀.getD (owner_pos mp1).val (0, 0) + (ε * z) • vTgt_pos mp1
               Ψ_cap (mkCubePt ((1 - α) • q₀ + α • q₁) z) =
                 mkCubePt ((1 - α) • g₀ + α • g₁) (z₀_tgt + slope_tgt * z)) ∧
             (∀ z ∈ Set.Icc (-1 : ℝ) 0, ∀ m : Fin M_neg, ∀ α ∈ Set.Icc (0 : ℝ) 1,
               let mp1 : Fin M_neg :=
                 ⟨(m.val + 1) % M_neg, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
               let q₀ := K₀[(owner_neg m).val]'(owner_neg m).isLt + (-ε * z) • vDom_neg m
               let q₁ := K₀[(owner_neg mp1).val]'(owner_neg mp1).isLt + (-ε * z) • vDom_neg mp1
               let g₀ := Γ₀.getD (owner_neg m).val (0, 0) + (-ε * z) • vTgt_neg m
               let g₁ := Γ₀.getD (owner_neg mp1).val (0, 0) + (-ε * z) • vTgt_neg mp1
               Ψ_cap (mkCubePt ((1 - α) • q₀ + α • q₁) z) =
                 mkCubePt ((1 - α) • g₀ + α • g₁) (z₀_tgt + slope_tgt * z))) :=
by
  classical
  intro hPair2D K₀ Γ₀ ε₁
    M_pos owner_pos first_pos last_pos vDom_pos vTgt_pos ν_pos
    M_neg owner_neg first_neg last_neg vDom_neg vTgt_neg ν_neg
    hSimp_K0 hSimp_Γ0 hLen_K0Γ0 hwRay_K0 hK0_sq hWedge_pos hWedge_neg

  
  have hMk_0 : ∀ (p : ℝ × ℝ) (z : ℝ), (mkCubePt p z) 0 = p.1 := fun _ _ => rfl
  have hMk_1 : ∀ (p : ℝ × ℝ) (z : ℝ), (mkCubePt p z) 1 = p.2 := fun _ _ => rfl
  have hMk_2 : ∀ (p : ℝ × ℝ) (z : ℝ), (mkCubePt p z) 2 = z := fun _ _ => rfl
  have hMk_self : ∀ x : R3, mkCubePt (x 0, x 1) (x 2) = x := by
    intro x
    ext i
    fin_cases i <;> rfl
  have hMk_lin : ∀ (a b : ℝ) (p₁ p₂ : ℝ × ℝ) (z₁ z₂ : ℝ),
      a • mkCubePt p₁ z₁ + b • mkCubePt p₂ z₂ =
        mkCubePt (a • p₁ + b • p₂) (a * z₁ + b * z₂) := by
    intro a b p₁ p₂ z₁ z₂
    ext i
    fin_cases i <;> simp [mkCubePt, BraidClosure.mkR3, smul_eq_mul]
  have hMk_lin3 : ∀ (c₀ c₁ c₂ : ℝ) (p₀ p₁ p₂ : ℝ × ℝ) (z₀ z₁ z₂ : ℝ),
      c₀ • mkCubePt p₀ z₀ + c₁ • mkCubePt p₁ z₁ + c₂ • mkCubePt p₂ z₂ =
        mkCubePt (c₀ • p₀ + c₁ • p₁ + c₂ • p₂) (c₀ * z₀ + c₁ * z₁ + c₂ * z₂) := by
    intro c₀ c₁ c₂ p₀ p₁ p₂ z₀ z₁ z₂
    ext i
    fin_cases i <;> simp [mkCubePt, BraidClosure.mkR3, smul_eq_mul]
  have hRefl_0 : ∀ x : R3, (reflectZ x) 0 = x 0 := fun _ => rfl
  have hRefl_1 : ∀ x : R3, (reflectZ x) 1 = x 1 := fun _ => rfl
  have hRefl_2 : ∀ x : R3, (reflectZ x) 2 = -(x 2) := fun _ => rfl
  have hRefl_mk : ∀ (p : ℝ × ℝ) (z : ℝ), reflectZ (mkCubePt p z) = mkCubePt p (-z) := by
    intro p z
    ext i
    fin_cases i <;> rfl
  have hRefl_cube : ∀ x : R3, reflectZ x ∈ closedCube3 1 ↔ x ∈ closedCube3 1 := by
    intro x
    constructor <;> intro hx i
    · fin_cases i
      · exact hx 0
      · exact hx 1
      · have h2 := hx 2
        rwa [hRefl_2, abs_neg] at h2
    · fin_cases i
      · exact hx 0
      · exact hx 1
      · change |(reflectZ x) 2| ≤ 1
        rw [hRefl_2, abs_neg]
        exact hx 2
  have hCont_mk_z : ∀ t : ℝ, Continuous (fun p : ℝ × ℝ => mkCubePt p t) := by
    intro t
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> dsimp
    · exact continuous_fst
    · exact continuous_snd
    · exact continuous_const
  have hClosedCell : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
    intro H
    induction H with
    | nil =>
      have hEq : polyCellSet [] = Set.univ := by ext x; simp [polyCellSet]
      rw [hEq]
      exact isClosed_univ
    | cons p tl ih =>
      have hEq : polyCellSet (p :: tl) = {x : R3 | inner ℝ p.1 x ≤ p.2} ∩ polyCellSet tl := by
        ext x; simp [polyCellSet]
      rw [hEq]
      exact (isClosed_le (continuous_const.inner continuous_id) continuous_const).inter ih
  have hClosedPart : ∀ {X : Set R3} {L : List PolyCell3},
      IsPolyCellPartition X L → IsClosed X := by
    intro X L hP
    rw [hP.2.2]
    clear X hP
    induction L with
    | nil =>
      have hEq : {x : R3 | ∃ H ∈ ([] : List PolyCell3), x ∈ polyCellSet H} = ∅ := by
        ext x; simp
      rw [hEq]
      exact isClosed_empty
    | cons H₀ rest ih =>
      have hEq : {x : R3 | ∃ H ∈ (H₀ :: rest), x ∈ polyCellSet H} =
          polyCellSet H₀ ∪ {x : R3 | ∃ H ∈ rest, x ∈ polyCellSet H} := by
        ext x
        simp only [List.mem_cons, exists_eq_or_imp, Set.mem_union, Set.mem_ofPred_eq]
      rw [hEq]
      exact (hClosedCell H₀).union ih
  have hPartAppend : ∀ {X₁ X₂ : Set R3} {L₁ L₂ : List PolyCell3},
      IsPolyCellPartition X₁ L₁ →
      IsPolyCellPartition X₂ L₂ →
      Disjoint (interior X₁) (interior X₂) →
      IsPolyCellPartition (X₁ ∪ X₂) (L₁ ++ L₂) := by
    intro X₁ X₂ L₁ L₂ hP₁ hP₂ hDisj
    have hSub₁ : ∀ H ∈ L₁, polyCellSet H ⊆ X₁ := fun H hH x hx => by
      rw [hP₁.2.2]; exact ⟨H, hH, hx⟩
    have hSub₂ : ∀ H ∈ L₂, polyCellSet H ⊆ X₂ := fun H hH x hx => by
      rw [hP₂.2.2]; exact ⟨H, hH, hx⟩
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      rcases List.mem_append.mp hH with h1 | h2
      · exact hP₁.1 H h1
      · exact hP₂.1 H h2
    · intro i j hij
      by_cases hi : i.val < L₁.length
      · by_cases hj : j.val < L₁.length
        · have hij' : (⟨i.val, hi⟩ : Fin L₁.length) ≠ ⟨j.val, hj⟩ :=
            fun h => hij (Fin.ext (congrArg (fun u : Fin L₁.length => u.val) h))
          simpa [List.getElem_append_left hi, List.getElem_append_left hj] using
            hP₁.2.1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij'
        · have hj2 : j.val - L₁.length < L₂.length := by
            have hj_lt : j.val < L₁.length + L₂.length := by
              simpa [List.length_append] using j.isLt
            omega
          have h1 : interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)) ⊆ interior X₁ := by
            simpa [List.getElem_append_left hi] using
              interior_mono (hSub₁ (L₁[i.val]'hi) (List.getElem_mem _))
          have h2 : interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)) ⊆ interior X₂ := by
            have hge : L₁.length ≤ j.val := Nat.le_of_not_lt hj
            simpa [List.getElem_append_right hge] using
              interior_mono (hSub₂ (L₂[j.val - L₁.length]'hj2) (List.getElem_mem _))
          exact Disjoint.mono h1 h2 hDisj
      · have hi2 : i.val - L₁.length < L₂.length := by
          have hi_lt : i.val < L₁.length + L₂.length := by
            simpa [List.length_append] using i.isLt
          omega
        by_cases hj : j.val < L₁.length
        · have h1 : interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)) ⊆ interior X₂ := by
            have hge : L₁.length ≤ i.val := Nat.le_of_not_lt hi
            simpa [List.getElem_append_right hge] using
              interior_mono (hSub₂ (L₂[i.val - L₁.length]'hi2) (List.getElem_mem _))
          have h2 : interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)) ⊆ interior X₁ := by
            simpa [List.getElem_append_left hj] using
              interior_mono (hSub₁ (L₁[j.val]'hj) (List.getElem_mem _))
          exact Disjoint.mono h1 h2 hDisj.symm
        · have hj2 : j.val - L₁.length < L₂.length := by
            have hj_lt : j.val < L₁.length + L₂.length := by
              simpa [List.length_append] using j.isLt
            omega
          have hge_i : L₁.length ≤ i.val := Nat.le_of_not_lt hi
          have hge_j : L₁.length ≤ j.val := Nat.le_of_not_lt hj
          have hij' : (⟨i.val - L₁.length, hi2⟩ : Fin L₂.length) ≠ ⟨j.val - L₁.length, hj2⟩ := by
            intro h
            have hval : i.val - L₁.length = j.val - L₁.length :=
              congrArg (fun u : Fin L₂.length => u.val) h
            exact hij (Fin.ext (by omega))
          simpa [List.getElem_append_right hge_i, List.getElem_append_right hge_j] using
            hP₂.2.1 ⟨i.val - L₁.length, hi2⟩ ⟨j.val - L₁.length, hj2⟩ hij'
    · ext x
      rw [Set.mem_union, hP₁.2.2, hP₂.2.2]
      simp only [Set.mem_setOf_eq, List.mem_append, or_and_right, exists_or]

  
  obtain ⟨hTetBary, hSlabI, hSlabII, hSlabIII, hTrapSeam, hReflPull⟩ :=
    tet3_slab_bary_and_trapezoid_seam
  obtain ⟨hZeroCollapse, hSubdivInv, hMeshConf⟩ :=
    indexed_tri_mesh_winding_conforming

  
  obtain ⟨σ₂, centStart, intDom, intTgt, idxTris, φ₀, φ₀_inv, hPair0⟩ :=
    hPair2D K₀ Γ₀ hSimp_K0 hSimp_Γ0 hLen_K0Γ0 hwRay_K0
  have hPair0_wit : IsPairedPolyWitness K₀ Γ₀ σ₂ centStart intDom intTgt idxTris φ₀ φ₀_inv :=
    hPair0
  rcases hPair0_wit with ⟨hσ₂_cases, _hcent_lt, _hintTgt_len, _hidx_ne, _hidx_nodup,
    _hidx_bounds, hConf_dom0, hDet_tgt0, _hPW_tgt0, _hInter0, _hInj_V0dom, _hInj_V0tgt,
    hCov_dom0, _hCov_tgt0, _hBdry0, _hIntChord0, hFanInt_ex, hFanBdry_ex,
    _hCont_φ0, _hCont_φ0inv, hMaps_φ0, _hMaps_φ0inv, hLeft_φ0, _hRight_φ0, hBary_φ0, _hEdge_φ0⟩
  let fanIntV : Fin centStart → List ℕ := fun w => Classical.choose (hFanInt_ex w.val w.isLt)
  let fanIntC : Fin centStart → List ℕ := fun w =>
    Classical.choose (Classical.choose_spec (hFanInt_ex w.val w.isLt))
  have hFanInt : ∀ w : Fin centStart,
      let fanV := fanIntV w
      let fanC := fanIntC w
      ∃ hlen : fanV.length = fanC.length,
        3 ≤ fanC.length ∧ fanV.Nodup ∧ fanC.Nodup ∧
        ∀ c a b : ℕ, ((c, a, b) ∈ idxTris ∧ (a = w.val ∨ b = w.val)) ↔
          ∃ j : Fin fanC.length,
            let x := fanV[j.val]'(Nat.lt_of_lt_of_eq j.isLt hlen.symm)
            let y := fanV[(j.val + 1) % fanC.length]'(Nat.lt_of_lt_of_eq
              (Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) hlen.symm)
            let cj := fanC[j.val]'j.isLt
            (c = cj ∧ a = w.val ∧ b = x) ∨ (c = cj ∧ a = y ∧ b = w.val) :=
    fun w => Classical.choose_spec (Classical.choose_spec (hFanInt_ex w.val w.isLt))
  let fanBdryV : Fin K₀.length → List ℕ := fun k => Classical.choose (hFanBdry_ex k)
  let fanBdryC : Fin K₀.length → List ℕ := fun k =>
    Classical.choose (Classical.choose_spec (hFanBdry_ex k))
  have hFanBdry : ∀ k : Fin K₀.length,
      let R := intDom.length
      let M := K₀.length
      let fanV := fanBdryV k
      let fanC := fanBdryC k
      ∃ hlen : fanV.length = fanC.length + 1,
        1 ≤ fanC.length ∧ fanV.Nodup ∧ fanC.Nodup ∧
        fanV[0]'(Nat.lt_of_lt_of_eq (Nat.zero_lt_succ _) hlen.symm) =
          R + (k.val + 1) % M ∧
        fanV[fanC.length]'(Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) hlen.symm) =
          R + (k.val + M - 1) % M ∧
        ∀ c a b : ℕ, ((c, a, b) ∈ idxTris ∧ (a = R + k.val ∨ b = R + k.val)) ↔
          ∃ j : Fin fanC.length,
            let x := fanV[j.val]'(Nat.lt_of_lt_of_eq (Nat.lt_succ_of_lt j.isLt) hlen.symm)
            let y := fanV[j.val + 1]'(Nat.lt_of_lt_of_eq (Nat.succ_lt_succ j.isLt) hlen.symm)
            let cj := fanC[j.val]'j.isLt
            (c = cj ∧ a = R + k.val ∧ b = x) ∨ (c = cj ∧ a = y ∧ b = R + k.val) :=
    fun k => Classical.choose_spec (Classical.choose_spec (hFanBdry_ex k))

  
  have hTriHull_iff : ∀ (A B C p : ℝ × ℝ),
      p ∈ triHull2D (A, B, C) ↔
        ∃ c₀ c₁ c₂ : ℝ, 0 ≤ c₀ ∧ 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ c₀ + c₁ + c₂ = 1 ∧
          p = c₀ • A + c₁ • B + c₂ • C := by
    intro A B C p
    constructor
    · intro hp
      let S : Set (ℝ × ℝ) := {q | ∃ c₀ c₁ c₂ : ℝ,
        0 ≤ c₀ ∧ 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ c₀ + c₁ + c₂ = 1 ∧ q = c₀ • A + c₁ • B + c₂ • C}
      have hSub : ({A, B, C} : Set (ℝ × ℝ)) ⊆ S := by
        rintro q (rfl | rfl | rfl)
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      have hConvS : Convex ℝ S := by
        rintro x ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, ha, rfl⟩
               y ⟨b₀, b₁, b₂, hb₀, hb₁, hb₂, hb, rfl⟩ u v hu hv huv
        refine ⟨u * a₀ + v * b₀, u * a₁ + v * b₁, u * a₂ + v * b₂,
          by positivity, by positivity, by positivity, by nlinarith, ?_⟩
        ext <;>
          simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;>
          ring
      exact convexHull_min hSub hConvS hp
    · rintro ⟨c₀, c₁, c₂, hc₀, hc₁, hc₂, hsum, rfl⟩
      have hA : A ∈ triHull2D (A, B, C) := subset_convexHull ℝ _ (by simp)
      have hB : B ∈ triHull2D (A, B, C) := subset_convexHull ℝ _ (by simp)
      have hC : C ∈ triHull2D (A, B, C) := subset_convexHull ℝ _ (by simp)
      have hConv := convex_convexHull ℝ ({A, B, C} : Set (ℝ × ℝ))
      by_cases h12 : c₁ + c₂ = 0
      · have hc₁0 : c₁ = 0 := by linarith
        have hc₂0 : c₂ = 0 := by linarith
        have hc₀1 : c₀ = 1 := by linarith
        rw [hc₀1, hc₁0, hc₂0, one_smul, zero_smul, zero_smul, add_zero, add_zero]
        exact hA
      · have h12_pos : 0 < c₁ + c₂ := lt_of_le_of_ne (by linarith) (Ne.symm h12)
        let M := (c₁ / (c₁ + c₂)) • B + (c₂ / (c₁ + c₂)) • C
        have hM : M ∈ triHull2D (A, B, C) :=
          hConv hB hC (div_nonneg hc₁ (le_of_lt h12_pos))
            (div_nonneg hc₂ (le_of_lt h12_pos)) (by field_simp)
        have hEqM : c₀ • A + c₁ • B + c₂ • C = c₀ • A + (c₁ + c₂) • M := by
          dsimp only [M]
          ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;>
            field_simp <;> ring
        rw [hEqM]
        exact hConv hA hM hc₀ (le_of_lt h12_pos) (by linarith)

  have hSegAvoid : ∀ (p₀ : ℝ × ℝ) (ρ : ℝ), 0 < ρ →
      ∀ (segs : List ((ℝ × ℝ) × (ℝ × ℝ))),
        ∃ p : ℝ × ℝ, dist p p₀ < ρ ∧ ∀ e ∈ segs, p ∉ segment ℝ e.1 e.2 := by
    intro p₀ ρ hρ segs
    let lineOf : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × ℝ := fun e =>
      if e.1 = e.2 then ((0, 1), e.1.2)
      else ((-(e.2.2 - e.1.2), e.2.1 - e.1.1), -(e.2.2 - e.1.2) * e.1.1 + (e.2.1 - e.1.1) * e.1.2)
    have hSegOnLine : ∀ e : (ℝ × ℝ) × (ℝ × ℝ),
        ((lineOf e).1.1 ≠ 0 ∨ (lineOf e).1.2 ≠ 0) ∧
        ∀ q ∈ segment ℝ e.1 e.2,
          (lineOf e).1.1 * q.1 + (lineOf e).1.2 * q.2 = (lineOf e).2 := by
      intro e
      by_cases hEq : e.1 = e.2
      · simp only [lineOf, hEq, ↓reduceIte]
        refine ⟨Or.inr one_ne_zero, ?_⟩
        rintro q ⟨u, v, _, _, huv, rfl⟩
        simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
        calc 0 * (u * e.2.1 + v * e.2.1) + 1 * (u * e.2.2 + v * e.2.2)
            = (u + v) * e.2.2 := by ring
          _ = e.2.2 := by rw [huv, one_mul]
      · simp only [lineOf, hEq, ↓reduceIte]
        refine ⟨?_, ?_⟩
        · by_contra hBoth
          apply hEq
          ext <;> linarith [not_or.mp hBoth |>.1 |> not_ne_iff.mp,
                            not_or.mp hBoth |>.2 |> not_ne_iff.mp]
        · rintro q ⟨u, v, _, _, huv, rfl⟩
          simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
          have hu : u = 1 - v := by linarith
          rw [hu]
          ring
    let lines := segs.map lineOf
    let badTheta : Finset ℝ := (lines.toFinset).image (fun l => -l.1.1 / l.1.2)
    let candTheta : Finset ℝ := (Finset.range (lines.length + 1)).image (fun k : ℕ => (k : ℝ))
    have hCardTheta : badTheta.card < candTheta.card := by
      have h1 : badTheta.card ≤ lines.length :=
        le_trans Finset.card_image_le (List.toFinset_card_le lines)
      have h2 : candTheta.card = lines.length + 1 := by
        rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      omega
    obtain ⟨θ, _, hθ_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hCardTheta
    have hSlopeNe : ∀ l ∈ lines, l.1.1 + l.1.2 * θ ≠ 0 := by
      intro l hl hZero
      by_cases hl2 : l.1.2 = 0
      · rw [hl2, zero_mul, add_zero] at hZero
        rcases List.mem_map.mp hl with ⟨e, _, rfl⟩
        rcases (hSegOnLine e).1 with h1 | h2
        · exact h1 hZero
        · exact h2 hl2
      · apply hθ_not
        refine Finset.mem_image.mpr ⟨l, List.mem_toFinset.mpr hl, ?_⟩
        rw [div_eq_iff hl2]
        linarith
    let r_max : ℝ := ρ / (2 * (1 + |θ|))
    have hrmax_pos : 0 < r_max := div_pos hρ (by positivity)
    let badS : Finset ℝ := (lines.toFinset).image
      (fun l => (l.2 - (l.1.1 * p₀.1 + l.1.2 * p₀.2)) / (l.1.1 + l.1.2 * θ))
    let candS : Finset ℝ := (Finset.range (lines.length + 1)).image
      (fun k : ℕ => ((k : ℝ) + 1) / ((lines.length : ℝ) + 2) * r_max)
    have hInjS : Function.Injective
        (fun k : ℕ => ((k : ℝ) + 1) / ((lines.length : ℝ) + 2) * r_max) := by
      intro a b hab
      have hden : ((lines.length : ℝ) + 2) ≠ 0 := by positivity
      have h1 : ((a : ℝ) + 1) / ((lines.length : ℝ) + 2) =
          ((b : ℝ) + 1) / ((lines.length : ℝ) + 2) := mul_right_cancel₀ (ne_of_gt hrmax_pos) hab
      have h2 : (a : ℝ) + 1 = (b : ℝ) + 1 := (div_left_inj' hden).mp h1
      have h3 : (a : ℝ) = (b : ℝ) := by linarith
      exact Nat.cast_injective h3
    have hCardS : badS.card < candS.card := by
      have h1 : badS.card ≤ lines.length :=
        le_trans Finset.card_image_le (List.toFinset_card_le lines)
      have h2 : candS.card = lines.length + 1 := by
        rw [Finset.card_image_of_injective _ hInjS, Finset.card_range]
      omega
    obtain ⟨s, hs_mem, hs_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hCardS
    rcases Finset.mem_image.mp hs_mem with ⟨k, hk_mem, rfl⟩
    have hk_lt : k < lines.length + 1 := Finset.mem_range.mp hk_mem
    have hfrac_pos : 0 < ((k : ℝ) + 1) / ((lines.length : ℝ) + 2) := by positivity
    have hfrac_le1 : ((k : ℝ) + 1) / ((lines.length : ℝ) + 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hk_le : (k : ℝ) ≤ (lines.length : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp hk_lt
      linarith
    let s₀ : ℝ := ((k : ℝ) + 1) / ((lines.length : ℝ) + 2) * r_max
    have hs₀_pos : 0 < s₀ := mul_pos hfrac_pos hrmax_pos
    have hs₀_le : s₀ ≤ r_max := by nlinarith
    refine ⟨p₀ + s₀ • ((1 : ℝ), θ), ?_, ?_⟩
    · rw [dist_eq_norm, add_sub_cancel_left, Prod.norm_def]
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one, Real.norm_eq_abs]
      have habs_s : |s₀| = s₀ := abs_of_pos hs₀_pos
      have h1 : |s₀| ≤ s₀ * (1 + |θ|) := by rw [habs_s]; nlinarith [abs_nonneg θ]
      have h2 : |s₀ * θ| ≤ s₀ * (1 + |θ|) := by rw [abs_mul, habs_s]; nlinarith [abs_nonneg θ]
      have hmax : max (|s₀|) (|s₀ * θ|) ≤ r_max * (1 + |θ|) :=
        le_trans (max_le h1 h2) (mul_le_mul_of_nonneg_right hs₀_le (by positivity))
      have hr_eq : r_max * (1 + |θ|) = ρ / 2 := by dsimp only [r_max]; field_simp
      linarith
    · intro e he hp_seg
      have hl_mem : lineOf e ∈ lines := List.mem_map_of_mem he
      have hOn := (hSegOnLine e).2 _ hp_seg
      apply hs_not
      refine Finset.mem_image.mpr ⟨lineOf e, List.mem_toFinset.mpr hl_mem, ?_⟩
      have hNe := hSlopeNe (lineOf e) hl_mem
      rw [div_eq_iff hNe]
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul, mul_one] at hOn
      dsimp only [s₀] at hOn
      linarith

  have hBaryTransfer : ∀ {K : ℕ} (V₁ V₂ : Fin K → ℝ × ℝ)
      (tris : List (Fin K × Fin K × Fin K)),
      (∀ τ ∈ tris, det2D (V₁ τ.2.1 - V₁ τ.1) (V₁ τ.2.2 - V₁ τ.1) ≠ 0) →
      (∀ τ₁ ∈ tris, ∀ τ₂ ∈ tris,
        triHull2D (V₁ τ₁.1, V₁ τ₁.2.1, V₁ τ₁.2.2) ∩
          triHull2D (V₁ τ₂.1, V₁ τ₂.2.1, V₁ τ₂.2.2) =
        convexHull ℝ (V₁ '' (({τ₁.1, τ₁.2.1, τ₁.2.2} : Set (Fin K)) ∩ {τ₂.1, τ₂.2.1, τ₂.2.2}))) →
      ∀ {τ₁ τ₂ : Fin K × Fin K × Fin K}, τ₁ ∈ tris → τ₂ ∈ tris →
      ∀ {α₀ α₁ α₂ β₀ β₁ β₂ : ℝ},
        0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
        0 ≤ β₀ → 0 ≤ β₁ → 0 ≤ β₂ → β₀ + β₁ + β₂ = 1 →
        α₀ • V₁ τ₁.1 + α₁ • V₁ τ₁.2.1 + α₂ • V₁ τ₁.2.2 =
          β₀ • V₁ τ₂.1 + β₁ • V₁ τ₂.2.1 + β₂ • V₁ τ₂.2.2 →
        α₀ • V₂ τ₁.1 + α₁ • V₂ τ₁.2.1 + α₂ • V₂ τ₁.2.2 =
          β₀ • V₂ τ₂.1 + β₁ • V₂ τ₂.2.1 + β₂ • V₂ τ₂.2.2 := by
    intro K V₁ V₂ tris hDet hInter τ₁ τ₂ hτ₁ hτ₂
      α₀ α₁ α₂ β₀ β₁ β₂ hα₀ hα₁ hα₂ hα hβ₀ hβ₁ hβ₂ hβ hEq
    let gOf : (Fin K × Fin K × Fin K) → ℝ × ℝ → ℝ × ℝ := fun τ q =>
      let A := V₁ τ.1; let B := V₁ τ.2.1; let C := V₁ τ.2.2
      let D := det2D (B - A) (C - A)
      let b₁ := det2D (q - A) (C - A) / D
      let b₂ := det2D (B - A) (q - A) / D
      let b₀ := 1 - b₁ - b₂
      b₀ • V₂ τ.1 + b₁ • V₂ τ.2.1 + b₂ • V₂ τ.2.2
    have hgEval : ∀ {τ : Fin K × Fin K × Fin K}, τ ∈ tris →
        ∀ (c₀ c₁ c₂ : ℝ), c₀ + c₁ + c₂ = 1 →
        gOf τ (c₀ • V₁ τ.1 + c₁ • V₁ τ.2.1 + c₂ • V₁ τ.2.2) =
          c₀ • V₂ τ.1 + c₁ • V₂ τ.2.1 + c₂ • V₂ τ.2.2 := by
      intro τ hτ c₀ c₁ c₂ hsum
      let A := V₁ τ.1; let B := V₁ τ.2.1; let C := V₁ τ.2.2
      let D := det2D (B - A) (C - A)
      have hD : D ≠ 0 := hDet τ hτ
      have hc₀ : c₀ = 1 - c₁ - c₂ := by linarith
      let q := c₀ • A + c₁ • B + c₂ • C
      have hn1 : det2D (q - A) (C - A) = c₁ * D := by
        dsimp only [q, A, B, C, D, det2D]
        rw [hc₀]
        simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
          Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
        ring
      have hn2 : det2D (B - A) (q - A) = c₂ * D := by
        dsimp only [q, A, B, C, D, det2D]
        rw [hc₀]
        simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
          Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
        ring
      change (1 - det2D (q - A) (C - A) / D - det2D (B - A) (q - A) / D) • V₂ τ.1 +
          (det2D (q - A) (C - A) / D) • V₂ τ.2.1 +
          (det2D (B - A) (q - A) / D) • V₂ τ.2.2 =
        c₀ • V₂ τ.1 + c₁ • V₂ τ.2.1 + c₂ • V₂ τ.2.2
      rw [hn1, hn2, mul_div_cancel_right₀ c₁ hD, mul_div_cancel_right₀ c₂ hD, ← hc₀]
    have hgAff : ∀ (τ : Fin K × Fin K × Fin K) (x y : ℝ × ℝ) (u v : ℝ),
        u + v = 1 → gOf τ (u • x + v • y) = u • gOf τ x + v • gOf τ y := by
      intro τ x y u v huv
      have hu : u = 1 - v := by linarith
      dsimp only [gOf, det2D, div_eq_mul_inv]
      rw [hu]
      ext <;>
        simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
          Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;> ring
    let E : Set (ℝ × ℝ) := {q : ℝ × ℝ | gOf τ₁ q = gOf τ₂ q}
    have hConvE : Convex ℝ E := by
      intro x hx y hy u v _ _ huv
      change gOf τ₁ (u • x + v • y) = gOf τ₂ (u • x + v • y)
      rw [hgAff τ₁ x y u v huv, hgAff τ₂ x y u v huv, hx, hy]
    have hSubE : V₁ '' (({τ₁.1, τ₁.2.1, τ₁.2.2} : Set (Fin K)) ∩ {τ₂.1, τ₂.2.1, τ₂.2.2}) ⊆ E := by
      rintro _ ⟨w, ⟨hw₁, hw₂⟩, rfl⟩
      have h1 : gOf τ₁ (V₁ w) = V₂ w := by
        rcases hw₁ with rfl | rfl | rfl
        · simpa using hgEval hτ₁ 1 0 0 (by norm_num)
        · simpa using hgEval hτ₁ 0 1 0 (by norm_num)
        · simpa using hgEval hτ₁ 0 0 1 (by norm_num)
      have h2 : gOf τ₂ (V₁ w) = V₂ w := by
        rcases hw₂ with rfl | rfl | rfl
        · simpa using hgEval hτ₂ 1 0 0 (by norm_num)
        · simpa using hgEval hτ₂ 0 1 0 (by norm_num)
        · simpa using hgEval hτ₂ 0 0 1 (by norm_num)
      exact h1.trans h2.symm
    let p := α₀ • V₁ τ₁.1 + α₁ • V₁ τ₁.2.1 + α₂ • V₁ τ₁.2.2
    have hp₁ : p ∈ triHull2D (V₁ τ₁.1, V₁ τ₁.2.1, V₁ τ₁.2.2) :=
      (hTriHull_iff _ _ _ p).mpr ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hα, rfl⟩
    have hp₂ : p ∈ triHull2D (V₁ τ₂.1, V₁ τ₂.2.1, V₁ τ₂.2.2) :=
      (hTriHull_iff _ _ _ p).mpr ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβ, hEq⟩
    have hp_inter : p ∈ convexHull ℝ
        (V₁ '' (({τ₁.1, τ₁.2.1, τ₁.2.2} : Set (Fin K)) ∩ {τ₂.1, τ₂.2.1, τ₂.2.2})) := by
      rw [← hInter τ₁ hτ₁ τ₂ hτ₂]
      exact ⟨hp₁, hp₂⟩
    have hpE : gOf τ₁ p = gOf τ₂ p := convexHull_min hSubE hConvE hp_inter
    calc α₀ • V₂ τ₁.1 + α₁ • V₂ τ₁.2.1 + α₂ • V₂ τ₁.2.2
        = gOf τ₁ p := (hgEval hτ₁ α₀ α₁ α₂ hα).symm
      _ = gOf τ₂ (β₀ • V₁ τ₂.1 + β₁ • V₁ τ₂.2.1 + β₂ • V₁ τ₂.2.2) := by
            dsimp only [p] at hpE
            rw [hpE, hEq]
      _ = β₀ • V₂ τ₂.1 + β₁ • V₂ τ₂.2.1 + β₂ • V₂ τ₂.2.2 :=
            hgEval hτ₂ β₀ β₁ β₂ hβ

  have hFlatMapDisj : ∀ {α β : Type} (L : List α) (f : α → List β),
      (L.flatMap f).Nodup →
      ∀ {i j : Fin L.length}, i ≠ j →
      ∀ {e : β}, e ∈ f (L[i.val]'i.isLt) → e ∈ f (L[j.val]'j.isLt) → False := by
    intro α β L f hNodup i j hij e hei hej
    have hAux : ∀ (M : List α), (M.flatMap f).Nodup →
        ∀ (a b : ℕ) (ha : a < M.length) (hb : b < M.length), a ≠ b →
        ∀ x : β, x ∈ f (M[a]'ha) → x ∉ f (M[b]'hb) := by
      intro M
      induction M with
      | nil => intro _ _ _ ha; exact absurd ha (Nat.not_lt_zero _)
      | cons hd tl ih =>
        intro hN a b ha hb hab x hxa hxb
        rw [List.flatMap_cons, List.nodup_append] at hN
        rcases hN with ⟨_, hN_tl, hDisj⟩
        cases a with
        | zero =>
          cases b with
          | zero => exact hab rfl
          | succ b' =>
            have hb' : b' < tl.length := Nat.lt_of_succ_lt_succ hb
            exact hDisj x hxa x
              (List.mem_flatMap.mpr ⟨tl[b']'hb', List.getElem_mem _, hxb⟩) rfl
        | succ a' =>
          cases b with
          | zero =>
            have ha' : a' < tl.length := Nat.lt_of_succ_lt_succ ha
            exact hDisj x hxb x
              (List.mem_flatMap.mpr ⟨tl[a']'ha', List.getElem_mem _, hxa⟩) rfl
          | succ b' =>
            exact ih hN_tl a' b' (Nat.lt_of_succ_lt_succ ha) (Nat.lt_of_succ_lt_succ hb)
              (fun h => hab (congrArg Nat.succ h)) x hxa hxb
    exact hAux L hNodup i.val j.val i.isLt j.isLt (fun h => hij (Fin.ext h)) e hei hej

  have hSubdivLenEq : ∀ (Q₁ Q₂ : List (ℝ × ℝ)) (subPts : ℕ → List ℝ),
      Q₁.length = Q₂.length →
      (subdivPoly2D Q₁ subPts).length = (subdivPoly2D Q₂ subPts).length := by
    intro Q₁ Q₂ subPts hLenEq
    have hOne : ∀ Q : List (ℝ × ℝ),
        (subdivPoly2D Q subPts).length =
          ((List.range Q.length).map (fun m => 1 + (subPts m).length)).sum := by
      intro Q
      unfold subdivPoly2D
      rw [List.length_flatMap]
      congr 1
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp [Nat.add_comm]
    rw [hOne Q₁, hOne Q₂, hLenEq]

  have hPocketSigmaEq : ∀ (Pk Pk' : List (ℝ × ℝ))
      (σ_k : ℤ) (cs_k : ℕ) (iDom_k iTgt_k : List (ℝ × ℝ))
      (tris_k : List (ℕ × ℕ × ℕ)) (φ_k φ_inv_k : ℝ × ℝ → ℝ × ℝ) (y_star : ℝ × ℝ),
      IsSimplePoly2D Pk' →
      Pk.length = Pk'.length →
      y_star ∉ polyEdgeSet2D Pk' →
      wRay Pk' y_star = σ₂ →
      IsPairedPolyWitness Pk Pk' σ_k cs_k iDom_k iTgt_k tris_k φ_k φ_inv_k →
      σ_k = σ₂ := by
    intro Pk Pk' σ_k cs_k iDom_k iTgt_k tris_k φ_k φ_inv_k y_star
      hSimp' hLenP hy_not hy_w hWit
    obtain ⟨ε_k, mTris, hTriData, _⟩ :=
      meisters_polygon_triangulation_and_parabola_homeo w_ray_engine_and_triangle Pk' hSimp'
    have hσ₂_ne0 : σ₂ ≠ 0 := by rcases hσ₂_cases with rfl | rfl <;> decide
    have hε_eq : ε_k = σ₂ := by
      rcases (hTriData.2.2.2.2.1 y_star hy_not).2 with h0 | hε
      · rw [hy_w] at h0; exact absurd h0 hσ₂_ne0
      · rw [hy_w] at hε; exact hε.symm
    have hwRay_off : ∀ q : ℝ × ℝ, q ∉ polyEdgeSet2D Pk' →
        wRay Pk' q = 0 ∨ wRay Pk' q = σ₂ := by
      intro q hq
      simpa only [hε_eq] using (hTriData.2.2.2.2.1 q hq).2
    have h3' : 3 ≤ Pk'.length := hSimp'.1
    have h3 : 3 ≤ Pk.length := by omega
    rcases hWit with ⟨hσk_cases, _, hiTgt_len, _, _, _, _, hDet_tk, _, _, _, _, _,
      hCov_tk, hBdry_k, _, _, _, _, _, _, _, _, _, _, _⟩
    let k0_dom : Fin Pk.length := ⟨0, by omega⟩
    let k0_tgt : Fin Pk'.length := ⟨0, by omega⟩
    have hmod_dom : (0 + 1) % Pk.length = 1 := Nat.mod_eq_of_lt (by omega)
    have hmod_tgt : (0 + 1) % Pk'.length = 1 := Nat.mod_eq_of_lt (by omega)
    obtain ⟨c₀, hc₀_mem, _⟩ := (hBdry_k k0_dom).1
    let R_k := iDom_k.length
    let t₀ : ℕ × ℕ × ℕ := (c₀, R_k + 0, R_k + (0 + 1) % Pk.length)
    have ht₀_mem : t₀ ∈ tris_k := hc₀_mem
    let u₀ := evalIdxTri2D iTgt_k Pk' t₀
    have hu₀_mem : u₀ ∈ tris_k.map (evalIdxTri2D iTgt_k Pk') :=
      List.mem_map_of_mem ht₀_mem
    have hDet0 : 0 < (σ_k : ℝ) * det2D (u₀.2.1 - u₀.1) (u₀.2.2 - u₀.1) :=
      hDet_tk u₀ hu₀_mem
    have hSub_u0 : triHull2D u₀ ⊆ jordanDisk2D Pk' := by
      intro q hq
      rw [← hCov_tk]
      exact Set.mem_iUnion₂.mpr ⟨u₀, hu₀_mem, hq⟩
    let C' := u₀.1
    let A' := Pk'[0]'(by omega)
    let B' := Pk'[1]'(by omega)
    have hu0_21 : u₀.2.1 = A' := by
      dsimp only [u₀, t₀, evalIdxTri2D, evalIdxVert2D]
      have hnot : ¬ (R_k + 0 < iTgt_k.length) := by omega
      have hsub : R_k + 0 - iTgt_k.length = 0 := by omega
      simp only [hnot, ↓reduceIte, hsub, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : 0 < Pk'.length), Option.getD_some]
      rfl
    have hu0_22 : u₀.2.2 = B' := by
      dsimp only [u₀, t₀, evalIdxTri2D, evalIdxVert2D]
      rw [hmod_dom]
      have hnot : ¬ (R_k + 1 < iTgt_k.length) := by omega
      have hsub : R_k + 1 - iTgt_k.length = 1 := by omega
      simp only [hnot, ↓reduceIte, hsub, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : 1 < Pk'.length), Option.getD_some]
      rfl
    have hu0_eq : u₀ = (C', A', B') := Prod.ext rfl (Prod.ext hu0_21 hu0_22)
    have hAB_ne : A' ≠ B' := by
      have hne := hSimp'.2.1 k0_tgt
      simpa only [k0_tgt, hmod_tgt] using hne
    have hNorm_pos : 0 < (B'.1 - A'.1) ^ 2 + (B'.2 - A'.2) ^ 2 := by
      by_contra hle
      have hsq1 : 0 ≤ (B'.1 - A'.1) ^ 2 := sq_nonneg _
      have hsq2 : 0 ≤ (B'.2 - A'.2) ^ 2 := sq_nonneg _
      have hz1 : (B'.1 - A'.1) ^ 2 = 0 := by linarith
      have hz2 : (B'.2 - A'.2) ^ 2 = 0 := by linarith
      apply hAB_ne
      ext
      · linarith [sq_eq_zero_iff.mp hz1]
      · linarith [sq_eq_zero_iff.mp hz2]
    let mid : ℝ × ℝ := (1 / 2 : ℝ) • A' + (1 / 2 : ℝ) • B'
    let nL : ℝ × ℝ := (-(B'.2 - A'.2), B'.1 - A'.1)
    obtain ⟨δ₀, hδ₀_pos, hJump⟩ := w_ray_engine_and_triangle.2.2.2.1 Pk' hSimp' k0_tgt
    have hJump' : ∀ δ : ℝ, 0 < δ → δ < δ₀ →
        mid + δ • nL ∉ polyEdgeSet2D Pk' ∧
        mid - δ • nL ∉ polyEdgeSet2D Pk' ∧
        wRay Pk' (mid + δ • nL) - wRay Pk' (mid - δ • nL) = 1 := by
      intro δ hδ1 hδ2
      have hB_idx : Pk'[(k0_tgt.val + 1) % Pk'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k0_tgt.isLt)) = B' := by
        congr 1
      simpa only [mid, nL, A', hB_idx] using hJump δ hδ1 hδ2
    let D_c := det2D (B' - A') (C' - mid)
    have hDc_eq : D_c = det2D (A' - C') (B' - C') := by
      dsimp only [D_c, mid, det2D]
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
      ring
    rw [hu0_eq, ← hDc_eq] at hDet0
    have hDc_ne : D_c ≠ 0 := fun h0 => by rw [h0, mul_zero] at hDet0; exact lt_irrefl 0 hDet0
    have hσk_sq : (σ_k : ℝ) * (σ_k : ℝ) = 1 := by
      rcases hσk_cases with rfl | rfl <;> norm_num
    let c₁ : ℝ := det2D ((σ_k : ℝ) • nL) (C' - mid) / D_c
    let c₂ : ℝ := det2D (B' - A') ((σ_k : ℝ) • nL) / D_c
    have hc₂_pos : 0 < c₂ := by
      have hnum : det2D (B' - A') ((σ_k : ℝ) • nL) =
          (σ_k : ℝ) * ((B'.1 - A'.1) ^ 2 + (B'.2 - A'.2) ^ 2) := by
        dsimp only [nL, det2D]
        simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
        ring
      have hcd : c₂ = ((B'.1 - A'.1) ^ 2 + (B'.2 - A'.2) ^ 2) / ((σ_k : ℝ) * D_c) := by
        dsimp only [c₂]
        rw [hnum]
        rcases hσk_cases with rfl | rfl <;> push_cast <;> field_simp [hDc_ne] <;> ring
      rw [hcd]
      exact div_pos hNorm_pos hDet0
    let δ : ℝ := min (δ₀ / 2) (1 / (4 * (|c₁| + c₂ + 1)))
    have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (div_pos one_pos (by positivity))
    have hδ_lt0 : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀_pos)
    have hδ_small : δ * (|c₁| + c₂ + 1) ≤ 1 / 4 := by
      have hle : δ ≤ 1 / (4 * (|c₁| + c₂ + 1)) := min_le_right _ _
      have hpos : 0 < |c₁| + c₂ + 1 := by positivity
      calc δ * (|c₁| + c₂ + 1)
          ≤ (1 / (4 * (|c₁| + c₂ + 1))) * (|c₁| + c₂ + 1) :=
            mul_le_mul_of_nonneg_right hle (le_of_lt hpos)
        _ = 1 / 4 := by field_simp [ne_of_gt hpos]
    let wC : ℝ := δ * c₂
    let wA : ℝ := (1 - δ * c₂) / 2 - δ * c₁
    let wB : ℝ := (1 - δ * c₂) / 2 + δ * c₁
    have hwC_nn : 0 ≤ wC := mul_nonneg (le_of_lt hδ_pos) (le_of_lt hc₂_pos)
    have hδc1 : |δ * c₁| ≤ δ * |c₁| := by rw [abs_mul, abs_of_pos hδ_pos]
    have hwA_nn : 0 ≤ wA := by
      dsimp only [wA]
      linarith [(abs_le.mp hδc1).2, abs_nonneg c₁, hc₂_pos, hδ_pos, hδ_small]
    have hwB_nn : 0 ≤ wB := by
      dsimp only [wB]
      linarith [(abs_le.mp hδc1).1, abs_nonneg c₁, hc₂_pos, hδ_pos, hδ_small]
    have hw_sum : wC + wA + wB = 1 := by dsimp only [wC, wA, wB]; ring
    let q_δ : ℝ × ℝ := mid + ((σ_k : ℝ) * δ) • nL
    have hq_eq : q_δ = wC • C' + wA • A' + wB • B' := by
      dsimp only [q_δ, wC, wA, wB, c₁, c₂]
      ext <;>
        simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
          Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;>
        field_simp [hDc_ne] <;>
        dsimp only [D_c, mid, nL, det2D] <;>
        simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
          Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;>
        ring
    have hq_in_disk : q_δ ∈ jordanDisk2D Pk' := by
      apply hSub_u0
      rw [hu0_eq, hTriHull_iff]
      exact ⟨wC, wA, wB, hwC_nn, hwA_nn, hwB_nn, hw_sum, hq_eq⟩
    obtain ⟨hNotP, hNotM, hwDiff⟩ := hJump' δ hδ_pos hδ_lt0
    have hp_cases := hwRay_off (mid + δ • nL) hNotP
    have hm_cases := hwRay_off (mid - δ • nL) hNotM
    by_contra hne_σ
    rcases hσ₂_cases with rfl | rfl
    · have hσk_neg : σ_k = -1 := by rcases hσk_cases with rfl | rfl; exact absurd rfl hne_σ; rfl
      have hq_minus : q_δ = mid - δ • nL := by
        dsimp only [q_δ]
        rw [hσk_neg]
        ext <;> simp [sub_eq_add_neg]
      rw [hq_minus] at hq_in_disk
      have hw_zero : wRay Pk' (mid - δ • nL) = 0 := by omega
      rcases hq_in_disk with hEdge | ⟨_, hw_ne⟩
      · exact hNotM hEdge
      · exact hw_ne hw_zero
    · have hσk_pos : σ_k = 1 := by rcases hσk_cases with rfl | rfl; rfl; exact absurd rfl hne_σ
      have hq_plus : q_δ = mid + δ • nL := by
        dsimp only [q_δ]
        rw [hσk_pos]
        ext <;> simp
      rw [hq_plus] at hq_in_disk
      have hw_zero : wRay Pk' (mid + δ • nL) = 0 := by omega
      rcases hq_in_disk with hEdge | ⟨_, hw_ne⟩
      · exact hNotP hEdge
      · exact hw_ne hw_zero

  
  obtain ⟨ε_pos, hε_pos_Ioc, hClear_pos⟩ :=
    wedge_star_pocket_clearance_and_polygons K₀ Γ₀ ε₁ σ₂ centStart intDom intTgt idxTris φ₀ φ₀_inv
      M_pos owner_pos first_pos last_pos vDom_pos vTgt_pos ν_pos fanBdryV fanBdryC
      hSimp_K0 hSimp_Γ0 hLen_K0Γ0 hwRay_K0 hK0_sq hPair0 hWedge_pos hFanBdry
  obtain ⟨ε_neg, hε_neg_Ioc, hClear_neg⟩ :=
    wedge_star_pocket_clearance_and_polygons K₀ Γ₀ ε₁ σ₂ centStart intDom intTgt idxTris φ₀ φ₀_inv
      M_neg owner_neg first_neg last_neg vDom_neg vTgt_neg ν_neg fanBdryV fanBdryC
      hSimp_K0 hSimp_Γ0 hLen_K0Γ0 hwRay_K0 hK0_sq hPair0 hWedge_neg hFanBdry

  refine ⟨min ε_pos ε_neg,
    ⟨lt_min hε_pos_Ioc.1 hε_neg_Ioc.1, le_trans (min_le_left _ _) hε_pos_Ioc.2⟩, ?_⟩
  intro ε hε_prism z₀_tgt slope_tgt hSlope_ne

  
  have hBuildOneSide : ∀ (M_s : ℕ) (ownerK : Fin M_s → Fin K₀.length)
      (firstIdx lastIdx : Fin K₀.length → Fin M_s)
      (vDom vTgt : Fin M_s → ℝ × ℝ) (ν_par : Fin K₀.length → ℝ)
      (ε_side slope_s : ℝ),
      WedgeHalfSlabSpec K₀ Γ₀ ε₁ M_s ownerK firstIdx lastIdx vDom vTgt ν_par →
      ε_side ∈ Set.Ioc (0 : ℝ) ε₁ →
      ε ∈ Set.Ioc (0 : ℝ) ε_side →
      slope_s ≠ 0 →
      (∀ s ∈ Set.Ioc (0 : ℝ) ε_side,
        let Ks := List.ofFn (fun m : Fin M_s =>
          K₀[(ownerK m).val]'(ownerK m).isLt + s • vDom m)
        let firstTgt : Fin Γ₀.length → Fin M_s :=
          fun k => firstIdx ⟨k.val, Nat.lt_of_lt_of_eq k.isLt hLen_K0Γ0.symm⟩
        let lastTgt : Fin Γ₀.length → Fin M_s :=
          fun k => lastIdx ⟨k.val, Nat.lt_of_lt_of_eq k.isLt hLen_K0Γ0.symm⟩
        jordanDisk2D Ks ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} ∧
        (∀ k : Fin K₀.length, (1 / 2 : ℝ) < 1 + s * ν_par k) ∧
        (∀ t ∈ idxTris,
          let c := t.1; let u := t.2.1; let v := t.2.2
          let cd := evalIdxVert2D intDom K₀ c
          let ud := evalIdxVert2D intDom K₀ u
          let vd := evalIdxVert2D intDom K₀ v
          let mud := starMidPt2D intDom K₀ c u
          let mvd := starMidPt2D intDom K₀ c v
          let duvd := starEdgeThird2D intDom K₀ M_s firstIdx lastIdx vDom s u v
          let dvud := starEdgeThird2D intDom K₀ M_s firstIdx lastIdx vDom s v u
          let ct := evalIdxVert2D intTgt Γ₀ c
          let ut := evalIdxVert2D intTgt Γ₀ u
          let vt := evalIdxVert2D intTgt Γ₀ v
          let mut_ := starMidPt2D intTgt Γ₀ c u
          let mvt := starMidPt2D intTgt Γ₀ c v
          let duvt := starEdgeThird2D intTgt Γ₀ M_s firstTgt lastTgt vTgt s u v
          let dvut := starEdgeThird2D intTgt Γ₀ M_s firstTgt lastTgt vTgt s v u
          0 < det2D (mud - cd) (duvd - cd) ∧
          0 < det2D (ud - cd) (duvd - mud) ∧
          0 < det2D (dvud - cd) (mvd - cd) ∧
          0 < det2D (vd - cd) (mvd - dvud) ∧
          0 < det2D (duvd - cd) (dvud - cd) ∧
          0 < det2D (ud - cd) (dvud - duvd) ∧
          0 < det2D (vd - cd) (dvud - duvd) ∧
          0 < (σ₂ : ℝ) * det2D (mut_ - ct) (duvt - ct) ∧
          0 < (σ₂ : ℝ) * det2D (ut - ct) (duvt - mut_) ∧
          0 < (σ₂ : ℝ) * det2D (dvut - ct) (mvt - ct) ∧
          0 < (σ₂ : ℝ) * det2D (vt - ct) (mvt - dvut) ∧
          0 < (σ₂ : ℝ) * det2D (duvt - ct) (dvut - ct) ∧
          0 < (σ₂ : ℝ) * det2D (ut - ct) (dvut - duvt) ∧
          0 < (σ₂ : ℝ) * det2D (vt - ct) (dvut - duvt)) ∧
        (∀ k : Fin K₀.length,
          let k_tgt : Fin Γ₀.length := ⟨k.val, Nat.lt_of_lt_of_eq k.isLt hLen_K0Γ0⟩
          let Pk := wedgeStarPocket2D intDom K₀ M_s firstIdx lastIdx vDom
            (fanBdryV k) (fanBdryC k) k s
          let Pk' := wedgeStarPocket2D intTgt Γ₀ M_s firstTgt lastTgt vTgt
            (fanBdryV k) (fanBdryC k) k_tgt s
          Pk.length = Pk'.length ∧
          IsSimplePoly2D Pk ∧
          IsSimplePoly2D Pk' ∧
          (∀ x : ℝ × ℝ, x ∉ polyEdgeSet2D Pk → wRay Pk x = 0 ∨ wRay Pk x = 1) ∧
          (∃ y_star : ℝ × ℝ, y_star ∉ polyEdgeSet2D Pk' ∧ wRay Pk' y_star = σ₂))) →
      let Ks_fn : ℝ → List (ℝ × ℝ) := fun s =>
        List.ofFn (fun m : Fin M_s => K₀[(ownerK m).val]'(ownerK m).isLt + s • vDom m)
      let Γs_fn : ℝ → List (ℝ × ℝ) := fun s =>
        List.ofFn (fun m : Fin M_s => Γ₀.getD (ownerK m).val (0, 0) + s • vTgt m)
      let D_side : Set R3 :=
        {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2 ∧ (x 0, x 1) ∈ jordanDisk2D (Ks_fn (ε * x 2))}
      ∃ (cells_side : List PolyCell3) (Ψ_side : R3 → R3),
        IsPolyCellPartition D_side cells_side ∧
        IsPiecewiseAffineMapOn D_side Ψ_side ∧
        Set.InjOn Ψ_side D_side ∧
        (∀ x ∈ D_side,
          ((Ψ_side x) 0, (Ψ_side x) 1) ∈ jordanDisk2D (Γs_fn (ε * x 2)) ∧
          (Ψ_side x) 2 = z₀_tgt + slope_s * (x 2)) ∧
        (∀ x ∈ D_side, x 2 = 0 → Ψ_side x = mkCubePt (φ₀ (x 0, x 1)) z₀_tgt) ∧
        (∀ z ∈ Set.Icc (0 : ℝ) 1, ∀ m : Fin M_s, ∀ α ∈ Set.Icc (0 : ℝ) 1,
          let mp1 : Fin M_s := ⟨(m.val + 1) % M_s, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
          let q₀ := K₀[(ownerK m).val]'(ownerK m).isLt + (ε * z) • vDom m
          let q₁ := K₀[(ownerK mp1).val]'(ownerK mp1).isLt + (ε * z) • vDom mp1
          let g₀ := Γ₀.getD (ownerK m).val (0, 0) + (ε * z) • vTgt m
          let g₁ := Γ₀.getD (ownerK mp1).val (0, 0) + (ε * z) • vTgt mp1
          Ψ_side (mkCubePt ((1 - α) • q₀ + α • q₁) z) =
            mkCubePt ((1 - α) • g₀ + α • g₁) (z₀_tgt + slope_s * z)) := by
    intro M_s ownerK firstIdx lastIdx vDom vTgt ν_par ε_side slope_s
      hWedge hε_side_Ioc hε_in_side hSlopeS_ne hClear Ks_fn Γs_fn D_side
    have hε_in_1 : ε ∈ Set.Ioc (0 : ℝ) ε₁ :=
      ⟨hε_in_side.1, le_trans hε_in_side.2 hε_side_Ioc.2⟩
    obtain ⟨hKs_sq_ε, hScale_ε, hDet14_ε, hPockets_ε⟩ := hClear ε hε_in_side
    let firstTgt : Fin Γ₀.length → Fin M_s :=
      fun k => firstIdx ⟨k.val, Nat.lt_of_lt_of_eq k.isLt hLen_K0Γ0.symm⟩
    let lastTgt : Fin Γ₀.length → Fin M_s :=
      fun k => lastIdx ⟨k.val, Nat.lt_of_lt_of_eq k.isLt hLen_K0Γ0.symm⟩

    
    have hZero_dom : jordanDisk2D (Ks_fn 0) = jordanDisk2D K₀ := by
      have hCol := (hZeroCollapse K₀ M_s ownerK firstIdx lastIdx
        hWedge.2.1 hWedge.2.2.1 hWedge.2.2.2.2.1 hWedge.2.2.2.2.2.1
        hWedge.2.2.2.2.2.2.1 hWedge.2.2.2.2.2.2.2.1 hWedge.2.2.2.2.2.2.2.2.1).2.2
      have hEqL : Ks_fn 0 = List.ofFn (fun m : Fin M_s => K₀[(ownerK m).val]'(ownerK m).isLt) := by
        dsimp only [Ks_fn]; simp only [zero_smul, add_zero]
      rw [hEqL]
      exact hCol
    have hZero_tgt : jordanDisk2D (Γs_fn 0) = jordanDisk2D Γ₀ := by
      let ownerTgt : Fin M_s → Fin Γ₀.length := fun m =>
        ⟨(ownerK m).val, Nat.lt_of_lt_of_eq (ownerK m).isLt hLen_K0Γ0⟩
      have h3Γ : 3 ≤ Γ₀.length := by rw [← hLen_K0Γ0]; exact hWedge.2.1
      have hMΓ : Γ₀.length ≤ M_s := by rw [← hLen_K0Γ0]; exact hWedge.2.2.1
      have hMonoΓ : Monotone (fun m : Fin M_s => (ownerTgt m).val) := hWedge.2.2.2.2.1
      have hBlkΓ : ∀ k : Fin Γ₀.length,
          (firstTgt k).val ≤ (lastTgt k).val ∧
          (∀ m : Fin M_s, ownerTgt m = k ↔
            (firstTgt k).val ≤ m.val ∧ m.val ≤ (lastTgt k).val) := by
        intro k
        let k_dom : Fin K₀.length := ⟨k.val, Nat.lt_of_lt_of_eq k.isLt hLen_K0Γ0.symm⟩
        obtain ⟨h1, h2⟩ := hWedge.2.2.2.2.2.1 k_dom
        refine ⟨h1, fun m => ?_⟩
        rw [← h2 m]
        constructor
        · intro h; apply Fin.ext; exact congrArg (fun x : Fin Γ₀.length => x.val) h
        · intro h; apply Fin.ext; exact congrArg (fun x : Fin K₀.length => x.val) h
      have h0Γ : ∀ h0 : 0 < Γ₀.length, (firstTgt ⟨0, h0⟩).val = 0 :=
        fun h0 => hWedge.2.2.2.2.2.2.1 (Nat.lt_of_lt_of_eq h0 hLen_K0Γ0.symm)
      have hStepΓ : ∀ (k : Fin Γ₀.length) (hk1 : k.val + 1 < Γ₀.length),
          (lastTgt k).val + 1 = (firstTgt ⟨k.val + 1, hk1⟩).val :=
        fun k hk1 => hWedge.2.2.2.2.2.2.2.1
          ⟨k.val, Nat.lt_of_lt_of_eq k.isLt hLen_K0Γ0.symm⟩
          (Nat.lt_of_lt_of_eq hk1 hLen_K0Γ0.symm)
      have hLastΓ : ∀ hL : 0 < Γ₀.length,
          (lastTgt ⟨Γ₀.length - 1, Nat.sub_lt hL Nat.zero_lt_one⟩).val + 1 = M_s := by
        intro hL
        have hL0 : 0 < K₀.length := Nat.lt_of_lt_of_eq hL hLen_K0Γ0.symm
        have hEqIdx : (⟨Γ₀.length - 1,
            Nat.lt_of_lt_of_eq (Nat.sub_lt hL Nat.zero_lt_one) hLen_K0Γ0.symm⟩ : Fin K₀.length) =
            ⟨K₀.length - 1, Nat.sub_lt hL0 Nat.zero_lt_one⟩ := by
          apply Fin.ext; dsimp; omega
        change (lastIdx ⟨Γ₀.length - 1,
          Nat.lt_of_lt_of_eq (Nat.sub_lt hL Nat.zero_lt_one) hLen_K0Γ0.symm⟩).val + 1 = M_s
        rw [hEqIdx]
        exact hWedge.2.2.2.2.2.2.2.2.1 hL0
      have hCol := (hZeroCollapse Γ₀ M_s ownerTgt firstTgt lastTgt
        h3Γ hMΓ hMonoΓ hBlkΓ h0Γ hStepΓ hLastΓ).2.2
      have hEqL : Γs_fn 0 = List.ofFn (fun m : Fin M_s => Γ₀[(ownerTgt m).val]'(ownerTgt m).isLt) := by
        dsimp only [Γs_fn, ownerTgt]
        congr 1
        funext m
        have hm_lt : (ownerK m).val < Γ₀.length := Nat.lt_of_lt_of_eq (ownerK m).isLt hLen_K0Γ0
        simp only [zero_smul, add_zero, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hm_lt, Option.getD_some]
      rw [hEqL]
      exact hCol

    
    have hPocketWitEx : ∀ k : Fin K₀.length,
        let k_tgt : Fin Γ₀.length := ⟨k.val, Nat.lt_of_lt_of_eq k.isLt hLen_K0Γ0⟩
        let Pk := wedgeStarPocket2D intDom K₀ M_s firstIdx lastIdx vDom
          (fanBdryV k) (fanBdryC k) k ε
        let Pk' := wedgeStarPocket2D intTgt Γ₀ M_s firstTgt lastTgt vTgt
          (fanBdryV k) (fanBdryC k) k_tgt ε
        ∃ (cs_k : ℕ) (iDom_k iTgt_k : List (ℝ × ℝ))
          (tris_k : List (ℕ × ℕ × ℕ)) (φ_k φ_inv_k : ℝ × ℝ → ℝ × ℝ),
          IsPairedPolyWitness Pk Pk' σ₂ cs_k iDom_k iTgt_k tris_k φ_k φ_inv_k := by
      intro k
      obtain ⟨hLenPk, hSimpPk, hSimpPk', hwRayPk, ⟨y_star, hy_not, hy_w⟩⟩ := hPockets_ε k
      obtain ⟨σ_k, cs_k, iDom_k, iTgt_k, tris_k, φ_k, φ_inv_k, hWit_k⟩ :=
        hPair2D _ _ hSimpPk hSimpPk' hLenPk hwRayPk
      have hWit_k' : IsPairedPolyWitness _ _ σ_k cs_k iDom_k iTgt_k tris_k φ_k φ_inv_k := hWit_k
      have hσ_eq : σ_k = σ₂ :=
        hPocketSigmaEq _ _ σ_k cs_k iDom_k iTgt_k tris_k φ_k φ_inv_k y_star
          hSimpPk' hLenPk hy_not hy_w hWit_k'
      rw [hσ_eq] at hWit_k'
      exact ⟨cs_k, iDom_k, iTgt_k, tris_k, φ_k, φ_inv_k, hWit_k'⟩

    let centStart_pk : Fin K₀.length → ℕ := fun k => Classical.choose (hPocketWitEx k)
    let intDom_pk : Fin K₀.length → List (ℝ × ℝ) := fun k =>
      Classical.choose (Classical.choose_spec (hPocketWitEx k))
    let intTgt_pk : Fin K₀.length → List (ℝ × ℝ) := fun k =>
      Classical.choose (Classical.choose_spec (Classical.choose_spec (hPocketWitEx k)))
    let idxTris_pk : Fin K₀.length → List (ℕ × ℕ × ℕ) := fun k =>
      Classical.choose (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (hPocketWitEx k))))
    let φ_pk : Fin K₀.length → ℝ × ℝ → ℝ × ℝ := fun k =>
      Classical.choose (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (Classical.choose_spec (hPocketWitEx k)))))
    let φ_inv_pk : Fin K₀.length → ℝ × ℝ → ℝ × ℝ := fun k =>
      Classical.choose (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (Classical.choose_spec
          (Classical.choose_spec (hPocketWitEx k))))))
    have hPocketWit : ∀ k : Fin K₀.length,
        let k_tgt : Fin Γ₀.length := ⟨k.val, Nat.lt_of_lt_of_eq k.isLt hLen_K0Γ0⟩
        let Pk := wedgeStarPocket2D intDom K₀ M_s firstIdx lastIdx vDom
          (fanBdryV k) (fanBdryC k) k ε
        let Pk' := wedgeStarPocket2D intTgt Γ₀ M_s firstTgt lastTgt vTgt
          (fanBdryV k) (fanBdryC k) k_tgt ε
        IsPairedPolyWitness Pk Pk' σ₂ (centStart_pk k) (intDom_pk k) (intTgt_pk k)
          (idxTris_pk k) (φ_pk k) (φ_inv_pk k) :=
      fun k => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (Classical.choose_spec
          (Classical.choose_spec (hPocketWitEx k))))))

    
    obtain ⟨N₀, N₁, V0_dom, V0_tgt, V1_dom, V1_tgt, tetsI, tetsII, tetsIII,
        htetsI_ne, hDetI, hDetII, hDetIII, hV0_props, hBaseCov, hBaseI, hBaseII,
        hTopII_in_III, hSeamPanels, hTopMesh_ex, hSliceMesh_all⟩ :=
      half_slab_indexed_tet_complex_and_slices K₀ Γ₀ ε₁ ε σ₂ centStart intDom intTgt idxTris
        φ₀ φ₀_inv M_s ownerK firstIdx lastIdx vDom vTgt ν_par fanIntV fanIntC fanBdryV fanBdryC
        centStart_pk intDom_pk intTgt_pk idxTris_pk φ_pk φ_inv_pk
        hSimp_K0 hSimp_Γ0 hLen_K0Γ0 hε_in_1 hPair0 hWedge hFanInt hFanBdry
        hScale_ε hDet14_ε hPocketWit

    
    let mkPairI : (Fin N₀ × Fin N₀ × Fin N₀ × Fin N₁) → Tet3 × Tet3 := fun q =>
      ((mkCubePt (V0_dom q.1) 0, mkCubePt (V0_dom q.2.1) 0,
        mkCubePt (V0_dom q.2.2.1) 0, mkCubePt (V1_dom q.2.2.2) 1),
       (mkCubePt (V0_tgt q.1) z₀_tgt, mkCubePt (V0_tgt q.2.1) z₀_tgt,
        mkCubePt (V0_tgt q.2.2.1) z₀_tgt, mkCubePt (V1_tgt q.2.2.2) (z₀_tgt + slope_s)))
    let mkPairII : (Fin N₀ × Fin N₀ × Fin N₁ × Fin N₁) → Tet3 × Tet3 := fun q =>
      ((mkCubePt (V0_dom q.1) 0, mkCubePt (V0_dom q.2.1) 0,
        mkCubePt (V1_dom q.2.2.1) 1, mkCubePt (V1_dom q.2.2.2) 1),
       (mkCubePt (V0_tgt q.1) z₀_tgt, mkCubePt (V0_tgt q.2.1) z₀_tgt,
        mkCubePt (V1_tgt q.2.2.1) (z₀_tgt + slope_s), mkCubePt (V1_tgt q.2.2.2) (z₀_tgt + slope_s)))
    let mkPairIII : (Fin N₀ × Fin N₁ × Fin N₁ × Fin N₁) → Tet3 × Tet3 := fun q =>
      ((mkCubePt (V0_dom q.1) 0, mkCubePt (V1_dom q.2.1) 1,
        mkCubePt (V1_dom q.2.2.1) 1, mkCubePt (V1_dom q.2.2.2) 1),
       (mkCubePt (V0_tgt q.1) z₀_tgt, mkCubePt (V1_tgt q.2.1) (z₀_tgt + slope_s),
        mkCubePt (V1_tgt q.2.2.1) (z₀_tgt + slope_s), mkCubePt (V1_tgt q.2.2.2) (z₀_tgt + slope_s)))

    let blocks : List ((Tet3 × Tet3) ×
        List ((Fin N₀ × Fin N₁) × (Fin N₀ × Fin N₁) × (Fin N₀ × Fin N₁))) :=
      (tetsI.map (fun q => (mkPairI q, [((q.1, q.2.2.2), (q.2.1, q.2.2.2), (q.2.2.1, q.2.2.2))]))) ++
      (tetsII.map (fun q => (mkPairII q,
        [((q.1, q.2.2.2), (q.2.1, q.2.2.2), (q.2.1, q.2.2.1)),
         ((q.1, q.2.2.2), (q.2.1, q.2.2.1), (q.1, q.2.2.1))]))) ++
      (tetsIII.map (fun q => (mkPairIII q, [((q.1, q.2.1), (q.1, q.2.2.1), (q.1, q.2.2.2))])))
    let allPairs : List (Tet3 × Tet3) := blocks.map Prod.fst
    let cells_side : List PolyCell3 := allPairs.map (fun P => tetCell P.1)

    have hallPairs_eq : allPairs =
        tetsI.map mkPairI ++ tetsII.map mkPairII ++ tetsIII.map mkPairIII := by
      dsimp only [allPairs, blocks]
      rw [List.map_append, List.map_append, List.map_map, List.map_map, List.map_map]
      rfl

    have hPairBasic : ∀ P ∈ allPairs,
        0 < tetDet P.1 ∧
        (interior (polyCellSet (tetCell P.1))).Nonempty ∧
        (∀ x : R3, (tetAffineMap P.1 P.2 x) 2 = z₀_tgt + slope_s * (x 2)) ∧
        (∀ x ∈ polyCellSet (tetCell P.1), x 2 ∈ Set.Icc (0 : ℝ) 1) := by
      intro P hP
      rw [hallPairs_eq] at hP
      rcases List.mem_append.mp hP with hI_II | hIII
      · rcases List.mem_append.mp hI_II with hI | hII
        · rcases List.mem_map.mp hI with ⟨q, hq, rfl⟩
          have hSl := hSlabI (V0_dom q.1) (V0_dom q.2.1) (V0_dom q.2.2.1) (V1_dom q.2.2.2)
            (V0_tgt q.1) (V0_tgt q.2.1) (V0_tgt q.2.2.1) (V1_tgt q.2.2.2) z₀_tgt slope_s
          have hd : 0 < tetDet (mkPairI q).1 := by rw [hSl.1]; exact (hDetI q hq).1
          exact ⟨hd, (hTetBary (mkPairI q).1 (mkPairI q).2 hd).2.2.1,
            (hSl.2.2 hd).1, (hSl.2.2 hd).2.1⟩
        · rcases List.mem_map.mp hII with ⟨q, hq, rfl⟩
          have hSl := hSlabII (V0_dom q.1) (V0_dom q.2.1) (V1_dom q.2.2.1) (V1_dom q.2.2.2)
            (V0_tgt q.1) (V0_tgt q.2.1) (V1_tgt q.2.2.1) (V1_tgt q.2.2.2) z₀_tgt slope_s
          have hd : 0 < tetDet (mkPairII q).1 := by rw [hSl.1]; exact (hDetII q hq).1
          exact ⟨hd, (hTetBary (mkPairII q).1 (mkPairII q).2 hd).2.2.1,
            (hSl.2.2 hd).1, (hSl.2.2 hd).2.1⟩
      · rcases List.mem_map.mp hIII with ⟨q, hq, rfl⟩
        have hSl := hSlabIII (V0_dom q.1) (V1_dom q.2.1) (V1_dom q.2.2.1) (V1_dom q.2.2.2)
          (V0_tgt q.1) (V1_tgt q.2.1) (V1_tgt q.2.2.1) (V1_tgt q.2.2.2) z₀_tgt slope_s
        have hd : 0 < tetDet (mkPairIII q).1 := by rw [hSl.1]; exact (hDetIII q hq).1
        exact ⟨hd, (hTetBary (mkPairIII q).1 (mkPairIII q).2 hd).2.2.1,
          (hSl.2.2 hd).1, (hSl.2.2 hd).2.1⟩

    
    let rawTopTris : List (Fin N₁ × Fin N₁ × Fin N₁) :=
      tetsIII.map (fun q => (q.2.1, q.2.2.1, q.2.2.2))
    obtain ⟨subPts1, bdryIdx1, intEdges1, hChain1, hVertInc1,
        hBdryDom1, hBdryTgt1, hEdgesNodup1, hEdgesPerm1⟩ := hTopMesh_ex
    obtain ⟨hSimp_Ksε, hSimp_Γsε, hwRay_Ksε⟩ := hWedge.2.2.2.2.2.2.2.2.2.2 ε hε_in_1
    have hLen_Ksε : (Ks_fn ε).length = M_s := List.length_ofFn
    have hLen_Γsε : (Γs_fn ε).length = M_s := List.length_ofFn
    obtain ⟨hSimp_Ks1sub, _, _, hDisk_Ks1sub⟩ :=
      hSubdivInv (Ks_fn ε) subPts1 hSimp_Ksε (fun m hm => hChain1 m (hLen_Ksε ▸ hm))
    obtain ⟨hSimp_Γs1sub, _, _, hDisk_Γs1sub⟩ :=
      hSubdivInv (Γs_fn ε) subPts1 hSimp_Γsε (fun m hm => hChain1 m (hLen_Γsε ▸ hm))
    have hTopNonempty : rawTopTris ≠ [] := by
      rcases List.exists_mem_of_ne_nil tetsI htetsI_ne with ⟨q0, hq0⟩
      obtain ⟨τ0, hτ0, _⟩ := hVertInc1 q0.2.2.2
      exact List.ne_nil_of_mem hτ0
    have hDetTop_dom : ∀ τ ∈ rawTopTris,
        0 < ((1 : ℤ) : ℝ) * det2D (V1_dom τ.2.1 - V1_dom τ.1) (V1_dom τ.2.2 - V1_dom τ.1) := by
      intro τ hτ
      rcases List.mem_map.mp hτ with ⟨q, hq, rfl⟩
      simpa using (hDetIII q hq).1
    have hDetTop_tgt : ∀ τ ∈ rawTopTris,
        0 < (σ₂ : ℝ) * det2D (V1_tgt τ.2.1 - V1_tgt τ.1) (V1_tgt τ.2.2 - V1_tgt τ.1) := by
      intro τ hτ
      rcases List.mem_map.mp hτ with ⟨q, hq, rfl⟩
      exact (hDetIII q hq).2
    obtain ⟨_, _hInj_V1dom, _hNodup_top, _hPW_top_dom, hCov_top_dom, hInter_top_dom⟩ :=
      hMeshConf N₁ V1_dom 1 (subdivPoly2D (Ks_fn ε) subPts1) bdryIdx1 rawTopTris intEdges1
        (Or.inl rfl) hSimp_Ks1sub hTopNonempty hDetTop_dom hVertInc1 hBdryDom1
        ⟨hEdgesNodup1, hEdgesPerm1⟩
    have hLen_sub1_eq :
        (subdivPoly2D (Ks_fn ε) subPts1).length = (subdivPoly2D (Γs_fn ε) subPts1).length :=
      hSubdivLenEq _ _ subPts1 (hLen_Ksε.trans hLen_Γsε.symm)
    obtain ⟨_, _hInj_V1tgt, _, _, hCov_top_tgt, hInter_top_tgt⟩ :=
      hMeshConf N₁ V1_tgt σ₂ (subdivPoly2D (Γs_fn ε) subPts1) bdryIdx1 rawTopTris intEdges1
        hσ₂_cases hSimp_Γs1sub hTopNonempty hDetTop_tgt hVertInc1 hBdryTgt1
        ⟨hEdgesNodup1, hLen_sub1_eq ▸ hEdgesPerm1⟩

    
    have hAtZ0 : ∀ P ∈ allPairs, ∀ x ∈ polyCellSet (tetCell P.1), x 2 = 0 →
        (x 0, x 1) ∈ jordanDisk2D K₀ ∧
        tetAffineMap P.1 P.2 x = mkCubePt (φ₀ (x 0, x 1)) z₀_tgt := by
      intro P hP x hx hx2
      have hx_mk : mkCubePt (x 0, x 1) 0 = x := by rw [← hx2]; exact hMk_self x
      rw [← hx_mk] at hx
      rw [hallPairs_eq] at hP
      rcases List.mem_append.mp hP with hI_II | hIII
      · rcases List.mem_append.mp hI_II with hI | hII
        · rcases List.mem_map.mp hI with ⟨q, hq, rfl⟩
          have hSl := hSlabI (V0_dom q.1) (V0_dom q.2.1) (V0_dom q.2.2.1) (V1_dom q.2.2.2)
            (V0_tgt q.1) (V0_tgt q.2.1) (V0_tgt q.2.2.1) (V1_tgt q.2.2.2) z₀_tgt slope_s
          have hd : 0 < tetDet (mkPairI q).1 := by rw [hSl.1]; exact (hDetI q hq).1
          have h0 := (hSl.2.2 hd).2.2 0 ⟨le_rfl, zero_le_one⟩ (x 0, x 1)
          obtain ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβsum, hp_eq⟩ := h0.1.mp hx
          simp only [sub_zero, one_smul, zero_smul, add_zero] at hp_eq
          have hMap := h0.2 β₀ β₁ β₂ hβsum
          simp only [sub_zero, one_smul, zero_smul, add_zero, mul_zero] at hMap
          obtain ⟨t, ht, hd_eq, hu_eq⟩ := hBaseI q hq
          let d := evalIdxTri2D intDom K₀ t
          let u := evalIdxTri2D intTgt Γ₀ t
          have hd1 : V0_dom q.1 = d.1 := congrArg Prod.fst hd_eq
          have hd2 : V0_dom q.2.1 = d.2.1 := congrArg (Prod.fst ∘ Prod.snd) hd_eq
          have hd3 : V0_dom q.2.2.1 = d.2.2 := congrArg (Prod.snd ∘ Prod.snd) hd_eq
          have hu1 : V0_tgt q.1 = u.1 := congrArg Prod.fst hu_eq
          have hu2 : V0_tgt q.2.1 = u.2.1 := congrArg (Prod.fst ∘ Prod.snd) hu_eq
          have hu3 : V0_tgt q.2.2.1 = u.2.2 := congrArg (Prod.snd ∘ Prod.snd) hu_eq
          have hp_in_d : (x 0, x 1) ∈ triHull2D d :=
            (hTriHull_iff d.1 d.2.1 d.2.2 (x 0, x 1)).mpr
              ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβsum, by rw [← hd1, ← hd2, ← hd3]; exact hp_eq⟩
          have hp_in_K0 : (x 0, x 1) ∈ jordanDisk2D K₀ := by
            rw [← hCov_dom0]
            exact Set.mem_iUnion₂.mpr ⟨d, List.mem_map_of_mem ht, hp_in_d⟩
          have hφ_eq : φ₀ (x 0, x 1) =
              β₀ • V0_tgt q.1 + β₁ • V0_tgt q.2.1 + β₂ • V0_tgt q.2.2.1 := by
            rw [hp_eq, hd1, hd2, hd3, hu1, hu2, hu3]
            exact hBary_φ0 t ht β₀ β₁ β₂ hβ₀ hβ₁ hβ₂ hβsum
          refine ⟨hp_in_K0, ?_⟩
          conv_lhs => rw [← hx_mk, hp_eq]
          rw [hMap, ← hφ_eq]
        · rcases List.mem_map.mp hII with ⟨q, hq, rfl⟩
          have hSl := hSlabII (V0_dom q.1) (V0_dom q.2.1) (V1_dom q.2.2.1) (V1_dom q.2.2.2)
            (V0_tgt q.1) (V0_tgt q.2.1) (V1_tgt q.2.2.1) (V1_tgt q.2.2.2) z₀_tgt slope_s
          have hd : 0 < tetDet (mkPairII q).1 := by rw [hSl.1]; exact (hDetII q hq).1
          obtain ⟨β, ⟨hβ0, hβ1⟩, hp_eq, hMap⟩ := ((hSl.2.2 hd).2.2.1 (x 0, x 1)).mp hx
          rw [hx_mk] at hMap
          obtain ⟨t, ht, ⟨hd1, hu1⟩, hOr⟩ := hBaseII q hq
          let d := evalIdxTri2D intDom K₀ t
          let u := evalIdxTri2D intTgt Γ₀ t
          rcases hOr with ⟨hd2, hu2⟩ | ⟨hd3, hu3⟩
          · have hp_comb : (x 0, x 1) = (1 - β) • d.1 + β • d.2.1 + (0 : ℝ) • d.2.2 := by
              rw [hp_eq, hd1, hd2, zero_smul, add_zero]
            have hp_in_K0 : (x 0, x 1) ∈ jordanDisk2D K₀ := by
              rw [← hCov_dom0]
              exact Set.mem_iUnion₂.mpr ⟨d, List.mem_map_of_mem ht,
                (hTriHull_iff _ _ _ _).mpr ⟨1 - β, β, 0, by linarith, hβ0, le_rfl, by ring, hp_comb⟩⟩
            have hφ_eq : φ₀ (x 0, x 1) = (1 - β) • V0_tgt q.1 + β • V0_tgt q.2.1 := by
              rw [hp_comb, hBary_φ0 t ht (1 - β) β 0 (by linarith) hβ0 le_rfl (by ring),
                zero_smul, add_zero, ← hu1, ← hu2]
            exact ⟨hp_in_K0, by rw [hMap, ← hφ_eq]⟩
          · have hp_comb : (x 0, x 1) = (1 - β) • d.1 + (0 : ℝ) • d.2.1 + β • d.2.2 := by
              rw [hp_eq, hd1, hd3, zero_smul, add_zero]
            have hp_in_K0 : (x 0, x 1) ∈ jordanDisk2D K₀ := by
              rw [← hCov_dom0]
              exact Set.mem_iUnion₂.mpr ⟨d, List.mem_map_of_mem ht,
                (hTriHull_iff _ _ _ _).mpr ⟨1 - β, 0, β, by linarith, le_rfl, hβ0, by ring, hp_comb⟩⟩
            have hφ_eq : φ₀ (x 0, x 1) = (1 - β) • V0_tgt q.1 + β • V0_tgt q.2.1 := by
              rw [hp_comb, hBary_φ0 t ht (1 - β) 0 β (by linarith) le_rfl hβ0 (by ring),
                zero_smul, add_zero, ← hu1, ← hu3]
            exact ⟨hp_in_K0, by rw [hMap, ← hφ_eq]⟩
      · rcases List.mem_map.mp hIII with ⟨q, hq, rfl⟩
        have hSl := hSlabIII (V0_dom q.1) (V1_dom q.2.1) (V1_dom q.2.2.1) (V1_dom q.2.2.2)
          (V0_tgt q.1) (V1_tgt q.2.1) (V1_tgt q.2.2.1) (V1_tgt q.2.2.2) z₀_tgt slope_s
        have hd : 0 < tetDet (mkPairIII q).1 := by rw [hSl.1]; exact (hDetIII q hq).1
        obtain ⟨hp_eq, hMap⟩ := ((hSl.2.2 hd).2.2.1 (x 0, x 1)).mp hx
        rw [hx_mk] at hMap
        obtain ⟨hφ_v, hv_in⟩ := hV0_props q.1
        exact ⟨hp_eq ▸ hv_in, by rw [hMap, hp_eq, hφ_v]⟩

    have hAtZ1 : ∀ P ∈ allPairs, ∀ x ∈ polyCellSet (tetCell P.1), x 2 = 1 →
        ∃ τ ∈ rawTopTris, ∃ β₀ β₁ β₂ : ℝ,
          0 ≤ β₀ ∧ 0 ≤ β₁ ∧ 0 ≤ β₂ ∧ β₀ + β₁ + β₂ = 1 ∧
          (x 0, x 1) = β₀ • V1_dom τ.1 + β₁ • V1_dom τ.2.1 + β₂ • V1_dom τ.2.2 ∧
          tetAffineMap P.1 P.2 x =
            mkCubePt (β₀ • V1_tgt τ.1 + β₁ • V1_tgt τ.2.1 + β₂ • V1_tgt τ.2.2)
              (z₀_tgt + slope_s) := by
      intro P hP x hx hx2
      have hx_mk : mkCubePt (x 0, x 1) 1 = x := by rw [← hx2]; exact hMk_self x
      rw [← hx_mk] at hx
      rw [hallPairs_eq] at hP
      rcases List.mem_append.mp hP with hI_II | hIII
      · rcases List.mem_append.mp hI_II with hI | hII
        · rcases List.mem_map.mp hI with ⟨q, hq, rfl⟩
          have hSl := hSlabI (V0_dom q.1) (V0_dom q.2.1) (V0_dom q.2.2.1) (V1_dom q.2.2.2)
            (V0_tgt q.1) (V0_tgt q.2.1) (V0_tgt q.2.2.1) (V1_tgt q.2.2.2) z₀_tgt slope_s
          have hd : 0 < tetDet (mkPairI q).1 := by rw [hSl.1]; exact (hDetI q hq).1
          have h1 := (hSl.2.2 hd).2.2 1 ⟨zero_le_one, le_rfl⟩ (x 0, x 1)
          obtain ⟨β₀, β₁, β₂, _, _, _, hβsum, hp_eq⟩ := h1.1.mp hx
          have hMap := h1.2 β₀ β₁ β₂ hβsum
          rw [← hp_eq] at hMap
          simp only [sub_self, zero_smul, zero_add, one_smul, mul_one] at hp_eq hMap
          have hp_v : (x 0, x 1) = V1_dom q.2.2.2 := by
            rw [hp_eq, ← add_smul, ← add_smul, hβsum, one_smul]
          have hMap_v : tetAffineMap (mkPairI q).1 (mkPairI q).2 x =
              mkCubePt (V1_tgt q.2.2.2) (z₀_tgt + slope_s) := by
            rw [← hx_mk, hMap, ← add_smul, ← add_smul, hβsum, one_smul]
          obtain ⟨τ, hτ, hOr⟩ := hVertInc1 q.2.2.2
          rcases hOr with hEq1 | hEq2 | hEq3
          · refine ⟨τ, hτ, 1, 0, 0, zero_le_one, le_rfl, le_rfl, by norm_num, ?_, ?_⟩
            · simp [hp_v, ← hEq1]
            · simp [hMap_v, ← hEq1]
          · refine ⟨τ, hτ, 0, 1, 0, le_rfl, zero_le_one, le_rfl, by norm_num, ?_, ?_⟩
            · simp [hp_v, ← hEq2]
            · simp [hMap_v, ← hEq2]
          · refine ⟨τ, hτ, 0, 0, 1, le_rfl, le_rfl, zero_le_one, by norm_num, ?_, ?_⟩
            · simp [hp_v, ← hEq3]
            · simp [hMap_v, ← hEq3]
        · rcases List.mem_map.mp hII with ⟨q, hq, rfl⟩
          have hSl := hSlabII (V0_dom q.1) (V0_dom q.2.1) (V1_dom q.2.2.1) (V1_dom q.2.2.2)
            (V0_tgt q.1) (V0_tgt q.2.1) (V1_tgt q.2.2.1) (V1_tgt q.2.2.2) z₀_tgt slope_s
          have hd : 0 < tetDet (mkPairII q).1 := by rw [hSl.1]; exact (hDetII q hq).1
          obtain ⟨β, ⟨hβ0, hβ1⟩, hp_eq, hMap⟩ := ((hSl.2.2 hd).2.2.2.1 (x 0, x 1)).mp hx
          rw [hx_mk] at hMap
          obtain ⟨q', hq', he1, he2⟩ := hTopII_in_III q hq
          let τ : Fin N₁ × Fin N₁ × Fin N₁ := (q'.2.1, q'.2.2.1, q'.2.2.2)
          have hτ : τ ∈ rawTopTris := List.mem_map_of_mem hq'
          refine ⟨τ, hτ, 0, β, 1 - β, le_rfl, hβ0, by linarith, by ring, ?_, ?_⟩
          · dsimp only [τ]
            rw [zero_smul, zero_add, ← he2, ← he1, hp_eq]
            exact add_comm _ _
          · dsimp only [τ]
            rw [hMap, zero_smul, zero_add, ← he2, ← he1, add_comm]
      · rcases List.mem_map.mp hIII with ⟨q, hq, rfl⟩
        have hSl := hSlabIII (V0_dom q.1) (V1_dom q.2.1) (V1_dom q.2.2.1) (V1_dom q.2.2.2)
          (V0_tgt q.1) (V1_tgt q.2.1) (V1_tgt q.2.2.1) (V1_tgt q.2.2.2) z₀_tgt slope_s
        have hd : 0 < tetDet (mkPairIII q).1 := by rw [hSl.1]; exact (hDetIII q hq).1
        have h1 := (hSl.2.2 hd).2.2.2 1 ⟨zero_le_one, le_rfl⟩ (x 0, x 1)
        obtain ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβsum, hp_eq⟩ := h1.1.mp hx
        have hMap := h1.2 β₀ β₁ β₂ hβsum
        rw [← hp_eq] at hMap
        simp only [sub_self, zero_smul, zero_add, one_smul, mul_one] at hp_eq hMap
        rw [hx_mk] at hMap
        exact ⟨(q.2.1, q.2.2.1, q.2.2.2), List.mem_map_of_mem hq,
          β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβsum, hp_eq, hMap⟩

    
    have hSliceAt : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        ∃ (K_sl : ℕ) (pairOf : Fin K_sl → Fin N₀ × Fin N₁)
          (sliceTris : List (Fin K_sl × Fin K_sl × Fin K_sl)),
          let V_sl_dom : Fin K_sl → ℝ × ℝ := fun α =>
            (1 - t) • V0_dom (pairOf α).1 + t • V1_dom (pairOf α).2
          let V_sl_tgt : Fin K_sl → ℝ × ℝ := fun α =>
            (1 - t) • V0_tgt (pairOf α).1 + t • V1_tgt (pairOf α).2
          Function.Injective pairOf ∧
          sliceTris.map (fun τ => (pairOf τ.1, pairOf τ.2.1, pairOf τ.2.2)) =
            blocks.flatMap Prod.snd ∧
          sliceTris.Nodup ∧
          (∀ τ ∈ sliceTris,
            0 < det2D (V_sl_dom τ.2.1 - V_sl_dom τ.1) (V_sl_dom τ.2.2 - V_sl_dom τ.1) ∧
            0 < (σ₂ : ℝ) * det2D (V_sl_tgt τ.2.1 - V_sl_tgt τ.1) (V_sl_tgt τ.2.2 - V_sl_tgt τ.1)) ∧
          List.Pairwise (fun τ₁ τ₂ =>
            Disjoint (triInt2D (V_sl_dom τ₁.1, V_sl_dom τ₁.2.1, V_sl_dom τ₁.2.2))
                     (triInt2D (V_sl_dom τ₂.1, V_sl_dom τ₂.2.1, V_sl_dom τ₂.2.2))) sliceTris ∧
          (⋃ τ ∈ sliceTris, triHull2D (V_sl_dom τ.1, V_sl_dom τ.2.1, V_sl_dom τ.2.2)) =
            jordanDisk2D (Ks_fn (ε * t)) ∧
          (⋃ τ ∈ sliceTris, triHull2D (V_sl_tgt τ.1, V_sl_tgt τ.2.1, V_sl_tgt τ.2.2)) =
            jordanDisk2D (Γs_fn (ε * t)) ∧
          (∀ τ₁ ∈ sliceTris, ∀ τ₂ ∈ sliceTris,
            triHull2D (V_sl_dom τ₁.1, V_sl_dom τ₁.2.1, V_sl_dom τ₁.2.2) ∩
              triHull2D (V_sl_dom τ₂.1, V_sl_dom τ₂.2.1, V_sl_dom τ₂.2.2) =
            convexHull ℝ (V_sl_dom ''
              (({τ₁.1, τ₁.2.1, τ₁.2.2} : Set (Fin K_sl)) ∩ {τ₂.1, τ₂.2.1, τ₂.2.2})) ∧
            triHull2D (V_sl_tgt τ₁.1, V_sl_tgt τ₁.2.1, V_sl_tgt τ₁.2.2) ∩
              triHull2D (V_sl_tgt τ₂.1, V_sl_tgt τ₂.2.1, V_sl_tgt τ₂.2.2) =
            convexHull ℝ (V_sl_tgt ''
              (({τ₁.1, τ₁.2.1, τ₁.2.2} : Set (Fin K_sl)) ∩ {τ₂.1, τ₂.2.1, τ₂.2.2}))) ∧
          (∀ B ∈ blocks, ∀ p : ℝ × ℝ,
            (mkCubePt p t ∈ polyCellSet (tetCell B.1.1) ↔
              ∃ e ∈ B.2, ∃ β₀ β₁ β₂ : ℝ,
                0 ≤ β₀ ∧ 0 ≤ β₁ ∧ 0 ≤ β₂ ∧ β₀ + β₁ + β₂ = 1 ∧
                p = β₀ • ((1 - t) • V0_dom e.1.1 + t • V1_dom e.1.2) +
                    β₁ • ((1 - t) • V0_dom e.2.1.1 + t • V1_dom e.2.1.2) +
                    β₂ • ((1 - t) • V0_dom e.2.2.1 + t • V1_dom e.2.2.2)) ∧
            (∀ e ∈ B.2, ∀ β₀ β₁ β₂ : ℝ,
              0 ≤ β₀ → 0 ≤ β₁ → 0 ≤ β₂ → β₀ + β₁ + β₂ = 1 →
              p = β₀ • ((1 - t) • V0_dom e.1.1 + t • V1_dom e.1.2) +
                  β₁ • ((1 - t) • V0_dom e.2.1.1 + t • V1_dom e.2.1.2) +
                  β₂ • ((1 - t) • V0_dom e.2.2.1 + t • V1_dom e.2.2.2) →
              tetAffineMap B.1.1 B.1.2 (mkCubePt p t) =
                mkCubePt
                  (β₀ • ((1 - t) • V0_tgt e.1.1 + t • V1_tgt e.1.2) +
                   β₁ • ((1 - t) • V0_tgt e.2.1.1 + t • V1_tgt e.2.1.2) +
                   β₂ • ((1 - t) • V0_tgt e.2.2.1 + t • V1_tgt e.2.2.2))
                  (z₀_tgt + slope_s * t))) := by
      intro t ht
      have ht0 : 0 < t := ht.1
      have ht1 : t < 1 := ht.2
      have h1mt : 0 < 1 - t := by linarith
      obtain ⟨K_sl, pairOf, subPts_t, bdryIdx_t, sliceTris, intEdges_t,
          hInjPair, hMapRaw, hChain_t, hVertInc_t,
          hBdryDom_t, hBdryTgt_t, hEdgesNodup_t, hEdgesPerm_t⟩ := hSliceMesh_all t ht
      let V_sl_dom : Fin K_sl → ℝ × ℝ := fun α =>
        (1 - t) • V0_dom (pairOf α).1 + t • V1_dom (pairOf α).2
      let V_sl_tgt : Fin K_sl → ℝ × ℝ := fun α =>
        (1 - t) • V0_tgt (pairOf α).1 + t • V1_tgt (pairOf α).2
      have hBlocksFlat : blocks.flatMap Prod.snd =
          (tetsI.map (fun q => ((q.1, q.2.2.2), (q.2.1, q.2.2.2), (q.2.2.1, q.2.2.2)))) ++
          (tetsII.flatMap (fun q =>
            [((q.1, q.2.2.2), (q.2.1, q.2.2.2), (q.2.1, q.2.2.1)),
             ((q.1, q.2.2.2), (q.2.1, q.2.2.1), (q.1, q.2.2.1))])) ++
          (tetsIII.map (fun q => ((q.1, q.2.1), (q.1, q.2.2.1), (q.1, q.2.2.2)))) := by
        dsimp only [blocks]
        rw [List.flatMap_append, List.flatMap_append, List.flatMap_map,
          List.flatMap_map, List.flatMap_map]
        have hFlatSing : ∀ {α β : Type} (L : List α) (g : α → β),
            L.flatMap (fun a => [g a]) = L.map g := by
          intro α β L g
          induction L with
          | nil => rfl
          | cons hd tl ih => simp [ih]
        rw [hFlatSing tetsI, hFlatSing tetsIII]
      have hMapBlocks : sliceTris.map (fun τ => (pairOf τ.1, pairOf τ.2.1, pairOf τ.2.2)) =
          blocks.flatMap Prod.snd := hMapRaw.trans hBlocksFlat.symm
      have hSliceNe : sliceTris ≠ [] := by
        intro hNil
        rw [hNil, List.map_nil] at hMapRaw
        rcases List.exists_mem_of_ne_nil tetsI htetsI_ne with ⟨q0, hq0⟩
        have hMem : ((q0.1, q0.2.2.2), (q0.2.1, q0.2.2.2), (q0.2.2.1, q0.2.2.2)) ∈
            (tetsI.map (fun q => ((q.1, q.2.2.2), (q.2.1, q.2.2.2), (q.2.2.1, q.2.2.2)))) ++
            (tetsII.flatMap (fun q =>
              [((q.1, q.2.2.2), (q.2.1, q.2.2.2), (q.2.1, q.2.2.1)),
               ((q.1, q.2.2.2), (q.2.1, q.2.2.1), (q.1, q.2.2.1))])) ++
            (tetsIII.map (fun q => ((q.1, q.2.1), (q.1, q.2.2.1), (q.1, q.2.2.2)))) :=
          List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hq0))
        rw [← hMapRaw] at hMem
        cases hMem
      have hDetRaw : ∀ e ∈ blocks.flatMap Prod.snd,
          0 < det2D (((1 - t) • V0_dom e.2.1.1 + t • V1_dom e.2.1.2) -
                     ((1 - t) • V0_dom e.1.1 + t • V1_dom e.1.2))
                    (((1 - t) • V0_dom e.2.2.1 + t • V1_dom e.2.2.2) -
                     ((1 - t) • V0_dom e.1.1 + t • V1_dom e.1.2)) ∧
          0 < (σ₂ : ℝ) *
              det2D (((1 - t) • V0_tgt e.2.1.1 + t • V1_tgt e.2.1.2) -
                     ((1 - t) • V0_tgt e.1.1 + t • V1_tgt e.1.2))
                    (((1 - t) • V0_tgt e.2.2.1 + t • V1_tgt e.2.2.2) -
                     ((1 - t) • V0_tgt e.1.1 + t • V1_tgt e.1.2)) := by
        intro e he
        rw [hBlocksFlat] at he
        rcases List.mem_append.mp he with hI_II | hIII
        · rcases List.mem_append.mp hI_II with hI | hII
          · rcases List.mem_map.mp hI with ⟨q, hq, rfl⟩
            obtain ⟨hd_d, hd_t⟩ := hDetI q hq
            have heq_d : det2D (((1 - t) • V0_dom q.2.1 + t • V1_dom q.2.2.2) -
                ((1 - t) • V0_dom q.1 + t • V1_dom q.2.2.2))
                (((1 - t) • V0_dom q.2.2.1 + t • V1_dom q.2.2.2) -
                ((1 - t) • V0_dom q.1 + t • V1_dom q.2.2.2)) =
                (1 - t) ^ 2 * det2D (V0_dom q.2.1 - V0_dom q.1) (V0_dom q.2.2.1 - V0_dom q.1) := by
              dsimp only [det2D]
              simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
                Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
              ring
            have heq_t : det2D (((1 - t) • V0_tgt q.2.1 + t • V1_tgt q.2.2.2) -
                ((1 - t) • V0_tgt q.1 + t • V1_tgt q.2.2.2))
                (((1 - t) • V0_tgt q.2.2.1 + t • V1_tgt q.2.2.2) -
                ((1 - t) • V0_tgt q.1 + t • V1_tgt q.2.2.2)) =
                (1 - t) ^ 2 * det2D (V0_tgt q.2.1 - V0_tgt q.1) (V0_tgt q.2.2.1 - V0_tgt q.1) := by
              dsimp only [det2D]
              simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
                Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
              ring
            rw [heq_d, heq_t]
            exact ⟨mul_pos (pow_pos h1mt 2) hd_d, by
              calc 0 < (1 - t) ^ 2 * ((σ₂ : ℝ) *
                  det2D (V0_tgt q.2.1 - V0_tgt q.1) (V0_tgt q.2.2.1 - V0_tgt q.1)) :=
                    mul_pos (pow_pos h1mt 2) hd_t
                _ = _ := by ring⟩
          · rcases List.mem_flatMap.mp hII with ⟨q, hq, he_pair⟩
            obtain ⟨hd_d, hd_t⟩ := hDetII q hq
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he_pair
            rcases he_pair with rfl | rfl
            · have heq_d : det2D (((1 - t) • V0_dom q.2.1 + t • V1_dom q.2.2.2) -
                  ((1 - t) • V0_dom q.1 + t • V1_dom q.2.2.2))
                  (((1 - t) • V0_dom q.2.1 + t • V1_dom q.2.2.1) -
                  ((1 - t) • V0_dom q.1 + t • V1_dom q.2.2.2)) =
                  t * (1 - t) * det2D (V0_dom q.2.1 - V0_dom q.1) (V1_dom q.2.2.1 - V1_dom q.2.2.2) := by
                dsimp only [det2D]
                simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
                  Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
                ring
              have heq_t : det2D (((1 - t) • V0_tgt q.2.1 + t • V1_tgt q.2.2.2) -
                  ((1 - t) • V0_tgt q.1 + t • V1_tgt q.2.2.2))
                  (((1 - t) • V0_tgt q.2.1 + t • V1_tgt q.2.2.1) -
                  ((1 - t) • V0_tgt q.1 + t • V1_tgt q.2.2.2)) =
                  t * (1 - t) * det2D (V0_tgt q.2.1 - V0_tgt q.1) (V1_tgt q.2.2.1 - V1_tgt q.2.2.2) := by
                dsimp only [det2D]
                simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
                  Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
                ring
              rw [heq_d, heq_t]
              exact ⟨mul_pos (mul_pos ht0 h1mt) hd_d, by
                calc 0 < (t * (1 - t)) * ((σ₂ : ℝ) *
                    det2D (V0_tgt q.2.1 - V0_tgt q.1) (V1_tgt q.2.2.1 - V1_tgt q.2.2.2)) :=
                      mul_pos (mul_pos ht0 h1mt) hd_t
                  _ = _ := by ring⟩
            · have heq_d : det2D (((1 - t) • V0_dom q.2.1 + t • V1_dom q.2.2.1) -
                  ((1 - t) • V0_dom q.1 + t • V1_dom q.2.2.2))
                  (((1 - t) • V0_dom q.1 + t • V1_dom q.2.2.1) -
                  ((1 - t) • V0_dom q.1 + t • V1_dom q.2.2.2)) =
                  t * (1 - t) * det2D (V0_dom q.2.1 - V0_dom q.1) (V1_dom q.2.2.1 - V1_dom q.2.2.2) := by
                dsimp only [det2D]
                simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
                  Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
                ring
              have heq_t : det2D (((1 - t) • V0_tgt q.2.1 + t • V1_tgt q.2.2.1) -
                  ((1 - t) • V0_tgt q.1 + t • V1_tgt q.2.2.2))
                  (((1 - t) • V0_tgt q.1 + t • V1_tgt q.2.2.1) -
                  ((1 - t) • V0_tgt q.1 + t • V1_tgt q.2.2.2)) =
                  t * (1 - t) * det2D (V0_tgt q.2.1 - V0_tgt q.1) (V1_tgt q.2.2.1 - V1_tgt q.2.2.2) := by
                dsimp only [det2D]
                simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
                  Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
                ring
              rw [heq_d, heq_t]
              exact ⟨mul_pos (mul_pos ht0 h1mt) hd_d, by
                calc 0 < (t * (1 - t)) * ((σ₂ : ℝ) *
                    det2D (V0_tgt q.2.1 - V0_tgt q.1) (V1_tgt q.2.2.1 - V1_tgt q.2.2.2)) :=
                      mul_pos (mul_pos ht0 h1mt) hd_t
                  _ = _ := by ring⟩
        · rcases List.mem_map.mp hIII with ⟨q, hq, rfl⟩
          obtain ⟨hd_d, hd_t⟩ := hDetIII q hq
          have heq_d : det2D (((1 - t) • V0_dom q.1 + t • V1_dom q.2.2.1) -
              ((1 - t) • V0_dom q.1 + t • V1_dom q.2.1))
              (((1 - t) • V0_dom q.1 + t • V1_dom q.2.2.2) -
              ((1 - t) • V0_dom q.1 + t • V1_dom q.2.1)) =
              t ^ 2 * det2D (V1_dom q.2.2.1 - V1_dom q.2.1) (V1_dom q.2.2.2 - V1_dom q.2.1) := by
            dsimp only [det2D]
            simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
              Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
            ring
          have heq_t : det2D (((1 - t) • V0_tgt q.1 + t • V1_tgt q.2.2.1) -
              ((1 - t) • V0_tgt q.1 + t • V1_tgt q.2.1))
              (((1 - t) • V0_tgt q.1 + t • V1_tgt q.2.2.2) -
              ((1 - t) • V0_tgt q.1 + t • V1_tgt q.2.1)) =
              t ^ 2 * det2D (V1_tgt q.2.2.1 - V1_tgt q.2.1) (V1_tgt q.2.2.2 - V1_tgt q.2.1) := by
            dsimp only [det2D]
            simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
              Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
            ring
          rw [heq_d, heq_t]
          exact ⟨mul_pos (pow_pos ht0 2) hd_d, by
            calc 0 < t ^ 2 * ((σ₂ : ℝ) *
                det2D (V1_tgt q.2.2.1 - V1_tgt q.2.1) (V1_tgt q.2.2.2 - V1_tgt q.2.1)) :=
                  mul_pos (pow_pos ht0 2) hd_t
              _ = _ := by ring⟩
      have hDetSl : ∀ τ ∈ sliceTris,
          0 < det2D (V_sl_dom τ.2.1 - V_sl_dom τ.1) (V_sl_dom τ.2.2 - V_sl_dom τ.1) ∧
          0 < (σ₂ : ℝ) * det2D (V_sl_tgt τ.2.1 - V_sl_tgt τ.1) (V_sl_tgt τ.2.2 - V_sl_tgt τ.1) := by
        intro τ hτ
        have he : (pairOf τ.1, pairOf τ.2.1, pairOf τ.2.2) ∈ blocks.flatMap Prod.snd := by
          rw [← hMapBlocks]; exact List.mem_map_of_mem hτ
        exact hDetRaw _ he
      have hεt_in_1 : ε * t ∈ Set.Ioc (0 : ℝ) ε₁ :=
        ⟨mul_pos hε_in_1.1 ht0, le_trans (mul_le_of_le_one_right (le_of_lt hε_in_1.1) (le_of_lt ht1)) hε_in_1.2⟩
      obtain ⟨hSimp_Kst, hSimp_Γst, _⟩ := hWedge.2.2.2.2.2.2.2.2.2.2 (ε * t) hεt_in_1
      have hLen_Kst : (Ks_fn (ε * t)).length = M_s := List.length_ofFn
      have hLen_Γst : (Γs_fn (ε * t)).length = M_s := List.length_ofFn
      obtain ⟨hSimp_Kst_sub, _, _, hDisk_Kst_sub⟩ :=
        hSubdivInv (Ks_fn (ε * t)) subPts_t hSimp_Kst (fun m hm => hChain_t m (hLen_Kst ▸ hm))
      obtain ⟨hSimp_Γst_sub, _, _, hDisk_Γst_sub⟩ :=
        hSubdivInv (Γs_fn (ε * t)) subPts_t hSimp_Γst (fun m hm => hChain_t m (hLen_Γst ▸ hm))
      obtain ⟨_, _hInj_Vsldom, hNodup_sl, hPW_sl_dom, hCov_sl_dom, hInter_sl_dom⟩ :=
        hMeshConf K_sl V_sl_dom 1 (subdivPoly2D (Ks_fn (ε * t)) subPts_t) bdryIdx_t sliceTris intEdges_t
          (Or.inl rfl) hSimp_Kst_sub hSliceNe
          (fun τ hτ => by simpa using (hDetSl τ hτ).1) hVertInc_t hBdryDom_t
          ⟨hEdgesNodup_t, hEdgesPerm_t⟩
      have hLen_subt_eq :
          (subdivPoly2D (Ks_fn (ε * t)) subPts_t).length =
          (subdivPoly2D (Γs_fn (ε * t)) subPts_t).length :=
        hSubdivLenEq _ _ subPts_t (hLen_Kst.trans hLen_Γst.symm)
      obtain ⟨_, _hInj_Vsltgt, _, _, hCov_sl_tgt, hInter_sl_tgt⟩ :=
        hMeshConf K_sl V_sl_tgt σ₂ (subdivPoly2D (Γs_fn (ε * t)) subPts_t) bdryIdx_t sliceTris intEdges_t
          hσ₂_cases hSimp_Γst_sub hSliceNe
          (fun τ hτ => (hDetSl τ hτ).2) hVertInc_t hBdryTgt_t
          ⟨hEdgesNodup_t, hLen_subt_eq ▸ hEdgesPerm_t⟩
      refine ⟨K_sl, pairOf, sliceTris, hInjPair, hMapBlocks, hNodup_sl, hDetSl, hPW_sl_dom,
        hCov_sl_dom.trans hDisk_Kst_sub, hCov_sl_tgt.trans hDisk_Γst_sub,
        fun τ₁ hτ₁ τ₂ hτ₂ => ⟨hInter_sl_dom τ₁ hτ₁ τ₂ hτ₂, hInter_sl_tgt τ₁ hτ₁ τ₂ hτ₂⟩, ?_⟩
      intro B hB p
      dsimp only [blocks] at hB
      rcases List.mem_append.mp hB with hI_II | hIII
      · rcases List.mem_append.mp hI_II with hI | hII
        · rcases List.mem_map.mp hI with ⟨q, hq, rfl⟩
          have hSl := hSlabI (V0_dom q.1) (V0_dom q.2.1) (V0_dom q.2.2.1) (V1_dom q.2.2.2)
            (V0_tgt q.1) (V0_tgt q.2.1) (V0_tgt q.2.2.1) (V1_tgt q.2.2.2) z₀_tgt slope_s
          have hd : 0 < tetDet (mkPairI q).1 := by rw [hSl.1]; exact (hDetI q hq).1
          have htI := (hSl.2.2 hd).2.2 t ⟨le_of_lt ht0, le_of_lt ht1⟩ p
          refine ⟨?_, ?_⟩
          · simp only [List.mem_singleton, exists_eq_left]
            exact htI.1
          · intro e he β₀ β₁ β₂ _ _ _ hβsum hp_eq
            rw [List.mem_singleton.mp he] at hp_eq ⊢
            rw [hp_eq]
            exact htI.2 β₀ β₁ β₂ hβsum
        · rcases List.mem_map.mp hII with ⟨q, hq, rfl⟩
          have hSl := hSlabII (V0_dom q.1) (V0_dom q.2.1) (V1_dom q.2.2.1) (V1_dom q.2.2.2)
            (V0_tgt q.1) (V0_tgt q.2.1) (V1_tgt q.2.2.1) (V1_tgt q.2.2.2) z₀_tgt slope_s
          have hd : 0 < tetDet (mkPairII q).1 := by rw [hSl.1]; exact (hDetII q hq).1
          have htII := (hSl.2.2 hd).2.2.2.2 t ht
          refine ⟨?_, ?_⟩
          · rw [htII.2.2.1 p, Set.mem_union, hTriHull_iff, hTriHull_iff]
            simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
          · intro e he β₀ β₁ β₂ _ _ _ hβsum hp_eq
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl
            · rw [hp_eq]; exact (htII.2.2.2 β₀ β₁ β₂ hβsum).1
            · rw [hp_eq]; exact (htII.2.2.2 β₀ β₁ β₂ hβsum).2
      · rcases List.mem_map.mp hIII with ⟨q, hq, rfl⟩
        have hSl := hSlabIII (V0_dom q.1) (V1_dom q.2.1) (V1_dom q.2.2.1) (V1_dom q.2.2.2)
          (V0_tgt q.1) (V1_tgt q.2.1) (V1_tgt q.2.2.1) (V1_tgt q.2.2.2) z₀_tgt slope_s
        have hd : 0 < tetDet (mkPairIII q).1 := by rw [hSl.1]; exact (hDetIII q hq).1
        have htIII := (hSl.2.2 hd).2.2.2 t ⟨le_of_lt ht0, le_of_lt ht1⟩ p
        refine ⟨?_, ?_⟩
        · simp only [List.mem_singleton, exists_eq_left]
          exact htIII.1
        · intro e he β₀ β₁ β₂ _ _ _ hβsum hp_eq
          rw [List.mem_singleton.mp he] at hp_eq ⊢
          rw [hp_eq]
          exact htIII.2 β₀ β₁ β₂ hβsum

    
    have hDside_eq : D_side = {x : R3 | ∃ H ∈ cells_side, x ∈ polyCellSet H} := by
      ext x
      simp only [D_side, cells_side, Set.mem_setOf_eq, List.mem_map]
      constructor
      · rintro ⟨hx_cube, hx2_nn, hx_disk⟩
        have hx2_le1 : x 2 ≤ 1 := (abs_le.mp (hx_cube 2)).2
        have hx_mk : mkCubePt (x 0, x 1) (x 2) = x := hMk_self x
        rcases eq_or_lt_of_le hx2_nn with hx2_0 | hx2_pos
        · have hz0 : x 2 = 0 := hx2_0.symm
          rw [hz0, mul_zero, hZero_dom, ← hCov_dom0] at hx_disk
          rcases Set.mem_iUnion₂.mp hx_disk with ⟨d, hd_mem, hp_d⟩
          obtain ⟨q, hq, hq_eq⟩ := hBaseCov d hd_mem
          obtain ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβsum, hp_eq⟩ :=
            (hTriHull_iff d.1 d.2.1 d.2.2 (x 0, x 1)).mp hp_d
          have hP_mem : mkPairI q ∈ allPairs := by
            rw [hallPairs_eq]
            exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hq))
          refine ⟨tetCell (mkPairI q).1, ⟨mkPairI q, hP_mem, rfl⟩, ?_⟩
          rw [← hx_mk, hz0]
          have hSl := hSlabI (V0_dom q.1) (V0_dom q.2.1) (V0_dom q.2.2.1) (V1_dom q.2.2.2)
            (V0_tgt q.1) (V0_tgt q.2.1) (V0_tgt q.2.2.1) (V1_tgt q.2.2.2) z₀_tgt slope_s
          have hd : 0 < tetDet (mkPairI q).1 := by rw [hSl.1]; exact (hDetI q hq).1
          rw [((hSl.2.2 hd).2.2 0 ⟨le_rfl, zero_le_one⟩ (x 0, x 1)).1]
          refine ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβsum, ?_⟩
          simp only [sub_zero, one_smul, zero_smul, add_zero]
          have h1 : V0_dom q.1 = d.1 := congrArg Prod.fst hq_eq
          have h2 : V0_dom q.2.1 = d.2.1 := congrArg (Prod.fst ∘ Prod.snd) hq_eq
          have h3 : V0_dom q.2.2.1 = d.2.2 := congrArg (Prod.snd ∘ Prod.snd) hq_eq
          rw [h1, h2, h3]
          exact hp_eq
        · rcases eq_or_lt_of_le hx2_le1 with hx2_1 | hx2_lt1
          · rw [hx2_1, mul_one, ← hDisk_Ks1sub, ← hCov_top_dom] at hx_disk
            rcases Set.mem_iUnion₂.mp hx_disk with ⟨τ, hτ, hp_τ⟩
            rcases List.mem_map.mp hτ with ⟨q, hq, rfl⟩
            obtain ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβsum, hp_eq⟩ :=
              (hTriHull_iff _ _ _ (x 0, x 1)).mp hp_τ
            have hP_mem : mkPairIII q ∈ allPairs := by
              rw [hallPairs_eq]
              exact List.mem_append_right _ (List.mem_map_of_mem hq)
            refine ⟨tetCell (mkPairIII q).1, ⟨mkPairIII q, hP_mem, rfl⟩, ?_⟩
            rw [← hx_mk, hx2_1]
            have hSl := hSlabIII (V0_dom q.1) (V1_dom q.2.1) (V1_dom q.2.2.1) (V1_dom q.2.2.2)
              (V0_tgt q.1) (V1_tgt q.2.1) (V1_tgt q.2.2.1) (V1_tgt q.2.2.2) z₀_tgt slope_s
            have hd : 0 < tetDet (mkPairIII q).1 := by rw [hSl.1]; exact (hDetIII q hq).1
            rw [((hSl.2.2 hd).2.2.2 1 ⟨zero_le_one, le_rfl⟩ (x 0, x 1)).1]
            refine ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβsum, ?_⟩
            simpa only [sub_self, zero_smul, zero_add, one_smul] using hp_eq
          · obtain ⟨K_sl, pairOf, sliceTris, _, hMapB, _, _, _, hCov_t, _, _, hBlkIff⟩ :=
              hSliceAt (x 2) ⟨hx2_pos, hx2_lt1⟩
            rw [← hCov_t] at hx_disk
            rcases Set.mem_iUnion₂.mp hx_disk with ⟨τ, hτ, hp_τ⟩
            obtain ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβsum, hp_eq⟩ :=
              (hTriHull_iff _ _ _ (x 0, x 1)).mp hp_τ
            have he_mem : (pairOf τ.1, pairOf τ.2.1, pairOf τ.2.2) ∈ blocks.flatMap Prod.snd := by
              rw [← hMapB]; exact List.mem_map_of_mem hτ
            rcases List.mem_flatMap.mp he_mem with ⟨B, hB, heB⟩
            refine ⟨tetCell B.1.1, ⟨B.1, List.mem_map_of_mem hB, rfl⟩, ?_⟩
            rw [← hx_mk]
            exact ((hBlkIff B hB (x 0, x 1)).1).mpr
              ⟨(pairOf τ.1, pairOf τ.2.1, pairOf τ.2.2), heB, β₀, β₁, β₂,
                hβ₀, hβ₁, hβ₂, hβsum, hp_eq⟩
      · rintro ⟨_, ⟨P, hP, rfl⟩, hx⟩
        have hx2_Icc : x 2 ∈ Set.Icc (0 : ℝ) 1 := (hPairBasic P hP).2.2.2 x hx
        obtain ⟨hx2_0, hx2_1⟩ := hx2_Icc
        have hx_disk_and_sq : (x 0, x 1) ∈ jordanDisk2D (Ks_fn (ε * x 2)) ∧
            |(x 0, x 1).1| < 1 ∧ |(x 0, x 1).2| < 1 := by
          rcases eq_or_lt_of_le hx2_0 with hz0 | hz_pos
          · have hz : x 2 = 0 := hz0.symm
            have hp0 := (hAtZ0 P hP x hx hz).1
            rw [hz, mul_zero, hZero_dom]
            exact ⟨hp0, hK0_sq hp0⟩
          · rcases eq_or_lt_of_le hx2_1 with hz1 | hz_lt1
            · obtain ⟨τ, hτ, β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβsum, hp_eq, _⟩ :=
                hAtZ1 P hP x hx hz1
              have hp_in : (x 0, x 1) ∈ jordanDisk2D (Ks_fn ε) := by
                rw [← hDisk_Ks1sub, ← hCov_top_dom]
                exact Set.mem_iUnion₂.mpr ⟨τ, hτ,
                  (hTriHull_iff _ _ _ _).mpr ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβsum, hp_eq⟩⟩
              rw [hz1, mul_one]
              exact ⟨hp_in, hKs_sq_ε hp_in⟩
            · obtain ⟨K_sl, pairOf, sliceTris, _, hMapB, _, _, _, hCov_t, _, _, hBlkIff⟩ :=
                hSliceAt (x 2) ⟨hz_pos, hz_lt1⟩
              rcases List.mem_map.mp hP with ⟨B, hB, rfl⟩
              have hx_mk : mkCubePt (x 0, x 1) (x 2) = x := hMk_self x
              rw [← hx_mk] at hx
              obtain ⟨e, heB, β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβsum, hp_eq⟩ :=
                ((hBlkIff B hB (x 0, x 1)).1).mp hx
              have he_raw : e ∈ sliceTris.map (fun τ => (pairOf τ.1, pairOf τ.2.1, pairOf τ.2.2)) := by
                rw [hMapB]; exact List.mem_flatMap.mpr ⟨B, hB, heB⟩
              rcases List.mem_map.mp he_raw with ⟨τ, hτ, rfl⟩
              have hp_in : (x 0, x 1) ∈ jordanDisk2D (Ks_fn (ε * x 2)) := by
                rw [← hCov_t]
                exact Set.mem_iUnion₂.mpr ⟨τ, hτ,
                  (hTriHull_iff _ _ _ _).mpr ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβsum, hp_eq⟩⟩
              have hεt_side : ε * x 2 ∈ Set.Ioc (0 : ℝ) ε_side :=
                ⟨mul_pos hε_in_side.1 hz_pos,
                 le_trans (mul_le_of_le_one_right (le_of_lt hε_in_side.1) (le_of_lt hz_lt1))
                   hε_in_side.2⟩
              exact ⟨hp_in, (hClear (ε * x 2) hεt_side).1 hp_in⟩
        refine ⟨?_, hx2_0, hx_disk_and_sq.1⟩
        intro i
        fin_cases i
        · change |x 0| ≤ 1; exact le_of_lt hx_disk_and_sq.2.1
        · change |x 1| ≤ 1; exact le_of_lt hx_disk_and_sq.2.2
        · change |x 2| ≤ 1; exact abs_le.mpr ⟨by linarith, hx2_1⟩

    
    have hPart_side : IsPolyCellPartition D_side cells_side := by
      refine ⟨?_, ?_, hDside_eq⟩
      · intro H hH
        rcases List.mem_map.mp hH with ⟨P, hP, rfl⟩
        exact (hPairBasic P hP).2.1
      · intro i j hij
        rw [Set.disjoint_left]
        intro x hxi hxj
        have hlen_cells : cells_side.length = blocks.length := by
          dsimp only [cells_side, allPairs]; simp
        let ib : Fin blocks.length := ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hlen_cells⟩
        let jb : Fin blocks.length := ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hlen_cells⟩
        have hij_b : ib ≠ jb :=
          fun h => hij (Fin.ext (congrArg (fun u : Fin blocks.length => u.val) h))
        have hci : cells_side[i.val]'i.isLt = tetCell (blocks[ib.val]'ib.isLt).1.1 := by
          dsimp only [cells_side, allPairs, ib]; simp
        have hcj : cells_side[j.val]'j.isLt = tetCell (blocks[jb.val]'jb.isLt).1.1 := by
          dsimp only [cells_side, allPairs, jb]; simp
        change x ∈ interior (polyCellSet (cells_side[i.val]'i.isLt)) at hxi
        change x ∈ interior (polyCellSet (cells_side[j.val]'j.isLt)) at hxj
        rw [hci] at hxi
        rw [hcj] at hxj
        let Bi := blocks[ib.val]'ib.isLt
        let Bj := blocks[jb.val]'jb.isLt
        have hBi_mem : Bi ∈ blocks := List.getElem_mem _
        have hBj_mem : Bj ∈ blocks := List.getElem_mem _
        have hPi_mem : Bi.1 ∈ allPairs := List.mem_map_of_mem hBi_mem
        have hdi : 0 < tetDet Bi.1.1 := (hPairBasic Bi.1 hPi_mem).1
        
        have ht_Ioo : x 2 ∈ Set.Ioo (0 : ℝ) 1 := by
          have hb_pos := ((hTetBary Bi.1.1 Bi.1.2 hdi).2.1 x).mp hxi
          have hx_exp := (hTetBary Bi.1.1 Bi.1.2 hdi).2.2.2.2 x
          have hb_sum : tetBary0 Bi.1.1 x + tetBary1 Bi.1.1 x +
              tetBary2 Bi.1.1 x + tetBary3 Bi.1.1 x = 1 := by
            unfold tetBary0; ring
          have hPi' := hPi_mem
          rw [hallPairs_eq] at hPi'
          rcases List.mem_append.mp hPi' with hI_II | hIII
          · rcases List.mem_append.mp hI_II with hI | hII
            · rcases List.mem_map.mp hI with ⟨q, _, hEqP⟩
              have hv0 : Bi.1.1.1 2 = 0 := by rw [← hEqP]; exact hMk_2 _ 0
              have hv1 : Bi.1.1.2.1 2 = 0 := by rw [← hEqP]; exact hMk_2 _ 0
              have hv2 : Bi.1.1.2.2.1 2 = 0 := by rw [← hEqP]; exact hMk_2 _ 0
              have hv3 : Bi.1.1.2.2.2 2 = 1 := by rw [← hEqP]; exact hMk_2 _ 1
              have hz_eq : x 2 = tetBary3 Bi.1.1 x := by
                have h2 := congrArg (fun v : R3 => v 2) hx_exp
                simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hv0, hv1, hv2, hv3] at h2
                linarith
              exact ⟨by linarith [hb_pos.2.2.2], by linarith [hb_pos.1, hb_pos.2.1, hb_pos.2.2.1]⟩
            · rcases List.mem_map.mp hII with ⟨q, _, hEqP⟩
              have hv0 : Bi.1.1.1 2 = 0 := by rw [← hEqP]; exact hMk_2 _ 0
              have hv1 : Bi.1.1.2.1 2 = 0 := by rw [← hEqP]; exact hMk_2 _ 0
              have hv2 : Bi.1.1.2.2.1 2 = 1 := by rw [← hEqP]; exact hMk_2 _ 1
              have hv3 : Bi.1.1.2.2.2 2 = 1 := by rw [← hEqP]; exact hMk_2 _ 1
              have hz_eq : x 2 = tetBary2 Bi.1.1 x + tetBary3 Bi.1.1 x := by
                have h2 := congrArg (fun v : R3 => v 2) hx_exp
                simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hv0, hv1, hv2, hv3] at h2
                linarith
              exact ⟨by linarith [hb_pos.2.2.1, hb_pos.2.2.2], by linarith [hb_pos.1, hb_pos.2.1]⟩
          · rcases List.mem_map.mp hIII with ⟨q, _, hEqP⟩
            have hv0 : Bi.1.1.1 2 = 0 := by rw [← hEqP]; exact hMk_2 _ 0
            have hv1 : Bi.1.1.2.1 2 = 1 := by rw [← hEqP]; exact hMk_2 _ 1
            have hv2 : Bi.1.1.2.2.1 2 = 1 := by rw [← hEqP]; exact hMk_2 _ 1
            have hv3 : Bi.1.1.2.2.2 2 = 1 := by rw [← hEqP]; exact hMk_2 _ 1
            have hz_eq : x 2 = tetBary1 Bi.1.1 x + tetBary2 Bi.1.1 x + tetBary3 Bi.1.1 x := by
              have h2 := congrArg (fun v : R3 => v 2) hx_exp
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hv0, hv1, hv2, hv3] at h2
              linarith
            exact ⟨by linarith [hb_pos.2.1, hb_pos.2.2.1, hb_pos.2.2.2], by linarith [hb_pos.1]⟩
        let t := x 2
        obtain ⟨K_sl, pairOf, sliceTris, hInjP, hMapB, hNodupSl, _, hPW_sl, _, _, _, hBlkIff⟩ :=
          hSliceAt t ht_Ioo
        let V_sl_dom : Fin K_sl → ℝ × ℝ := fun α =>
          (1 - t) • V0_dom (pairOf α).1 + t • V1_dom (pairOf α).2
        have hOpenSlice : IsOpen {p : ℝ × ℝ |
            mkCubePt p t ∈ interior (polyCellSet (tetCell Bi.1.1)) ∩
                           interior (polyCellSet (tetCell Bj.1.1))} :=
          (isOpen_interior.inter isOpen_interior).preimage (hCont_mk_z t)
        have hp_in_open : (x 0, x 1) ∈ {p : ℝ × ℝ |
            mkCubePt p t ∈ interior (polyCellSet (tetCell Bi.1.1)) ∩
                           interior (polyCellSet (tetCell Bj.1.1))} := by
          rw [Set.mem_setOf_eq]
          dsimp only [t]
          rw [hMk_self x]
          exact ⟨hxi, hxj⟩
        obtain ⟨ρ, hρ_pos, hBallSub⟩ := Metric.isOpen_iff.mp hOpenSlice (x 0, x 1) hp_in_open
        let allSegs : List ((ℝ × ℝ) × (ℝ × ℝ)) := sliceTris.flatMap (fun τ =>
          [(V_sl_dom τ.1, V_sl_dom τ.2.1),
           (V_sl_dom τ.2.1, V_sl_dom τ.2.2),
           (V_sl_dom τ.2.2, V_sl_dom τ.1)])
        obtain ⟨p₀, hp₀_dist, hp₀_avoid⟩ := hSegAvoid (x 0, x 1) ρ hρ_pos allSegs
        obtain ⟨hp₀_int_i, hp₀_int_j⟩ := hBallSub hp₀_dist
        obtain ⟨ei, hei_B, β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβsum, hp₀_ei⟩ :=
          ((hBlkIff Bi hBi_mem p₀).1).mp (interior_subset hp₀_int_i)
        obtain ⟨ej, hej_B, γ₀, γ₁, γ₂, hγ₀, hγ₁, hγ₂, hγsum, hp₀_ej⟩ :=
          ((hBlkIff Bj hBj_mem p₀).1).mp (interior_subset hp₀_int_j)
        have hInjPair3 : Function.Injective
            (fun τ : Fin K_sl × Fin K_sl × Fin K_sl => (pairOf τ.1, pairOf τ.2.1, pairOf τ.2.2)) := by
          rintro ⟨a₁, a₂, a₃⟩ ⟨b₁, b₂, b₃⟩ h
          exact Prod.ext (hInjP (congrArg Prod.fst h))
            (Prod.ext (hInjP (congrArg (Prod.fst ∘ Prod.snd) h))
              (hInjP (congrArg (Prod.snd ∘ Prod.snd) h)))
        have hRawNodup : (blocks.flatMap Prod.snd).Nodup := by
          rw [← hMapB]
          exact hNodupSl.map hInjPair3
        have hei_ne_ej : ei ≠ ej := fun hEq => by
          rw [hEq] at hei_B
          exact hFlatMapDisj blocks Prod.snd hRawNodup hij_b hei_B hej_B
        have hei_map : ei ∈ sliceTris.map (fun τ => (pairOf τ.1, pairOf τ.2.1, pairOf τ.2.2)) := by
          rw [hMapB]; exact List.mem_flatMap.mpr ⟨Bi, hBi_mem, hei_B⟩
        have hej_map : ej ∈ sliceTris.map (fun τ => (pairOf τ.1, pairOf τ.2.1, pairOf τ.2.2)) := by
          rw [hMapB]; exact List.mem_flatMap.mpr ⟨Bj, hBj_mem, hej_B⟩
        rcases List.mem_map.mp hei_map with ⟨τi, hτi, rfl⟩
        rcases List.mem_map.mp hej_map with ⟨τj, hτj, rfl⟩
        have hτ_ne : τi ≠ τj := fun hEq => hei_ne_ej (by rw [hEq])
        have hp₀_not_edge : ∀ τ ∈ sliceTris,
            p₀ ∉ triEdges2D (V_sl_dom τ.1, V_sl_dom τ.2.1, V_sl_dom τ.2.2) := by
          intro τ hτ hEdge
          rcases hEdge with (h1 | h2) | h3
          · exact hp₀_avoid (V_sl_dom τ.1, V_sl_dom τ.2.1)
              (List.mem_flatMap.mpr ⟨τ, hτ, by simp⟩) h1
          · exact hp₀_avoid (V_sl_dom τ.2.1, V_sl_dom τ.2.2)
              (List.mem_flatMap.mpr ⟨τ, hτ, by simp⟩) h2
          · exact hp₀_avoid (V_sl_dom τ.2.2, V_sl_dom τ.1)
              (List.mem_flatMap.mpr ⟨τ, hτ, by simp⟩) h3
        have hp₀_triInt_i : p₀ ∈ triInt2D (V_sl_dom τi.1, V_sl_dom τi.2.1, V_sl_dom τi.2.2) :=
          ⟨(hTriHull_iff _ _ _ p₀).mpr ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβsum, hp₀_ei⟩,
           hp₀_not_edge τi hτi⟩
        have hp₀_triInt_j : p₀ ∈ triInt2D (V_sl_dom τj.1, V_sl_dom τj.2.1, V_sl_dom τj.2.2) :=
          ⟨(hTriHull_iff _ _ _ p₀).mpr ⟨γ₀, γ₁, γ₂, hγ₀, hγ₁, hγ₂, hγsum, hp₀_ej⟩,
           hp₀_not_edge τj hτj⟩
        rcases List.mem_iff_getElem.mp hτi with ⟨ii, hii, hτi_eq⟩
        rcases List.mem_iff_getElem.mp hτj with ⟨jj, hjj, hτj_eq⟩
        have hij_idx : ii ≠ jj := fun h => hτ_ne (by rw [← hτi_eq, ← hτj_eq]; congr 1)
        have hPW_get := List.pairwise_iff_getElem.mp hPW_sl
        have hDisj_ij : Disjoint
            (triInt2D (V_sl_dom τi.1, V_sl_dom τi.2.1, V_sl_dom τi.2.2))
            (triInt2D (V_sl_dom τj.1, V_sl_dom τj.2.1, V_sl_dom τj.2.2)) := by
          rw [← hτi_eq, ← hτj_eq]
          rcases lt_trichotomy ii jj with hlt | heq | hgt
          · exact hPW_get ii jj hii hjj hlt
          · exact absurd heq hij_idx
          · exact (hPW_get jj ii hjj hii hgt).symm
        exact Set.disjoint_left.mp hDisj_ij hp₀_triInt_i hp₀_triInt_j

    
    have hOverlap : ∀ P₁ ∈ allPairs, ∀ P₂ ∈ allPairs,
        ∀ x ∈ polyCellSet (tetCell P₁.1), x ∈ polyCellSet (tetCell P₂.1) →
        tetAffineMap P₁.1 P₁.2 x = tetAffineMap P₂.1 P₂.2 x := by
      intro P₁ hP₁ P₂ hP₂ x hx₁ hx₂
      obtain ⟨hx2_0, hx2_1⟩ := (hPairBasic P₁ hP₁).2.2.2 x hx₁
      rcases eq_or_lt_of_le hx2_0 with hz0 | hz_pos
      · rw [(hAtZ0 P₁ hP₁ x hx₁ hz0.symm).2, (hAtZ0 P₂ hP₂ x hx₂ hz0.symm).2]
      · rcases eq_or_lt_of_le hx2_1 with hz1 | hz_lt1
        · obtain ⟨τ₁, hτ₁, α₀, α₁, α₂, hα₀, hα₁, hα₂, hα, hp₁, hM₁⟩ := hAtZ1 P₁ hP₁ x hx₁ hz1
          obtain ⟨τ₂, hτ₂, β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβ, hp₂, hM₂⟩ := hAtZ1 P₂ hP₂ x hx₂ hz1
          have hTgtEq := hBaryTransfer V1_dom V1_tgt rawTopTris
            (fun τ hτ => ne_of_gt (by simpa using hDetTop_dom τ hτ)) hInter_top_dom
            hτ₁ hτ₂ hα₀ hα₁ hα₂ hα hβ₀ hβ₁ hβ₂ hβ (hp₁.symm.trans hp₂)
          rw [hM₁, hM₂, hTgtEq]
        · obtain ⟨K_sl, pairOf, sliceTris, _, hMapB, _, hDetSl, _, _, _, hInterSl, hBlkIff⟩ :=
            hSliceAt (x 2) ⟨hz_pos, hz_lt1⟩
          rcases List.mem_map.mp hP₁ with ⟨B₁, hB₁, rfl⟩
          rcases List.mem_map.mp hP₂ with ⟨B₂, hB₂, rfl⟩
          have hx_mk : mkCubePt (x 0, x 1) (x 2) = x := hMk_self x
          rw [← hx_mk] at hx₁ hx₂ ⊢
          obtain ⟨e₁, he₁B, α₀, α₁, α₂, hα₀, hα₁, hα₂, hα, hp₁⟩ :=
            ((hBlkIff B₁ hB₁ (x 0, x 1)).1).mp hx₁
          obtain ⟨e₂, he₂B, β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβ, hp₂⟩ :=
            ((hBlkIff B₂ hB₂ (x 0, x 1)).1).mp hx₂
          have hM₁ := (hBlkIff B₁ hB₁ (x 0, x 1)).2 e₁ he₁B α₀ α₁ α₂ hα₀ hα₁ hα₂ hα hp₁
          have hM₂ := (hBlkIff B₂ hB₂ (x 0, x 1)).2 e₂ he₂B β₀ β₁ β₂ hβ₀ hβ₁ hβ₂ hβ hp₂
          have he₁_map : e₁ ∈ sliceTris.map (fun τ => (pairOf τ.1, pairOf τ.2.1, pairOf τ.2.2)) := by
            rw [hMapB]; exact List.mem_flatMap.mpr ⟨B₁, hB₁, he₁B⟩
          have he₂_map : e₂ ∈ sliceTris.map (fun τ => (pairOf τ.1, pairOf τ.2.1, pairOf τ.2.2)) := by
            rw [hMapB]; exact List.mem_flatMap.mpr ⟨B₂, hB₂, he₂B⟩
          rcases List.mem_map.mp he₁_map with ⟨τ₁, hτ₁, rfl⟩
          rcases List.mem_map.mp he₂_map with ⟨τ₂, hτ₂, rfl⟩
          let V_sl_dom : Fin K_sl → ℝ × ℝ := fun α =>
            (1 - x 2) • V0_dom (pairOf α).1 + (x 2) • V1_dom (pairOf α).2
          let V_sl_tgt : Fin K_sl → ℝ × ℝ := fun α =>
            (1 - x 2) • V0_tgt (pairOf α).1 + (x 2) • V1_tgt (pairOf α).2
          have hTgtEq := hBaryTransfer V_sl_dom V_sl_tgt sliceTris
            (fun τ hτ => ne_of_gt (hDetSl τ hτ).1)
            (fun τa hτa τb hτb => (hInterSl τa hτa τb hτb).1)
            hτ₁ hτ₂ hα₀ hα₁ hα₂ hα hβ₀ hβ₁ hβ₂ hβ (hp₁.symm.trans hp₂)
          rw [hM₁, hM₂]
          exact congrArg (fun p => mkCubePt p (z₀_tgt + slope_s * x 2)) hTgtEq

    
    let Ψ_side : R3 → R3 := fun x =>
      match allPairs.find? (fun P => @decide (x ∈ polyCellSet (tetCell P.1))
          (Classical.propDecidable _)) with
      | some P => tetAffineMap P.1 P.2 x
      | none => 0

    have hEqOn_cell : ∀ P ∈ allPairs,
        Set.EqOn Ψ_side (tetAffineMap P.1 P.2) (polyCellSet (tetCell P.1)) := by
      intro P hP x hx
      dsimp only [Ψ_side]
      cases hFind : allPairs.find? (fun Q => @decide (x ∈ polyCellSet (tetCell Q.1))
          (Classical.propDecidable _)) with
      | none =>
        exfalso
        have hFalse := List.find?_eq_none.mp hFind P hP
        simp only [decide_eq_true_eq] at hFalse
        exact hFalse hx
      | some Q =>
        have hQ_mem : Q ∈ allPairs := List.mem_of_find?_eq_some hFind
        have hxQ : x ∈ polyCellSet (tetCell Q.1) := by
          simpa only [decide_eq_true_eq] using List.find?_some hFind
        exact hOverlap Q hQ_mem P hP x hxQ hx

    have hCont_side : ContinuousOn Ψ_side D_side := by
      rw [hDside_eq]
      have hClosedMap : ∀ (L : List (Tet3 × Tet3)),
          IsClosed {x : R3 | ∃ H ∈ L.map (fun P => tetCell P.1), x ∈ polyCellSet H} := by
        intro L
        induction L with
        | nil =>
          simp only [List.map_nil]
          have hE : {x : R3 | ∃ H ∈ ([] : List PolyCell3), x ∈ polyCellSet H} = ∅ := by
            ext x; simp
          rw [hE]
          exact isClosed_empty
        | cons Q tl ih_c =>
          have hU : {x : R3 | ∃ H ∈ (Q :: tl).map (fun P => tetCell P.1), x ∈ polyCellSet H} =
              polyCellSet (tetCell Q.1) ∪
              {x : R3 | ∃ H ∈ tl.map (fun P => tetCell P.1), x ∈ polyCellSet H} := by
            ext x; simp only [List.map_cons, List.mem_cons, exists_eq_or_imp,
              Set.mem_union, Set.mem_setOf_eq]
          rw [hU]
          exact (hClosedCell _).union ih_c
      have hSubCont : ∀ (L : List (Tet3 × Tet3)),
          (∀ P ∈ L, P ∈ allPairs) →
          ContinuousOn Ψ_side {x : R3 | ∃ H ∈ L.map (fun P => tetCell P.1), x ∈ polyCellSet H} := by
        intro L
        induction L with
        | nil =>
          intro _
          simp only [List.map_nil]
          have hEmpty : {x : R3 | ∃ H ∈ ([] : List PolyCell3), x ∈ polyCellSet H} = ∅ := by
            ext x; simp
          rw [hEmpty]
          exact continuousOn_empty Ψ_side
        | cons P₀ rest ih =>
          intro hSub
          have hP₀ : P₀ ∈ allPairs := hSub P₀ List.mem_cons_self
          have hRest : ∀ P ∈ rest, P ∈ allPairs := fun P hP => hSub P (List.mem_cons_of_mem _ hP)
          let S₀ := polyCellSet (tetCell P₀.1)
          let S_rest := {x : R3 | ∃ H ∈ rest.map (fun P => tetCell P.1), x ∈ polyCellSet H}
          have hUnion : {x : R3 | ∃ H ∈ (P₀ :: rest).map (fun P => tetCell P.1), x ∈ polyCellSet H} =
              S₀ ∪ S_rest := by
            ext x
            simp only [S₀, S_rest, List.map_cons, List.mem_cons, exists_eq_or_imp,
              Set.mem_union, Set.mem_setOf_eq]
          rw [hUnion]
          have hCont₀ : ContinuousOn Ψ_side S₀ :=
            ((tetAffineMap P₀.1 P₀.2).continuous_of_finiteDimensional.continuousOn).congr
              (hEqOn_cell P₀ hP₀)
          exact ContinuousOn.union_of_isClosed hCont₀ (ih hRest) (hClosedCell _) (hClosedMap rest)
      exact hSubCont allPairs (fun _ h => h)

    have hPA_side : IsPiecewiseAffineMapOn D_side Ψ_side := by
      refine ⟨hCont_side, cells_side, hPart_side, ?_⟩
      intro H hH
      rcases List.mem_map.mp hH with ⟨P, hP, rfl⟩
      exact ⟨tetAffineMap P.1 P.2, hEqOn_cell P hP⟩

    
    have hTarget_side : ∀ x ∈ D_side,
        ((Ψ_side x) 0, (Ψ_side x) 1) ∈ jordanDisk2D (Γs_fn (ε * x 2)) ∧
        (Ψ_side x) 2 = z₀_tgt + slope_s * (x 2) := by
      intro x hxD
      have hx_ex : ∃ H ∈ cells_side, x ∈ polyCellSet H := by
        rw [hDside_eq] at hxD; exact hxD
      rcases hx_ex with ⟨H, hH_mem, hxP⟩
      rcases List.mem_map.mp hH_mem with ⟨P, hP, rfl⟩
      have hΨ_eq : Ψ_side x = tetAffineMap P.1 P.2 x := hEqOn_cell P hP hxP
      rw [hΨ_eq]
      refine ⟨?_, (hPairBasic P hP).2.2.1 x⟩
      obtain ⟨hx2_0, hx2_1⟩ := (hPairBasic P hP).2.2.2 x hxP
      rcases eq_or_lt_of_le hx2_0 with hz0 | hz_pos
      · have hz : x 2 = 0 := hz0.symm
        obtain ⟨hp_in_K0, hMap0⟩ := hAtZ0 P hP x hxP hz
        rw [hMap0, hMk_0, hMk_1, Prod.mk.eta, hz, mul_zero, hZero_tgt]
        exact hMaps_φ0 hp_in_K0
      · rcases eq_or_lt_of_le hx2_1 with hz1 | hz_lt1
        · obtain ⟨τ, hτ, β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβsum, _, hMap1⟩ := hAtZ1 P hP x hxP hz1
          rw [hMap1, hMk_0, hMk_1, Prod.mk.eta, hz1, mul_one, ← hDisk_Γs1sub, ← hCov_top_tgt]
          exact Set.mem_iUnion₂.mpr ⟨τ, hτ,
            (hTriHull_iff _ _ _ _).mpr ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβsum, rfl⟩⟩
        · obtain ⟨K_sl, pairOf, sliceTris, _, hMapB, _, _, _, _, hCovTgt_t, _, hBlkIff⟩ :=
            hSliceAt (x 2) ⟨hz_pos, hz_lt1⟩
          rcases List.mem_map.mp hP with ⟨B, hB, rfl⟩
          have hx_mk : mkCubePt (x 0, x 1) (x 2) = x := hMk_self x
          rw [← hx_mk] at hxP ⊢
          obtain ⟨e, heB, β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβsum, hp_eq⟩ :=
            ((hBlkIff B hB (x 0, x 1)).1).mp hxP
          have hMap_t := (hBlkIff B hB (x 0, x 1)).2 e heB β₀ β₁ β₂ hβ₀ hβ₁ hβ₂ hβsum hp_eq
          have he_map : e ∈ sliceTris.map (fun τ => (pairOf τ.1, pairOf τ.2.1, pairOf τ.2.2)) := by
            rw [hMapB]; exact List.mem_flatMap.mpr ⟨B, hB, heB⟩
          rcases List.mem_map.mp he_map with ⟨τ, hτ, rfl⟩
          rw [hMk_2, hMap_t, hMk_0, hMk_1, Prod.mk.eta, ← hCovTgt_t]
          exact Set.mem_iUnion₂.mpr ⟨τ, hτ,
            (hTriHull_iff _ _ _ _).mpr ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβsum, rfl⟩⟩

    have hZ0_agree : ∀ x ∈ D_side, x 2 = 0 →
        Ψ_side x = mkCubePt (φ₀ (x 0, x 1)) z₀_tgt := by
      intro x hxD hz0
      rw [hDside_eq] at hxD
      rcases hxD with ⟨H, hH_mem, hxP⟩
      rcases List.mem_map.mp hH_mem with ⟨P, hP, rfl⟩
      rw [hEqOn_cell P hP hxP]
      exact (hAtZ0 P hP x hxP hz0).2

    
    have hInj_side : Set.InjOn Ψ_side D_side := by
      intro x₁ hx₁D x₂ hx₂D hΨ_eq
      have hz_eq_tgt : z₀_tgt + slope_s * (x₁ 2) = z₀_tgt + slope_s * (x₂ 2) := by
        rw [← (hTarget_side x₁ hx₁D).2, ← (hTarget_side x₂ hx₂D).2, hΨ_eq]
      have hz_eq : x₁ 2 = x₂ 2 := mul_left_cancel₀ hSlopeS_ne (by linarith)
      rw [hDside_eq] at hx₁D hx₂D
      rcases hx₁D with ⟨H₁, hH₁_mem, hx₁P⟩
      rcases List.mem_map.mp hH₁_mem with ⟨P₁, hP₁, rfl⟩
      rcases hx₂D with ⟨H₂, hH₂_mem, hx₂P⟩
      rcases List.mem_map.mp hH₂_mem with ⟨P₂, hP₂, rfl⟩
      rw [hEqOn_cell P₁ hP₁ hx₁P, hEqOn_cell P₂ hP₂ hx₂P] at hΨ_eq
      obtain ⟨hx2_0, hx2_1⟩ := (hPairBasic P₁ hP₁).2.2.2 x₁ hx₁P
      have hxy_eq : (x₁ 0, x₁ 1) = (x₂ 0, x₂ 1) := by
        rcases eq_or_lt_of_le hx2_0 with hz0 | hz_pos
        · have hz₁ : x₁ 2 = 0 := hz0.symm
          have hz₂ : x₂ 2 = 0 := hz_eq.symm.trans hz₁
          obtain ⟨hp₁_K0, hM₁⟩ := hAtZ0 P₁ hP₁ x₁ hx₁P hz₁
          obtain ⟨hp₂_K0, hM₂⟩ := hAtZ0 P₂ hP₂ x₂ hx₂P hz₂
          rw [hM₁, hM₂] at hΨ_eq
          have hφ_eq : φ₀ (x₁ 0, x₁ 1) = φ₀ (x₂ 0, x₂ 1) :=
            Prod.ext (by simpa [hMk_0] using congrArg (fun v : R3 => v 0) hΨ_eq)
                     (by simpa [hMk_1] using congrArg (fun v : R3 => v 1) hΨ_eq)
          calc (x₁ 0, x₁ 1) = φ₀_inv (φ₀ (x₁ 0, x₁ 1)) := (hLeft_φ0 _ hp₁_K0).symm
            _ = φ₀_inv (φ₀ (x₂ 0, x₂ 1)) := by rw [hφ_eq]
            _ = (x₂ 0, x₂ 1) := hLeft_φ0 _ hp₂_K0
        · rcases eq_or_lt_of_le hx2_1 with hz1 | hz_lt1
          · have hz₂ : x₂ 2 = 1 := hz_eq.symm.trans hz1
            obtain ⟨τ₁, hτ₁, α₀, α₁, α₂, hα₀, hα₁, hα₂, hα, hp₁, hM₁⟩ :=
              hAtZ1 P₁ hP₁ x₁ hx₁P hz1
            obtain ⟨τ₂, hτ₂, β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβ, hp₂, hM₂⟩ :=
              hAtZ1 P₂ hP₂ x₂ hx₂P hz₂
            rw [hM₁, hM₂] at hΨ_eq
            have hTgtCombEq :
                α₀ • V1_tgt τ₁.1 + α₁ • V1_tgt τ₁.2.1 + α₂ • V1_tgt τ₁.2.2 =
                β₀ • V1_tgt τ₂.1 + β₁ • V1_tgt τ₂.2.1 + β₂ • V1_tgt τ₂.2.2 :=
              Prod.ext (by simpa [hMk_0] using congrArg (fun v : R3 => v 0) hΨ_eq)
                       (by simpa [hMk_1] using congrArg (fun v : R3 => v 1) hΨ_eq)
            have hDetTopTgt_ne : ∀ τ ∈ rawTopTris,
                det2D (V1_tgt τ.2.1 - V1_tgt τ.1) (V1_tgt τ.2.2 - V1_tgt τ.1) ≠ 0 := by
              intro τ hτ h0
              have hpos := hDetTop_tgt τ hτ
              rw [h0, mul_zero] at hpos
              exact lt_irrefl 0 hpos
            have hDomEq := hBaryTransfer V1_tgt V1_dom rawTopTris hDetTopTgt_ne hInter_top_tgt
              hτ₁ hτ₂ hα₀ hα₁ hα₂ hα hβ₀ hβ₁ hβ₂ hβ hTgtCombEq
            exact hp₁.trans (hDomEq.trans hp₂.symm)
          · let t := x₁ 2
            obtain ⟨K_sl, pairOf, sliceTris, _, hMapB, _, hDetSl, _, _, _, hInterSl, hBlkIff⟩ :=
              hSliceAt t ⟨hz_pos, hz_lt1⟩
            rcases List.mem_map.mp hP₁ with ⟨B₁, hB₁, rfl⟩
            rcases List.mem_map.mp hP₂ with ⟨B₂, hB₂, rfl⟩
            have hx₁_mk : mkCubePt (x₁ 0, x₁ 1) t = x₁ := hMk_self x₁
            have hx₂_mk : mkCubePt (x₂ 0, x₂ 1) t = x₂ := by
              dsimp only [t]; rw [hz_eq]; exact hMk_self x₂
            rw [← hx₁_mk] at hx₁P hΨ_eq
            rw [← hx₂_mk] at hx₂P hΨ_eq
            obtain ⟨e₁, he₁B, α₀, α₁, α₂, hα₀, hα₁, hα₂, hα, hp₁⟩ :=
              ((hBlkIff B₁ hB₁ (x₁ 0, x₁ 1)).1).mp hx₁P
            obtain ⟨e₂, he₂B, β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβ, hp₂⟩ :=
              ((hBlkIff B₂ hB₂ (x₂ 0, x₂ 1)).1).mp hx₂P
            have hM₁ := (hBlkIff B₁ hB₁ (x₁ 0, x₁ 1)).2 e₁ he₁B α₀ α₁ α₂ hα₀ hα₁ hα₂ hα hp₁
            have hM₂ := (hBlkIff B₂ hB₂ (x₂ 0, x₂ 1)).2 e₂ he₂B β₀ β₁ β₂ hβ₀ hβ₁ hβ₂ hβ hp₂
            rw [hM₁, hM₂] at hΨ_eq
            have he₁_map : e₁ ∈ sliceTris.map (fun τ => (pairOf τ.1, pairOf τ.2.1, pairOf τ.2.2)) := by
              rw [hMapB]; exact List.mem_flatMap.mpr ⟨B₁, hB₁, he₁B⟩
            have he₂_map : e₂ ∈ sliceTris.map (fun τ => (pairOf τ.1, pairOf τ.2.1, pairOf τ.2.2)) := by
              rw [hMapB]; exact List.mem_flatMap.mpr ⟨B₂, hB₂, he₂B⟩
            rcases List.mem_map.mp he₁_map with ⟨τ₁, hτ₁, rfl⟩
            rcases List.mem_map.mp he₂_map with ⟨τ₂, hτ₂, rfl⟩
            let V_sl_dom : Fin K_sl → ℝ × ℝ := fun α =>
              (1 - t) • V0_dom (pairOf α).1 + t • V1_dom (pairOf α).2
            let V_sl_tgt : Fin K_sl → ℝ × ℝ := fun α =>
              (1 - t) • V0_tgt (pairOf α).1 + t • V1_tgt (pairOf α).2
            have hTgtCombEq :
                α₀ • V_sl_tgt τ₁.1 + α₁ • V_sl_tgt τ₁.2.1 + α₂ • V_sl_tgt τ₁.2.2 =
                β₀ • V_sl_tgt τ₂.1 + β₁ • V_sl_tgt τ₂.2.1 + β₂ • V_sl_tgt τ₂.2.2 := by
              have hc0 := congrArg (fun v : R3 => v 0) hΨ_eq
              have hc1 := congrArg (fun v : R3 => v 1) hΨ_eq
              simp only [hMk_0] at hc0
              simp only [hMk_1] at hc1
              exact Prod.ext hc0 hc1
            have hDetSlTgt_ne : ∀ τ ∈ sliceTris,
                det2D (V_sl_tgt τ.2.1 - V_sl_tgt τ.1) (V_sl_tgt τ.2.2 - V_sl_tgt τ.1) ≠ 0 := by
              intro τ hτ h0
              have hpos := (hDetSl τ hτ).2
              rw [h0, mul_zero] at hpos
              exact lt_irrefl 0 hpos
            have hDomEq := hBaryTransfer V_sl_tgt V_sl_dom sliceTris hDetSlTgt_ne
              (fun τa hτa τb hτb => (hInterSl τa hτa τb hτb).2)
              hτ₁ hτ₂ hα₀ hα₁ hα₂ hα hβ₀ hβ₁ hβ₂ hβ hTgtCombEq
            exact hp₁.trans (hDomEq.trans hp₂.symm)
      rw [← hMk_self x₁, ← hMk_self x₂, hxy_eq, hz_eq]

    
    have hEvalFace : ∀ {P : Tet3 × Tet3}, P ∈ allPairs →
        ∀ {b₀ b₁ b₂ b₃ : ℝ}, 0 ≤ b₀ → 0 ≤ b₁ → 0 ≤ b₂ → 0 ≤ b₃ → b₀ + b₁ + b₂ + b₃ = 1 →
        Ψ_side (b₀ • P.1.1 + b₁ • P.1.2.1 + b₂ • P.1.2.2.1 + b₃ • P.1.2.2.2) =
          b₀ • P.2.1 + b₁ • P.2.2.1 + b₂ • P.2.2.2.1 + b₃ • P.2.2.2.2 := by
      intro P hP b₀ b₁ b₂ b₃ hb₀ hb₁ hb₂ hb₃ hbsum
      have hd : 0 < tetDet P.1 := (hPairBasic P hP).1
      have hBary := hTetBary P.1 P.2 hd
      let x := b₀ • P.1.1 + b₁ • P.1.2.1 + b₂ • P.1.2.2.1 + b₃ • P.1.2.2.2
      obtain ⟨he0, he1, he2, he3, hAff⟩ := hBary.2.2.2.1 b₀ b₁ b₂ b₃ hbsum
      have hx_in : x ∈ polyCellSet (tetCell P.1) := by
        rw [hBary.1 x, he0, he1, he2, he3]
        exact ⟨hb₀, hb₁, hb₂, hb₃⟩
      change Ψ_side x = _
      rw [hEqOn_cell P hP hx_in]
      exact hAff

    have hSeam_side : ∀ z ∈ Set.Icc (0 : ℝ) 1, ∀ m : Fin M_s, ∀ α ∈ Set.Icc (0 : ℝ) 1,
        let mp1 : Fin M_s := ⟨(m.val + 1) % M_s, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
        let q₀ := K₀[(ownerK m).val]'(ownerK m).isLt + (ε * z) • vDom m
        let q₁ := K₀[(ownerK mp1).val]'(ownerK mp1).isLt + (ε * z) • vDom mp1
        let g₀ := Γ₀.getD (ownerK m).val (0, 0) + (ε * z) • vTgt m
        let g₁ := Γ₀.getD (ownerK mp1).val (0, 0) + (ε * z) • vTgt mp1
        Ψ_side (mkCubePt ((1 - α) • q₀ + α • q₁) z) =
          mkCubePt ((1 - α) • g₀ + α • g₁) (z₀_tgt + slope_s * z) := by
      intro z ⟨hz0, hz1⟩ m α ⟨hα0, hα1⟩ mp1 q₀ q₁ g₀ g₁
      let qm_s := K₀[(ownerK m).val]'(ownerK m).isLt + ε • vDom m
      let qmp1_s := K₀[(ownerK mp1).val]'(ownerK mp1).isLt + ε • vDom mp1
      let gm_s := Γ₀.getD (ownerK m).val (0, 0) + ε • vTgt m
      let gmp1_s := Γ₀.getD (ownerK mp1).val (0, 0) + ε • vTgt mp1
      have hPanels := hSeamPanels m
      by_cases hSame : ownerK m = ownerK mp1
      · have hSame' : ownerK m = ownerK ⟨(m.val + 1) % M_s, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩ := hSame
        rw [if_pos hSame'] at hPanels
        obtain ⟨q, hq, hv0_d, hv0_t, hv2_d, hv2_t, hv3_d, hv3_t⟩ := hPanels
        have hP_mem : mkPairIII q ∈ allPairs := by
          rw [hallPairs_eq]
          exact List.mem_append_right _ (List.mem_map_of_mem hq)
        let b₀ : ℝ := 1 - z
        let b₂ : ℝ := (1 - α) * z
        let b₃ : ℝ := α * z
        have hb₀ : 0 ≤ b₀ := by linarith
        have hb₂ : 0 ≤ b₂ := mul_nonneg (by linarith) hz0
        have hb₃ : 0 ≤ b₃ := mul_nonneg hα0 hz0
        have hbsum : b₀ + 0 + b₂ + b₃ = 1 := by dsimp only [b₀, b₂, b₃]; ring
        have hx_eq : mkCubePt ((1 - α) • q₀ + α • q₁) z =
            b₀ • (mkPairIII q).1.1 + (0 : ℝ) • (mkPairIII q).1.2.1 +
            b₂ • (mkPairIII q).1.2.2.1 + b₃ • (mkPairIII q).1.2.2.2 := by
          dsimp only [mkPairIII]
          rw [zero_smul, add_zero, hv0_d, hv2_d, hv3_d, hSame, hMk_lin3]
          congr 1
          · dsimp only [b₀, b₂, b₃, q₀, q₁, qm_s, qmp1_s]
            rw [hSame]
            ext <;>
              simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;>
              ring
          · dsimp only [b₀, b₂, b₃]; ring
        have hy_eq : b₀ • (mkPairIII q).2.1 + (0 : ℝ) • (mkPairIII q).2.2.1 +
            b₂ • (mkPairIII q).2.2.2.1 + b₃ • (mkPairIII q).2.2.2.2 =
            mkCubePt ((1 - α) • g₀ + α • g₁) (z₀_tgt + slope_s * z) := by
          dsimp only [mkPairIII]
          rw [zero_smul, add_zero, hv0_t, hv2_t, hv3_t, hSame, hMk_lin3]
          congr 1
          · dsimp only [b₀, b₂, b₃, g₀, g₁, gm_s, gmp1_s]
            rw [hSame]
            ext <;>
              simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;>
              ring
          · dsimp only [b₀, b₂, b₃]; ring
        rw [hx_eq, hEvalFace hP_mem hb₀ le_rfl hb₂ hb₃ hbsum, hy_eq]
      · have hSame' : ownerK m ≠ ownerK ⟨(m.val + 1) % M_s, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩ := hSame
        rw [if_neg hSame'] at hPanels
        obtain ⟨k, diagA, hm_eq, hmp1_eq, hP1_ex, hP2_ex, hDiag_ex⟩ := hPanels
        let kp1 : Fin K₀.length := ⟨(k.val + 1) % K₀.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
        let A₀ := K₀[k.val]'k.isLt
        let B₀ := K₀[kp1.val]'kp1.isLt
        let A₀' := Γ₀.getD k.val (0, 0)
        let B₀' := Γ₀.getD kp1.val (0, 0)
        have hmp1_eq' : mp1 = firstIdx kp1 := hmp1_eq
        have hown_m : ownerK m = k := by
          rw [hm_eq]
          exact (hWedge.2.2.2.2.2.1 k).2 (lastIdx k) |>.mpr
            ⟨(hWedge.2.2.2.2.2.1 k).1, le_rfl⟩
        have hown_mp1 : ownerK mp1 = kp1 := by
          rw [hmp1_eq']
          exact (hWedge.2.2.2.2.2.1 kp1).2 (firstIdx kp1) |>.mpr
            ⟨le_rfl, (hWedge.2.2.2.2.2.1 kp1).1⟩
        let μ : ℝ := 1 + ε * ν_par k
        have hμ_pos : 0 < μ := by linarith [hScale_ε k]
        obtain ⟨hv_dom, hv_tgt⟩ := hWedge.2.2.2.2.2.2.2.2.2.1 k
        have hPar_dom : qmp1_s - qm_s = μ • (B₀ - A₀) := by
          have hm_v : vDom mp1 - vDom m = (ν_par k) • (B₀ - A₀) := by
            rw [hmp1_eq', hm_eq]; exact hv_dom
          have h0 : K₀[(ownerK m).val]'(ownerK m).isLt = A₀ := by congr 1; exact congrArg Fin.val hown_m
          have h1 : K₀[(ownerK mp1).val]'(ownerK mp1).isLt = B₀ := by congr 1; exact congrArg Fin.val hown_mp1
          dsimp only [qm_s, qmp1_s, μ]
          rw [h0, h1]
          calc (B₀ + ε • vDom mp1) - (A₀ + ε • vDom m)
              = (B₀ - A₀) + ε • (vDom mp1 - vDom m) := by rw [smul_sub]; abel
            _ = (1 : ℝ) • (B₀ - A₀) + (ε * ν_par k) • (B₀ - A₀) := by
                  rw [hm_v, smul_smul, one_smul]
            _ = (1 + ε * ν_par k) • (B₀ - A₀) := (add_smul _ _ _).symm
        have hPar_tgt : gmp1_s - gm_s = μ • (B₀' - A₀') := by
          have hm_v : vTgt mp1 - vTgt m = (ν_par k) • (B₀' - A₀') := by
            rw [hmp1_eq', hm_eq]; exact hv_tgt
          have h0 : Γ₀.getD (ownerK m).val (0, 0) = A₀' := by rw [hown_m]
          have h1 : Γ₀.getD (ownerK mp1).val (0, 0) = B₀' := by rw [hown_mp1]
          dsimp only [gm_s, gmp1_s, μ]
          rw [h0, h1]
          calc (B₀' + ε • vTgt mp1) - (A₀' + ε • vTgt m)
              = (B₀' - A₀') + ε • (vTgt mp1 - vTgt m) := by rw [smul_sub]; abel
            _ = (1 : ℝ) • (B₀' - A₀') + (ε * ν_par k) • (B₀' - A₀') := by
                  rw [hm_v, smul_smul, one_smul]
            _ = (1 + ε * ν_par k) • (B₀' - A₀') := (add_smul _ _ _).symm
        have hq0_eq : q₀ = (1 - z) • A₀ + z • qm_s := by
          have h0 : K₀[(ownerK m).val]'(ownerK m).isLt = A₀ := by congr 1; exact congrArg Fin.val hown_m
          dsimp only [q₀, qm_s]; rw [h0]
          ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;> ring
        have hq1_eq : q₁ = (1 - z) • B₀ + z • qmp1_s := by
          have h1 : K₀[(ownerK mp1).val]'(ownerK mp1).isLt = B₀ := by congr 1; exact congrArg Fin.val hown_mp1
          dsimp only [q₁, qmp1_s]; rw [h1]
          ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;> ring
        have hg0_eq : g₀ = (1 - z) • A₀' + z • gm_s := by
          have h0 : Γ₀.getD (ownerK m).val (0, 0) = A₀' := by rw [hown_m]
          dsimp only [g₀, gm_s]; rw [h0]
          ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;> ring
        have hg1_eq : g₁ = (1 - z) • B₀' + z • gmp1_s := by
          have h1 : Γ₀.getD (ownerK mp1).val (0, 0) = B₀' := by rw [hown_mp1]
          dsimp only [g₁, gmp1_s]; rw [h1]
          ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;> ring
        obtain ⟨pan, hpan_mem, c₀, c₁, c₂, hc₀, hc₁, hc₂, hcsum, hDomPan, hTgtPan⟩ :=
          hTrapSeam A₀ B₀ qm_s qmp1_s A₀' B₀' gm_s gmp1_s μ z₀_tgt slope_s diagA
            hμ_pos hPar_dom hPar_tgt z ⟨hz0, hz1⟩ α ⟨hα0, hα1⟩
        rw [hq0_eq, hq1_eq, hg0_eq, hg1_eq, hDomPan, hTgtPan]
        let P_pos := (2 / 3 : ℝ) • qm_s + (1 / 3 : ℝ) • qmp1_s
        let P_neg := (1 / 3 : ℝ) • qm_s + (2 / 3 : ℝ) • qmp1_s
        let P_pos' := (2 / 3 : ℝ) • gm_s + (1 / 3 : ℝ) • gmp1_s
        let P_neg' := (1 / 3 : ℝ) • gm_s + (2 / 3 : ℝ) • gmp1_s
        rcases List.mem_append.mp hpan_mem with hFirst2 | hMid2
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hFirst2
          rcases hFirst2 with rfl | rfl
          · obtain ⟨q, hq, hv0_d, hv0_t, hv2_d, hv2_t, hv3_d, hv3_t⟩ := hP1_ex
            have hPm : mkPairIII q ∈ allPairs := by
              rw [hallPairs_eq]; exact List.mem_append_right _ (List.mem_map_of_mem hq)
            have hEval := hEvalFace hPm hc₀ le_rfl hc₁ hc₂ (by linarith)
            dsimp only [mkPairIII] at hEval
            rw [zero_smul, add_zero, zero_smul, add_zero,
              hv0_d, hv2_d, hv3_d, hv0_t, hv2_t, hv3_t] at hEval
            exact hEval
          · obtain ⟨q, hq, hv0_d, hv0_t, hv2_d, hv2_t, hv3_d, hv3_t⟩ := hP2_ex
            have hPm : mkPairIII q ∈ allPairs := by
              rw [hallPairs_eq]; exact List.mem_append_right _ (List.mem_map_of_mem hq)
            have hEval := hEvalFace hPm hc₀ le_rfl hc₁ hc₂ (by linarith)
            dsimp only [mkPairIII] at hEval
            rw [zero_smul, add_zero, zero_smul, add_zero,
              hv0_d, hv2_d, hv3_d, hv0_t, hv2_t, hv3_t] at hEval
            exact hEval
        · cases diagA
          · simp only [Bool.false_eq_true, ↓reduceIte] at hDiag_ex hMid2
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hMid2
            rcases hMid2 with rfl | rfl
            · obtain ⟨q, hq, hv1_d, hv1_t, hv2_d, hv2_t, hv3_d, hv3_t⟩ := hDiag_ex.1
              have hPm : mkPairI q ∈ allPairs := by
                rw [hallPairs_eq]
                exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hq))
              have hEval := hEvalFace hPm le_rfl hc₀ hc₁ hc₂ (by linarith)
              dsimp only [mkPairI] at hEval
              rw [zero_smul, zero_add, zero_smul, zero_add,
                hv1_d, hv2_d, hv3_d, hv1_t, hv2_t, hv3_t] at hEval
              exact hEval
            · obtain ⟨q, hq, hv1_d, hv1_t, hv2_d, hv2_t, hv3_d, hv3_t⟩ := hDiag_ex.2
              have hPm : mkPairII q ∈ allPairs := by
                rw [hallPairs_eq]
                exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hq))
              have hEval := hEvalFace hPm le_rfl hc₀ hc₂ hc₁ (by linarith)
              dsimp only [mkPairII] at hEval
              rw [zero_smul, zero_add, zero_smul, zero_add,
                hv1_d, hv2_d, hv3_d, hv1_t, hv2_t, hv3_t] at hEval
              change Ψ_side (c₀ • mkCubePt B₀ 0 + c₂ • mkCubePt P_neg 1 + c₁ • mkCubePt P_pos 1) =
                c₀ • mkCubePt B₀' z₀_tgt + c₂ • mkCubePt P_neg' (z₀_tgt + slope_s) +
                c₁ • mkCubePt P_pos' (z₀_tgt + slope_s) at hEval
              have hL : c₀ • mkCubePt B₀ 0 + c₁ • mkCubePt P_pos 1 + c₂ • mkCubePt P_neg 1 =
                  c₀ • mkCubePt B₀ 0 + c₂ • mkCubePt P_neg 1 + c₁ • mkCubePt P_pos 1 := by abel
              have hR : c₀ • mkCubePt B₀' z₀_tgt + c₂ • mkCubePt P_neg' (z₀_tgt + slope_s) +
                  c₁ • mkCubePt P_pos' (z₀_tgt + slope_s) =
                  c₀ • mkCubePt B₀' z₀_tgt + c₁ • mkCubePt P_pos' (z₀_tgt + slope_s) +
                  c₂ • mkCubePt P_neg' (z₀_tgt + slope_s) := by abel
              rw [hL, hEval, hR]
          · simp only [↓reduceIte] at hDiag_ex hMid2
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hMid2
            rcases hMid2 with rfl | rfl
            · obtain ⟨q, hq, hv0_d, hv0_t, hv2_d, hv2_t, hv3_d, hv3_t⟩ := hDiag_ex.1
              have hPm : mkPairII q ∈ allPairs := by
                rw [hallPairs_eq]
                exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hq))
              have hEval := hEvalFace hPm hc₀ le_rfl hc₂ hc₁ (by linarith)
              dsimp only [mkPairII] at hEval
              rw [zero_smul, add_zero, zero_smul, add_zero,
                hv0_d, hv2_d, hv3_d, hv0_t, hv2_t, hv3_t] at hEval
              change Ψ_side (c₀ • mkCubePt A₀ 0 + c₂ • mkCubePt P_neg 1 + c₁ • mkCubePt P_pos 1) =
                c₀ • mkCubePt A₀' z₀_tgt + c₂ • mkCubePt P_neg' (z₀_tgt + slope_s) +
                c₁ • mkCubePt P_pos' (z₀_tgt + slope_s) at hEval
              have hL : c₀ • mkCubePt A₀ 0 + c₁ • mkCubePt P_pos 1 + c₂ • mkCubePt P_neg 1 =
                  c₀ • mkCubePt A₀ 0 + c₂ • mkCubePt P_neg 1 + c₁ • mkCubePt P_pos 1 := by abel
              have hR : c₀ • mkCubePt A₀' z₀_tgt + c₂ • mkCubePt P_neg' (z₀_tgt + slope_s) +
                  c₁ • mkCubePt P_pos' (z₀_tgt + slope_s) =
                  c₀ • mkCubePt A₀' z₀_tgt + c₁ • mkCubePt P_pos' (z₀_tgt + slope_s) +
                  c₂ • mkCubePt P_neg' (z₀_tgt + slope_s) := by abel
              rw [hL, hEval, hR]
            · obtain ⟨q, hq, hv1_d, hv1_t, hv2_d, hv2_t, hv3_d, hv3_t⟩ := hDiag_ex.2
              have hPm : mkPairI q ∈ allPairs := by
                rw [hallPairs_eq]
                exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hq))
              have hEval := hEvalFace hPm le_rfl hc₀ hc₁ hc₂ (by linarith)
              dsimp only [mkPairI] at hEval
              rw [zero_smul, zero_add, zero_smul, zero_add,
                hv1_d, hv2_d, hv3_d, hv1_t, hv2_t, hv3_t] at hEval
              exact hEval

    exact ⟨cells_side, Ψ_side, hPart_side, hPA_side, hInj_side,
      hTarget_side, hZ0_agree, hSeam_side⟩

  
  have hε_in_pos : ε ∈ Set.Ioc (0 : ℝ) ε_pos :=
    ⟨hε_prism.1, le_trans hε_prism.2 (min_le_left _ _)⟩
  have hε_in_neg : ε ∈ Set.Ioc (0 : ℝ) ε_neg :=
    ⟨hε_prism.1, le_trans hε_prism.2 (min_le_right _ _)⟩

  obtain ⟨cells_upper, Ψ_upper, hPart_upper, hPA_upper, hInj_upper,
      hTgt_upper, hZ0_upper, hSeam_upper⟩ :=
    hBuildOneSide M_pos owner_pos first_pos last_pos vDom_pos vTgt_pos ν_pos
      ε_pos slope_tgt hWedge_pos hε_pos_Ioc hε_in_pos hSlope_ne hClear_pos
  obtain ⟨cells_neg_raw, Ψ_neg_raw, hPart_neg_raw, hPA_neg_raw, hInj_neg_raw,
      hTgt_neg_raw, hZ0_neg_raw, hSeam_neg_raw⟩ :=
    hBuildOneSide M_neg owner_neg first_neg last_neg vDom_neg vTgt_neg ν_neg
      ε_neg (-slope_tgt) hWedge_neg hε_neg_Ioc hε_in_neg (neg_ne_zero.mpr hSlope_ne) hClear_neg

  intro K_slice Γ_slice D_hole
  let Ks_pos : ℝ → List (ℝ × ℝ) := fun s =>
    List.ofFn (fun m : Fin M_pos => K₀[(owner_pos m).val]'(owner_pos m).isLt + s • vDom_pos m)
  let Γs_pos : ℝ → List (ℝ × ℝ) := fun s =>
    List.ofFn (fun m : Fin M_pos => Γ₀.getD (owner_pos m).val (0, 0) + s • vTgt_pos m)
  let Ks_neg : ℝ → List (ℝ × ℝ) := fun s =>
    List.ofFn (fun m : Fin M_neg => K₀[(owner_neg m).val]'(owner_neg m).isLt + s • vDom_neg m)
  let Γs_neg : ℝ → List (ℝ × ℝ) := fun s =>
    List.ofFn (fun m : Fin M_neg => Γ₀.getD (owner_neg m).val (0, 0) + s • vTgt_neg m)

  let D_upper : Set R3 :=
    {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2 ∧ (x 0, x 1) ∈ jordanDisk2D (Ks_pos (ε * x 2))}
  let D_neg_pos : Set R3 :=
    {y : R3 | y ∈ closedCube3 1 ∧ 0 ≤ y 2 ∧ (y 0, y 1) ∈ jordanDisk2D (Ks_neg (ε * y 2))}
  let D_lower : Set R3 := reflectZ ⁻¹' D_neg_pos

  
  have hZero_Kpos : jordanDisk2D (Ks_pos 0) = jordanDisk2D K₀ := by
    have hCol := (hZeroCollapse K₀ M_pos owner_pos first_pos last_pos
      hWedge_pos.2.1 hWedge_pos.2.2.1 hWedge_pos.2.2.2.2.1 hWedge_pos.2.2.2.2.2.1
      hWedge_pos.2.2.2.2.2.2.1 hWedge_pos.2.2.2.2.2.2.2.1 hWedge_pos.2.2.2.2.2.2.2.2.1).2.2
    have hEqL : Ks_pos 0 = List.ofFn (fun m : Fin M_pos => K₀[(owner_pos m).val]'(owner_pos m).isLt) := by
      dsimp only [Ks_pos]; simp only [zero_smul, add_zero]
    rw [hEqL]; exact hCol
  have hZero_Kneg : jordanDisk2D (Ks_neg 0) = jordanDisk2D K₀ := by
    have hCol := (hZeroCollapse K₀ M_neg owner_neg first_neg last_neg
      hWedge_neg.2.1 hWedge_neg.2.2.1 hWedge_neg.2.2.2.2.1 hWedge_neg.2.2.2.2.2.1
      hWedge_neg.2.2.2.2.2.2.1 hWedge_neg.2.2.2.2.2.2.2.1 hWedge_neg.2.2.2.2.2.2.2.2.1).2.2
    have hEqL : Ks_neg 0 = List.ofFn (fun m : Fin M_neg => K₀[(owner_neg m).val]'(owner_neg m).isLt) := by
      dsimp only [Ks_neg]; simp only [zero_smul, add_zero]
    rw [hEqL]; exact hCol

  have hDupper_char : D_upper = {x ∈ D_hole | 0 ≤ x 2} := by
    ext x
    simp only [D_upper, D_hole, K_slice, Ks_pos, Set.mem_setOf_eq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨h1, ?_⟩, h2⟩
      simp only [h2, ↓reduceIte]
      exact h3
    · rintro ⟨⟨h1, h3⟩, h2⟩
      simp only [h2, ↓reduceIte] at h3
      exact ⟨h1, h2, h3⟩

  have hDlower_char : D_lower = {x ∈ D_hole | x 2 ≤ 0} := by
    ext x
    change reflectZ x ∈ D_neg_pos ↔ x ∈ D_hole ∧ x 2 ≤ 0
    simp only [D_neg_pos, D_hole, hRefl_cube, hRefl_0, hRefl_1, hRefl_2, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hc, hz, hd⟩
      have hx2_le : x 2 ≤ 0 := by linarith
      refine ⟨⟨hc, ?_⟩, hx2_le⟩
      rcases lt_or_eq_of_le hx2_le with hlt | hz0
      · have hnot : ¬ (0 ≤ x 2) := not_le_of_gt hlt
        dsimp only [K_slice]
        simp only [hnot, ↓reduceIte]
        have hmul : -ε * x 2 = ε * -x 2 := by ring
        simpa only [Ks_neg, hmul] using hd
      · dsimp only [K_slice]
        rw [hz0] at hd ⊢
        simp only [le_rfl, ↓reduceIte, mul_zero, neg_zero] at hd ⊢
        change (x 0, x 1) ∈ jordanDisk2D (Ks_pos 0)
        rw [hZero_Kpos, ← hZero_Kneg]
        exact hd
    · rintro ⟨⟨hc, hd⟩, hx2_le⟩
      refine ⟨hc, by linarith, ?_⟩
      rcases lt_or_eq_of_le hx2_le with hlt | hz0
      · have hnot : ¬ (0 ≤ x 2) := not_le_of_gt hlt
        dsimp only [K_slice] at hd
        simp only [hnot, ↓reduceIte] at hd
        have hmul : ε * -x 2 = -ε * x 2 := by ring
        simpa only [Ks_neg, hmul] using hd
      · dsimp only [K_slice] at hd
        rw [hz0] at hd ⊢
        simp only [le_rfl, ↓reduceIte, mul_zero, neg_zero] at hd ⊢
        change (x 0, x 1) ∈ jordanDisk2D (Ks_pos 0) at hd
        rw [hZero_Kneg, ← hZero_Kpos]
        exact hd

  have hDhole_union : D_hole = D_upper ∪ D_lower := by
    ext x
    rw [Set.mem_union, hDupper_char, hDlower_char]
    simp only [Set.mem_setOf_eq]
    exact ⟨fun hx => (le_total 0 (x 2)).imp (fun h => ⟨hx, h⟩) (fun h => ⟨hx, h⟩),
           fun h => h.elim (fun p => p.1) (fun p => p.1)⟩

  have hDisj_UL : Disjoint (interior D_upper) (interior D_lower) := by
    rw [Set.disjoint_left]
    intro x hxu hxl
    have hzu : 0 ≤ x 2 := (interior_subset hxu).2.1
    have hzl : x 2 ≤ 0 := by
      have h := interior_subset hxl
      rw [hDlower_char] at h
      exact h.2
    have hz0 : x 2 = 0 := le_antisymm hzl hzu
    obtain ⟨r, hr_pos, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x hxu
    let y : R3 := x + BraidClosure.mkR3 0 0 (-r / 2)
    have hy_dist : dist y x < r := by
      rw [dist_eq_norm, add_sub_cancel_left]
      have hsq : ‖BraidClosure.mkR3 0 0 (-r / 2)‖ ^ 2 =
          ∑ i : Fin 3, ‖(BraidClosure.mkR3 0 0 (-r / 2)).ofLp i‖ ^ 2 :=
        PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) _
      rw [Fin.sum_univ_three] at hsq
      have hc0 : ‖(BraidClosure.mkR3 0 0 (-r / 2)).ofLp 0‖ ^ 2 = 0 := by
        change |(0 : ℝ)| ^ 2 = 0; norm_num
      have hc1 : ‖(BraidClosure.mkR3 0 0 (-r / 2)).ofLp 1‖ ^ 2 = 0 := by
        change |(0 : ℝ)| ^ 2 = 0; norm_num
      have hc2 : ‖(BraidClosure.mkR3 0 0 (-r / 2)).ofLp 2‖ ^ 2 = (r / 2) ^ 2 := by
        change |-r / 2| ^ 2 = (r / 2) ^ 2
        rw [sq_abs]; ring
      rw [hc0, hc1, hc2] at hsq
      nlinarith [norm_nonneg (BraidClosure.mkR3 0 0 (-r / 2))]
    have hy_in : y ∈ D_upper := interior_subset (hBall hy_dist)
    have hy2_nn : 0 ≤ y 2 := hy_in.2.1
    have hy2_val : y 2 = -r / 2 := by
      dsimp only [y]
      change x 2 + (BraidClosure.mkR3 0 0 (-r / 2)) 2 = -r / 2
      rw [hz0]; simp [BraidClosure.mkR3]
    linarith

  let cells_lower : List PolyCell3 := cells_neg_raw.map reflectZPolyCell
  let Ψ_lower : R3 → R3 := fun x => Ψ_neg_raw (reflectZ x)
  have hPart_lower : IsPolyCellPartition D_lower cells_lower :=
    (hReflPull D_neg_pos cells_neg_raw Ψ_neg_raw).1 hPart_neg_raw
  have hPA_lower : IsPiecewiseAffineMapOn D_lower Ψ_lower :=
    (hReflPull D_neg_pos cells_neg_raw Ψ_neg_raw).2 hPA_neg_raw

  let cells_hole : List PolyCell3 := cells_upper ++ cells_lower
  let Ψ_cap : R3 → R3 := fun x => if 0 ≤ x 2 then Ψ_upper x else Ψ_lower x

  have hEqOn_upper : Set.EqOn Ψ_cap Ψ_upper D_upper := by
    intro x hx
    dsimp only [Ψ_cap]
    simp only [hx.2.1, ↓reduceIte]
  have hEqOn_lower : Set.EqOn Ψ_cap Ψ_lower D_lower := by
    intro x hx
    have hx_char := hx
    rw [hDlower_char] at hx_char
    dsimp only [Ψ_cap]
    by_cases hz : 0 ≤ x 2
    · have hz0 : x 2 = 0 := le_antisymm hx_char.2 hz
      have hx_up : x ∈ D_upper := by rw [hDupper_char]; exact ⟨hx_char.1, hz⟩
      simp only [hz, ↓reduceIte]
      have h1 := hZ0_upper x hx_up hz0
      have hrz0 : (reflectZ x) 2 = 0 := by rw [hRefl_2, hz0, neg_zero]
      have h2 := hZ0_neg_raw (reflectZ x) hx hrz0
      rw [hRefl_0, hRefl_1] at h2
      exact h1.trans h2.symm
    · simp only [hz, ↓reduceIte]

  have hPart_hole : IsPolyCellPartition D_hole cells_hole := by
    rw [hDhole_union]
    exact hPartAppend hPart_upper hPart_lower hDisj_UL

  have hPA_hole : IsPiecewiseAffineMapOn D_hole Ψ_cap := by
    obtain ⟨hCont_u, cells_u, hPart_u, hAff_u⟩ := hPA_upper
    obtain ⟨hCont_l, cells_l, hPart_l, hAff_l⟩ := hPA_lower
    have hCont_cap : ContinuousOn Ψ_cap D_hole := by
      rw [hDhole_union]
      exact ContinuousOn.union_of_isClosed
        (hCont_u.congr hEqOn_upper)
        (hCont_l.congr hEqOn_lower)
        (hClosedPart hPart_upper)
        (hClosedPart hPart_lower)
    refine ⟨hCont_cap, cells_u ++ cells_l, ?_, ?_⟩
    · rw [hDhole_union]
      exact hPartAppend hPart_u hPart_l hDisj_UL
    · intro H hH
      rcases List.mem_append.mp hH with hHu | hHl
      · obtain ⟨A, hA⟩ := hAff_u H hHu
        have hEq_u : D_upper = {x : R3 | ∃ H' ∈ cells_u, x ∈ polyCellSet H'} := hPart_u.2.2
        have hSub : polyCellSet H ⊆ D_upper := fun x hx => by
          rw [hEq_u]; exact ⟨H, hHu, hx⟩
        exact ⟨A, (hEqOn_upper.mono hSub).trans hA⟩
      · obtain ⟨A, hA⟩ := hAff_l H hHl
        have hEq_l : D_lower = {x : R3 | ∃ H' ∈ cells_l, x ∈ polyCellSet H'} := hPart_l.2.2
        have hSub : polyCellSet H ⊆ D_lower := fun x hx => by
          rw [hEq_l]; exact ⟨H, hHl, hx⟩
        exact ⟨A, (hEqOn_lower.mono hSub).trans hA⟩

  have hTgt_hole : ∀ x ∈ D_hole,
      ((Ψ_cap x) 0, (Ψ_cap x) 1) ∈ jordanDisk2D (Γ_slice (x 2)) ∧
      (Ψ_cap x) 2 = z₀_tgt + slope_tgt * (x 2) := by
    intro x hxD
    by_cases hz : 0 ≤ x 2
    · have hx_up : x ∈ D_upper := by rw [hDupper_char]; exact ⟨hxD, hz⟩
      rw [hEqOn_upper hx_up]
      obtain ⟨hxy, hz_out⟩ := hTgt_upper x hx_up
      refine ⟨?_, hz_out⟩
      dsimp only [Γ_slice]
      simp only [hz, ↓reduceIte]
      exact hxy
    · have hz_lt : x 2 < 0 := lt_of_not_ge hz
      have hx_lo : x ∈ D_lower := by rw [hDlower_char]; exact ⟨hxD, le_of_lt hz_lt⟩
      rw [hEqOn_lower hx_lo]
      obtain ⟨hxy, hz_out⟩ := hTgt_neg_raw (reflectZ x) hx_lo
      rw [hRefl_2] at hxy hz_out
      refine ⟨?_, by linarith⟩
      dsimp only [Γ_slice]
      simp only [hz, ↓reduceIte]
      have hmul : -ε * x 2 = ε * -x 2 := by ring
      simpa only [Γs_neg, hmul] using hxy

  have hInj_hole : Set.InjOn Ψ_cap D_hole := by
    intro x₁ hx₁ x₂ hx₂ hEq
    have hz_eq_tgt : z₀_tgt + slope_tgt * (x₁ 2) = z₀_tgt + slope_tgt * (x₂ 2) := by
      rw [← (hTgt_hole x₁ hx₁).2, ← (hTgt_hole x₂ hx₂).2, hEq]
    have hz_eq : x₁ 2 = x₂ 2 := mul_left_cancel₀ hSlope_ne (by linarith)
    by_cases hz : 0 ≤ x₁ 2
    · have hx₁_up : x₁ ∈ D_upper := by rw [hDupper_char]; exact ⟨hx₁, hz⟩
      have hx₂_up : x₂ ∈ D_upper := by rw [hDupper_char]; exact ⟨hx₂, hz_eq ▸ hz⟩
      rw [hEqOn_upper hx₁_up, hEqOn_upper hx₂_up] at hEq
      exact hInj_upper hx₁_up hx₂_up hEq
    · have hz_le : x₁ 2 ≤ 0 := le_of_not_ge hz
      have hx₁_lo : x₁ ∈ D_lower := by rw [hDlower_char]; exact ⟨hx₁, hz_le⟩
      have hx₂_lo : x₂ ∈ D_lower := by rw [hDlower_char]; exact ⟨hx₂, hz_eq ▸ hz_le⟩
      rw [hEqOn_lower hx₁_lo, hEqOn_lower hx₂_lo] at hEq
      have hRefl_eq : reflectZ x₁ = reflectZ x₂ := hInj_neg_raw hx₁_lo hx₂_lo hEq
      ext i
      fin_cases i
      · change x₁ 0 = x₂ 0
        simpa only [hRefl_0] using congrArg (fun v : R3 => v 0) hRefl_eq
      · change x₁ 1 = x₂ 1
        simpa only [hRefl_1] using congrArg (fun v : R3 => v 1) hRefl_eq
      · change x₁ 2 = x₂ 2
        exact hz_eq

  have hSeam_pos : ∀ z ∈ Set.Icc (0 : ℝ) 1, ∀ m : Fin M_pos, ∀ α ∈ Set.Icc (0 : ℝ) 1,
      let mp1 : Fin M_pos := ⟨(m.val + 1) % M_pos, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
      let q₀ := K₀[(owner_pos m).val]'(owner_pos m).isLt + (ε * z) • vDom_pos m
      let q₁ := K₀[(owner_pos mp1).val]'(owner_pos mp1).isLt + (ε * z) • vDom_pos mp1
      let g₀ := Γ₀.getD (owner_pos m).val (0, 0) + (ε * z) • vTgt_pos m
      let g₁ := Γ₀.getD (owner_pos mp1).val (0, 0) + (ε * z) • vTgt_pos mp1
      Ψ_cap (mkCubePt ((1 - α) • q₀ + α • q₁) z) =
        mkCubePt ((1 - α) • g₀ + α • g₁) (z₀_tgt + slope_tgt * z) := by
    intro z hz m α hα mp1 q₀ q₁ g₀ g₁
    dsimp only [Ψ_cap]
    rw [hMk_2]
    simp only [hz.1, ↓reduceIte]
    exact hSeam_upper z hz m α hα

  have hSeam_neg : ∀ z ∈ Set.Icc (-1 : ℝ) 0, ∀ m : Fin M_neg, ∀ α ∈ Set.Icc (0 : ℝ) 1,
      let mp1 : Fin M_neg := ⟨(m.val + 1) % M_neg, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
      let q₀ := K₀[(owner_neg m).val]'(owner_neg m).isLt + (-ε * z) • vDom_neg m
      let q₁ := K₀[(owner_neg mp1).val]'(owner_neg mp1).isLt + (-ε * z) • vDom_neg mp1
      let g₀ := Γ₀.getD (owner_neg m).val (0, 0) + (-ε * z) • vTgt_neg m
      let g₁ := Γ₀.getD (owner_neg mp1).val (0, 0) + (-ε * z) • vTgt_neg mp1
      Ψ_cap (mkCubePt ((1 - α) • q₀ + α • q₁) z) =
        mkCubePt ((1 - α) • g₀ + α • g₁) (z₀_tgt + slope_tgt * z) := by
    intro z ⟨hz_lo, hz_hi⟩ m α ⟨hα0, hα1⟩ mp1 q₀ q₁ g₀ g₁
    let p := (1 - α) • q₀ + α • q₁
    have hmul : -ε * z = ε * (-z) := by ring
    have hp_edge : p ∈ polyEdgeSet2D (Ks_neg (ε * (-z))) := by
      have hlen : (Ks_neg (ε * (-z))).length = M_neg := List.length_ofFn
      let idx : Fin (Ks_neg (ε * (-z))).length :=
        ⟨m.val, Nat.lt_of_lt_of_eq m.isLt hlen.symm⟩
      refine Set.mem_iUnion.mpr ⟨idx, 1 - α, α, by linarith, hα0, by ring, ?_⟩
      have hg0 : (Ks_neg (ε * (-z)))[idx.val]'idx.isLt = q₀ := by
        dsimp only [Ks_neg, q₀, idx]
        rw [List.getElem_ofFn, hmul]
      have hg1 : (Ks_neg (ε * (-z)))[(idx.val + 1) % (Ks_neg (ε * (-z))).length]'(Nat.mod_lt _
          (Nat.zero_lt_of_lt idx.isLt)) = q₁ := by
        dsimp only [Ks_neg, q₁, idx, mp1]
        rw [List.getElem_ofFn, hmul]
        have hFinEq : ∀ (p : (m.val + 1) % (List.ofFn fun m : Fin M_neg =>
              K₀[(owner_neg m).val]'(owner_neg m).isLt + (ε * (-z)) • vDom_neg m).length < M_neg),
            (⟨(m.val + 1) % (List.ofFn fun m : Fin M_neg =>
              K₀[(owner_neg m).val]'(owner_neg m).isLt + (ε * (-z)) • vDom_neg m).length, p⟩ : Fin M_neg) =
            ⟨(m.val + 1) % M_neg, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩ := by
          intro p
          apply Fin.ext
          dsimp only
          rw [List.length_ofFn]
        rw [hFinEq]
      rw [hg0, hg1]
    have hp_disk : p ∈ jordanDisk2D (Ks_neg (ε * (-z))) := Or.inl hp_edge
    have hp_sq : |p.1| < 1 ∧ |p.2| < 1 := by
      rcases eq_or_lt_of_le (show 0 ≤ -z by linarith) with hz0 | hz_pos
      · have h0 : ε * (-z) = 0 := by rw [← hz0, mul_zero]
        rw [h0, hZero_Kneg] at hp_disk
        exact hK0_sq hp_disk
      · have hs_in : ε * (-z) ∈ Set.Ioc (0 : ℝ) ε_neg :=
          ⟨mul_pos hε_in_neg.1 hz_pos,
           le_trans (mul_le_of_le_one_right (le_of_lt hε_in_neg.1) (by linarith)) hε_in_neg.2⟩
        exact (hClear_neg (ε * (-z)) hs_in).1 hp_disk
    have hpt_lo : mkCubePt p z ∈ D_lower := by
      change reflectZ (mkCubePt p z) ∈ D_neg_pos
      rw [hRefl_mk]
      refine ⟨?_, by rw [hMk_2]; linarith, by rw [hMk_0, hMk_1, Prod.mk.eta]; exact hp_disk⟩
      intro i
      fin_cases i
      · exact le_of_lt hp_sq.1
      · exact le_of_lt hp_sq.2
      · change |-z| ≤ 1; rw [abs_neg]; exact abs_le.mpr ⟨hz_lo, by linarith⟩
    rw [hEqOn_lower hpt_lo]
    dsimp only [Ψ_lower]
    rw [hRefl_mk]
    have hRaw := hSeam_neg_raw (-z) ⟨by linarith, by linarith⟩ m α ⟨hα0, hα1⟩
    have hz_lin : z₀_tgt + -slope_tgt * -z = z₀_tgt + slope_tgt * z := by ring
    simpa only [p, q₀, q₁, g₀, g₁, hmul, hz_lin] using hRaw

  exact ⟨cells_hole, Ψ_cap, hPart_hole, hPA_hole, hInj_hole, hTgt_hole, hSeam_pos, hSeam_neg⟩


theorem kept_collar_and_exterior_cell_partition : ∀ (C₂ C₂_rim : List (ℝ × ℝ)) (ε₀ σ_side ε δ₀ κ : ℝ)
      (cells_col2 : List PolyCell3) (Φ₂₁ : R3 → R3),
      IsSimplePoly2D C₂ →
      IsSimplePoly2D C₂_rim →
      jordanDisk2D C₂_rim ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} →
      IsCompact (jordanDisk2D C₂) →
      IsCompact (jordanDisk2D C₂_rim) →
      IsOpen (jordanInt2D C₂) →
      IsOpen (jordanInt2D C₂_rim) →
      jordanDisk2D C₂ ⊆ jordanInt2D C₂_rim →
      0 < ε₀ → ε₀ < 1 →
      (σ_side = 1 ∨ σ_side = -1) →
      ε ∈ Set.Ioo (0 : ℝ) ε₀ →
      0 < δ₀ →
      (κ = 1 ∨ κ = -1) →
      (let B_col2 : Set (ℝ × ℝ) := jordanDisk2D C₂_rim \ jordanInt2D C₂
       let W_col2 : Set R3 := {x : R3 | (x 0, x 1) ∈ B_col2 ∧ |x 2| ≤ ε₀}
       let W_keep_cube : Set R3 :=
         {x : R3 | x ∈ closedCube3 1 ∧
           ((x 0, x 1) ∉ jordanDisk2D C₂_rim ∨
            ((x 0, x 1) ∈ B_col2 ∧ δ₀ ≤ collarCutHeight Φ₂₁ σ_side κ ε x))}
       IsCompact B_col2 →
       IsPolyCellPartition W_col2 cells_col2 →
       IsPiecewiseAffineMapOn W_col2 Φ₂₁ →
       (∀ x ∈ closedCube3 1, (x 0, x 1) ∈ polyEdgeSet2D C₂_rim →
         δ₀ < collarCutHeight Φ₂₁ σ_side κ ε x) →
       {x : R3 | x ∈ closedCube3 1 ∧ (x 0, x 1) ∈ B_col2 ∧
         collarCutHeight Φ₂₁ σ_side κ ε x = δ₀} ⊆
         closure {x : R3 | x ∈ closedCube3 1 ∧ (x 0, x 1) ∈ B_col2 ∧
           δ₀ < collarCutHeight Φ₂₁ σ_side κ ε x} →
       ∃ cells_keep : List PolyCell3, IsPolyCellPartition W_keep_cube cells_keep) :=
by
  classical
  intro C₂ C₂_rim ε₀ σ_side ε δ₀ κ cells_col2 Φ₂₁
    _hSimp_C2 hSimp_rim hRim_sub _hComp_C2 hComp_rim _hOpen_C2 hOpen_rim
    hC2_sub_rim _hε₀_pos _hε₀_lt1 _hσ_side hε_Ioo _hδ₀_pos _hκ
    B_col2 W_col2 W_keep_cube _hComp_B _hPart_Wcol2 hPA_Φ21 hRim_gt hClos

  
  
  
  have hMkR3_0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := fun _ _ _ => rfl
  have hMkR3_1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := fun _ _ _ => rfl
  have hMkR3_2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := fun _ _ _ => rfl
  have hMk_0 : ∀ (p : ℝ × ℝ) (z : ℝ), (mkCubePt p z) 0 = p.1 := fun _ _ => rfl
  have hMk_1 : ∀ (p : ℝ × ℝ) (z : ℝ), (mkCubePt p z) 1 = p.2 := fun _ _ => rfl
  have hMk_2 : ∀ (p : ℝ × ℝ) (z : ℝ), (mkCubePt p z) 2 = z := fun _ _ => rfl

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_projXY : Continuous (fun x : R3 => (x 0, x 1)) :=
    (hCont_coord 0).prodMk (hCont_coord 1)

  have hInner_mkR3 : ∀ (a b c : ℝ) (x : R3),
      inner ℝ (BraidClosure.mkR3 a b c) x = a * x 0 + b * x 1 + c * x 2 := by
    intro a b c x
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    change (x 0) * a + (x 1) * b + (x 2) * c = a * x 0 + b * x 1 + c * x 2
    ring

  have hNormSq_R3 : ∀ x : R3, ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
    intro x
    have h := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at h
    have h0 : ‖x.ofLp 0‖ ^ 2 = (x 0) ^ 2 := by change |x 0| ^ 2 = (x 0) ^ 2; exact sq_abs _
    have h1 : ‖x.ofLp 1‖ ^ 2 = (x 1) ^ 2 := by change |x 1| ^ 2 = (x 1) ^ 2; exact sq_abs _
    have h2 : ‖x.ofLp 2‖ ^ 2 = (x 2) ^ 2 := by change |x 2| ^ 2 = (x 2) ^ 2; exact sq_abs _
    linarith

  have hMemBall_R3 : ∀ {x y : R3} {r : ℝ}, 0 < r →
      (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 + (y 2 - x 2) ^ 2 < r ^ 2 →
      y ∈ Metric.ball x r := by
    intro x y r hr hlt
    rw [Metric.mem_ball, dist_eq_norm]
    have hsq : ‖y - x‖ ^ 2 = (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 + (y 2 - x 2) ^ 2 :=
      hNormSq_R3 (y - x)
    nlinarith [norm_nonneg (y - x)]

  have hOpenCube : ∀ B : ℝ, IsOpen (openCube3 B) := by
    intro B
    have hEq : openCube3 B = ⋂ i : Fin 3, {x : R3 | |x i| < B} := by
      ext x; simp [openCube3]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (hCont_coord i).abs continuous_const

  have hClosedCube : ∀ B : ℝ, IsClosed (closedCube3 B) := by
    intro B
    have hEq : closedCube3 B = ⋂ i : Fin 3, {x : R3 | |x i| ≤ B} := by
      ext x; simp [closedCube3]
    rw [hEq]
    exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const

  have hCompactCube : ∀ B : ℝ, IsCompact (closedCube3 B) := by
    intro B
    let M : ℝ := max B 0
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) (2 * M)) (hClosedCube B) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hM0 : 0 ≤ M := le_max_right B 0
    have hBM : B ≤ M := le_max_left B 0
    have hsq : ∀ i : Fin 3, (x i) ^ 2 ≤ M ^ 2 := by
      intro i
      have hi : |x i| ≤ M := le_trans (hx i) hBM
      have h0 : 0 ≤ |x i| := abs_nonneg _
      have habs : |x i| ^ 2 = (x i) ^ 2 := sq_abs _
      nlinarith
    have h0 := hsq 0; have h1 := hsq 1; have h2 := hsq 2
    have hn := hNormSq_R3 x
    nlinarith [norm_nonneg x]

  have hClosedCell : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
    intro H
    induction H with
    | nil =>
      have hEq : polyCellSet [] = Set.univ := by ext x; simp [polyCellSet]
      rw [hEq]; exact isClosed_univ
    | cons p tl ih =>
      have hEq : polyCellSet (p :: tl) = {x : R3 | inner ℝ p.1 x ≤ p.2} ∩ polyCellSet tl := by
        ext x; simp [polyCellSet]
      rw [hEq]
      exact (isClosed_le (continuous_const.inner continuous_id) continuous_const).inter ih

  have hClosedUnion : ∀ L : List PolyCell3, IsClosed {x : R3 | ∃ H ∈ L, x ∈ polyCellSet H} := by
    intro L
    induction L with
    | nil =>
      have hEq : {x : R3 | ∃ H ∈ ([] : List PolyCell3), x ∈ polyCellSet H} = ∅ := by
        ext x; simp
      rw [hEq]; exact isClosed_empty
    | cons H₀ rest ih =>
      have hEq : {x : R3 | ∃ H ∈ (H₀ :: rest), x ∈ polyCellSet H} =
          polyCellSet H₀ ∪ {x : R3 | ∃ H ∈ rest, x ∈ polyCellSet H} := by
        ext x; simp only [List.mem_cons, exists_eq_or_imp, Set.mem_union, Set.mem_ofPred_eq]
      rw [hEq]; exact (hClosedCell H₀).union ih

  have hConvexCell : ∀ H : PolyCell3, Convex ℝ (polyCellSet H) := by
    intro H x hx y hy a b ha hb hab p hp
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    have h1 : a * inner ℝ p.1 x ≤ a * p.2 := mul_le_mul_of_nonneg_left (hx p hp) ha
    have h2 : b * inner ℝ p.1 y ≤ b * p.2 := mul_le_mul_of_nonneg_left (hy p hp) hb
    calc a * inner ℝ p.1 x + b * inner ℝ p.1 y
        ≤ a * p.2 + b * p.2 := add_le_add h1 h2
      _ = (a + b) * p.2 := by ring
      _ = p.2 := by rw [hab, one_mul]

  have hIntStrict : ∀ (H : PolyCell3) (p : R3 × ℝ), p ∈ H → p.1 ≠ 0 →
      ∀ x ∈ interior (polyCellSet H), inner ℝ p.1 x < p.2 := by
    intro H p hp hp_ne x hx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    have hnorm_pos : 0 < ‖p.1‖ := norm_pos_iff.mpr hp_ne
    let η : ℝ := r / (2 * ‖p.1‖)
    have hη_pos : 0 < η := div_pos hr (by linarith)
    have hmem : x + η • p.1 ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_of_pos hη_pos]
      have hmul : η * ‖p.1‖ = r / 2 := by
        calc (r / (2 * ‖p.1‖)) * ‖p.1‖
            = (r / 2) * (‖p.1‖ / ‖p.1‖) := by ring
          _ = r / 2 := by rw [div_self (ne_of_gt hnorm_pos), mul_one]
      linarith
    have hle : inner ℝ p.1 (x + η • p.1) ≤ p.2 := interior_subset (hball hmem) p hp
    rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at hle
    have hpos : 0 < η * ‖p.1‖ ^ 2 := mul_pos hη_pos (sq_pos_of_pos hnorm_pos)
    linarith

  
  let triH1 : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → ℝ × ℝ → ℝ :=
    fun t q => det2D (t.2.2 - t.2.1) (q - t.2.1)
  let triH2 : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → ℝ × ℝ → ℝ :=
    fun t q => det2D (t.1 - t.2.2) (q - t.2.2)
  let triH3 : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → ℝ × ℝ → ℝ :=
    fun t q => det2D (t.2.1 - t.1) (q - t.1)

  have hCont_det2D : ∀ d p₀ : ℝ × ℝ, Continuous (fun q : ℝ × ℝ => det2D d (q - p₀)) := by
    intro d p₀
    change Continuous (fun q : ℝ × ℝ => d.1 * (q.2 - p₀.2) - d.2 * (q.1 - p₀.1))
    exact (continuous_const.mul (continuous_snd.sub continuous_const)).sub
      (continuous_const.mul (continuous_fst.sub continuous_const))

  have hAff_det2D : ∀ (d p₀ x y : ℝ × ℝ) {u v : ℝ}, u + v = 1 →
      det2D d ((u • x + v • y) - p₀) = u * det2D d (x - p₀) + v * det2D d (y - p₀) := by
    intro d p₀ x y u v huv
    have hu : u = 1 - v := by linarith
    subst hu
    simp [det2D]
    ring

  have hSeg_det2D : ∀ {u v q : ℝ × ℝ}, q ∈ segment ℝ u v → det2D (v - u) (q - u) = 0 := by
    rintro u v q ⟨a, b, _, _, hab, rfl⟩
    rw [hAff_det2D (v - u) u u v hab]
    simp only [det2D, Prod.fst_sub, Prod.snd_sub]
    ring

  have hSegComp : ∀ u v : ℝ × ℝ, IsCompact (segment ℝ u v) := by
    intro u v
    rw [segment_eq_image]
    exact isCompact_Icc.image (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const))

  have hTriHull_iff : ∀ (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) →
      ∀ q : ℝ × ℝ, q ∈ triHull2D t ↔ 0 ≤ triH1 t q ∧ 0 ≤ triH2 t q ∧ 0 ≤ triH3 t q := by
    intro t hDt q
    let D_t := det2D (t.2.1 - t.1) (t.2.2 - t.1)
    have hDt_pos : 0 < D_t := hDt
    have hDt_ne : D_t ≠ 0 := ne_of_gt hDt_pos
    constructor
    · intro hq
      have hSub : triHull2D t ⊆ {p : ℝ × ℝ | 0 ≤ triH1 t p ∧ 0 ≤ triH2 t p ∧ 0 ≤ triH3 t p} := by
        refine convexHull_min ?_ ?_
        · intro p hp
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
          rcases hp with rfl | rfl | rfl
          · refine ⟨?_, ?_, ?_⟩
            · have h : triH1 t t.1 = D_t := by
                simp only [triH1, D_t, det2D, Prod.fst_sub, Prod.snd_sub]; ring
              linarith
            · have h : triH2 t t.1 = 0 := by
                simp only [triH2, det2D, Prod.fst_sub, Prod.snd_sub]; ring
              linarith
            · have h : triH3 t t.1 = 0 := by
                simp only [triH3, det2D, Prod.fst_sub, Prod.snd_sub]; ring
              linarith
          · refine ⟨?_, ?_, ?_⟩
            · have h : triH1 t t.2.1 = 0 := by
                simp only [triH1, det2D, Prod.fst_sub, Prod.snd_sub]; ring
              linarith
            · have h : triH2 t t.2.1 = D_t := by
                simp only [triH2, D_t, det2D, Prod.fst_sub, Prod.snd_sub]; ring
              linarith
            · have h : triH3 t t.2.1 = 0 := by
                simp only [triH3, det2D, Prod.fst_sub, Prod.snd_sub]; ring
              linarith
          · refine ⟨?_, ?_, ?_⟩
            · have h : triH1 t t.2.2 = 0 := by
                simp only [triH1, det2D, Prod.fst_sub, Prod.snd_sub]; ring
              linarith
            · have h : triH2 t t.2.2 = 0 := by
                simp only [triH2, det2D, Prod.fst_sub, Prod.snd_sub]; ring
              linarith
            · exact le_of_lt hDt_pos
        · intro x hx y hy u v hu hv huv
          refine ⟨?_, ?_, ?_⟩
          · dsimp only [triH1]; rw [hAff_det2D _ _ _ _ huv]
            exact add_nonneg (mul_nonneg hu hx.1) (mul_nonneg hv hy.1)
          · dsimp only [triH2]; rw [hAff_det2D _ _ _ _ huv]
            exact add_nonneg (mul_nonneg hu hx.2.1) (mul_nonneg hv hy.2.1)
          · dsimp only [triH3]; rw [hAff_det2D _ _ _ _ huv]
            exact add_nonneg (mul_nonneg hu hx.2.2) (mul_nonneg hv hy.2.2)
      exact hSub hq
    · rintro ⟨h1, h2, h3⟩
      let α : ℝ := triH1 t q / D_t
      let β : ℝ := triH2 t q / D_t
      let γ : ℝ := triH3 t q / D_t
      have hα0 : 0 ≤ α := div_nonneg h1 (le_of_lt hDt_pos)
      have hβ0 : 0 ≤ β := div_nonneg h2 (le_of_lt hDt_pos)
      have hγ0 : 0 ≤ γ := div_nonneg h3 (le_of_lt hDt_pos)
      have hSumH : triH1 t q + triH2 t q + triH3 t q = D_t := by
        simp only [triH1, triH2, triH3, D_t, det2D, Prod.fst_sub, Prod.snd_sub]; ring
      have hSum1 : α + β + γ = 1 := by
        dsimp only [α, β, γ]
        rw [← add_div, ← add_div, hSumH, div_self hDt_ne]
      have hCombH : (triH1 t q) • t.1 + (triH2 t q) • t.2.1 + (triH3 t q) • t.2.2 = D_t • q := by
        ext <;> simp only [triH1, triH2, triH3, D_t, det2D, Prod.fst_sub, Prod.snd_sub,
          Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
      have hComb : α • t.1 + β • t.2.1 + γ • t.2.2 = q := by
        have hsmul := congrArg (fun v : ℝ × ℝ => D_t⁻¹ • v) hCombH
        change D_t⁻¹ • ((triH1 t q) • t.1 + (triH2 t q) • t.2.1 + (triH3 t q) • t.2.2) =
          D_t⁻¹ • (D_t • q) at hsmul
        rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
          inv_mul_cancel₀ hDt_ne, one_smul] at hsmul
        have heq1 : D_t⁻¹ * triH1 t q = α := by dsimp [α]; ring
        have heq2 : D_t⁻¹ * triH2 t q = β := by dsimp [β]; ring
        have heq3 : D_t⁻¹ * triH3 t q = γ := by dsimp [γ]; ring
        rwa [heq1, heq2, heq3] at hsmul
      dsimp only [triHull2D]
      let S : Set (ℝ × ℝ) := {t.1, t.2.1, t.2.2}
      have haS : t.1 ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
      have hbS : t.2.1 ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
      have hcS : t.2.2 ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
      rw [← hComb]
      rcases eq_or_lt_of_le (add_nonneg hβ0 hγ0) with hbg0 | hbg_pos
      · have hβ_eq : β = 0 := by linarith
        have hγ_eq : γ = 0 := by linarith
        have hα_eq : α = 1 := by linarith
        rw [hα_eq, hβ_eq, hγ_eq, one_smul, zero_smul, zero_smul, add_zero, add_zero]
        exact haS
      · have hbg_ne : β + γ ≠ 0 := ne_of_gt hbg_pos
        let m : ℝ × ℝ := (β / (β + γ)) • t.2.1 + (γ / (β + γ)) • t.2.2
        have hmS : m ∈ convexHull ℝ S :=
          (convex_convexHull ℝ S) hbS hcS (div_nonneg hβ0 (le_of_lt hbg_pos))
            (div_nonneg hγ0 (le_of_lt hbg_pos)) (by rw [← add_div, div_self hbg_ne])
        have hcomb_m : α • t.1 + (β + γ) • m ∈ convexHull ℝ S :=
          (convex_convexHull ℝ S) haS hmS hα0 (le_of_lt hbg_pos) (by linarith)
        have hm_expand : (β + γ) • m = β • t.2.1 + γ • t.2.2 := by
          dsimp only [m]
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hbg_ne, mul_div_cancel₀ _ hbg_ne]
        rwa [hm_expand, ← add_assoc] at hcomb_m

  have hTriInt_of_pos : ∀ (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) →
      ∀ q : ℝ × ℝ, 0 < triH1 t q → 0 < triH2 t q → 0 < triH3 t q → q ∈ triInt2D t := by
    intro t hDt q h1 h2 h3
    refine ⟨(hTriHull_iff t hDt q).mpr ⟨le_of_lt h1, le_of_lt h2, le_of_lt h3⟩, ?_⟩
    rintro ((hab | hbc) | hca)
    · have h0 : triH3 t q = 0 := hSeg_det2D hab
      linarith
    · have h0 : triH1 t q = 0 := hSeg_det2D hbc
      linarith
    · have h0 : triH2 t q = 0 := hSeg_det2D hca
      linarith

  
  
  
  have hWind : WindingEngineSpec := w_ray_engine_and_triangle
  obtain ⟨ε_ori, tris_raw, hPT_rim, _⟩ :=
    meisters_polygon_triangulation_and_parabola_homeo hWind C₂_rim hSimp_rim

  let swapTri : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
    fun u => (u.1, u.2.2, u.2.1)
  have hSwapHull : ∀ u, triHull2D (swapTri u) = triHull2D u := by
    intro u
    dsimp only [triHull2D, swapTri]
    congr 1
    ext x; simp; tauto
  have hSwapInt : ∀ u, triInt2D (swapTri u) = triInt2D u := by
    intro u
    have hEd : triEdges2D (swapTri u) = triEdges2D u := by
      dsimp only [triEdges2D, swapTri]
      rw [segment_symm ℝ u.1 u.2.2, segment_symm ℝ u.2.2 u.2.1, segment_symm ℝ u.2.1 u.1]
      ext x; simp [or_assoc, or_comm]
    dsimp only [triInt2D]
    rw [hSwapHull, hEd]

  let tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
    if ε_ori = 1 then tris_raw else tris_raw.map swapTri

  have hTris_det : ∀ t ∈ tris, 0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) := by
    intro t ht
    dsimp only [tris] at ht
    split_ifs at ht with hε1
    · have h := (hPT_rim.2.1 t ht).2.2.2
      simpa [hε1] using h
    · have hε_neg : ε_ori = -1 := by
        rcases hPT_rim.1 with h1 | hm1
        · exact absurd h1 hε1
        · exact hm1
      rcases List.mem_map.mp ht with ⟨u, hu, rfl⟩
      have h := (hPT_rim.2.1 u hu).2.2.2
      rw [hε_neg] at h
      have hneg : det2D ((swapTri u).2.1 - (swapTri u).1) ((swapTri u).2.2 - (swapTri u).1) =
          -det2D (u.2.1 - u.1) (u.2.2 - u.1) := by
        dsimp [swapTri, det2D]; ring
      rw [hneg]
      push_cast at h
      linarith

  have hTris_pair : List.Pairwise (fun t₁ t₂ => Disjoint (triInt2D t₁) (triInt2D t₂)) tris := by
    dsimp only [tris]
    split_ifs with hε1
    · exact hPT_rim.2.2.1
    · refine hPT_rim.2.2.1.map swapTri ?_
      intro u₁ u₂ hdisj
      rwa [hSwapInt, hSwapInt]

  have hε_ori_ne : ε_ori ≠ 0 := by
    rcases hPT_rim.1 with rfl | rfl <;> norm_num

  have hTris_union : (⋃ t ∈ tris, triHull2D t) = jordanDisk2D C₂_rim := by
    have hRawEq : (⋃ t ∈ tris, triHull2D t) = (⋃ u ∈ tris_raw, triHull2D u) := by
      dsimp only [tris]
      split_ifs with hε1
      · rfl
      · ext x
        simp only [Set.mem_iUnion, List.mem_map]
        constructor
        · rintro ⟨_, ⟨u, hu, rfl⟩, hx⟩
          exact ⟨u, hu, by rwa [hSwapHull] at hx⟩
        · rintro ⟨u, hu, hx⟩
          exact ⟨swapTri u, ⟨u, hu, rfl⟩, by rwa [hSwapHull]⟩
    rw [hRawEq]
    let D := ⋃ u ∈ tris_raw, triHull2D u
    have hEdgeSub : polyEdgeSet2D C₂_rim ⊆ D := hPT_rim.2.2.2.1
    have hOutside : ∀ x : ℝ × ℝ, x ∉ polyEdgeSet2D C₂_rim →
        ((x ∈ D ↔ wRay C₂_rim x = ε_ori) ∧ (wRay C₂_rim x = 0 ∨ wRay C₂_rim x = ε_ori)) :=
      hPT_rim.2.2.2.2.1
    ext x
    simp only [jordanDisk2D, jordanInt2D, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · intro hxD
      by_cases hxE : x ∈ polyEdgeSet2D C₂_rim
      · exact Or.inl hxE
      · refine Or.inr ⟨hxE, ?_⟩
        rw [(hOutside x hxE).1.mp hxD]
        exact hε_ori_ne
    · rintro (hxE | ⟨hxNotE, hwNe⟩)
      · exact hEdgeSub hxE
      · rcases (hOutside x hxNotE).2 with hw0 | hwε
        · exact absurd hw0 hwNe
        · exact (hOutside x hxNotE).1.mpr hwε

  
  let M_rim : ℕ := C₂_rim.length
  have hM_rim3 : 3 ≤ M_rim := hSimp_rim.1
  have hM_rim_pos : 0 < M_rim := by omega
  let seg_rim : Fin M_rim → Set (ℝ × ℝ) := fun i =>
    segment ℝ (C₂_rim[i.val]'i.isLt)
      (C₂_rim[(i.val + 1) % M_rim]'(Nat.mod_lt _ hM_rim_pos))

  have hNoOpenInSegs : ∀ (S : Finset (Fin M_rim)) (W : Set (ℝ × ℝ)),
      IsOpen W → W.Nonempty → ¬ (W ⊆ ⋃ i ∈ (S : Set (Fin M_rim)), seg_rim i) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro W _ ⟨z, hz⟩ hSub
      have hz' := hSub hz
      simp at hz'
    | @insert i S hi_not ih =>
      intro W hOpenW ⟨z, hz⟩ hSub
      let a := C₂_rim[i.val]'i.isLt
      let b := C₂_rim[(i.val + 1) % M_rim]'(Nat.mod_lt _ hM_rim_pos)
      have hab_ne : a ≠ b := hSimp_rim.2.1 i
      have hClosed_i : IsClosed (seg_rim i) := (hSegComp a b).isClosed
      have hNotSubSeg : ∃ w ∈ W, w ∉ seg_rim i := by
        by_cases hz_seg : z ∈ seg_rim i
        · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hOpenW z hz
          let nL : ℝ × ℝ := (-(b.2 - a.2), b.1 - a.1)
          let η : ℝ := r / (2 * (‖nL‖ + 1))
          have hden_pos : 0 < 2 * (‖nL‖ + 1) := by linarith [norm_nonneg nL]
          have hη_pos : 0 < η := div_pos hr hden_pos
          let z' : ℝ × ℝ := z + η • nL
          have hz'_ball : z' ∈ Metric.ball z r := by
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_eq_abs, abs_of_pos hη_pos]
            have hle : η * ‖nL‖ ≤ η * (‖nL‖ + 1) := by nlinarith
            have heq : η * (‖nL‖ + 1) = r / 2 := by
              dsimp only [η]
              field_simp [ne_of_gt (by linarith [norm_nonneg nL] : (0 : ℝ) < ‖nL‖ + 1)]
            linarith
          refine ⟨z', hball hz'_ball, fun hz'_seg => ?_⟩
          have hd0 : det2D (b - a) (z - a) = 0 := hSeg_det2D hz_seg
          have hd1 : det2D (b - a) (z' - a) = 0 := hSeg_det2D hz'_seg
          have hdiff : det2D (b - a) (z' - a) - det2D (b - a) (z - a) =
              η * ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2) := by
            dsimp [z', nL, det2D]; ring
          have hsq_pos : 0 < (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2 := by
            by_contra hle0
            have h1 : b.1 - a.1 = 0 := by nlinarith [sq_nonneg (b.1 - a.1), sq_nonneg (b.2 - a.2)]
            have h2 : b.2 - a.2 = 0 := by nlinarith [sq_nonneg (b.1 - a.1), sq_nonneg (b.2 - a.2)]
            exact hab_ne (Prod.ext (by linarith) (by linarith))
          have hpos : 0 < η * ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2) := mul_pos hη_pos hsq_pos
          linarith
        · exact ⟨z, hz, hz_seg⟩
      obtain ⟨w₀, hw₀W, hw₀Not⟩ := hNotSubSeg
      let W' : Set (ℝ × ℝ) := W ∩ (seg_rim i)ᶜ
      have hOpenW' : IsOpen W' := hOpenW.inter hClosed_i.isOpen_compl
      have hNeW' : W'.Nonempty := ⟨w₀, hw₀W, hw₀Not⟩
      refine ih W' hOpenW' hNeW' ?_
      intro y ⟨hyW, hyNot_i⟩
      have hyU := hSub hyW
      simp only [Finset.coe_insert, Set.mem_insert_iff, Set.iUnion_iUnion_eq_or_left,
        Set.mem_union] at hyU
      rcases hyU with hy_i | hy_S
      · exact absurd hy_i hyNot_i
      · exact hy_S

  have hIntClos : jordanDisk2D C₂_rim ⊆ closure (jordanInt2D C₂_rim) := by
    intro p hp
    rw [ ← hTris_union, Set.mem_iUnion₂] at hp
    rcases hp with ⟨t, ht, hp_hull⟩
    have hDt : 0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) := hTris_det t ht
    obtain ⟨hp1, hp2, hp3⟩ := (hTriHull_iff t hDt p).mp hp_hull
    rw [mem_closure_iff]
    intro V hOpenV hpV
    let c_t : ℝ × ℝ := (1 / 3 : ℝ) • t.1 + (1 / 3 : ℝ) • t.2.1 + (1 / 3 : ℝ) • t.2.2
    let γ_c : ℝ → ℝ × ℝ := fun lam => (1 - lam) • p + lam • c_t
    have hCont_γc : Continuous γ_c :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hγc0 : γ_c 0 = p := by ext <;> simp [γ_c]
    have hPreV : γ_c ⁻¹' V ∈ nhds (0 : ℝ) :=
      hCont_γc.continuousAt.preimage_mem_nhds (hOpenV.mem_nhds (by rwa [hγc0]))
    obtain ⟨r_c, hr_c, hball_c⟩ := Metric.mem_nhds_iff.mp hPreV
    let lam₀ : ℝ := min (1 / 2) (r_c / 2)
    have hlam_pos : 0 < lam₀ := lt_min (by norm_num) (by linarith)
    have hlam_le1 : lam₀ ≤ 1 / 2 := min_le_left _ _
    have hlam_ball : lam₀ ∈ Metric.ball (0 : ℝ) r_c := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hlam_pos]
      have hle : lam₀ ≤ r_c / 2 := min_le_right _ _
      linarith
    let p_lam : ℝ × ℝ := γ_c lam₀
    have hp_lam_V : p_lam ∈ V := hball_c hlam_ball
    have hc1 : triH1 t c_t = det2D (t.2.1 - t.1) (t.2.2 - t.1) / 3 := by
      dsimp [triH1, c_t, det2D]; ring
    have hc2 : triH2 t c_t = det2D (t.2.1 - t.1) (t.2.2 - t.1) / 3 := by
      dsimp [triH2, c_t, det2D]; ring
    have hc3 : triH3 t c_t = det2D (t.2.1 - t.1) (t.2.2 - t.1) / 3 := by
      dsimp [triH3, c_t, det2D]; ring
    have hpl1 : 0 < triH1 t p_lam := by
      dsimp only [p_lam, γ_c, triH1]
      rw [hAff_det2D _ _ _ _ (by ring : (1 - lam₀) + lam₀ = 1)]
      change 0 < (1 - lam₀) * triH1 t p + lam₀ * triH1 t c_t
      rw [hc1]; nlinarith
    have hpl2 : 0 < triH2 t p_lam := by
      dsimp only [p_lam, γ_c, triH2]
      rw [hAff_det2D _ _ _ _ (by ring : (1 - lam₀) + lam₀ = 1)]
      change 0 < (1 - lam₀) * triH2 t p + lam₀ * triH2 t c_t
      rw [hc2]; nlinarith
    have hpl3 : 0 < triH3 t p_lam := by
      dsimp only [p_lam, γ_c, triH3]
      rw [hAff_det2D _ _ _ _ (by ring : (1 - lam₀) + lam₀ = 1)]
      change 0 < (1 - lam₀) * triH3 t p + lam₀ * triH3 t c_t
      rw [hc3]; nlinarith
    let W : Set (ℝ × ℝ) :=
      V ∩ {q : ℝ × ℝ | 0 < triH1 t q ∧ 0 < triH2 t q ∧ 0 < triH3 t q}
    have hOpenW : IsOpen W :=
      hOpenV.inter ((isOpen_lt continuous_const (hCont_det2D _ _)).inter
        ((isOpen_lt continuous_const (hCont_det2D _ _)).inter
          (isOpen_lt continuous_const (hCont_det2D _ _))))
    have hNeW : W.Nonempty := ⟨p_lam, hp_lam_V, hpl1, hpl2, hpl3⟩
    have hNotSub : ¬ (W ⊆ polyEdgeSet2D C₂_rim) := by
      let U_fin : Finset (Fin M_rim) := Finset.univ
      have hPolyEq : polyEdgeSet2D C₂_rim = ⋃ i ∈ (U_fin : Set (Fin M_rim)), seg_rim i := by
        ext q; simp [polyEdgeSet2D, seg_rim, M_rim, U_fin]
      rw [hPolyEq]
      exact hNoOpenInSegs U_fin W hOpenW hNeW
    obtain ⟨q, hqW, hqNotEdge⟩ := Set.not_subset.mp hNotSub
    have hq_hull : q ∈ triHull2D t :=
      (hTriHull_iff t hDt q).mpr ⟨le_of_lt hqW.2.1, le_of_lt hqW.2.2.1, le_of_lt hqW.2.2.2⟩
    have hq_disk : q ∈ jordanDisk2D C₂_rim := by
      rw [← hTris_union]
      exact Set.mem_iUnion₂.mpr ⟨t, ht, hq_hull⟩
    rcases hq_disk with hEdge | hInt
    · exact absurd hEdge hqNotEdge
    · exact ⟨q, hqW.1, hInt⟩

  
  have hExtClos : polyEdgeSet2D C₂_rim ⊆ closure ((jordanDisk2D C₂_rim)ᶜ) := by
    rintro p₀ hp₀
    rcases Set.mem_iUnion.mp hp₀ with ⟨i, hp₀_seg⟩
    let a := C₂_rim[i.val]'i.isLt
    let b := C₂_rim[(i.val + 1) % M_rim]'(Nat.mod_lt _ hM_rim_pos)
    have hab_ne : a ≠ b := hSimp_rim.2.1 i
    let mid : ℝ × ℝ := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
    have hmid_open : mid ∈ openSegment ℝ a b :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    have ha_not_open : a ∉ openSegment ℝ a b := fun ha =>
      hab_ne ((left_mem_openSegment_iff.mp ha))
    have hb_not_open : b ∉ openSegment ℝ a b := fun hb =>
      hab_ne (right_mem_openSegment_iff.mp hb)
    have hOpenSubClos : openSegment ℝ a b ⊆ closure ((jordanDisk2D C₂_rim)ᶜ) := by
      intro p_α hp_α
      rw [Metric.mem_closure_iff]
      intro r hr
      let S_sub : Set (ℝ × ℝ) := segment ℝ p_α mid
      have hSub_open : S_sub ⊆ openSegment ℝ a b :=
        (convex_openSegment a b).segment_subset hp_α hmid_open
      have hComp_S : IsCompact S_sub := hSegComp p_α mid
      have hNe_S : S_sub.Nonempty := ⟨p_α, left_mem_segment ℝ p_α mid⟩
      let I_other : Finset (Fin M_rim) := Finset.univ.erase i
      let E_other : Set (ℝ × ℝ) := ⋃ j ∈ (I_other : Set (Fin M_rim)), seg_rim j
      have hComp_E : IsCompact E_other :=
        I_other.finite_toSet.isCompact_biUnion (fun j _ => hSegComp _ _)
      let j₁ : Fin M_rim := ⟨(i.val + 1) % M_rim, Nat.mod_lt _ hM_rim_pos⟩
      have hj₁_ne : j₁ ≠ i := by
        intro hEq
        have hv : (i.val + 1) % M_rim = i.val := congrArg Fin.val hEq
        by_cases hlt : i.val + 1 < M_rim
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · have heqM : i.val + 1 = M_rim := by omega
          rw [heqM, Nat.mod_self] at hv; omega
      have hNe_E : E_other.Nonempty :=
        ⟨C₂_rim[j₁.val]'j₁.isLt, Set.mem_biUnion (Finset.mem_erase.mpr ⟨hj₁_ne, Finset.mem_univ _⟩)
          (left_mem_segment ℝ _ _)⟩
      have hDisj_SE : Disjoint S_sub E_other := by
        rw [Set.disjoint_left]
        intro x hxS hxE
        have hx_open : x ∈ openSegment ℝ a b := hSub_open hxS
        have hx_seg_i : x ∈ seg_rim i := openSegment_subset_segment ℝ a b hx_open
        rcases Set.mem_iUnion₂.mp hxE with ⟨j, hj_mem, hx_seg_j⟩
        have hij_ne : i.val ≠ j.val :=
          Fin.val_ne_of_ne (Ne.symm (Finset.mem_erase.mp hj_mem).1)
        by_cases h_ij : (i.val + 1) % M_rim = j.val
        · have hj2 : (j.val + 1) % M_rim = (i.val + 2) % M_rim := by
            rw [← h_ij, Nat.mod_add_mod]
          have h1 : C₂_rim[j.val]'j.isLt =
              C₂_rim[(i.val + 1) % M_rim]'(Nat.mod_lt _ hM_rim_pos) := by simp [← h_ij]
          have h2 : C₂_rim[(j.val + 1) % M_rim]'(Nat.mod_lt _ hM_rim_pos) =
              C₂_rim[(i.val + 2) % M_rim]'(Nat.mod_lt _ hM_rim_pos) := by simp [hj2]
          have hseg_eq : seg_rim j =
              segment ℝ (C₂_rim[(i.val + 1) % M_rim]'(Nat.mod_lt _ hM_rim_pos))
                (C₂_rim[(i.val + 2) % M_rim]'(Nat.mod_lt _ hM_rim_pos)) := by
            dsimp only [seg_rim]; rw [h1, h2]
          rw [hseg_eq] at hx_seg_j
          have hxb : x = b := hSimp_rim.2.2.1 i ⟨hx_seg_i, hx_seg_j⟩
          exact hb_not_open (hxb ▸ hx_open)
        · by_cases h_ji : (j.val + 1) % M_rim = i.val
          · have hi2 : (i.val + 1) % M_rim = (j.val + 2) % M_rim := by
              rw [← h_ji, Nat.mod_add_mod]
            have h1 : C₂_rim[i.val]'i.isLt =
                C₂_rim[(j.val + 1) % M_rim]'(Nat.mod_lt _ hM_rim_pos) := by simp [← h_ji]
            have h2 : C₂_rim[(i.val + 1) % M_rim]'(Nat.mod_lt _ hM_rim_pos) =
                C₂_rim[(j.val + 2) % M_rim]'(Nat.mod_lt _ hM_rim_pos) := by simp [hi2]
            have hseg_eq : seg_rim i =
                segment ℝ (C₂_rim[(j.val + 1) % M_rim]'(Nat.mod_lt _ hM_rim_pos))
                  (C₂_rim[(j.val + 2) % M_rim]'(Nat.mod_lt _ hM_rim_pos)) := by
              dsimp only [seg_rim]; rw [h1, h2]
            have hxa_eq : C₂_rim[(j.val + 1) % M_rim]'(Nat.mod_lt _ hM_rim_pos) = a := by
              dsimp only [a]; simp [h_ji]
            rw [hseg_eq] at hx_seg_i
            have hxa : x = a := by
              have hmem := hSimp_rim.2.2.1 j ⟨hx_seg_j, hx_seg_i⟩
              rwa [Set.mem_singleton_iff, hxa_eq] at hmem
            exact ha_not_open (hxa ▸ hx_open)
          · exact Set.disjoint_left.mp (hSimp_rim.2.2.2 i j hij_ne h_ij h_ji) hx_seg_i hx_seg_j
      obtain ⟨⟨u₀, v₀⟩, ⟨hu₀S, hv₀E⟩, hMinSE⟩ :=
        (hComp_S.prod hComp_E).exists_isMinOn (hNe_S.prod hNe_E) continuous_dist.continuousOn
      have hMinSE' : ∀ p ∈ S_sub ×ˢ E_other, dist u₀ v₀ ≤ dist p.1 p.2 :=
        isMinOn_iff.mp hMinSE
      have huv_ne : u₀ ≠ v₀ := fun hEq =>
        Set.disjoint_left.mp hDisj_SE hu₀S (hEq ▸ hv₀E)
      let d_other : ℝ := dist u₀ v₀
      have hd_other_pos : 0 < d_other := dist_pos.mpr huv_ne
      obtain ⟨δ₀_jmp, hδ₀_jmp_pos, hJmp⟩ := hWind.2.2.2.1 C₂_rim hSimp_rim i
      let nL : ℝ × ℝ := (-(b.2 - a.2), b.1 - a.1)
      have hnL1_pos : 0 < ‖nL‖ + 1 := by linarith [norm_nonneg nL]
      let η : ℝ := min (δ₀_jmp / 2) (min (d_other / (2 * (‖nL‖ + 1))) (r / (2 * (‖nL‖ + 1))))
      have hη_pos : 0 < η := lt_min (by linarith)
        (lt_min (div_pos hd_other_pos (by linarith)) (div_pos hr (by linarith)))
      have hη_lt_jmp : η < δ₀_jmp :=
        lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hη_nL_lt_d : η * ‖nL‖ < d_other := by
        have hle : η ≤ d_other / (2 * (‖nL‖ + 1)) :=
          le_trans (min_le_right _ _) (min_le_left _ _)
        have h1 : η * ‖nL‖ ≤ η * (‖nL‖ + 1) := by nlinarith
        have h2 : (d_other / (2 * (‖nL‖ + 1))) * (‖nL‖ + 1) = d_other / 2 := by
          field_simp [ne_of_gt hnL1_pos]
        nlinarith
      have hη_nL_lt_r : η * ‖nL‖ < r := by
        have hle : η ≤ r / (2 * (‖nL‖ + 1)) :=
          le_trans (min_le_right _ _) (min_le_right _ _)
        have h1 : η * ‖nL‖ ≤ η * (‖nL‖ + 1) := by nlinarith
        have h2 : (r / (2 * (‖nL‖ + 1))) * (‖nL‖ + 1) = r / 2 := by
          field_simp [ne_of_gt hnL1_pos]
        nlinarith
      have hShiftDisj : ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
          Disjoint ((fun u => u + (sgn * η) • nL) '' S_sub) (polyEdgeSet2D C₂_rim) := by
        intro sgn hsgn
        rw [Set.disjoint_left]
        rintro _ ⟨u, huS, rfl⟩ hyEdge
        have habs_sgn : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
        have hsgn_ne : sgn ≠ 0 := by rcases hsgn with rfl | rfl <;> norm_num
        rcases Set.mem_iUnion.mp hyEdge with ⟨j, hy_j⟩
        by_cases hji : j = i
        · rw [hji] at hy_j
          have hu_seg : u ∈ seg_rim i := openSegment_subset_segment ℝ a b (hSub_open huS)
          have hdu : det2D (b - a) (u - a) = 0 := hSeg_det2D hu_seg
          have hdy : det2D (b - a) ((u + (sgn * η) • nL) - a) = 0 := hSeg_det2D hy_j
          have hdiff : det2D (b - a) ((u + (sgn * η) • nL) - a) - det2D (b - a) (u - a) =
              sgn * η * ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2) := by
            dsimp [nL, det2D]; ring
          rw [hdu, hdy, sub_zero] at hdiff
          have hsq_ne : (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2 ≠ 0 := by
            intro h0
            have h1 : b.1 - a.1 = 0 := by nlinarith [sq_nonneg (b.1 - a.1), sq_nonneg (b.2 - a.2)]
            have h2 : b.2 - a.2 = 0 := by nlinarith [sq_nonneg (b.1 - a.1), sq_nonneg (b.2 - a.2)]
            exact hab_ne (Prod.ext (by linarith) (by linarith))
          exact mul_ne_zero (mul_ne_zero hsgn_ne (ne_of_gt hη_pos)) hsq_ne hdiff.symm
        · have hyE : u + (sgn * η) • nL ∈ E_other :=
            Set.mem_biUnion (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩) hy_j
          have hge : d_other ≤ dist u (u + (sgn * η) • nL) := hMinSE' ⟨u, _⟩ ⟨huS, hyE⟩
          have hdist_eq : dist u (u + (sgn * η) • nL) = η * ‖nL‖ := by
            rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_eq_abs, abs_mul, habs_sgn, one_mul, abs_of_pos hη_pos]
          linarith
      have hPre_pos : IsPreconnected ((fun u => u + ((1 : ℝ) * η) • nL) '' S_sub) :=
        (convex_segment p_α mid).isPreconnected.image _
          (continuous_id.add continuous_const).continuousOn
      have hPre_neg : IsPreconnected ((fun u => u + ((-1 : ℝ) * η) • nL) '' S_sub) :=
        (convex_segment p_α mid).isPreconnected.image _
          (continuous_id.add continuous_const).continuousOn
      have hmid_S : mid ∈ S_sub := right_mem_segment ℝ p_α mid
      have hw_pos : wRay C₂_rim (p_α + η • nL) = wRay C₂_rim (mid + η • nL) := by
        simpa only [one_mul] using hWind.2.2.1 C₂_rim hSimp_rim.1 _ hPre_pos
          (hShiftDisj 1 (Or.inl rfl)) (p_α + ((1 : ℝ) * η) • nL)
          (Set.mem_image_of_mem _ (left_mem_segment ℝ p_α mid))
          (mid + ((1 : ℝ) * η) • nL) (Set.mem_image_of_mem _ hmid_S)
      have hw_neg : wRay C₂_rim (p_α - η • nL) = wRay C₂_rim (mid - η • nL) := by
        have hEq1 : ∀ u : ℝ × ℝ, u + ((-1 : ℝ) * η) • nL = u - η • nL := by
          intro u; ext <;> simp [sub_eq_add_neg]
        simpa only [hEq1] using hWind.2.2.1 C₂_rim hSimp_rim.1 _ hPre_neg
          (hShiftDisj (-1) (Or.inr rfl)) (p_α + ((-1 : ℝ) * η) • nL)
          (Set.mem_image_of_mem _ (left_mem_segment ℝ p_α mid))
          (mid + ((-1 : ℝ) * η) • nL) (Set.mem_image_of_mem _ hmid_S)
      have hJmp_η := hJmp η hη_pos hη_lt_jmp
      have hw_diff : wRay C₂_rim (p_α + η • nL) - wRay C₂_rim (p_α - η • nL) = 1 := by
        rw [hw_pos, hw_neg]; exact hJmp_η.2.2
      have hNotEdge_pos : p_α + η • nL ∉ polyEdgeSet2D C₂_rim := by
        intro hmem
        exact Set.disjoint_left.mp (hShiftDisj 1 (Or.inl rfl))
          ⟨p_α, left_mem_segment ℝ p_α mid, by simp⟩ hmem
      have hNotEdge_neg : p_α - η • nL ∉ polyEdgeSet2D C₂_rim := by
        intro hmem
        have hEq1 : p_α + ((-1 : ℝ) * η) • nL = p_α - η • nL := by
          ext <;> simp [sub_eq_add_neg]
        exact Set.disjoint_left.mp (hShiftDisj (-1) (Or.inr rfl))
          ⟨p_α, left_mem_segment ℝ p_α mid, hEq1⟩ hmem
      rcases (hPT_rim.2.2.2.2.1 _ hNotEdge_pos).2 with hw_p0 | hw_pε
      · refine ⟨p_α + η • nL, ?_, ?_⟩
        · rintro (hE | hI)
          · exact hNotEdge_pos hE
          · exact hI.2 hw_p0
        · rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_eq_abs, abs_of_pos hη_pos]
          exact hη_nL_lt_r
      · rcases (hPT_rim.2.2.2.2.1 _ hNotEdge_neg).2 with hw_n0 | hw_nε
        · refine ⟨p_α - η • nL, ?_, ?_⟩
          · rintro (hE | hI)
            · exact hNotEdge_neg hE
            · exact hI.2 hw_n0
          · rw [dist_comm, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
              Real.norm_eq_abs, abs_of_pos hη_pos]
            exact hη_nL_lt_r
        · exfalso
          rw [hw_pε, hw_nε, sub_self] at hw_diff
          norm_num at hw_diff
    exact (closure_minimal hOpenSubClos isClosed_closure)
      (segment_subset_closure_openSegment hp₀_seg)

  
  
  
  let D_disk : Set (ℝ × ℝ) := jordanDisk2D C₂_rim
  let U_int : Set (ℝ × ℝ) := jordanInt2D C₂_rim
  let W_ext : Set R3 := {x : R3 | x ∈ closedCube3 1 ∧ (x 0, x 1) ∉ U_int}
  let K₀ : Set R3 := {x : R3 | (x 0, x 1) ∈ D_disk ∧ |x 2| ≤ 2}

  let edgeHP : (ℝ × ℝ) → (ℝ × ℝ) → R3 × ℝ := fun u v =>
    (BraidClosure.mkR3 (v.2 - u.2) (-(v.1 - u.1)) 0,
     (v.2 - u.2) * u.1 - (v.1 - u.1) * u.2)
  have hEdgeHP_le : ∀ (u v : ℝ × ℝ) (x : R3),
      (inner ℝ (edgeHP u v).1 x ≤ (edgeHP u v).2) ↔
      0 ≤ det2D (v - u) ((x 0, x 1) - u) := by
    intro u v x
    simp only [edgeHP, det2D, Prod.fst_sub, Prod.snd_sub, hInner_mkR3]
    constructor <;> intro h <;> linarith

  let prismCell : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → PolyCell3 := fun t =>
    [edgeHP t.1 t.2.1, edgeHP t.2.1 t.2.2, edgeHP t.2.2 t.1,
     (BraidClosure.mkR3 0 0 1, 2), (BraidClosure.mkR3 0 0 (-1), 2)]

  have hPrismSet : ∀ t ∈ tris,
      polyCellSet (prismCell t) = {x : R3 | (x 0, x 1) ∈ triHull2D t ∧ |x 2| ≤ 2} := by
    intro t ht
    have hDt : 0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) := hTris_det t ht
    ext x
    simp only [polyCellSet, prismCell, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Set.mem_ofPred_eq]
    rw [hEdgeHP_le, hEdgeHP_le, hEdgeHP_le, hInner_mkR3, hInner_mkR3, hTriHull_iff t hDt (x 0, x 1)]
    dsimp only [triH1, triH2, triH3]
    constructor
    · rintro ⟨h3, h1, h2, hz1, hz2⟩
      exact ⟨⟨h1, h2, h3⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · rintro ⟨⟨h1, h2, h3⟩, hz⟩
      rcases abs_le.mp hz with ⟨hz_lo, hz_hi⟩
      exact ⟨h3, h1, h2, by linarith, by linarith⟩

  have hPrismInt_nonempty : ∀ t ∈ tris, (interior (polyCellSet (prismCell t))).Nonempty := by
    intro t ht
    have hDt : 0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) := hTris_det t ht
    let O_t : Set R3 := {x : R3 |
      0 < triH1 t (x 0, x 1) ∧ 0 < triH2 t (x 0, x 1) ∧ 0 < triH3 t (x 0, x 1) ∧ |x 2| < 2}
    have hOpenO : IsOpen O_t := by
      change IsOpen ({x : R3 | 0 < det2D (t.2.2 - t.2.1) ((x 0, x 1) - t.2.1)} ∩
        ({x : R3 | 0 < det2D (t.1 - t.2.2) ((x 0, x 1) - t.2.2)} ∩
          ({x : R3 | 0 < det2D (t.2.1 - t.1) ((x 0, x 1) - t.1)} ∩
            {x : R3 | |x 2| < 2})))
      exact (isOpen_lt continuous_const ((hCont_det2D _ _).comp hCont_projXY)).inter
        ((isOpen_lt continuous_const ((hCont_det2D _ _).comp hCont_projXY)).inter
          ((isOpen_lt continuous_const ((hCont_det2D _ _).comp hCont_projXY)).inter
            (isOpen_lt (hCont_coord 2).abs continuous_const)))
    have hSubO : O_t ⊆ polyCellSet (prismCell t) := by
      rw [hPrismSet t ht]
      intro x ⟨h1, h2, h3, hz⟩
      exact ⟨(hTriHull_iff t hDt _).mpr ⟨le_of_lt h1, le_of_lt h2, le_of_lt h3⟩, le_of_lt hz⟩
    let c_t : ℝ × ℝ := (1 / 3 : ℝ) • t.1 + (1 / 3 : ℝ) • t.2.1 + (1 / 3 : ℝ) • t.2.2
    refine ⟨mkCubePt c_t 0, interior_maximal hSubO hOpenO ?_⟩
    have hc_xy : ((mkCubePt c_t 0) 0, (mkCubePt c_t 0) 1) = c_t :=
      Prod.ext (hMk_0 c_t 0) (hMk_1 c_t 0)
    change 0 < triH1 t ((mkCubePt c_t 0) 0, (mkCubePt c_t 0) 1) ∧
      0 < triH2 t ((mkCubePt c_t 0) 0, (mkCubePt c_t 0) 1) ∧
      0 < triH3 t ((mkCubePt c_t 0) 0, (mkCubePt c_t 0) 1) ∧
      |(mkCubePt c_t 0) 2| < 2
    rw [hc_xy, hMk_2]
    have hc1 : triH1 t c_t = det2D (t.2.1 - t.1) (t.2.2 - t.1) / 3 := by
      dsimp [triH1, c_t, det2D]; ring
    have hc2 : triH2 t c_t = det2D (t.2.1 - t.1) (t.2.2 - t.1) / 3 := by
      dsimp [triH2, c_t, det2D]; ring
    have hc3 : triH3 t c_t = det2D (t.2.1 - t.1) (t.2.2 - t.1) / 3 := by
      dsimp [triH3, c_t, det2D]; ring
    exact ⟨by linarith, by linarith, by linarith, by norm_num⟩

  have hEdgeHP_ne : ∀ {u v : ℝ × ℝ}, u ≠ v → (edgeHP u v).1 ≠ 0 := by
    intro u v huv h0
    have h0_0 : (edgeHP u v).1 0 = 0 := by rw [h0]; rfl
    have h0_1 : (edgeHP u v).1 1 = 0 := by rw [h0]; rfl
    dsimp only [edgeHP] at h0_0 h0_1
    rw [hMkR3_0] at h0_0
    rw [hMkR3_1] at h0_1
    exact huv (Prod.ext (by linarith) (by linarith))

  have hPrismInt_sub : ∀ t ∈ tris, ∀ x ∈ interior (polyCellSet (prismCell t)),
      (x 0, x 1) ∈ triInt2D t := by
    intro t ht x hx
    have hDt : 0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) := hTris_det t ht
    have hab_ne : t.1 ≠ t.2.1 := by
      intro hEq
      have h0 : det2D (t.2.1 - t.1) (t.2.2 - t.1) = 0 := by
        rw [hEq]; simp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
      linarith
    have hbc_ne : t.2.1 ≠ t.2.2 := by
      intro hEq
      have h0 : det2D (t.2.1 - t.1) (t.2.2 - t.1) = 0 := by
        rw [← hEq]; simp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
      linarith
    have hca_ne : t.2.2 ≠ t.1 := by
      intro hEq
      have h0 : det2D (t.2.1 - t.1) (t.2.2 - t.1) = 0 := by
        rw [hEq]; simp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
      linarith
    have hs3 : inner ℝ (edgeHP t.1 t.2.1).1 x < (edgeHP t.1 t.2.1).2 :=
      hIntStrict (prismCell t) (edgeHP t.1 t.2.1) (by simp [prismCell]) (hEdgeHP_ne hab_ne) x hx
    have hs1 : inner ℝ (edgeHP t.2.1 t.2.2).1 x < (edgeHP t.2.1 t.2.2).2 :=
      hIntStrict (prismCell t) (edgeHP t.2.1 t.2.2) (by simp [prismCell]) (hEdgeHP_ne hbc_ne) x hx
    have hs2 : inner ℝ (edgeHP t.2.2 t.1).1 x < (edgeHP t.2.2 t.1).2 :=
      hIntStrict (prismCell t) (edgeHP t.2.2 t.1) (by simp [prismCell]) (hEdgeHP_ne hca_ne) x hx
    dsimp only [edgeHP] at hs1 hs2 hs3
    rw [hInner_mkR3] at hs1 hs2 hs3
    have hpos1 : 0 < triH1 t (x 0, x 1) := by dsimp [triH1, det2D]; linarith
    have hpos2 : 0 < triH2 t (x 0, x 1) := by dsimp [triH2, det2D]; linarith
    have hpos3 : 0 < triH3 t (x 0, x 1) := by dsimp [triH3, det2D]; linarith
    exact hTriInt_of_pos t hDt (x 0, x 1) hpos1 hpos2 hpos3

  let cells_K₀ : List PolyCell3 := tris.map prismCell
  have hPart_K0 : IsPolyCellPartition K₀ cells_K₀ := by
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      rcases List.mem_map.mp hH with ⟨t, ht, rfl⟩
      exact hPrismInt_nonempty t ht
    · intro i j hij
      have hi_lt : i.val < tris.length := by simpa [cells_K₀] using i.isLt
      have hj_lt : j.val < tris.length := by simpa [cells_K₀] using j.isLt
      have hPairIdx := List.pairwise_iff_getElem.mp hTris_pair
      have hDisj2D : Disjoint (triInt2D (tris[i.val]'hi_lt)) (triInt2D (tris[j.val]'hj_lt)) := by
        rcases lt_trichotomy i.val j.val with hlt | heq | hgt
        · exact hPairIdx i.val j.val hi_lt hj_lt hlt
        · exact absurd (Fin.ext heq) hij
        · exact (hPairIdx j.val i.val hj_lt hi_lt hgt).symm
      rw [Set.disjoint_left]
      intro x hxi hxj
      have hxi' : x ∈ interior (polyCellSet (prismCell (tris[i.val]'hi_lt))) := by
        simpa [cells_K₀] using hxi
      have hxj' : x ∈ interior (polyCellSet (prismCell (tris[j.val]'hj_lt))) := by
        simpa [cells_K₀] using hxj
      exact Set.disjoint_left.mp hDisj2D
        (hPrismInt_sub _ (List.getElem_mem _) x hxi')
        (hPrismInt_sub _ (List.getElem_mem _) x hxj')
    · ext x
      simp only [K₀, D_disk, ← hTris_union, cells_K₀, List.mem_map, Set.mem_ofPred_eq,
        Set.mem_iUnion]
      constructor
      · rintro ⟨⟨t, ht, hxt⟩, hz⟩
        refine ⟨prismCell t, ⟨t, ht, rfl⟩, ?_⟩
        rw [hPrismSet t ht]
        exact ⟨hxt, hz⟩
      · rintro ⟨_, ⟨t, ht, rfl⟩, hxP⟩
        rw [hPrismSet t ht] at hxP
        exact ⟨⟨t, ht, hxP.1⟩, hxP.2⟩

  have hCompact_K0 : IsCompact K₀ := by
    have hClosed_K0 : IsClosed K₀ :=
      (hComp_rim.isClosed.preimage hCont_projXY).inter
        (isClosed_le (hCont_coord 2).abs continuous_const)
    refine IsCompact.of_isClosed_subset (hCompactCube 2) hClosed_K0 ?_
    intro x ⟨hxD, hx2⟩ i
    obtain ⟨hx0, hx1⟩ := hRim_sub hxD
    have hx0' : |x 0| < 1 := hx0
    have hx1' : |x 1| < 1 := hx1
    fin_cases i
    · change |x 0| ≤ 2; linarith
    · change |x 1| ≤ 2; linarith
    · exact hx2

  have hPart_Cube1 : IsPolyCellPartition (closedCube3 1) [pullbackCubePlanes 1] := by
    have hCubeEq : polyCellSet (pullbackCubePlanes 1) = closedCube3 1 := by
      ext x
      simp only [polyCellSet, pullbackCubePlanes, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Set.mem_ofPred_eq, closedCube3]
      rw [hInner_mkR3, hInner_mkR3, hInner_mkR3, hInner_mkR3, hInner_mkR3, hInner_mkR3]
      constructor
      · rintro ⟨h0p, h0n, h1p, h1n, h2p, h2n⟩ i
        fin_cases i
        · change |x 0| ≤ 1; exact abs_le.mpr ⟨by linarith, by linarith⟩
        · change |x 1| ≤ 1; exact abs_le.mpr ⟨by linarith, by linarith⟩
        · change |x 2| ≤ 1; exact abs_le.mpr ⟨by linarith, by linarith⟩
      · intro hx
        rcases abs_le.mp (hx 0) with ⟨h0a, h0b⟩
        rcases abs_le.mp (hx 1) with ⟨h1a, h1b⟩
        rcases abs_le.mp (hx 2) with ⟨h2a, h2b⟩
        exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      simp only [List.mem_singleton] at hH
      subst hH
      rw [hCubeEq]
      have hSubOpen : openCube3 1 ⊆ closedCube3 1 := fun _ hx i => le_of_lt (hx i)
      refine ⟨0, interior_maximal hSubOpen (hOpenCube 1) ?_⟩
      intro i; change |(0 : ℝ)| < 1; norm_num
    · intro i j hij
      have hi1 : i.val < 1 := by simp
      have hj1 : j.val < 1 := by simp
      exact absurd (Fin.ext (by omega : i.val = j.val)) hij
    · ext x
      simp [hCubeEq]

  have hInt_K0 : interior K₀ = {x : R3 | (x 0, x 1) ∈ U_int ∧ |x 2| < 2} := by
    refine Set.Subset.antisymm ?_ ?_
    · intro x hx
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
      refine ⟨?_, ?_⟩
      · by_contra hNotU
        have hxK : x ∈ K₀ := interior_subset hx
        have hEdge : (x 0, x 1) ∈ polyEdgeSet2D C₂_rim := by
          rcases hxK.1 with hE | hI
          · exact hE
          · exact absurd hI hNotU
        obtain ⟨q, hq_compl, hdist_q⟩ :=
          Metric.mem_closure_iff.mp (hExtClos hEdge) (r / 2) (by linarith)
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hdist_q
        have hq0 : |q.1 - x 0| < r / 2 := by
          rw [abs_sub_comm]; exact lt_of_le_of_lt (le_max_left _ _) hdist_q
        have hq1 : |q.2 - x 1| < r / 2 := by
          rw [abs_sub_comm]; exact lt_of_le_of_lt (le_max_right _ _) hdist_q
        let y : R3 := mkCubePt q (x 2)
        have hy_ball : y ∈ Metric.ball x r := by
          refine hMemBall_R3 hr ?_
          rw [hMk_0, hMk_1, hMk_2]
          have hsq0 : (q.1 - x 0) ^ 2 < (r / 2) ^ 2 := by
            have := sq_abs (q.1 - x 0); nlinarith [abs_nonneg (q.1 - x 0)]
          have hsq1 : (q.2 - x 1) ^ 2 < (r / 2) ^ 2 := by
            have := sq_abs (q.2 - x 1); nlinarith [abs_nonneg (q.2 - x 1)]
          nlinarith
        have hy_K0 : y ∈ K₀ := interior_subset (hball hy_ball)
        have hq_D : q ∈ D_disk := by
          have hy_D : (y 0, y 1) ∈ D_disk := hy_K0.1
          have hy_xy : (y 0, y 1) = q := Prod.ext (hMk_0 q (x 2)) (hMk_1 q (x 2))
          rwa [hy_xy] at hy_D
        exact hq_compl hq_D
      · let s_z : ℝ := if 0 ≤ x 2 then 1 else -1
        let y : R3 := BraidClosure.mkR3 (x 0) (x 1) (x 2 + (r / 2) * s_z)
        have hs_sq : s_z ^ 2 = 1 := by dsimp [s_z]; split_ifs <;> norm_num
        have hy_ball : y ∈ Metric.ball x r := by
          refine hMemBall_R3 hr ?_
          rw [hMkR3_0, hMkR3_1, hMkR3_2]
          have hsub : (x 2 + (r / 2) * s_z - x 2) ^ 2 = (r / 2) ^ 2 := by
            calc (x 2 + (r / 2) * s_z - x 2) ^ 2 = (r / 2) ^ 2 * s_z ^ 2 := by ring
              _ = (r / 2) ^ 2 := by rw [hs_sq, mul_one]
          nlinarith
        have hy_K0 : y ∈ K₀ := interior_subset (hball hy_ball)
        have hy2 : |x 2 + (r / 2) * s_z| ≤ 2 := by
          simpa only [y, hMkR3_2] using hy_K0.2
        have habs_add : |x 2 + (r / 2) * s_z| = |x 2| + r / 2 := by
          dsimp only [s_z]
          split_ifs with hz0
          · rw [mul_one, abs_of_nonneg (by linarith), abs_of_nonneg hz0]
          · have hz_neg : x 2 < 0 := not_le.mp hz0
            rw [mul_neg_one, abs_of_neg (by linarith), abs_of_neg hz_neg]
            ring
        linarith
    · exact interior_maximal (fun x ⟨hxU, hx2⟩ => ⟨Or.inr hxU, le_of_lt hx2⟩)
        ((hOpen_rim.preimage hCont_projXY).inter (isOpen_lt (hCont_coord 2).abs continuous_const))

  have hSubId_eq : closedCube3 1 \ ((fun x : R3 => x) '' interior K₀) = W_ext := by
    rw [Set.image_id', hInt_K0]
    ext x
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, W_ext]
    constructor
    · rintro ⟨hxC, hNot⟩
      exact ⟨hxC, fun hxU => hNot ⟨hxU, lt_of_le_of_lt (hxC 2) (by norm_num)⟩⟩
    · rintro ⟨hxC, hNotU⟩
      exact ⟨hxC, fun h => hNotU h.1⟩

  have hRegClosed_Wext : W_ext ⊆ closure (interior W_ext) := by
    let V_open : Set R3 := {y : R3 | y ∈ openCube3 1 ∧ (y 0, y 1) ∉ D_disk}
    have hOpenV : IsOpen V_open :=
      (hOpenCube 1).inter (hComp_rim.isClosed.isOpen_compl.preimage hCont_projXY)
    have hSubV : V_open ⊆ interior W_ext :=
      interior_maximal (fun y ⟨hyO, hyNotD⟩ =>
        ⟨fun i => le_of_lt (hyO i), fun hyU => hyNotD (Or.inr hyU)⟩) hOpenV
    intro x ⟨hxC, hxNotU⟩
    rw [Metric.mem_closure_iff]
    intro ρ hρ
    let τ_z : ℝ := min (1 / 2) (ρ / 4)
    have hτz_pos : 0 < τ_z := lt_min (by norm_num) (by linarith)
    have hτz_le1 : τ_z ≤ 1 / 2 := min_le_left _ _
    have hτz_le2 : τ_z ≤ ρ / 4 := min_le_right _ _
    let z' : ℝ := (1 - τ_z) * (x 2)
    have hx2_le1 : |x 2| ≤ 1 := hxC 2
    have hz'_lt1 : |z'| < 1 := by
      dsimp only [z']
      rw [abs_mul, abs_of_pos (by linarith)]
      nlinarith [abs_nonneg (x 2)]
    have hz'_diff : |z' - x 2| ≤ ρ / 4 := by
      have hEq : z' - x 2 = -τ_z * x 2 := by dsimp [z']; ring
      rw [hEq, abs_mul, abs_neg, abs_of_pos hτz_pos]
      nlinarith [abs_nonneg (x 2)]
    let p : ℝ × ℝ := (x 0, x 1)
    have hExistsQ : ∃ q : ℝ × ℝ, q ∉ D_disk ∧ |q.1| < 1 ∧ |q.2| < 1 ∧
        |q.1 - p.1| < ρ / 3 ∧ |q.2 - p.2| < ρ / 3 := by
      by_cases hpD : p ∈ D_disk
      · obtain ⟨hp0, hp1⟩ := hRim_sub hpD
        have hpEdge : p ∈ polyEdgeSet2D C₂_rim := by
          rcases hpD with hE | hI
          · exact hE
          · exact absurd hI hxNotU
        let δ_p : ℝ := min (ρ / 3) (min ((1 - |p.1|) / 2) ((1 - |p.2|) / 2))
        have hδp_pos : 0 < δ_p := lt_min (by linarith) (lt_min (by linarith) (by linarith))
        obtain ⟨q, hqNotD, hdist_pq⟩ :=
          Metric.mem_closure_iff.mp (hExtClos hpEdge) δ_p hδp_pos
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hdist_pq
        have hd0 : |q.1 - p.1| < δ_p := by
          rw [abs_sub_comm]; exact lt_of_le_of_lt (le_max_left _ _) hdist_pq
        have hd1 : |q.2 - p.2| < δ_p := by
          rw [abs_sub_comm]; exact lt_of_le_of_lt (le_max_right _ _) hdist_pq
        have hδ_le_ρ : δ_p ≤ ρ / 3 := min_le_left _ _
        have hδ_le0 : δ_p ≤ (1 - |p.1|) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
        have hδ_le1 : δ_p ≤ (1 - |p.2|) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
        have hq0_abs : |q.1| < 1 := by
          have htri : |q.1| ≤ |p.1| + |q.1 - p.1| := by
            simpa using abs_add_le p.1 (q.1 - p.1)
          linarith
        have hq1_abs : |q.2| < 1 := by
          have htri : |q.2| ≤ |p.2| + |q.2 - p.2| := by
            simpa using abs_add_le p.2 (q.2 - p.2)
          linarith
        exact ⟨q, hqNotD, hq0_abs, hq1_abs, lt_of_lt_of_le hd0 hδ_le_ρ, lt_of_lt_of_le hd1 hδ_le_ρ⟩
      · obtain ⟨r_D, hr_D, hball_D⟩ :=
          Metric.isOpen_iff.mp hComp_rim.isClosed.isOpen_compl p hpD
        let τ_p : ℝ := min (1 / 2) (min (ρ / 4) (r_D / 2))
        have hτp_pos : 0 < τ_p := lt_min (by norm_num) (lt_min (by linarith) (by linarith))
        have hτp_le_half : τ_p ≤ 1 / 2 := min_le_left _ _
        have hτp_le_ρ : τ_p ≤ ρ / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
        have hτp_le_rD : τ_p ≤ r_D / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
        let q : ℝ × ℝ := (1 - τ_p) • p
        have hp0_le1 : |p.1| ≤ 1 := hxC 0
        have hp1_le1 : |p.2| ≤ 1 := hxC 1
        have hq0_abs : |q.1| < 1 := by
          change |(1 - τ_p) * p.1| < 1
          rw [abs_mul, abs_of_pos (by linarith)]
          nlinarith [abs_nonneg p.1]
        have hq1_abs : |q.2| < 1 := by
          change |(1 - τ_p) * p.2| < 1
          rw [abs_mul, abs_of_pos (by linarith)]
          nlinarith [abs_nonneg p.2]
        have hd0 : |q.1 - p.1| ≤ τ_p := by
          have hEq : q.1 - p.1 = -τ_p * p.1 := by dsimp [q]; ring
          rw [hEq, abs_mul, abs_neg, abs_of_pos hτp_pos]
          nlinarith [abs_nonneg p.1]
        have hd1 : |q.2 - p.2| ≤ τ_p := by
          have hEq : q.2 - p.2 = -τ_p * p.2 := by dsimp [q]; ring
          rw [hEq, abs_mul, abs_neg, abs_of_pos hτp_pos]
          nlinarith [abs_nonneg p.2]
        have hq_ball : q ∈ Metric.ball p r_D := by
          rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          exact max_lt (by linarith) (by linarith)
        exact ⟨q, hball_D hq_ball, hq0_abs, hq1_abs, by linarith, by linarith⟩
    obtain ⟨q, hqNotD, hq0_lt1, hq1_lt1, hqd0, hqd1⟩ := hExistsQ
    let y : R3 := mkCubePt q z'
    have hy_V : y ∈ V_open := by
      refine ⟨?_, ?_⟩
      · intro i
        fin_cases i
        · simpa [y, hMk_0] using hq0_lt1
        · simpa [y, hMk_1] using hq1_lt1
        · simpa [y, hMk_2] using hz'_lt1
      · simpa [y, hMk_0, hMk_1] using hqNotD
    refine ⟨y, hSubV hy_V, ?_⟩
    rw [dist_comm]
    refine Metric.mem_ball.mp (hMemBall_R3 hρ ?_)
    rw [hMk_0, hMk_1, hMk_2]
    have hs0 : (q.1 - x 0) ^ 2 < (ρ / 3) ^ 2 := by
      have := sq_abs (q.1 - x 0); nlinarith [abs_nonneg (q.1 - x 0)]
    have hs1 : (q.2 - x 1) ^ 2 < (ρ / 3) ^ 2 := by
      have := sq_abs (q.2 - x 1); nlinarith [abs_nonneg (q.2 - x 1)]
    have hs2 : (z' - x 2) ^ 2 ≤ (ρ / 4) ^ 2 := by
      have := sq_abs (z' - x 2); nlinarith [abs_nonneg (z' - x 2)]
    nlinarith

  have hPA_id_K0 : IsPiecewiseAffineMapOn K₀ (fun x : R3 => x) :=
    ⟨continuousOn_id, cells_K₀, hPart_K0, fun _ _ => ⟨AffineMap.id ℝ R3, fun _ _ => rfl⟩⟩

  obtain ⟨_, cells_ext, hPart_ext_raw⟩ :=
    pa_open_image_and_sub_partition.2.2.2 (closedCube3 1) K₀ K₀
      [pullbackCubePlanes 1] cells_K₀ (fun x => x)
      (hCompactCube 1) hPart_Cube1 hCompact_K0 hPA_id_K0 (fun _ _ _ _ h => h)
      hCompact_K0 Set.Subset.rfl hPart_K0
      (by rwa [hSubId_eq])
  have hPart_ext : IsPolyCellPartition W_ext cells_ext := by
    rwa [hSubId_eq] at hPart_ext_raw

  
  
  
  let W_col_keep : Set R3 :=
    {x : R3 | x ∈ closedCube3 1 ∧ (x 0, x 1) ∈ B_col2 ∧ δ₀ ≤ collarCutHeight Φ₂₁ σ_side κ ε x}
  obtain ⟨hCont_Φ, cells_Φ, hPart_Φ, hAff_Φ⟩ := hPA_Φ21

  have hε_pos : 0 < ε := hε_Ioo.1
  have hε_ne : ε ≠ 0 := ne_of_gt hε_pos
  have hScale_cont : ∀ s : ℝ, Continuous (scaleZ3 s) := by
    intro s
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> dsimp [scaleZ3, BraidClosure.mkR3]
    · exact hCont_coord 0
    · exact hCont_coord 1
    · exact continuous_const.mul (hCont_coord 2)
  have hScale_inv1 : ∀ x : R3, scaleZ3 (1 / ε) (scaleZ3 ε x) = x := by
    intro x; ext i; fin_cases i <;> simp [scaleZ3, BraidClosure.mkR3, hε_ne]
  have hScale_inv2 : ∀ y : R3, scaleZ3 ε (scaleZ3 (1 / ε) y) = y := by
    intro y; ext i; fin_cases i <;> simp [scaleZ3, BraidClosure.mkR3, hε_ne]

  let H_Φ : Fin cells_Φ.length → PolyCell3 := fun i => cells_Φ[i.val]'i.isLt
  have hAff_idx : ∀ i : Fin cells_Φ.length, ∃ A : R3 →ᵃ[ℝ] R3,
      Set.EqOn Φ₂₁ A (polyCellSet (H_Φ i)) :=
    fun i => hAff_Φ (H_Φ i) (List.getElem_mem _)
  let A_Φ : Fin cells_Φ.length → (R3 →ᵃ[ℝ] R3) := fun i => Classical.choose (hAff_idx i)
  have hEq_A : ∀ i : Fin cells_Φ.length, Set.EqOn Φ₂₁ (A_Φ i) (polyCellSet (H_Φ i)) :=
    fun i => Classical.choose_spec (hAff_idx i)

  let pullScaleZ : PolyCell3 → PolyCell3 := fun H =>
    H.map (fun p => (BraidClosure.mkR3 (p.1 0) (p.1 1) (ε * p.1 2), p.2))
  have hPullScale_mem : ∀ (H : PolyCell3) (x : R3),
      x ∈ polyCellSet (pullScaleZ H) ↔ scaleZ3 ε x ∈ polyCellSet H := by
    intro H x
    simp only [polyCellSet, pullScaleZ, Set.mem_ofPred_eq, List.forall_mem_map]
    refine forall₂_congr fun p _ => ?_
    have hInnerEq : inner ℝ (BraidClosure.mkR3 (p.1 0) (p.1 1) (ε * p.1 2)) x =
        inner ℝ p.1 (scaleZ3 ε x) := by
      rw [hInner_mkR3, PiLp.inner_apply, Fin.sum_univ_three]
      change p.1 0 * x 0 + p.1 1 * x 1 + ε * p.1 2 * x 2 =
        (x 0) * p.1 0 + (x 1) * p.1 1 + (ε * x 2) * p.1 2
      ring
    rw [hInnerEq]

  let e₀ : R3 := BraidClosure.mkR3 1 0 0
  let e₁ : R3 := BraidClosure.mkR3 0 1 0
  let e₂ : R3 := BraidClosure.mkR3 0 0 1
  let w_Φ : Fin cells_Φ.length → R3 := fun i =>
    BraidClosure.mkR3
      (σ_side * ((A_Φ i).linear e₀ 2))
      (σ_side * ((A_Φ i).linear e₁ 2))
      (σ_side * ε * ((A_Φ i).linear e₂ 2) - κ * ε)
  let c_Φ : Fin cells_Φ.length → ℝ := fun i => σ_side * ((A_Φ i 0) 2)

  have hAffCut_eq : ∀ (i : Fin cells_Φ.length) (x : R3),
      scaleZ3 ε x ∈ polyCellSet (H_Φ i) →
      collarCutHeight Φ₂₁ σ_side κ ε x = inner ℝ (w_Φ i) x + c_Φ i := by
    intro i x hx_cell
    have hSc_decomp : scaleZ3 ε x = (x 0) • e₀ + (x 1) • e₁ + (ε * x 2) • e₂ := by
      ext k; fin_cases k <;> simp [scaleZ3, e₀, e₁, e₂, BraidClosure.mkR3]
    have hAff_decomp : ∀ y : R3, A_Φ i y = (A_Φ i).linear y + A_Φ i 0 := by
      intro y
      have hy : y = y +ᵥ (0 : R3) := (add_zero y).symm
      conv_lhs => rw [hy]
      rw [AffineMap.map_vadd]
      rfl
    unfold collarCutHeight
    rw [hEq_A i hx_cell, hAff_decomp, hSc_decomp, map_add, map_add,
      map_smul, map_smul, map_smul]
    dsimp only [w_Φ, c_Φ]
    rw [hInner_mkR3]
    change σ_side * ((x 0) * ((A_Φ i).linear e₀ 2) + (x 1) * ((A_Φ i).linear e₁ 2) +
        (ε * x 2) * ((A_Φ i).linear e₂ 2) + (A_Φ i 0) 2) - κ * ε * x 2 =
      σ_side * ((A_Φ i).linear e₀ 2) * x 0 + σ_side * ((A_Φ i).linear e₁ 2) * x 1 +
        (σ_side * ε * ((A_Φ i).linear e₂ 2) - κ * ε) * x 2 + σ_side * (A_Φ i 0) 2
    ring

  let H_cut : Fin cells_Φ.length → PolyCell3 := fun i =>
    pullScaleZ (H_Φ i) ++ [(e₂, 1), (-e₂, 1), (-w_Φ i, c_Φ i - δ₀)]

  have hHcut_mem : ∀ (i : Fin cells_Φ.length) (x : R3),
      x ∈ polyCellSet (H_cut i) ↔
        scaleZ3 ε x ∈ polyCellSet (H_Φ i) ∧ |x 2| ≤ 1 ∧
        δ₀ ≤ collarCutHeight Φ₂₁ σ_side κ ε x := by
    intro i x
    have hApp : polyCellSet (H_cut i) =
        polyCellSet (pullScaleZ (H_Φ i)) ∩
          polyCellSet [(e₂, 1), (-e₂, 1), (-w_Φ i, c_Φ i - δ₀)] := by
      ext z; simp [polyCellSet, H_cut, List.mem_append, or_imp, forall_and]
    rw [hApp, Set.mem_inter_iff, hPullScale_mem]
    simp only [polyCellSet, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Set.mem_ofPred_eq, inner_neg_left]
    have he2 : inner ℝ e₂ x = x 2 := by dsimp [e₂]; rw [hInner_mkR3]; ring
    rw [he2]
    constructor
    · rintro ⟨hxH, hz1, hz2, hcut⟩
      rw [hAffCut_eq i x hxH]
      exact ⟨hxH, abs_le.mpr ⟨by linarith, hz1⟩, by linarith⟩
    · rintro ⟨hxH, hz, hcut⟩
      rw [hAffCut_eq i x hxH] at hcut
      rcases abs_le.mp hz with ⟨hz_lo, hz_hi⟩
      exact ⟨hxH, hz_hi, by linarith, by linarith⟩

  let keepFn : Fin cells_Φ.length → Option PolyCell3 := fun i =>
    if (interior (polyCellSet (H_cut i))).Nonempty then some (H_cut i) else none
  let cells_col_keep : List PolyCell3 := (List.finRange cells_Φ.length).filterMap keepFn

  have hScale_int : ∀ (i : Fin cells_Φ.length) (z : R3),
      z ∈ interior (polyCellSet (H_cut i)) →
      scaleZ3 ε z ∈ interior (polyCellSet (H_Φ i)) := by
    intro i z hz
    let U_pre : Set R3 := (scaleZ3 (1 / ε)) ⁻¹' interior (polyCellSet (H_cut i))
    have hOpen_pre : IsOpen U_pre := isOpen_interior.preimage (hScale_cont (1 / ε))
    have hSub_pre : U_pre ⊆ polyCellSet (H_Φ i) := by
      intro y hy
      have hy_cut : scaleZ3 (1 / ε) y ∈ polyCellSet (H_cut i) := interior_subset hy
      have hsc := ((hHcut_mem i (scaleZ3 (1 / ε) y)).mp hy_cut).1
      rwa [hScale_inv2] at hsc
    refine interior_maximal hSub_pre hOpen_pre ?_
    change scaleZ3 (1 / ε) (scaleZ3 ε z) ∈ interior (polyCellSet (H_cut i))
    rwa [hScale_inv1]

  have hPart_col_keep : IsPolyCellPartition W_col_keep cells_col_keep := by
    refine ⟨?_, ?_, ?_⟩
    · intro H' hH'
      rcases List.mem_filterMap.mp hH' with ⟨i, _, hi_eq⟩
      dsimp only [keepFn] at hi_eq
      split_ifs at hi_eq with hne
      cases hi_eq
      exact hne
    · have hPairKeep : List.Pairwise
          (fun H₁ H₂ => Disjoint (interior (polyCellSet H₁)) (interior (polyCellSet H₂)))
          cells_col_keep := by
        refine List.Pairwise.filterMap keepFn ?_ (List.nodup_finRange cells_Φ.length)
        intro i j hij H₁ h1 H₂ h2
        dsimp only [keepFn] at h1 h2
        split_ifs at h1 with hne1
        split_ifs at h2 with hne2
        cases h1; cases h2
        rw [Set.disjoint_left]
        intro z hz1 hz2
        exact Set.disjoint_left.mp (hPart_Φ.2.1 i j hij)
          (hScale_int i z hz1) (hScale_int j z hz2)
      intro a b hab
      have hPairIdx := List.pairwise_iff_getElem.mp hPairKeep
      rcases lt_trichotomy a.val b.val with hlt | heq | hgt
      · exact hPairIdx a.val b.val a.isLt b.isLt hlt
      · exact absurd (Fin.ext heq) hab
      · exact (hPairIdx b.val a.val b.isLt a.isLt hgt).symm
    · let U_union : Set R3 := {x : R3 | ∃ H' ∈ cells_col_keep, x ∈ polyCellSet H'}
      change W_col_keep = U_union
      refine Set.Subset.antisymm ?_ ?_
      · have hClosedU : IsClosed U_union := hClosedUnion cells_col_keep
        let U_strict : Set R3 := {x : R3 |
          x ∈ closedCube3 1 ∧ (x 0, x 1) ∈ B_col2 ∧
          δ₀ < collarCutHeight Φ₂₁ σ_side κ ε x}
        have hStrictSub : U_strict ⊆ U_union := by
          intro x ⟨hxC, hxB, hxGt⟩
          rw [← hClosedU.closure_eq, mem_closure_iff]
          intro O hOpenO hxO
          let γ : ℝ → R3 := fun t => BraidClosure.mkR3 (x 0) (x 1) (t * x 2)
          have hCont_γ : Continuous γ := by
            refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun k => ?_)
            fin_cases k <;> dsimp [γ, BraidClosure.mkR3]
            · exact continuous_const
            · exact continuous_const
            · exact continuous_id.mul continuous_const
          have hγ1 : γ 1 = x := by
            ext k; fin_cases k <;> simp [γ, BraidClosure.mkR3]
          have hMaps_γ : Set.MapsTo (fun t => scaleZ3 ε (γ t)) (Set.Icc (0 : ℝ) 1) W_col2 := by
            intro t ⟨ht0, ht1⟩
            refine ⟨hxB, ?_⟩
            change |ε * (t * x 2)| ≤ ε₀
            rw [abs_mul, abs_mul, abs_of_pos hε_pos, abs_of_nonneg ht0]
            have hx2 : |x 2| ≤ 1 := hxC 2
            have htx2 : t * |x 2| ≤ 1 := by nlinarith [abs_nonneg (x 2)]
            nlinarith [hε_Ioo.2, abs_nonneg (x 2)]
          have hCont_cutγ : ContinuousOn
              (fun t => collarCutHeight Φ₂₁ σ_side κ ε (γ t)) (Set.Icc (0 : ℝ) 1) := by
            unfold collarCutHeight
            have hCont_Φγ : ContinuousOn (fun t => Φ₂₁ (scaleZ3 ε (γ t))) (Set.Icc (0 : ℝ) 1) :=
              hCont_Φ.comp ((hScale_cont ε).comp hCont_γ).continuousOn hMaps_γ
            have hCont_z : ContinuousOn (fun t => (Φ₂₁ (scaleZ3 ε (γ t))) 2) (Set.Icc (0 : ℝ) 1) :=
              (hCont_coord 2).comp_continuousOn hCont_Φγ
            exact (continuousOn_const.mul hCont_z).sub
              (continuousOn_const.mul (hCont_coord 2 |>.comp hCont_γ).continuousOn)
          have hPreO : γ ⁻¹' O ∈ nhds (1 : ℝ) :=
            hCont_γ.continuousAt.preimage_mem_nhds (hOpenO.mem_nhds (by rwa [hγ1]))
          obtain ⟨r_O, hr_O, hγ_O⟩ := Metric.mem_nhds_iff.mp hPreO
          let η_cut : ℝ := collarCutHeight Φ₂₁ σ_side κ ε x - δ₀
          have hη_cut_pos : 0 < η_cut := by dsimp [η_cut]; linarith
          obtain ⟨r_cut, hr_cut, hγ_cut⟩ :=
            Metric.continuousOn_iff.mp hCont_cutγ 1 ⟨by norm_num, le_rfl⟩
              (η_cut / 2) (by linarith)
          let step_t : ℝ := min (1 / 2) (min (r_O / 2) (r_cut / 2))
          have hstep_pos : 0 < step_t :=
            lt_min (by norm_num) (lt_min (by linarith) (by linarith))
          have hstep_le_half : step_t ≤ 1 / 2 := min_le_left _ _
          have hstep_le_O : step_t ≤ r_O / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
          have hstep_le_cut : step_t ≤ r_cut / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
          let t₀ : ℝ := 1 - step_t
          have ht₀_Icc : t₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
          have ht₀_dist : dist t₀ 1 = step_t := by
            rw [Real.dist_eq, show t₀ - 1 = -step_t by dsimp [t₀]; ring,
              abs_neg, abs_of_pos hstep_pos]
          let x_t : R3 := γ t₀
          have hxt_O : x_t ∈ O := hγ_O (by rw [Metric.mem_ball, ht₀_dist]; linarith)
          have hxt2_lt1 : |x_t 2| < 1 := by
            change |t₀ * x 2| < 1
            rw [abs_mul, abs_of_nonneg ht₀_Icc.1]
            have hx2 : |x 2| ≤ 1 := hxC 2
            have ht₀_lt1 : t₀ < 1 := by dsimp [t₀]; linarith
            nlinarith [abs_nonneg (x 2)]
          have hxt_cut_gt : δ₀ < collarCutHeight Φ₂₁ σ_side κ ε x_t := by
            have hdist_lt := hγ_cut t₀ ht₀_Icc (by rw [ht₀_dist]; linarith)
            rw [hγ1, Real.dist_eq] at hdist_lt
            have hlo := (abs_lt.mp hdist_lt).1
            dsimp [η_cut] at hlo
            linarith
          let y_t : R3 := scaleZ3 ε x_t
          have hyt_W : y_t ∈ W_col2 := hMaps_γ ht₀_Icc
          have hyt_mem : y_t ∈ {y : R3 | ∃ H ∈ cells_Φ, y ∈ polyCellSet H} := by
            rwa [← hPart_Φ.2.2]
          rcases hyt_mem with ⟨H_hit, hH_mem, hyt_H⟩
          obtain ⟨idx, hidx_lt, rfl⟩ := List.mem_iff_getElem.mp hH_mem
          let i : Fin cells_Φ.length := ⟨idx, hidx_lt⟩
          have hy_i : y_t ∈ polyCellSet (H_Φ i) := hyt_H
          have hxt_Hcut : x_t ∈ polyCellSet (H_cut i) :=
            (hHcut_mem i x_t).mpr ⟨hy_i, le_of_lt hxt2_lt1, le_of_lt hxt_cut_gt⟩
          have hNe_int_i : (interior (polyCellSet (H_cut i))).Nonempty := by
            obtain ⟨z_int, hz_int⟩ := hPart_Φ.1 (H_Φ i) (List.getElem_mem _)
            let ξ : ℝ → R3 := fun lam => scaleZ3 (1 / ε) ((1 - lam) • y_t + lam • z_int)
            have hCont_ξ : Continuous ξ :=
              (hScale_cont (1 / ε)).comp
                (((continuous_const.sub continuous_id).smul continuous_const).add
                  (continuous_id.smul continuous_const))
            have hξ0 : ξ 0 = x_t := by
              dsimp only [ξ, y_t]
              rw [sub_zero, one_smul, zero_smul, add_zero, hScale_inv1]
            let V_cut : Set R3 :=
              {z : R3 | |z 2| < 1 ∧ inner ℝ (-w_Φ i) z < c_Φ i - δ₀}
            have hOpen_Vcut : IsOpen V_cut := by
              change IsOpen ({z : R3 | |z 2| < 1} ∩ {z : R3 | inner ℝ (-w_Φ i) z < c_Φ i - δ₀})
              exact (isOpen_lt (hCont_coord 2).abs continuous_const).inter
                (isOpen_lt (continuous_const.inner continuous_id) continuous_const)
            have hxt_Vcut : x_t ∈ V_cut := by
              refine ⟨hxt2_lt1, ?_⟩
              rw [inner_neg_left]
              have hEq := hAffCut_eq i x_t hy_i
              linarith
            have hPre_ξ : ξ ⁻¹' V_cut ∈ nhds (0 : ℝ) :=
              hCont_ξ.continuousAt.preimage_mem_nhds (hOpen_Vcut.mem_nhds (by rwa [hξ0]))
            obtain ⟨r_ξ, hr_ξ, hball_ξ⟩ := Metric.mem_nhds_iff.mp hPre_ξ
            let lam₀ : ℝ := min (1 / 2) (r_ξ / 2)
            have hlam₀_pos : 0 < lam₀ := lt_min (by norm_num) (by linarith)
            have hlam₀_le1 : lam₀ ≤ 1 / 2 := min_le_left _ _
            have hlam₀_le_r : lam₀ ≤ r_ξ / 2 := min_le_right _ _
            have hlam₀_ball : lam₀ ∈ Metric.ball (0 : ℝ) r_ξ := by
              rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hlam₀_pos]
              linarith
            have hξ_Vcut : ξ lam₀ ∈ V_cut := hball_ξ hlam₀_ball
            have hOpenSeg_mem : (1 - lam₀) • y_t + lam₀ • z_int ∈ openSegment ℝ y_t z_int :=
              ⟨1 - lam₀, lam₀, by linarith, hlam₀_pos, by ring, rfl⟩
            have hComb_int : (1 - lam₀) • y_t + lam₀ • z_int ∈ interior (polyCellSet (H_Φ i)) :=
              (hConvexCell (H_Φ i)).openSegment_closure_interior_subset_interior
                (subset_closure hy_i) hz_int hOpenSeg_mem
            let O_Hcut : Set R3 :=
              ((scaleZ3 ε) ⁻¹' interior (polyCellSet (H_Φ i))) ∩ V_cut
            have hOpen_OHcut : IsOpen O_Hcut :=
              (isOpen_interior.preimage (hScale_cont ε)).inter hOpen_Vcut
            have hSub_OHcut : O_Hcut ⊆ polyCellSet (H_cut i) := by
              intro z ⟨hz_pre, hz2_lt, hz_cut⟩
              have hz_H : scaleZ3 ε z ∈ polyCellSet (H_Φ i) := interior_subset hz_pre
              rw [inner_neg_left] at hz_cut
              refine (hHcut_mem i z).mpr ⟨hz_H, le_of_lt hz2_lt, ?_⟩
              rw [hAffCut_eq i z hz_H]
              linarith
            refine ⟨ξ lam₀, interior_maximal hSub_OHcut hOpen_OHcut ⟨?_, hξ_Vcut⟩⟩
            change scaleZ3 ε (scaleZ3 (1 / ε) ((1 - lam₀) • y_t + lam₀ • z_int)) ∈
              interior (polyCellSet (H_Φ i))
            rwa [hScale_inv2]
          have hHcut_in_keep : H_cut i ∈ cells_col_keep := by
            refine List.mem_filterMap.mpr ⟨i, List.mem_finRange i, ?_⟩
            dsimp only [keepFn]
            simp only [hNe_int_i, ↓reduceIte]
          exact ⟨x_t, hxt_O, H_cut i, hHcut_in_keep, hxt_Hcut⟩
        have hClosSub : closure U_strict ⊆ U_union :=
          closure_minimal hStrictSub hClosedU
        intro x ⟨hxC, hxB, hxGe⟩
        rcases lt_or_eq_of_le hxGe with hGt | hEq
        · exact hStrictSub ⟨hxC, hxB, hGt⟩
        · exact hClosSub (hClos ⟨hxC, hxB, hEq.symm⟩)
      · rintro x ⟨H', hH'_mem, hxH'⟩
        rcases List.mem_filterMap.mp hH'_mem with ⟨i, _, hi_eq⟩
        dsimp only [keepFn] at hi_eq
        split_ifs at hi_eq with hne
        cases hi_eq
        obtain ⟨hx_sc, hx2_le1, hx_cut⟩ := (hHcut_mem i x).mp hxH'
        have hx_Wcol2 : scaleZ3 ε x ∈ W_col2 := by
          rw [hPart_Φ.2.2]
          exact ⟨H_Φ i, List.getElem_mem _, hx_sc⟩
        have hx_B : (x 0, x 1) ∈ B_col2 := hx_Wcol2.1
        obtain ⟨hx0_lt1, hx1_lt1⟩ := hRim_sub hx_B.1
        have hx_cube : x ∈ closedCube3 1 := by
          intro k; fin_cases k
          · exact le_of_lt hx0_lt1
          · exact le_of_lt hx1_lt1
          · exact hx2_le1
        exact ⟨hx_cube, hx_B, hx_cut⟩

  
  
  
  have hKeep_union : W_keep_cube = W_ext ∪ W_col_keep := by
    ext x
    simp only [W_keep_cube, W_ext, W_col_keep, U_int, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hxC, hNotRim | ⟨hxB, hGe⟩⟩
      · exact Or.inl ⟨hxC, fun hInt => hNotRim (Or.inr hInt)⟩
      · exact Or.inr ⟨hxC, hxB, hGe⟩
    · rintro (⟨hxC, hNotInt⟩ | ⟨hxC, hxB, hGe⟩)
      · by_cases hEdge : (x 0, x 1) ∈ polyEdgeSet2D C₂_rim
        · have hNotInt2 : (x 0, x 1) ∉ jordanInt2D C₂ :=
            fun hI2 => hNotInt (hC2_sub_rim (Or.inr hI2))
          exact ⟨hxC, Or.inr ⟨⟨Or.inl hEdge, hNotInt2⟩, le_of_lt (hRim_gt x hxC hEdge)⟩⟩
        · refine ⟨hxC, Or.inl ?_⟩
          rintro (hE | hI)
          · exact hEdge hE
          · exact hNotInt hI
      · exact ⟨hxC, Or.inr ⟨hxB, hGe⟩⟩

  have hDisj_int : Disjoint (interior W_ext) (interior W_col_keep) := by
    rw [Set.disjoint_left]
    intro x hx_ext hx_col
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx_ext
    have hx_disk : (x 0, x 1) ∈ jordanDisk2D C₂_rim := (interior_subset hx_col).2.1.1
    obtain ⟨q, hq_int, hdist_q⟩ :=
      Metric.mem_closure_iff.mp (hIntClos hx_disk) (r / 2) (by linarith)
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hdist_q
    have hq0 : |q.1 - x 0| < r / 2 := by
      rw [abs_sub_comm]; exact lt_of_le_of_lt (le_max_left _ _) hdist_q
    have hq1 : |q.2 - x 1| < r / 2 := by
      rw [abs_sub_comm]; exact lt_of_le_of_lt (le_max_right _ _) hdist_q
    let y : R3 := mkCubePt q (x 2)
    have hy_ball : y ∈ Metric.ball x r := by
      refine hMemBall_R3 hr ?_
      rw [hMk_0, hMk_1, hMk_2]
      have hs0 : (q.1 - x 0) ^ 2 < (r / 2) ^ 2 := by
        have := sq_abs (q.1 - x 0); nlinarith [abs_nonneg (q.1 - x 0)]
      have hs1 : (q.2 - x 1) ^ 2 < (r / 2) ^ 2 := by
        have := sq_abs (q.2 - x 1); nlinarith [abs_nonneg (q.2 - x 1)]
      nlinarith
    have hy_ext : y ∈ W_ext := interior_subset (hball hy_ball)
    have hy_xy : (y 0, y 1) = q := Prod.ext (hMk_0 q (x 2)) (hMk_1 q (x 2))
    exact hy_ext.2 (hy_xy.symm ▸ hq_int)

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
      have hi_len : i.val < L₁.length + L₂.length := by
        simpa only [List.length_append] using i.isLt
      have hj_len : j.val < L₁.length + L₂.length := by
        simpa only [List.length_append] using j.isLt
      by_cases hi : i.val < L₁.length <;> by_cases hj : j.val < L₁.length
      · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
          (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
        rw [List.getElem_append_left hi, List.getElem_append_left hj]
        refine hP₁.2.1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ ?_
        intro h; exact hij (Fin.ext (Fin.mk.inj h))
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

  refine ⟨cells_ext ++ cells_col_keep, ?_⟩
  rw [hKeep_union]
  exact hAppendPart hPart_ext hPart_col_keep hDisj_int


theorem inplace_wedge_lid_bicollar_cap : ∀ (C₁ C₂ C₂_rim : List (ℝ × ℝ)) (U₁_in : Set (ℝ × ℝ))
      (r_U1 η_in ε₀ σ_side : ℝ) (cells_col2 : List PolyCell3) (Φ₂₁ : R3 → R3),
      IsSimplePoly2D C₁ →
      IsSimplePoly2D C₂ →
      IsSimplePoly2D C₂_rim →
      jordanDisk2D C₁ ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} →
      jordanDisk2D C₂_rim ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} →
      IsCompact (jordanDisk2D C₁) →
      IsCompact (jordanDisk2D C₂) →
      IsCompact (jordanDisk2D C₂_rim) →
      IsOpen (jordanInt2D C₁) →
      IsOpen (jordanInt2D C₂) →
      IsOpen (jordanInt2D C₂_rim) →
      (jordanInt2D C₁).Nonempty →
      jordanDisk2D C₂ ⊆ jordanInt2D C₂_rim →
      0 < r_U1 → 0 < η_in → 0 < ε₀ → ε₀ < 1 →
      (σ_side = 1 ∨ σ_side = -1) →
      U₁_in ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} →
      (∀ p₀ ∈ jordanDisk2D C₁, ∀ p : ℝ × ℝ,
        ‖mkCubePt p 0 - mkCubePt p₀ 0‖ ≤ r_U1 → p ∈ U₁_in) →
      (let B_col2 : Set (ℝ × ℝ) := jordanDisk2D C₂_rim \ jordanInt2D C₂
       let W_col2 : Set R3 := {x : R3 | (x 0, x 1) ∈ B_col2 ∧ |x 2| ≤ ε₀}
       IsCompact B_col2 →
       IsPolyCellPartition W_col2 cells_col2 →
       IsPiecewiseAffineMapOn W_col2 Φ₂₁ →
       Set.InjOn Φ₂₁ W_col2 →
       Φ₂₁ '' {mkCubePt q 0 | q ∈ polyEdgeSet2D C₂} = {mkCubePt p 0 | p ∈ polyEdgeSet2D C₁} →
       (∀ q ∈ B_col2 \ polyEdgeSet2D C₂, 0 < σ_side * (Φ₂₁ (mkCubePt q 0)) 2) →
       ∃ (ε δ₀ d_rim : ℝ) (D_hole W_keep_cube : Set R3)
         (cells_hole cells_keep : List PolyCell3) (Ψ_cap : R3 → R3),
         ε ∈ Set.Ioo (0 : ℝ) ε₀ ∧
         0 < δ₀ ∧ 4 * ε < δ₀ ∧ δ₀ + ε ≤ η_in ∧
         0 < d_rim ∧
         IsClosed D_hole ∧
         IsClosed W_keep_cube ∧
         D_hole ∪ W_keep_cube = closedCube3 1 ∧
         Disjoint (interior D_hole) (interior W_keep_cube) ∧
         IsPolyCellPartition D_hole cells_hole ∧
         IsPolyCellPartition W_keep_cube cells_keep ∧
         D_hole ⊆ {x : R3 | x ∈ closedCube3 1 ∧ (x 0, x 1) ∈ jordanInt2D C₂_rim} ∧
         (∀ p ∈ jordanDisk2D C₂, mkCubePt p 0 ∈ D_hole \ W_keep_cube) ∧
         (∀ x ∈ D_hole, ∀ y ∈ W_keep_cube, ‖x - y‖ < d_rim → (y 0, y 1) ∈ B_col2) ∧
         IsPiecewiseAffineMapOn D_hole Ψ_cap ∧
         Set.InjOn Ψ_cap D_hole ∧
         (∀ x ∈ D_hole,
           (Ψ_cap x 0, Ψ_cap x 1) ∈ U₁_in ∧
           |(Ψ_cap x) 2| ≤ η_in ∧
           δ₀ - ε ≤ σ_side * (Ψ_cap x) 2) ∧
         (∀ x ∈ D_hole ∩ W_keep_cube,
           (x 0, x 1) ∈ B_col2 ∧ Ψ_cap x = Φ₂₁ (scaleZ3 ε x)) ∧
         (∀ x ∈ D_hole, ∀ y ∈ W_keep_cube,
           (y 0, y 1) ∈ B_col2 → Ψ_cap x = Φ₂₁ (scaleZ3 ε y) → x = y)) :=
by
  classical
  intro C₁ C₂ C₂_rim U₁_in r_U1 η_in ε₀ σ_side cells_col2 Φ₂₁
    hSimp_C1 hSimp_C2 hSimp_rim hSub_C1 hRim_sub
    hComp_C1 hComp_C2 hComp_rim hOpen_C1 hOpen_C2 hOpen_rim
    hNe_C1 hC2_sub_rim hr_U1 hη_in hε₀ hε₀_lt1 hσ_side
    hU1_sub hU1_nhd B_col2 W_col2 hComp_Bcol2 hPart_Wcol2 hPA_Φ21 hInj_Φ21
    hImgC2_Φ21 hSign_Φ21

  
  have hMk_self : ∀ x : R3, mkCubePt (x 0, x 1) (x 2) = x := by
    intro x
    ext i
    fin_cases i <;> rfl
  have hMk_scale : ∀ (ε : ℝ) (x : R3), mkCubePt (x 0, x 1) (ε * (x 2)) = scaleZ3 ε x := by
    intro ε x
    ext i
    fin_cases i <;> rfl
  have hMk_0 : ∀ (p : ℝ × ℝ) (z : ℝ), (mkCubePt p z) 0 = p.1 := fun _ _ => rfl
  have hMk_1 : ∀ (p : ℝ × ℝ) (z : ℝ), (mkCubePt p z) 1 = p.2 := fun _ _ => rfl
  have hMk_2 : ∀ (p : ℝ × ℝ) (z : ℝ), (mkCubePt p z) 2 = z := fun _ _ => rfl
  have hσ_sq : σ_side * σ_side = 1 := by
    rcases hσ_side with rfl | rfl <;> norm_num
  have hσ_ne : σ_side ≠ 0 := by
    rcases hσ_side with rfl | rfl <;> norm_num
  have hClosedCell : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
    intro H
    induction H with
    | nil =>
      have hEq : polyCellSet [] = Set.univ := by
        ext x
        simp [polyCellSet]
      rw [hEq]
      exact isClosed_univ
    | cons p tl ih =>
      have hEq : polyCellSet (p :: tl) = {x : R3 | inner ℝ p.1 x ≤ p.2} ∩ polyCellSet tl := by
        ext x
        simp [polyCellSet]
      rw [hEq]
      exact (isClosed_le (continuous_const.inner continuous_id) continuous_const).inter ih
  have hClosedPart : ∀ {X : Set R3} {L : List PolyCell3},
      IsPolyCellPartition X L → IsClosed X := by
    intro X L hP
    rw [hP.2.2]
    clear X hP
    induction L with
    | nil =>
      have hEq : {x : R3 | ∃ H ∈ ([] : List PolyCell3), x ∈ polyCellSet H} = ∅ := by
        ext x
        simp
      rw [hEq]
      exact isClosed_empty
    | cons H₀ rest ih =>
      have hEq : {x : R3 | ∃ H ∈ (H₀ :: rest), x ∈ polyCellSet H} =
          polyCellSet H₀ ∪ {x : R3 | ∃ H ∈ rest, x ∈ polyCellSet H} := by
        ext x
        simp only [List.mem_cons, exists_eq_or_imp, Set.mem_union, Set.mem_ofPred_eq]
      rw [hEq]
      exact (hClosedCell H₀).union ih
  have hProj_norm_le : ∀ x y : R3,
      ‖mkCubePt (x 0, x 1) 0 - mkCubePt (y 0, y 1) 0‖ ≤ ‖x - y‖ := by
    intro x y
    have hsq1 : ‖mkCubePt (x 0, x 1) 0 - mkCubePt (y 0, y 1) 0‖ ^ 2 =
        ∑ i : Fin 3, ‖(mkCubePt (x 0, x 1) 0 - mkCubePt (y 0, y 1) 0).ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) _
    have hsq2 : ‖x - y‖ ^ 2 = ∑ i : Fin 3, ‖(x - y).ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) _
    rw [Fin.sum_univ_three] at hsq1 hsq2
    have hc0 : ‖(mkCubePt (x 0, x 1) 0 - mkCubePt (y 0, y 1) 0).ofLp 0‖ ^ 2 = (x 0 - y 0) ^ 2 := by
      change |mkCubePt (x 0, x 1) 0 0 - mkCubePt (y 0, y 1) 0 0| ^ 2 = (x 0 - y 0) ^ 2
      rw [hMk_0, hMk_0, sq_abs]
    have hc1 : ‖(mkCubePt (x 0, x 1) 0 - mkCubePt (y 0, y 1) 0).ofLp 1‖ ^ 2 = (x 1 - y 1) ^ 2 := by
      change |mkCubePt (x 0, x 1) 0 1 - mkCubePt (y 0, y 1) 0 1| ^ 2 = (x 1 - y 1) ^ 2
      rw [hMk_1, hMk_1, sq_abs]
    have hc2 : ‖(mkCubePt (x 0, x 1) 0 - mkCubePt (y 0, y 1) 0).ofLp 2‖ ^ 2 = 0 := by
      change |mkCubePt (x 0, x 1) 0 2 - mkCubePt (y 0, y 1) 0 2| ^ 2 = 0
      rw [hMk_2, hMk_2]
      norm_num
    have hd0 : ‖(x - y).ofLp 0‖ ^ 2 = (x 0 - y 0) ^ 2 := by
      change |x 0 - y 0| ^ 2 = (x 0 - y 0) ^ 2; exact sq_abs _
    have hd1 : ‖(x - y).ofLp 1‖ ^ 2 = (x 1 - y 1) ^ 2 := by
      change |x 1 - y 1| ^ 2 = (x 1 - y 1) ^ 2; exact sq_abs _
    have hd2 : ‖(x - y).ofLp 2‖ ^ 2 = (x 2 - y 2) ^ 2 := by
      change |x 2 - y 2| ^ 2 = (x 2 - y 2) ^ 2; exact sq_abs _
    rw [hc0, hc1, hc2] at hsq1
    rw [hd0, hd1, hd2] at hsq2
    have hdiff2 : 0 ≤ (x 2 - y 2) ^ 2 := sq_nonneg _
    have hsq_le : ‖mkCubePt (x 0, x 1) 0 - mkCubePt (y 0, y 1) 0‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by linarith
    nlinarith [norm_nonneg (mkCubePt (x 0, x 1) 0 - mkCubePt (y 0, y 1) 0), norm_nonneg (x - y)]

  
  obtain ⟨δ₀, ε₁, d_rim, κ, K₀, Γ₀,
      M_pos, owner_pos, first_pos, last_pos, vDom_pos, vTgt_pos, ν_pos,
      M_neg, owner_neg, first_neg, last_neg, vDom_neg, vTgt_neg, ν_neg,
      hδ₀_pos, hδ₀_lt_half, hε₁_Ioo, _hε₁_le_δ, hd_rim_pos, hC2_sep_rim, hκ_cases,
      hSimp_K0, hSimp_Γ0, hLen_K0Γ0, hwRay_K0, hK0_sub_rim, _hΓ0_sub_U1, _hK0_verts,
      hWedge_pos, hWedge_neg, hSlice_all⟩ :=
    collar_level_curves_and_monotone_nesting C₁ C₂ C₂_rim U₁_in r_U1 η_in ε₀ σ_side cells_col2 Φ₂₁
      hSimp_C1 hSimp_C2 hSimp_rim hSub_C1 hRim_sub hComp_C1 hComp_C2 hComp_rim
      hOpen_C1 hOpen_C2 hOpen_rim hNe_C1 hC2_sub_rim hr_U1 hη_in hε₀ hε₀_lt1
      hσ_side hU1_sub hU1_nhd hComp_Bcol2 hPart_Wcol2 hPA_Φ21 hInj_Φ21
      hImgC2_Φ21 hSign_Φ21

  have hK0_sub_sq : jordanDisk2D K₀ ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} :=
    fun p hp => hRim_sub (Or.inr (hK0_sub_rim hp))

  
  obtain ⟨ε_prism, hε_prism_Ioc, hPrism_all⟩ :=
    corner_coned_half_slab_prism_cap paired_polygon_common_triangulation
      K₀ Γ₀ ε₁ M_pos owner_pos first_pos last_pos vDom_pos vTgt_pos ν_pos
      M_neg owner_neg first_neg last_neg vDom_neg vTgt_neg ν_neg
      hSimp_K0 hSimp_Γ0 hLen_K0Γ0 hwRay_K0 hK0_sub_sq hWedge_pos hWedge_neg

  
  let ε : ℝ := min (min (ε₀ / 2) ε_prism) (min (δ₀ / 5) ((η_in - δ₀) / 2))
  have hε_pos : 0 < ε :=
    lt_min (lt_min (by linarith) hε_prism_Ioc.1) (lt_min (by linarith) (by linarith))
  have hε_le_half0 : ε ≤ ε₀ / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hε_le_prism : ε ≤ ε_prism := le_trans (min_le_left _ _) (min_le_right _ _)
  have hε_le_δ5 : ε ≤ δ₀ / 5 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hε_le_η : ε ≤ (η_in - δ₀) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hε_Ioo : ε ∈ Set.Ioo (0 : ℝ) ε₀ := ⟨hε_pos, by linarith⟩
  have h4ε_lt : 4 * ε < δ₀ := by linarith
  have hδ₀_ε_le : δ₀ + ε ≤ η_in := by linarith
  have hε_in_prism : ε ∈ Set.Ioc (0 : ℝ) ε_prism := ⟨hε_pos, hε_le_prism⟩
  have hε_in_1 : ε ∈ Set.Ioc (0 : ℝ) ε₁ := ⟨hε_pos, le_trans hε_le_prism hε_prism_Ioc.2⟩

  let K_slice : ℝ → List (ℝ × ℝ) := fun z =>
    if 0 ≤ z then
      List.ofFn (fun m : Fin M_pos =>
        K₀[(owner_pos m).val]'(owner_pos m).isLt + (ε * z) • vDom_pos m)
    else
      List.ofFn (fun m : Fin M_neg =>
        K₀[(owner_neg m).val]'(owner_neg m).isLt + (-ε * z) • vDom_neg m)
  let Γ_slice : ℝ → List (ℝ × ℝ) := fun z =>
    if 0 ≤ z then
      List.ofFn (fun m : Fin M_pos =>
        Γ₀.getD (owner_pos m).val (0, 0) + (ε * z) • vTgt_pos m)
    else
      List.ofFn (fun m : Fin M_neg =>
        Γ₀.getD (owner_neg m).val (0, 0) + (-ε * z) • vTgt_neg m)
  let D_hole : Set R3 :=
    {x : R3 | x ∈ closedCube3 1 ∧ (x 0, x 1) ∈ jordanDisk2D (K_slice (x 2))}
  let W_keep_cube : Set R3 :=
    {x : R3 | x ∈ closedCube3 1 ∧
      ((x 0, x 1) ∉ jordanDisk2D C₂_rim ∨
       ((x 0, x 1) ∈ B_col2 ∧ δ₀ ≤ collarCutHeight Φ₂₁ σ_side κ ε x))}

  obtain ⟨hC2_bdry_lt, hRim_gt, hSlice_eq, hClos_eq, hSeam_pos, hSeam_neg, hNest_sep⟩ :=
    hSlice_all ε hε_in_1

  have hκ_ne : κ ≠ 0 := by
    rcases hκ_cases with rfl | rfl <;> norm_num
  have hSlope_ne : σ_side * κ * ε ≠ 0 :=
    mul_ne_zero (mul_ne_zero hσ_ne hκ_ne) (ne_of_gt hε_pos)

  obtain ⟨cells_hole, Ψ_cap, hPart_D, hPA_cap, hInj_cap, hCap_slice, hCap_pos, hCap_neg⟩ :=
    hPrism_all ε hε_in_prism (σ_side * δ₀) (σ_side * κ * ε) hSlope_ne

  have hRim_edge_gt : ∀ x ∈ closedCube3 1, (x 0, x 1) ∈ polyEdgeSet2D C₂_rim →
      δ₀ < collarCutHeight Φ₂₁ σ_side κ ε x := by
    intro x hx hq_rim
    have hnot_int_rim : (x 0, x 1) ∉ jordanInt2D C₂_rim :=
      fun hInt => hInt.1 hq_rim
    have hnot_int2 : (x 0, x 1) ∉ jordanInt2D C₂ :=
      fun hInt2 => hnot_int_rim (hC2_sub_rim (Or.inr hInt2))
    have hx_B : (x 0, x 1) ∈ B_col2 := ⟨Or.inl hq_rim, hnot_int2⟩
    have hx2 : x 2 ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (hx 2)
    have hgt := hRim_gt (x 0, x 1) hx_B (x 2) hx2 ⟨(x 0, x 1), hnot_int_rim, by
      rw [sub_self, norm_zero]
      exact le_of_lt hd_rim_pos⟩
    rwa [hMk_self x] at hgt

  
  obtain ⟨cells_keep, hPart_W⟩ :=
    kept_collar_and_exterior_cell_partition C₂ C₂_rim ε₀ σ_side ε δ₀ κ cells_col2 Φ₂₁
      hSimp_C2 hSimp_rim hRim_sub hComp_C2 hComp_rim hOpen_C2 hOpen_rim
      hC2_sub_rim hε₀ hε₀_lt1 hσ_side hε_Ioo hδ₀_pos hκ_cases
      hComp_Bcol2 hPart_Wcol2 hPA_Φ21 hRim_edge_gt hClos_eq

  
  have hD_iff : ∀ x : R3, x ∈ D_hole ↔
      x ∈ closedCube3 1 ∧
      ((x 0, x 1) ∈ jordanDisk2D C₂ ∨
       ((x 0, x 1) ∈ B_col2 ∧ collarCutHeight Φ₂₁ σ_side κ ε x ≤ δ₀)) := by
    intro x
    constructor
    · rintro ⟨hx_cube, hx_disk⟩
      have hx2 : x 2 ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (hx_cube 2)
      rw [(hSlice_eq (x 2) hx2).1] at hx_disk
      rcases hx_disk with hC2 | ⟨hxB, hle⟩
      · exact ⟨hx_cube, Or.inl hC2⟩
      · rw [hMk_self x] at hle
        exact ⟨hx_cube, Or.inr ⟨hxB, hle⟩⟩
    · rintro ⟨hx_cube, hcases⟩
      have hx2 : x 2 ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (hx_cube 2)
      refine ⟨hx_cube, ?_⟩
      rw [(hSlice_eq (x 2) hx2).1]
      rcases hcases with hC2 | ⟨hxB, hle⟩
      · exact Or.inl hC2
      · refine Or.inr ⟨hxB, ?_⟩
        rwa [hMk_self x]

  have hD_sub_rim : D_hole ⊆ {x : R3 | x ∈ closedCube3 1 ∧ (x 0, x 1) ∈ jordanInt2D C₂_rim} := by
    intro x hx
    obtain ⟨hx_cube, hcases⟩ := (hD_iff x).mp hx
    refine ⟨hx_cube, ?_⟩
    rcases hcases with hC2 | ⟨hxB, hle⟩
    · exact hC2_sub_rim hC2
    · rcases hxB.1 with hEdge | hInt
      · exfalso
        linarith [hRim_edge_gt x hx_cube hEdge]
      · exact hInt

  have hInter_char : ∀ x ∈ D_hole ∩ W_keep_cube,
      x ∈ closedCube3 1 ∧ (x 0, x 1) ∈ B_col2 ∧ collarCutHeight Φ₂₁ σ_side κ ε x = δ₀ := by
    rintro x ⟨hxD, hxW⟩
    have hx_rim_int : (x 0, x 1) ∈ jordanInt2D C₂_rim := (hD_sub_rim hxD).2
    have hx_rim_disk : (x 0, x 1) ∈ jordanDisk2D C₂_rim := Or.inr hx_rim_int
    obtain ⟨hx_cube, hW_or⟩ := hxW
    rcases hW_or with hnot_rim | ⟨hxB, hge⟩
    · exact absurd hx_rim_disk hnot_rim
    · obtain ⟨_, hD_or⟩ := (hD_iff x).mp hxD
      rcases hD_or with hC2 | ⟨_, hle⟩
      · exfalso
        rcases hC2 with hEdge2 | hInt2
        · have hx2 : x 2 ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (hx_cube 2)
          have hlt := hC2_bdry_lt (x 0, x 1) (Or.inl hEdge2) (x 2) hx2 hEdge2
          rw [hMk_self x] at hlt
          linarith
        · exact hxB.2 hInt2
      · exact ⟨hx_cube, hxB, le_antisymm hle hge⟩

  have hSeam_eq : ∀ x ∈ D_hole ∩ W_keep_cube,
      (x 0, x 1) ∈ B_col2 ∧ Ψ_cap x = Φ₂₁ (scaleZ3 ε x) := by
    intro x hxDW
    obtain ⟨hx_cube, hxB, hcut_eq⟩ := hInter_char x hxDW
    refine ⟨hxB, ?_⟩
    have hx2 : x 2 ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (hx_cube 2)
    have hx_edge : (x 0, x 1) ∈ polyEdgeSet2D (K_slice (x 2)) := by
      rw [(hSlice_eq (x 2) hx2).2.1]
      refine ⟨hxB, ?_⟩
      rwa [hMk_self x]
    by_cases hz0 : 0 ≤ x 2
    · let f_pos : Fin M_pos → ℝ × ℝ := fun m =>
        K₀[(owner_pos m).val]'(owner_pos m).isLt + (ε * (x 2)) • vDom_pos m
      have hKs_eq : K_slice (x 2) = List.ofFn f_pos := by
        dsimp only [K_slice]
        simp only [hz0, ↓reduceIte]
        rfl
      rw [hKs_eq] at hx_edge
      rcases Set.mem_iUnion.mp hx_edge with ⟨i, hi_seg⟩
      rcases hi_seg with ⟨u, α, hu, hα0, huα, hseg_eq⟩
      have hα_mem : α ∈ Set.Icc (0 : ℝ) 1 := ⟨hα0, by linarith⟩
      have hu_eq : u = 1 - α := by linarith
      rw [hu_eq] at hseg_eq
      let m : Fin M_pos := ⟨i.val, by simpa only [List.length_ofFn] using i.isLt⟩
      let mp1 : Fin M_pos := ⟨(m.val + 1) % M_pos, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
      have hget0 : (List.ofFn f_pos)[i.val]'i.isLt = f_pos m := by
        rw [List.getElem_ofFn]
      have hget1 : (List.ofFn f_pos)[(i.val + 1) % (List.ofFn f_pos).length]'(Nat.mod_lt _
          (Nat.zero_lt_of_lt i.isLt)) = f_pos mp1 := by
        rw [List.getElem_ofFn]
        congr 1
        apply Fin.ext
        change (m.val + 1) % (List.ofFn f_pos).length = (m.val + 1) % M_pos
        rw [List.length_ofFn]
      rw [hget0, hget1] at hseg_eq
      have hx_mk : x = mkCubePt ((1 - α) • f_pos m + α • f_pos mp1) (x 2) := by
        rw [hseg_eq]
        exact (hMk_self x).symm
      have hsc_mk : scaleZ3 ε x = mkCubePt ((1 - α) • f_pos m + α • f_pos mp1) (ε * (x 2)) := by
        rw [hseg_eq]
        exact (hMk_scale ε x).symm
      have hz_Icc : x 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨hz0, hx2.2⟩
      have h1 := hCap_pos (x 2) hz_Icc m α hα_mem
      have h2 := hSeam_pos (x 2) hz_Icc m α hα_mem
      have h3 : σ_side * δ₀ + σ_side * κ * ε * (x 2) = σ_side * (δ₀ + κ * ε * (x 2)) := by ring
      calc Ψ_cap x
          = Ψ_cap (mkCubePt ((1 - α) • f_pos m + α • f_pos mp1) (x 2)) :=
            congrArg Ψ_cap hx_mk
        _ = mkCubePt ((1 - α) • (Γ₀.getD (owner_pos m).val (0, 0) + (ε * (x 2)) • vTgt_pos m) +
              α • (Γ₀.getD (owner_pos mp1).val (0, 0) + (ε * (x 2)) • vTgt_pos mp1))
              (σ_side * δ₀ + σ_side * κ * ε * (x 2)) := h1
        _ = mkCubePt ((1 - α) • (Γ₀.getD (owner_pos m).val (0, 0) + (ε * (x 2)) • vTgt_pos m) +
              α • (Γ₀.getD (owner_pos mp1).val (0, 0) + (ε * (x 2)) • vTgt_pos mp1))
              (σ_side * (δ₀ + κ * ε * (x 2))) := by rw [h3]
        _ = Φ₂₁ (mkCubePt ((1 - α) • f_pos m + α • f_pos mp1) (ε * (x 2))) := h2.symm
        _ = Φ₂₁ (scaleZ3 ε x) := congrArg Φ₂₁ hsc_mk.symm
    · have hz_le0 : x 2 ≤ 0 := le_of_not_ge hz0
      let f_neg : Fin M_neg → ℝ × ℝ := fun m =>
        K₀[(owner_neg m).val]'(owner_neg m).isLt + (-ε * (x 2)) • vDom_neg m
      have hKs_eq : K_slice (x 2) = List.ofFn f_neg := by
        dsimp only [K_slice]
        simp only [hz0, ↓reduceIte]
        rfl
      rw [hKs_eq] at hx_edge
      rcases Set.mem_iUnion.mp hx_edge with ⟨i, hi_seg⟩
      rcases hi_seg with ⟨u, α, hu, hα0, huα, hseg_eq⟩
      have hα_mem : α ∈ Set.Icc (0 : ℝ) 1 := ⟨hα0, by linarith⟩
      have hu_eq : u = 1 - α := by linarith
      rw [hu_eq] at hseg_eq
      let m : Fin M_neg := ⟨i.val, by simpa only [List.length_ofFn] using i.isLt⟩
      let mp1 : Fin M_neg := ⟨(m.val + 1) % M_neg, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
      have hget0 : (List.ofFn f_neg)[i.val]'i.isLt = f_neg m := by
        rw [List.getElem_ofFn]
      have hget1 : (List.ofFn f_neg)[(i.val + 1) % (List.ofFn f_neg).length]'(Nat.mod_lt _
          (Nat.zero_lt_of_lt i.isLt)) = f_neg mp1 := by
        rw [List.getElem_ofFn]
        congr 1
        apply Fin.ext
        change (m.val + 1) % (List.ofFn f_neg).length = (m.val + 1) % M_neg
        rw [List.length_ofFn]
      rw [hget0, hget1] at hseg_eq
      have hx_mk : x = mkCubePt ((1 - α) • f_neg m + α • f_neg mp1) (x 2) := by
        rw [hseg_eq]
        exact (hMk_self x).symm
      have hsc_mk : scaleZ3 ε x = mkCubePt ((1 - α) • f_neg m + α • f_neg mp1) (ε * (x 2)) := by
        rw [hseg_eq]
        exact (hMk_scale ε x).symm
      have hz_Icc : x 2 ∈ Set.Icc (-1 : ℝ) 0 := ⟨hx2.1, hz_le0⟩
      have h1 := hCap_neg (x 2) hz_Icc m α hα_mem
      have h2 := hSeam_neg (x 2) hz_Icc m α hα_mem
      have h3 : σ_side * δ₀ + σ_side * κ * ε * (x 2) = σ_side * (δ₀ + κ * ε * (x 2)) := by ring
      calc Ψ_cap x
          = Ψ_cap (mkCubePt ((1 - α) • f_neg m + α • f_neg mp1) (x 2)) :=
            congrArg Ψ_cap hx_mk
        _ = mkCubePt ((1 - α) • (Γ₀.getD (owner_neg m).val (0, 0) + (-ε * (x 2)) • vTgt_neg m) +
              α • (Γ₀.getD (owner_neg mp1).val (0, 0) + (-ε * (x 2)) • vTgt_neg mp1))
              (σ_side * δ₀ + σ_side * κ * ε * (x 2)) := h1
        _ = mkCubePt ((1 - α) • (Γ₀.getD (owner_neg m).val (0, 0) + (-ε * (x 2)) • vTgt_neg m) +
              α • (Γ₀.getD (owner_neg mp1).val (0, 0) + (-ε * (x 2)) • vTgt_neg mp1))
              (σ_side * (δ₀ + κ * ε * (x 2))) := by rw [h3]
        _ = Φ₂₁ (mkCubePt ((1 - α) • f_neg m + α • f_neg mp1) (ε * (x 2))) := h2.symm
        _ = Φ₂₁ (scaleZ3 ε x) := congrArg Φ₂₁ hsc_mk.symm

  refine ⟨ε, δ₀, d_rim, D_hole, W_keep_cube, cells_hole, cells_keep, Ψ_cap,
    hε_Ioo, hδ₀_pos, h4ε_lt, hδ₀_ε_le, hd_rim_pos,
    hClosedPart hPart_D, hClosedPart hPart_W,
    ?_, ?_, hPart_D, hPart_W, hD_sub_rim, ?_, ?_,
    hPA_cap, hInj_cap, ?_, hSeam_eq, ?_⟩
  · 
    ext x
    constructor
    · rintro (hD | hW)
      · exact hD.1
      · exact hW.1
    · intro hx_cube
      by_cases hrim : (x 0, x 1) ∈ jordanDisk2D C₂_rim
      · by_cases hint2 : (x 0, x 1) ∈ jordanInt2D C₂
        · exact Or.inl ((hD_iff x).mpr ⟨hx_cube, Or.inl (Or.inr hint2)⟩)
        · have hxB : (x 0, x 1) ∈ B_col2 := ⟨hrim, hint2⟩
          rcases le_total (collarCutHeight Φ₂₁ σ_side κ ε x) δ₀ with hle | hge
          · exact Or.inl ((hD_iff x).mpr ⟨hx_cube, Or.inr ⟨hxB, hle⟩⟩)
          · exact Or.inr ⟨hx_cube, Or.inr ⟨hxB, hge⟩⟩
      · exact Or.inr ⟨hx_cube, Or.inl hrim⟩
  · 
    rw [Set.disjoint_left]
    intro x hx_intD hx_intW
    have hxDW : x ∈ D_hole ∩ W_keep_cube := ⟨interior_subset hx_intD, interior_subset hx_intW⟩
    obtain ⟨hx_cube, hxB, hcut_eq⟩ := hInter_char x hxDW
    have hx_clos := hClos_eq ⟨hx_cube, hxB, hcut_eq⟩
    obtain ⟨y, hy_intD, _, hyB, hy_gt⟩ :=
      mem_closure_iff.mp hx_clos (interior D_hole) isOpen_interior hx_intD
    obtain ⟨hy_cube, hD_or⟩ := (hD_iff y).mp (interior_subset hy_intD)
    rcases hD_or with hC2 | ⟨_, hy_le⟩
    · rcases hC2 with hEdge2 | hInt2
      · have hy2 : y 2 ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (hy_cube 2)
        have hlt := hC2_bdry_lt (y 0, y 1) (Or.inl hEdge2) (y 2) hy2 hEdge2
        rw [hMk_self y] at hlt
        linarith
      · exact hyB.2 hInt2
    · linarith
  · 
    intro p hp
    have hp_sq : |p.1| < 1 ∧ |p.2| < 1 := hRim_sub (Or.inr (hC2_sub_rim hp))
    have hp_cube : mkCubePt p 0 ∈ closedCube3 1 := by
      intro i
      fin_cases i
      · exact le_of_lt hp_sq.1
      · exact le_of_lt hp_sq.2
      · change |(0 : ℝ)| ≤ 1; norm_num
    have hp_xy : ((mkCubePt p 0) 0, (mkCubePt p 0) 1) = p := Prod.ext (hMk_0 p 0) (hMk_1 p 0)
    have hp_D : mkCubePt p 0 ∈ D_hole := by
      rw [hD_iff]
      refine ⟨hp_cube, Or.inl ?_⟩
      rwa [hp_xy]
    refine ⟨hp_D, fun hp_W => ?_⟩
    obtain ⟨_, hpB, hcut_eq⟩ := hInter_char (mkCubePt p 0) ⟨hp_D, hp_W⟩
    rw [hp_xy] at hpB
    rcases hp with hEdge2 | hInt2
    · have hlt := hC2_bdry_lt p (Or.inl hEdge2) 0 ⟨by norm_num, by norm_num⟩ hEdge2
      linarith
    · exact hpB.2 hInt2
  · 
    intro x hxD y hyW hdist
    have hxy_lt : ‖mkCubePt (x 0, x 1) 0 - mkCubePt (y 0, y 1) 0‖ < d_rim :=
      lt_of_le_of_lt (hProj_norm_le x y) hdist
    rcases hyW.2 with hnot_rim | ⟨hyB, _⟩
    · exfalso
      have hy_compl : (y 0, y 1) ∈ (jordanInt2D C₂_rim)ᶜ :=
        fun hInt => hnot_rim (Or.inr hInt)
      obtain ⟨hx_cube, hD_or⟩ := (hD_iff x).mp hxD
      rcases hD_or with hC2 | ⟨hxB, hle⟩
      · have hge := hC2_sep_rim (x 0, x 1) hC2 (y 0, y 1) hy_compl
        linarith
      · have hx2 : x 2 ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (hx_cube 2)
        have hgt := hRim_gt (x 0, x 1) hxB (x 2) hx2 ⟨(y 0, y 1), hy_compl, le_of_lt hxy_lt⟩
        rw [hMk_self x] at hgt
        linarith
    · exact hyB
  · 
    intro x hxD
    obtain ⟨hxy_Γ, hz_eq⟩ := hCap_slice x hxD
    have hx_cube : x ∈ closedCube3 1 := hxD.1
    have hx2_abs : |x 2| ≤ 1 := hx_cube 2
    have hx2 : x 2 ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hx2_abs
    have hxy_U1 : ((Ψ_cap x) 0, (Ψ_cap x) 1) ∈ U₁_in :=
      (hSlice_eq (x 2) hx2).2.2 hxy_Γ
    have hσ_ht : σ_side * (Ψ_cap x) 2 = δ₀ + κ * ε * (x 2) := by
      rw [hz_eq]
      calc σ_side * (σ_side * δ₀ + σ_side * κ * ε * (x 2))
          = (σ_side * σ_side) * δ₀ + (σ_side * σ_side) * (κ * ε * (x 2)) := by ring
        _ = δ₀ + κ * ε * (x 2) := by rw [hσ_sq]; ring
    have hκ_bd : -ε ≤ κ * ε * (x 2) ∧ κ * ε * (x 2) ≤ ε := by
      rcases abs_le.mp hx2_abs with ⟨hlo, hhi⟩
      rcases hκ_cases with rfl | rfl
      · exact ⟨by nlinarith, by nlinarith⟩
      · exact ⟨by nlinarith, by nlinarith⟩
    have hht_lo : δ₀ - ε ≤ σ_side * (Ψ_cap x) 2 := by linarith [hσ_ht, hκ_bd.1]
    have hht_hi : σ_side * (Ψ_cap x) 2 ≤ η_in := by linarith [hσ_ht, hκ_bd.2, hδ₀_ε_le]
    have hht_pos : 0 < σ_side * (Ψ_cap x) 2 := by linarith [h4ε_lt, hε_pos, hht_lo]
    have habs_z : |(Ψ_cap x) 2| ≤ η_in := by
      have habs_σ : |σ_side| = 1 := by
        rcases hσ_side with rfl | rfl <;> norm_num
      have hmul_abs : |σ_side * (Ψ_cap x) 2| = |(Ψ_cap x) 2| := by
        rw [abs_mul, habs_σ, one_mul]
      rw [← hmul_abs, abs_of_pos hht_pos]
      exact hht_hi
    exact ⟨hxy_U1, habs_z, hht_lo⟩
  · 
    intro x hxD y hyW hyB hEq
    have hy_cube : y ∈ closedCube3 1 := hyW.1
    have hy_cut_ge : δ₀ ≤ collarCutHeight Φ₂₁ σ_side κ ε y := by
      rcases hyW.2 with hnot_rim | ⟨_, hge⟩
      · exact absurd hyB.1 hnot_rim
      · exact hge
    obtain ⟨hxy_Γ, hz_eq⟩ := hCap_slice x hxD
    have hσ_y : σ_side * (Φ₂₁ (scaleZ3 ε y)) 2 = δ₀ + κ * ε * (x 2) := by
      rw [← hEq, hz_eq]
      calc σ_side * (σ_side * δ₀ + σ_side * κ * ε * (x 2))
          = (σ_side * σ_side) * δ₀ + (σ_side * σ_side) * (κ * ε * (x 2)) := by ring
        _ = δ₀ + κ * ε * (x 2) := by rw [hσ_sq]; ring
    have hz_xy : x 2 = y 2 := by
      by_contra hne_z
      have hx2 : x 2 ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (hxD.1 2)
      have hnot_Γ := hNest_sep (x 2) hx2 y hy_cube hyB hy_cut_ge hne_z hσ_y
      rw [← hEq] at hnot_Γ
      exact hnot_Γ hxy_Γ
    have hy_cut_le : collarCutHeight Φ₂₁ σ_side κ ε y ≤ δ₀ := by
      unfold collarCutHeight
      rw [hσ_y, hz_xy]
      linarith
    have hyD : y ∈ D_hole := (hD_iff y).mpr ⟨hy_cube, Or.inr ⟨hyB, hy_cut_le⟩⟩
    have hy_seam : Ψ_cap y = Φ₂₁ (scaleZ3 ε y) := (hSeam_eq y ⟨hyD, hyW⟩).2
    exact hInj_cap hxD hyD (hEq.trans hy_seam.symm)

