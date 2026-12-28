import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part22

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem rect_slab_parabola_pl_homeo (hWind : WindingEngineSpec)
    (hMeisters : MeistersParabolaProp)
    (hClip : CommonTriRefinementProp)
    (x_lo x_hi : ℝ)
    (R Q : List (ℝ × ℝ))
    (tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) :
    RectCenterFanData x_lo x_hi R →
    R.length = Q.length →
    IsSimplePoly2D Q →
    PolyTriangulationData Q 1 tris →
    ∃ (Φ_s Φ_s_inv : ℝ × ℝ → ℝ × ℝ)
      (domT tgtT : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
      SlabPLHomeoData {p : ℝ × ℝ | x_lo ≤ p.1 ∧ p.1 ≤ x_hi ∧ |p.2| ≤ 1}
        R Q (⋃ t ∈ tris, triHull2D t) Φ_s Φ_s_inv domT tgtT :=
by
  classical
  let IsOrientedAffInvPair2D : ((ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ)) → ((ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ)) → Prop :=
    fun A B =>
      0 < det2D (A (1, 0) - A (0, 0)) (A (0, 1) - A (0, 0)) ∧
      (∀ p : ℝ × ℝ, B (A p) = p) ∧
      (∀ q : ℝ × ℝ, A (B q) = q)
  let StarGaugePolyData : Set (ℝ × ℝ) → ℝ × ℝ → List (ℝ × ℝ) → (ℝ × ℝ → ℝ) → Prop :=
    fun K c P ρ =>
      Convex ℝ K ∧
      IsSimplePoly2D P ∧
      (∀ v : ℝ × ℝ, 0 ≤ ρ v) ∧
      (∀ v : ℝ × ℝ, ρ v = 0 ↔ v = (0, 0)) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ v : ℝ × ℝ, ρ (t • v) = t * ρ v) ∧
      K = {p : ℝ × ℝ | ρ (p - c) ≤ 1} ∧
      polyEdgeSet2D P = {p : ℝ × ℝ | ρ (p - c) = 1} ∧
      (∀ i : Fin P.length,
        0 < det2D ((P[i.val]'i.isLt) - c)
                  ((P[(i.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) - c))
  let IsPATriHomeoFrom2D :
      Set (ℝ × ℝ) → Set (ℝ × ℝ) → List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) →
      (ℝ × ℝ → ℝ × ℝ) → (ℝ × ℝ → ℝ × ℝ) → Prop :=
    fun K X trisK f f_inv =>
      (∀ T ∈ trisK, 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1)) ∧
      (∀ i j : Fin trisK.length, i ≠ j →
        Disjoint (interior (triHull2D (trisK[i.val]'i.isLt)))
                 (interior (triHull2D (trisK[j.val]'j.isLt)))) ∧
      K = (⋃ T ∈ trisK, triHull2D T) ∧
      Set.MapsTo f K X ∧
      Set.MapsTo f_inv X K ∧
      (∀ q ∈ K, f_inv (f q) = q) ∧
      (∀ x ∈ X, f (f_inv x) = x) ∧
      (∀ T ∈ trisK, ∃ A B : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ),
        IsOrientedAffInvPair2D A B ∧
        Set.EqOn f A (triHull2D T) ∧
        Set.EqOn f_inv B (A '' triHull2D T))

  have hGetEq : ∀ (L : List (ℝ × ℝ)) (a b : ℕ) (ha : a < L.length) (hb : b < L.length),
      a = b → L[a]'ha = L[b]'hb := by
    rintro L a _ _ _ rfl
    rfl
  have hAffEval : ∀ m00 m01 m10 m11 b0 b1 : ℝ, ∀ p : ℝ × ℝ,
      pcr_mkAff2D m00 m01 m10 m11 b0 b1 p =
        (m00 * p.1 + m01 * p.2 + b0, m10 * p.1 + m11 * p.2 + b1) :=
    fun _ _ _ _ _ _ _ => rfl
  have hAffInvEval : ∀ m00 m01 m10 m11 b0 b1 : ℝ, ∀ q : ℝ × ℝ,
      pcr_mkAffInv2D m00 m01 m10 m11 b0 b1 q =
        let d := m00 * m11 - m01 * m10
        ((m11 / d) * q.1 + (-m01 / d) * q.2 + (-(m11 * b0 - m01 * b1) / d),
         (-m10 / d) * q.1 + (m00 / d) * q.2 + (-(-m10 * b0 + m00 * b1) / d)) :=
    fun _ _ _ _ _ _ _ => rfl

  
  have hS1 :
      IsSimplePoly2D Q →
      PolyTriangulationData Q 1 tris →
      ∃ (uTris' : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
        (Φ_par Φ_par_inv : ℝ × ℝ → ℝ × ℝ),
        IsPATriHomeoFrom2D (convexHull ℝ {p | p ∈ parabolaPoly Q.length})
          (⋃ t ∈ tris, triHull2D t) uTris' Φ_par Φ_par_inv ∧
        PolyBdryEdgeAffOn (parabolaPoly Q.length) Q Φ_par := by
    intro hSimpQ hPT
    obtain ⟨ε', tris', hPT', hParaImp⟩ := hMeisters Q hSimpQ
    have hQ0 : 0 < Q.length := by have := hSimpQ.1; omega
    obtain ⟨δ₀, hδ₀_pos, hJump⟩ := hWind.2.2.2.1 Q hSimpQ ⟨0, hQ0⟩
    obtain ⟨hx_pos_out, hx_neg_out, hw_diff⟩ :=
      hJump (δ₀ / 2) (by linarith) (by linarith)
    let a₀ := Q[0]'hQ0
    let b₀ := Q[(0 + 1) % Q.length]'(Nat.mod_lt _ hQ0)
    let mid₀ := (1 / 2 : ℝ) • a₀ + (1 / 2 : ℝ) • b₀
    let nL₀ : ℝ × ℝ := (-(b₀.2 - a₀.2), b₀.1 - a₀.1)
    let x_pos : ℝ × ℝ := mid₀ + (δ₀ / 2) • nL₀
    let x_neg : ℝ × ℝ := mid₀ - (δ₀ / 2) • nL₀
    have hx_pos_out' : x_pos ∉ polyEdgeSet2D Q := hx_pos_out
    have hw_diff' : wRay Q x_pos - wRay Q x_neg = 1 := hw_diff
    have hw_pos01 := hPT.2.2.2.2.2 rfl x_pos
    have hw_neg01 := hPT.2.2.2.2.2 rfl x_neg
    have hw_pos1 : wRay Q x_pos = 1 := by
      rcases hw_pos01 with h1 | h1 <;> rcases hw_neg01 with h2 | h2 <;> omega
    have hε' : ε' = 1 := by
      rcases (hPT'.2.2.2.2.1 x_pos hx_pos_out').2 with h0 | he
      · omega
      · omega
    obtain ⟨uTris', Φ_par, hPara⟩ := hParaImp hε'
    let D : Set (ℝ × ℝ) := ⋃ t ∈ tris, triHull2D t
    let D' : Set (ℝ × ℝ) := ⋃ t ∈ tris', triHull2D t
    have hD_eq : D' = D := by
      ext x
      by_cases hx : x ∈ polyEdgeSet2D Q
      · exact ⟨fun _ => hPT.2.2.2.1 hx, fun _ => hPT'.2.2.2.1 hx⟩
      · have h1 := (hPT'.2.2.2.2.1 x hx).1
        have h2 := (hPT.2.2.2.2.1 x hx).1
        rw [hε'] at h1
        exact h1.trans h2.symm
    let M := Q.length
    let C := parabolaPoly M
    let convC : Set (ℝ × ℝ) := convexHull ℝ {p | p ∈ C}
    have hBij : Set.BijOn Φ_par convC D := by
      have hb : Set.BijOn Φ_par convC D' := hPara.2.2.2.2.1
      rwa [hD_eq] at hb
    let Φ_par_inv : ℝ × ℝ → ℝ × ℝ := fun z =>
      if hz : ∃ q ∈ convC, Φ_par q = z then Classical.choose hz else (0, 0)
    have hLeftInv : ∀ q ∈ convC, Φ_par_inv (Φ_par q) = q := by
      intro q hq
      have hex : ∃ q' ∈ convC, Φ_par q' = Φ_par q := ⟨q, hq, rfl⟩
      have hval : Φ_par_inv (Φ_par q) = Classical.choose hex := by
        simp only [Φ_par_inv, hex, ↓reduceDIte]
      rw [hval]
      obtain ⟨hq', heq⟩ := Classical.choose_spec hex
      exact hBij.injOn hq' hq heq
    have hMapsInv : Set.MapsTo Φ_par_inv D convC := by
      intro z hz
      obtain ⟨q, hq, rfl⟩ := hBij.surjOn hz
      rwa [hLeftInv q hq]
    have hRightInv : ∀ z ∈ D, Φ_par (Φ_par_inv z) = z := by
      intro z hz
      obtain ⟨q, hq, rfl⟩ := hBij.surjOn hz
      rw [hLeftInv q hq]
    have hCramerPair : ∀ m00 m01 m10 m11 b0 b1 : ℝ,
        0 < m00 * m11 - m01 * m10 →
        IsOrientedAffInvPair2D (pcr_mkAff2D m00 m01 m10 m11 b0 b1)
          (pcr_mkAffInv2D m00 m01 m10 m11 b0 b1) := by
      intro m00 m01 m10 m11 b0 b1 hd
      have hd_ne : m00 * m11 - m01 * m10 ≠ 0 := ne_of_gt hd
      refine ⟨?_, ?_, ?_⟩
      · have hdet :
            det2D (pcr_mkAff2D m00 m01 m10 m11 b0 b1 (1, 0) -
                    pcr_mkAff2D m00 m01 m10 m11 b0 b1 (0, 0))
                  (pcr_mkAff2D m00 m01 m10 m11 b0 b1 (0, 1) -
                    pcr_mkAff2D m00 m01 m10 m11 b0 b1 (0, 0)) =
              m00 * m11 - m01 * m10 := by
          rw [hAffEval, hAffEval, hAffEval]
          simp only [det2D, Prod.fst_sub, Prod.snd_sub]
          ring
        linarith
      · intro p
        rw [hAffEval, hAffInvEval]
        dsimp only
        generalize hd_var : m00 * m11 - m01 * m10 = d at hd_ne ⊢
        ext <;> field_simp [hd_ne] <;> subst hd_var <;> ring
      · intro q
        rw [hAffInvEval, hAffEval]
        dsimp only
        generalize hd_var : m00 * m11 - m01 * m10 = d at hd_ne ⊢
        ext <;> field_simp [hd_ne] <;> subst hd_var <;> ring
    have hIntNotSeg : ∀ X Y Z : ℝ × ℝ,
        0 < det2D (Y - X) (Z - X) →
        ∀ x ∈ interior (convexHull ℝ ({X, Y, Z} : Set (ℝ × ℝ))),
          x ∉ segment ℝ X Y := by
      intro X Y Z hdet x hx_int hx_seg
      have hHalfConv : Convex ℝ {p : ℝ × ℝ | 0 ≤ det2D (Y - X) (p - X)} := by
        intro p₁ hp₁ p₂ hp₂ a b ha hb hab
        change 0 ≤ det2D (Y - X) ((a • p₁ + b • p₂) - X)
        have hlin : det2D (Y - X) ((a • p₁ + b • p₂) - X) =
            a * det2D (Y - X) (p₁ - X) + b * det2D (Y - X) (p₂ - X) := by
          have hb_eq : b = 1 - a := by linarith
          subst hb_eq
          simp only [det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
        rw [hlin]
        have hp₁' : 0 ≤ det2D (Y - X) (p₁ - X) := hp₁
        have hp₂' : 0 ≤ det2D (Y - X) (p₂ - X) := hp₂
        exact add_nonneg (mul_nonneg ha hp₁') (mul_nonneg hb hp₂')
      have hSubHalf : convexHull ℝ ({X, Y, Z} : Set (ℝ × ℝ)) ⊆
          {p : ℝ × ℝ | 0 ≤ det2D (Y - X) (p - X)} := by
        refine convexHull_min ?_ hHalfConv
        intro p hp
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rcases hp with rfl | rfl | rfl
        · change 0 ≤ det2D (Y - p) (p - p)
          simp only [det2D, Prod.fst_sub, Prod.snd_sub]; linarith
        · change 0 ≤ det2D (p - X) (p - X)
          simp only [det2D, Prod.fst_sub, Prod.snd_sub]; linarith
        · change 0 ≤ det2D (Y - X) (p - X); exact le_of_lt hdet
      rw [segment_eq_image] at hx_seg
      rcases hx_seg with ⟨α, _, hα_eq⟩
      dsimp only at hα_eq
      have hx_zero : det2D (Y - X) (x - X) = 0 := by
        rw [← hα_eq]
        simp only [det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      have hsq_pos : 0 < (Y.1 - X.1) ^ 2 + (Y.2 - X.2) ^ 2 := by
        by_contra hle
        have h1 : Y.1 - X.1 = 0 := by nlinarith [sq_nonneg (Y.1 - X.1), sq_nonneg (Y.2 - X.2)]
        have h2 : Y.2 - X.2 = 0 := by nlinarith [sq_nonneg (Y.1 - X.1), sq_nonneg (Y.2 - X.2)]
        have hdet0 : det2D (Y - X) (Z - X) = 0 := by
          simp only [det2D, Prod.fst_sub, Prod.snd_sub, h1, h2, zero_mul, sub_self]
        linarith
      obtain ⟨r, hr_pos, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x hx_int
      let n_out : ℝ × ℝ := (Y.2 - X.2, -(Y.1 - X.1))
      let s : ℝ := r / (2 * (‖n_out‖ + 1))
      have hs_pos : 0 < s := div_pos hr_pos (by linarith [norm_nonneg n_out])
      let x' : ℝ × ℝ := x + s • n_out
      have hx'_ball : x' ∈ Metric.ball x r := by
        rw [Metric.mem_ball, dist_eq_norm, show x' - x = s • n_out by simp [x'],
          norm_smul, Real.norm_of_nonneg (le_of_lt hs_pos)]
        have hden : 0 < 2 * (‖n_out‖ + 1) := by linarith [norm_nonneg n_out]
        have hs_eq : s * (2 * (‖n_out‖ + 1)) = r := div_mul_cancel₀ r (ne_of_gt hden)
        nlinarith [norm_nonneg n_out]
      have hx'_nonneg : 0 ≤ det2D (Y - X) (x' - X) :=
        hSubHalf (interior_subset (hBall hx'_ball))
      have hx'_neg : det2D (Y - X) (x' - X) = -s * ((Y.1 - X.1) ^ 2 + (Y.2 - X.2) ^ 2) := by
        have hexp : det2D (Y - X) (x' - X) =
            det2D (Y - X) (x - X) - s * ((Y.1 - X.1) ^ 2 + (Y.2 - X.2) ^ 2) := by
          dsimp only [x', n_out]
          simp only [det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
        linarith
      nlinarith
    have hIntSubTriInt : ∀ t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
        0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) →
        interior (triHull2D t) ⊆ triInt2D t := by
      rintro ⟨A, B, E⟩ hdet x hx
      dsimp only at hdet
      refine ⟨interior_subset hx, ?_⟩
      rintro ((hAB | hBE) | hEA)
      · exact hIntNotSeg A B E hdet x hx hAB
      · have hSet : ({B, E, A} : Set (ℝ × ℝ)) = {A, B, E} := by ext; simp; tauto
        have hdet' : 0 < det2D (E - B) (A - B) := by
          have : det2D (E - B) (A - B) = det2D (B - A) (E - A) := by
            simp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
          linarith
        exact hIntNotSeg B E A hdet' x (by simpa [triHull2D, hSet] using hx) hBE
      · have hSet : ({E, A, B} : Set (ℝ × ℝ)) = {A, B, E} := by ext; simp; tauto
        have hdet' : 0 < det2D (A - E) (B - E) := by
          have : det2D (A - E) (B - E) = det2D (B - A) (E - A) := by
            simp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
          linarith
        exact hIntNotSeg E A B hdet' x (by simpa [triHull2D, hSet] using hx) hEA
    have hIdxAff : ∀ k : Fin uTris'.length,
        let kt : Fin tris'.length := ⟨k.val, hPara.1 ▸ k.isLt⟩
        ∃ F G : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ),
          IsOrientedAffInvPair2D F G ∧
          Set.EqOn Φ_par F (triHull2D (uTris'[k.val]'k.isLt)) ∧
          Set.EqOn Φ_par_inv G (F '' triHull2D (uTris'[k.val]'k.isLt)) ∧
          F '' triHull2D (uTris'[k.val]'k.isLt) = triHull2D (tris'[kt.val]'kt.isLt) := by
      intro k kt
      obtain ⟨hImg_k, m00, m01, m10, m11, b0, b1, hd, hForm⟩ :=
        hPara.2.2.2.2.2.2.1 kt k.isLt
      let F := pcr_mkAff2D m00 m01 m10 m11 b0 b1
      let G := pcr_mkAffInv2D m00 m01 m10 m11 b0 b1
      have hPair := hCramerPair m00 m01 m10 m11 b0 b1 hd
      have hEqF : Set.EqOn Φ_par F (triHull2D (uTris'[k.val]'k.isLt)) := by
        intro p hp
        rw [hForm p hp]
        rfl
      have hImgF : F '' triHull2D (uTris'[k.val]'k.isLt) = triHull2D (tris'[kt.val]'kt.isLt) := by
        rw [← hEqF.image_eq, hImg_k]
      refine ⟨F, G, hPair, hEqF, ?_, hImgF⟩
      rintro z ⟨q, hq_u, rfl⟩
      have hq_conv : q ∈ convC := by
        have hcov : (⋃ u ∈ uTris', triHull2D u) = convC := hPara.2.1
        rw [← hcov]
        exact Set.mem_biUnion (List.getElem_mem _) hq_u
      calc Φ_par_inv (F q) = Φ_par_inv (Φ_par q) := by rw [hEqF hq_u]
        _ = q := hLeftInv q hq_conv
        _ = G (F q) := (hPair.2.1 q).symm
    refine ⟨uTris', Φ_par, Φ_par_inv,
      ⟨hPara.2.2.2.1, ?_, hPara.2.1.symm, hBij.mapsTo, hMapsInv, hLeftInv, hRightInv, ?_⟩, ?_⟩
    · intro i j hij
      let it : Fin tris'.length := ⟨i.val, hPara.1 ▸ i.isLt⟩
      let jt : Fin tris'.length := ⟨j.val, hPara.1 ▸ j.isLt⟩
      have hij_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
      have hDisjT : Disjoint (triInt2D (tris'[it.val]'it.isLt))
          (triInt2D (tris'[jt.val]'jt.isLt)) := by
        have hpw := List.pairwise_iff_getElem.mp hPT'.2.2.1
        rcases Nat.lt_or_gt_of_ne hij_val with hlt | hgt
        · exact hpw i.val j.val it.isLt jt.isLt hlt
        · exact (hpw j.val i.val jt.isLt it.isLt hgt).symm
      have hMapInt : ∀ k : Fin uTris'.length,
          ∀ q ∈ interior (triHull2D (uTris'[k.val]'k.isLt)),
            Φ_par q ∈ triInt2D (tris'[k.val]'(hPara.1 ▸ k.isLt)) := by
        intro k q hq
        obtain ⟨F, G, hPair, hEqF, _, hImgF⟩ := hIdxAff k
        have hq_hull : q ∈ triHull2D (uTris'[k.val]'k.isLt) := interior_subset hq
        have hOpenPre : IsOpen (G ⁻¹' interior (triHull2D (uTris'[k.val]'k.isLt))) :=
          isOpen_interior.preimage G.continuous_of_finiteDimensional
        have hSubPre : G ⁻¹' interior (triHull2D (uTris'[k.val]'k.isLt)) ⊆
            triHull2D (tris'[k.val]'(hPara.1 ▸ k.isLt)) := by
          intro z hz
          rw [← hImgF]
          exact ⟨G z, interior_subset hz, hPair.2.2 z⟩
        have hInIntT : Φ_par q ∈ interior (triHull2D (tris'[k.val]'(hPara.1 ▸ k.isLt))) := by
          refine interior_maximal hSubPre hOpenPre ?_
          change G (Φ_par q) ∈ interior (triHull2D (uTris'[k.val]'k.isLt))
          rwa [hEqF hq_hull, hPair.2.1 q]
        exact hIntSubTriInt _ (hPara.2.2.1 _ (List.getElem_mem _)).2.2.2 hInIntT
      rw [Set.disjoint_left]
      intro q hqi hqj
      exact Set.disjoint_left.mp hDisjT (hMapInt i q hqi) (hMapInt j q hqj)
    · intro U hU
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hU
      obtain ⟨F, G, hPair, hEqF, hEqG, _⟩ := hIdxAff ⟨k, hk⟩
      exact ⟨F, G, hPair, hEqF, hEqG⟩
    · have hClen : (parabolaPoly Q.length).length = Q.length := by simp [parabolaPoly]
      refine ⟨hClen, ?_⟩
      intro i hq α hα
      dsimp only
      have hCi : (parabolaPoly Q.length)[i.val]'i.isLt = ((i.val : ℝ), (i.val : ℝ) ^ 2) := by
        simp [parabolaPoly]
      have hCi1 : (parabolaPoly Q.length)[(i.val + 1) % (parabolaPoly Q.length).length]'(Nat.mod_lt _
          (Nat.zero_lt_of_lt i.isLt)) =
          ((((i.val + 1) % Q.length : ℕ) : ℝ), (((i.val + 1) % Q.length : ℕ) : ℝ) ^ 2) := by
        simp [parabolaPoly]
      rw [hCi, hCi1]
      exact hPara.2.2.2.2.2.2.2 ⟨i.val, hq⟩ α hα

  
  have hS2 : ∀ (M : ℕ), 4 ≤ M →
      ∃ ρ_C : ℝ × ℝ → ℝ,
        StarGaugePolyData (convexHull ℝ {p | p ∈ parabolaPoly M})
          ((1 : ℝ), (2 : ℝ)) (parabolaPoly M) ρ_C := by
    intro M hM4
    let C := parabolaPoly M
    let c_par : ℝ × ℝ := (1, 2)
    let convC : Set (ℝ × ℝ) := convexHull ℝ {p | p ∈ C}
    have hClen : C.length = M := by simp [C, parabolaPoly]
    let pt : ℕ → ℝ × ℝ := fun r => ((r : ℝ), (r : ℝ) ^ 2)
    have hCget : ∀ (r : ℕ) (hr : r < C.length), C[r]'hr = pt r := by
      intro r hr
      simp [C, parabolaPoly, pt]
    let L : ℝ := (M : ℝ) - 1
    have hML : ((M - 1 : ℕ) : ℝ) = L := by
      dsimp [L]
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hM2_cast : ((M - 2 : ℕ) : ℝ) = L - 1 := by
      dsimp [L]
      rw [Nat.cast_sub (by omega)]
      norm_num
      ring
    have hL3 : 3 ≤ L := by
      have hM4r : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM4
      dsimp [L]
      linarith
    have hL_pos : 0 < L := by linarith
    have hL_ne : L ≠ 0 := ne_of_gt hL_pos
    let E : ℕ → ℝ × ℝ := fun m => pt m
    let E' : ℕ → ℝ × ℝ := fun m => pt ((m + 1) % M)
    let d_vec : ℕ → ℝ × ℝ := fun m => E' m - E m
    let h_val : ℕ → ℝ := fun m => det2D (E m - c_par) (E' m - c_par)
    let l_fn : ℕ → ℝ × ℝ → ℝ := fun m p => det2D (d_vec m) (p - E m)
    have hl_ident : ∀ (m : ℕ) (p : ℝ × ℝ),
        l_fn m p = h_val m - det2D (p - c_par) (d_vec m) := by
      intro m p
      simp only [l_fn, h_val, d_vec, det2D, Prod.fst_sub, Prod.snd_sub]
      ring
    have hl_comb : ∀ (m : ℕ) (p q : ℝ × ℝ) (a b : ℝ),
        a + b = 1 → l_fn m (a • p + b • q) = a * l_fn m p + b * l_fn m q := by
      intro m p q a b hab
      have hb : b = 1 - a := by linarith
      subst hb
      simp only [l_fn, det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have hm_lt : ∀ m : ℕ, m < M - 1 →
        d_vec m = (1, 2 * (m : ℝ) + 1) ∧
        h_val m = (m : ℝ) ^ 2 - (m : ℝ) + 1 ∧
        (∀ p : ℝ × ℝ, l_fn m p = p.2 - (2 * (m : ℝ) + 1) * p.1 + (m : ℝ) * ((m : ℝ) + 1)) := by
      intro m hm
      have hmod : (m + 1) % M = m + 1 := Nat.mod_eq_of_lt (by omega)
      refine ⟨?_, ?_, ?_⟩
      · ext <;> simp [d_vec, E, E', pt, hmod, Nat.cast_add, Nat.cast_one]; ring
      · simp [h_val, E, E', pt, c_par, det2D, hmod, Nat.cast_add, Nat.cast_one]; ring
      · intro p
        simp [l_fn, d_vec, E, E', pt, det2D, hmod, Nat.cast_add, Nat.cast_one]; ring
    have hm_last : ∀ m : ℕ, m = M - 1 →
        d_vec m = (-L, -(L ^ 2)) ∧
        h_val m = L * (L - 2) ∧
        (∀ p : ℝ × ℝ, l_fn m p = L * (L * p.1 - p.2)) := by
      intro m hm
      have hmod : (m + 1) % M = 0 := by
        rw [hm, Nat.sub_add_cancel (by omega), Nat.mod_self]
      have hmr : (m : ℝ) = L := by rw [hm, hML]
      refine ⟨?_, ?_, ?_⟩
      · ext <;> simp [d_vec, E, E', pt, hmod, hmr]
      · simp [h_val, E, E', pt, c_par, det2D, hmod, hmr]; ring
      · intro p
        simp [l_fn, d_vec, E, E', pt, det2D, hmod, hmr]; ring
    have hh_pos : ∀ m : ℕ, m < M → 0 < h_val m := by
      intro m hmM
      by_cases hm : m < M - 1
      · rw [(hm_lt m hm).2.1]
        nlinarith [sq_nonneg ((m : ℝ) - 1 / 2)]
      · have hm' : m = M - 1 := by omega
        rw [(hm_last m hm').2.1]
        nlinarith
    have hl_E : ∀ m : ℕ, l_fn m (E m) = 0 ∧ l_fn m (E' m) = 0 := by
      intro m
      refine ⟨?_, ?_⟩
      · simp [l_fn, det2D]
      · simp only [l_fn, d_vec, det2D, Prod.fst_sub, Prod.snd_sub]; ring
    have hl_pt : ∀ (m r : ℕ), m < M → r < M →
        0 ≤ l_fn m (pt r) ∧ (r ≠ m → r ≠ (m + 1) % M → 0 < l_fn m (pt r)) := by
      intro m r hmM hr
      by_cases hm : m < M - 1
      · have hmod : (m + 1) % M = m + 1 := Nat.mod_eq_of_lt (by omega)
        have hval : l_fn m (pt r) = ((r : ℝ) - (m : ℝ)) * ((r : ℝ) - ((m : ℝ) + 1)) := by
          rw [(hm_lt m hm).2.2 (pt r)]
          dsimp [pt]
          ring
        rw [hval, hmod]
        refine ⟨?_, ?_⟩
        · rcases (show r ≤ m ∨ m + 1 ≤ r by omega) with hle | hge
          · have h1 : (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast hle
            nlinarith
          · have h1 : (m : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hge
            nlinarith
        · intro hne1 hne2
          rcases (show r < m ∨ m + 1 < r by omega) with hlt | hgt
          · have h1 : (r : ℝ) < (m : ℝ) := by exact_mod_cast hlt
            nlinarith
          · have h1 : (m : ℝ) + 1 < (r : ℝ) := by exact_mod_cast hgt
            nlinarith
      · have hm' : m = M - 1 := by omega
        have hmod : (m + 1) % M = 0 := by
          rw [hm', Nat.sub_add_cancel (by omega), Nat.mod_self]
        have hval : l_fn m (pt r) = L * (r : ℝ) * (L - (r : ℝ)) := by
          rw [(hm_last m hm').2.2 (pt r)]
          dsimp [pt]
          ring
        rw [hval, hmod]
        have hr_le : (r : ℝ) ≤ L := by
          rw [← hML]
          exact_mod_cast (show r ≤ M - 1 by omega)
        have hr_nn : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
        refine ⟨mul_nonneg (mul_nonneg (le_of_lt hL_pos) hr_nn) (by linarith), ?_⟩
        intro hne1 hne2
        have hr_pos : 0 < (r : ℝ) := Nat.cast_pos.mpr (by omega)
        have hr_lt : (r : ℝ) < L := by
          rw [← hML]
          exact_mod_cast (show r < M - 1 by omega)
        exact mul_pos (mul_pos hL_pos hr_pos) (by linarith)
    have hModClen : ∀ k : ℕ, k % C.length = k % M := by
      intro k; rw [hClen]
    have hMod2Ne : ∀ r : ℕ, r < M → (r + 2) % M ≠ r ∧ (r + 2) % M ≠ (r + 1) % M := by
      intro r hrM
      by_cases h2 : r + 2 < M
      · rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt (by omega)]
        omega
      · by_cases h1 : r + 1 < M
        · have hr_eq : r + 2 = M := by omega
          rw [hr_eq, Nat.mod_self, Nat.mod_eq_of_lt h1]
          omega
        · have hr_eq : r + 1 = M := by omega
          have h2_eq : (r + 2) % M = 1 := by
            rw [show r + 2 = 1 + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h2_eq, hr_eq, Nat.mod_self]
          omega
    have hMod1Inj : ∀ a b : ℕ, a < M → b < M → a ≠ b → (b + 1) % M ≠ (a + 1) % M := by
      intro a b ha hb hab
      by_cases ha1 : a + 1 < M <;> by_cases hb1 : b + 1 < M
      · rw [Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt ha1]; omega
      · have hb_eq : b + 1 = M := by omega
        rw [hb_eq, Nat.mod_self, Nat.mod_eq_of_lt ha1]; omega
      · have ha_eq : a + 1 = M := by omega
        rw [Nat.mod_eq_of_lt hb1, ha_eq, Nat.mod_self]; omega
      · omega
    have hSimpC : IsSimplePoly2D C := by
      refine ⟨by omega, ?_, ?_, ?_⟩
      · intro i hi_eq
        have hiM : i.val < M := by have := i.isLt; omega
        have h1 : C[i.val]'i.isLt = E i.val := hCget i.val i.isLt
        have h2 : C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) = E' i.val := by
          rw [hCget]; dsimp only [E']; rw [hModClen]
        rw [h1, h2] at hi_eq
        have hh0 : h_val i.val = 0 := by
          dsimp only [h_val]
          rw [hi_eq]
          simp only [det2D, Prod.fst_sub, Prod.snd_sub]
          ring
        linarith [hh_pos i.val hiM]
      · intro i p ⟨hp1, hp2⟩
        have hiM : i.val < M := by have := i.isLt; omega
        have h1 : C[i.val]'i.isLt = E i.val := hCget i.val i.isLt
        have h2 : C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) = E' i.val := by
          rw [hCget]; dsimp only [E']; rw [hModClen]
        have h3 : C[(i.val + 2) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
            pt ((i.val + 2) % M) := by
          rw [hCget, hModClen]
        rw [h1, h2] at hp1
        rw [h2, h3] at hp2
        rw [h2, Set.mem_singleton_iff]
        rw [segment_eq_image] at hp1 hp2
        rcases hp1 with ⟨α, _, rfl⟩
        rcases hp2 with ⟨β, ⟨hβ0, _⟩, hEq⟩
        dsimp only at hEq ⊢
        have hl1 : l_fn i.val ((1 - α) • E i.val + α • E' i.val) = 0 := by
          rw [hl_comb i.val _ _ (1 - α) α (by ring), (hl_E i.val).1, (hl_E i.val).2]
          ring
        have hl2 : l_fn i.val ((1 - β) • E' i.val + β • pt ((i.val + 2) % M)) =
            β * l_fn i.val (pt ((i.val + 2) % M)) := by
          rw [hl_comb i.val _ _ (1 - β) β (by ring), (hl_E i.val).2]
          ring
        rw [← hEq, hl2] at hl1
        obtain ⟨hne_a, hne_b⟩ := hMod2Ne i.val hiM
        have hpos_i2 : 0 < l_fn i.val (pt ((i.val + 2) % M)) :=
          (hl_pt i.val ((i.val + 2) % M) hiM (Nat.mod_lt _ (by omega))).2 hne_a hne_b
        have hβ_zero : β = 0 := by nlinarith
        rw [← hEq, hβ_zero]
        simp
      · intro i j hij hij1 hji1
        have hiM : i.val < M := by have := i.isLt; omega
        have hjM : j.val < M := by have := j.isLt; omega
        have hij1' : (i.val + 1) % M ≠ j.val := by rwa [← hModClen]
        have hji1' : (j.val + 1) % M ≠ i.val := by rwa [← hModClen]
        have hij11 : (j.val + 1) % M ≠ (i.val + 1) % M := hMod1Inj i.val j.val hiM hjM hij
        have h1i : C[i.val]'i.isLt = E i.val := hCget i.val i.isLt
        have h2i : C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) = E' i.val := by
          rw [hCget]; dsimp only [E']; rw [hModClen]
        have h1j : C[j.val]'j.isLt = E j.val := hCget j.val j.isLt
        have h2j : C[(j.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) = E' j.val := by
          rw [hCget]; dsimp only [E']; rw [hModClen]
        rw [h1i, h2i, h1j, h2j, Set.disjoint_left]
        intro p hp_i hp_j
        rw [segment_eq_image] at hp_i hp_j
        rcases hp_i with ⟨α, _, rfl⟩
        rcases hp_j with ⟨β, ⟨hβ0, hβ1⟩, hEq⟩
        dsimp only at hEq
        have hl_zero : l_fn i.val ((1 - α) • E i.val + α • E' i.val) = 0 := by
          rw [hl_comb i.val _ _ (1 - α) α (by ring), (hl_E i.val).1, (hl_E i.val).2]
          ring
        have hl_Ej : 0 < l_fn i.val (E j.val) :=
          (hl_pt i.val j.val hiM hjM).2 hij.symm hij1'.symm
        have hl_E'j : 0 < l_fn i.val (E' j.val) :=
          (hl_pt i.val ((j.val + 1) % M) hiM (Nat.mod_lt _ (by omega))).2 hji1' hij11
        have hl_pos : 0 < l_fn i.val ((1 - β) • E j.val + β • E' j.val) := by
          rw [hl_comb i.val _ _ (1 - β) β (by ring)]
          rcases eq_or_lt_of_le hβ0 with rfl | hβ_pos
          · linarith
          · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (le_of_lt hl_Ej))
              (mul_pos hβ_pos hl_E'j)
        rw [← hEq] at hl_zero
        linarith
    have hPtMemC : ∀ r : ℕ, r < M → pt r ∈ ({p : ℝ × ℝ | p ∈ C} : Set (ℝ × ℝ)) := by
      intro r hr
      have hrC : r < C.length := hClen.symm ▸ hr
      rw [← hCget r hrC]
      exact List.getElem_mem hrC
    have hConvChar : convC = {p : ℝ × ℝ | ∀ m : Fin M, 0 ≤ l_fn m.val p} := by
      refine Set.Subset.antisymm ?_ ?_
      · refine convexHull_min ?_ ?_
        · intro p hp m
          obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hp
          rw [hCget r hr]
          exact (hl_pt m.val r m.isLt (hClen ▸ hr)).1
        · intro p hp q hq a b ha hb hab m
          rw [hl_comb m.val p q a b hab]
          exact add_nonneg (mul_nonneg ha (hp m)) (mul_nonneg hb (hq m))
      · rintro ⟨x, y⟩ hp
        have hm0 := hp ⟨0, by omega⟩
        dsimp only at hm0
        rw [(hm_lt 0 (by omega)).2.2 (x, y)] at hm0
        simp only [Nat.cast_zero] at hm0
        have hmL := hp ⟨M - 1, by omega⟩
        dsimp only at hmL
        rw [(hm_last (M - 1) rfl).2.2 (x, y)] at hmL
        have hmP := hp ⟨M - 2, by omega⟩
        dsimp only at hmP
        rw [(hm_lt (M - 2) (by omega)).2.2 (x, y), hM2_cast] at hmP
        dsimp only at hmL hmP
        have hy_hi : y ≤ L * x := by nlinarith
        have hx0 : 0 ≤ x := by nlinarith
        have hxL : x ≤ L := by nlinarith
        let k : ℕ := min (M - 2) (Int.floor x).toNat
        have hk_lt1 : k < M - 1 := by dsimp [k]; omega
        have hk_lt : k < M := by omega
        have hk1_lt : k + 1 < M := by omega
        have hfl_nn : 0 ≤ Int.floor x := Int.floor_nonneg.mpr hx0
        have htoNat_eq : (((Int.floor x).toNat : ℕ) : ℝ) = (Int.floor x : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hfl_nn
        have hk_lo : (k : ℝ) ≤ x := by
          rcases le_total (Int.floor x).toNat (M - 2) with hle | hge
          · have hk_eq : k = (Int.floor x).toNat := min_eq_right hle
            rw [hk_eq, htoNat_eq]
            exact Int.floor_le x
          · have hk_eq : k = M - 2 := min_eq_left hge
            have hle_r : ((M - 2 : ℕ) : ℝ) ≤ (((Int.floor x).toNat : ℕ) : ℝ) := by exact_mod_cast hge
            rw [hk_eq]
            linarith [Int.floor_le x]
        have hk_hi : x ≤ (k : ℝ) + 1 := by
          rcases le_total (Int.floor x).toNat (M - 2) with hle | hge
          · have hk_eq : k = (Int.floor x).toNat := min_eq_right hle
            rw [hk_eq, htoNat_eq]
            exact le_of_lt (Int.lt_floor_add_one x)
          · have hk_eq : k = M - 2 := min_eq_left hge
            rw [hk_eq, hM2_cast]
            linarith
        let α : ℝ := x - (k : ℝ)
        let p_lo : ℝ × ℝ := (1 - α) • pt k + α • pt (k + 1)
        have hp_lo_mem : p_lo ∈ convC := by
          refine (convex_convexHull ℝ _).segment_subset
            (subset_convexHull ℝ _ (hPtMemC k hk_lt))
            (subset_convexHull ℝ _ (hPtMemC (k + 1) hk1_lt)) ?_
          rw [segment_eq_image]
          exact ⟨α, ⟨by dsimp [α]; linarith, by dsimp [α]; linarith⟩, rfl⟩
        let β : ℝ := x / L
        let p_hi : ℝ × ℝ := (1 - β) • pt 0 + β • pt (M - 1)
        have hp_hi_mem : p_hi ∈ convC := by
          refine (convex_convexHull ℝ _).segment_subset
            (subset_convexHull ℝ _ (hPtMemC 0 (by omega)))
            (subset_convexHull ℝ _ (hPtMemC (M - 1) (by omega))) ?_
          rw [segment_eq_image]
          exact ⟨β, ⟨div_nonneg hx0 (le_of_lt hL_pos), (div_le_one hL_pos).mpr hxL⟩, rfl⟩
        have hp_lo_coords : p_lo = (x, (2 * (k : ℝ) + 1) * x - (k : ℝ) * ((k : ℝ) + 1)) := by
          ext <;> simp [p_lo, α, pt, Nat.cast_add, Nat.cast_one] <;> ring
        have hp_hi_coords : p_hi = (x, L * x) := by
          dsimp only [p_hi, β, pt]
          ext <;> simp only [hML, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
            smul_eq_mul, Nat.cast_zero] <;> field_simp [hL_ne] <;> ring
        have hmk := hp ⟨k, hk_lt⟩
        dsimp only at hmk
        rw [(hm_lt k hk_lt1).2.2 (x, y)] at hmk
        dsimp only at hmk
        let y_lo := (2 * (k : ℝ) + 1) * x - (k : ℝ) * ((k : ℝ) + 1)
        have hy_lo : y_lo ≤ y := by dsimp [y_lo]; linarith
        refine (convex_convexHull ℝ _).segment_subset hp_lo_mem hp_hi_mem ?_
        change (x, y) ∈ segment ℝ p_lo p_hi
        rw [hp_lo_coords, show ((2 * (k : ℝ) + 1) * x - (k : ℝ) * ((k : ℝ) + 1)) = y_lo from rfl,
          hp_hi_coords, segment_eq_image]
        by_cases hEqY : L * x = y_lo
        · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
          ext <;> simp
          linarith
        · have hltY : y_lo < L * x := lt_of_le_of_ne (by linarith) (Ne.symm hEqY)
          let γ : ℝ := (y - y_lo) / (L * x - y_lo)
          have hden_ne : L * x - y_lo ≠ 0 := ne_of_gt (by linarith)
          refine ⟨γ, ⟨div_nonneg (by linarith) (by linarith),
            (div_le_one (by linarith)).mpr (by linarith)⟩, ?_⟩
          ext
          · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]; ring
          · simp only [γ, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
            field_simp [hden_ne]
            ring
    have hUnivNe : (Finset.univ : Finset (Fin M)).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    let s_fn : ℕ → ℝ × ℝ → ℝ := fun m v => det2D v (d_vec m) / h_val m
    let ρ_C : ℝ × ℝ → ℝ := fun v => (Finset.univ : Finset (Fin M)).sup' hUnivNe (fun m => s_fn m.val v)
    have hZeroSum : ∀ v : ℝ × ℝ,
        (L / 2) * (h_val 0 * s_fn 0 v) +
        (L / 2) * (h_val (M - 2) * s_fn (M - 2) v) +
        h_val (M - 1) * s_fn (M - 1) v = 0 := by
      intro v
      have hmul : ∀ m : ℕ, m < M → h_val m * s_fn m v = det2D v (d_vec m) :=
        fun m hmM => mul_div_cancel₀ _ (ne_of_gt (hh_pos m hmM))
      rw [hmul 0 (by omega), hmul (M - 2) (by omega), hmul (M - 1) (by omega)]
      have hd0 : d_vec 0 = (1, 1) := by
        rw [(hm_lt 0 (by omega)).1]; norm_num
      have hdP : d_vec (M - 2) = (1, 2 * L - 1) := by
        rw [(hm_lt (M - 2) (by omega)).1, hM2_cast]
        congr 1
        ring
      have hdL : d_vec (M - 1) = (-L, -(L ^ 2)) := (hm_last (M - 1) rfl).1
      rw [hd0, hdP, hdL]
      unfold det2D
      ring
    have hρ_nn : ∀ v : ℝ × ℝ, 0 ≤ ρ_C v := by
      intro v
      have hs0 : s_fn 0 v ≤ ρ_C v :=
        Finset.le_sup' (fun m : Fin M => s_fn m.val v) (Finset.mem_univ (⟨0, by omega⟩ : Fin M))
      have hsP : s_fn (M - 2) v ≤ ρ_C v :=
        Finset.le_sup' (fun m : Fin M => s_fn m.val v) (Finset.mem_univ (⟨M - 2, by omega⟩ : Fin M))
      have hsL : s_fn (M - 1) v ≤ ρ_C v :=
        Finset.le_sup' (fun m : Fin M => s_fn m.val v) (Finset.mem_univ (⟨M - 1, by omega⟩ : Fin M))
      have hw0 : 0 < (L / 2) * h_val 0 := mul_pos (by linarith) (hh_pos 0 (by omega))
      have hwP : 0 < (L / 2) * h_val (M - 2) := mul_pos (by linarith) (hh_pos (M - 2) (by omega))
      have hwL : 0 < h_val (M - 1) := hh_pos (M - 1) (by omega)
      have hz := hZeroSum v
      nlinarith
    refine ⟨ρ_C, convex_convexHull ℝ _, hSimpC, hρ_nn, ?_, ?_, ?_, ?_, ?_⟩
    · intro v
      constructor
      · intro hv0
        have hs0 : s_fn 0 v ≤ 0 := by
          linarith [Finset.le_sup' (fun m : Fin M => s_fn m.val v)
            (Finset.mem_univ (⟨0, by omega⟩ : Fin M))]
        have hsP : s_fn (M - 2) v ≤ 0 := by
          linarith [Finset.le_sup' (fun m : Fin M => s_fn m.val v)
            (Finset.mem_univ (⟨M - 2, by omega⟩ : Fin M))]
        have hsL : s_fn (M - 1) v ≤ 0 := by
          linarith [Finset.le_sup' (fun m : Fin M => s_fn m.val v)
            (Finset.mem_univ (⟨M - 1, by omega⟩ : Fin M))]
        have hw0 : 0 < (L / 2) * h_val 0 := mul_pos (by linarith) (hh_pos 0 (by omega))
        have hwP : 0 < (L / 2) * h_val (M - 2) := mul_pos (by linarith) (hh_pos (M - 2) (by omega))
        have hwL : 0 < h_val (M - 1) := hh_pos (M - 1) (by omega)
        have hz := hZeroSum v
        have hs0_eq : s_fn 0 v = 0 := by nlinarith
        have hsP_eq : s_fn (M - 2) v = 0 := by nlinarith
        have hd0_zero : det2D v (d_vec 0) = 0 := by
          have := mul_div_cancel₀ (det2D v (d_vec 0)) (ne_of_gt (hh_pos 0 (by omega)))
          change h_val 0 * s_fn 0 v = _ at this
          rw [hs0_eq, mul_zero] at this
          exact this.symm
        have hdP_zero : det2D v (d_vec (M - 2)) = 0 := by
          have := mul_div_cancel₀ (det2D v (d_vec (M - 2))) (ne_of_gt (hh_pos (M - 2) (by omega)))
          change h_val (M - 2) * s_fn (M - 2) v = _ at this
          rw [hsP_eq, mul_zero] at this
          exact this.symm
        have hd0 : d_vec 0 = (1, 1) := by rw [(hm_lt 0 (by omega)).1]; norm_num
        have hdP : d_vec (M - 2) = (1, 2 * L - 1) := by
          rw [(hm_lt (M - 2) (by omega)).1, hM2_cast]; congr 1; ring
        rw [hd0] at hd0_zero
        rw [hdP] at hdP_zero
        unfold det2D at hd0_zero hdP_zero
        dsimp at hd0_zero hdP_zero
        exact Prod.ext (by nlinarith) (by nlinarith)
      · rintro rfl
        refine le_antisymm ?_ (hρ_nn (0, 0))
        rw [Finset.sup'_le_iff]
        intro m _
        simp [s_fn, det2D]
    · intro t ht v
      have hs_smul : ∀ m : Fin M, s_fn m.val (t • v) = t * s_fn m.val v := by
        intro m
        dsimp only [s_fn]
        unfold det2D
        simp
        ring
      refine le_antisymm ?_ ?_
      · rw [Finset.sup'_le_iff]
        intro m _
        rw [hs_smul m]
        exact mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun k : Fin M => s_fn k.val v) (Finset.mem_univ m)) ht
      · obtain ⟨m_max, hm_mem, hm_eq⟩ :=
          Finset.exists_mem_eq_sup' hUnivNe (fun m : Fin M => s_fn m.val v)
        have hm_eq' : ρ_C v = s_fn m_max.val v := hm_eq
        calc t * ρ_C v = t * s_fn m_max.val v := by rw [hm_eq']
          _ = s_fn m_max.val (t • v) := (hs_smul m_max).symm
          _ ≤ ρ_C (t • v) := Finset.le_sup' (fun m : Fin M => s_fn m.val (t • v)) hm_mem
    · change convC = {p : ℝ × ℝ | ρ_C (p - c_par) ≤ 1}
      rw [hConvChar]
      ext p
      simp only [Set.mem_ofPred_eq, ρ_C, Finset.sup'_le_iff, Finset.mem_univ, forall_true_left]
      refine forall_congr' fun m => ?_
      dsimp only [s_fn]
      rw [div_le_one (hh_pos m.val m.isLt), hl_ident m.val p]
      constructor <;> intro h <;> linarith
    · refine Set.Subset.antisymm ?_ ?_
      · intro p hp
        change p ∈ polyEdgeSet2D C at hp
        unfold polyEdgeSet2D at hp
        rcases Set.mem_iUnion.mp hp with ⟨i, hi_seg⟩
        have hiM : i.val < M := by have := i.isLt; omega
        have h1 : C[i.val]'i.isLt = E i.val := hCget i.val i.isLt
        have h2 : C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) = E' i.val := by
          rw [hCget]; dsimp only [E']; rw [hModClen]
        rw [h1, h2] at hi_seg
        have hp_conv : p ∈ convC :=
          (convex_convexHull ℝ _).segment_subset
            (subset_convexHull ℝ _ (hPtMemC i.val hiM))
            (subset_convexHull ℝ _ (hPtMemC ((i.val + 1) % M) (Nat.mod_lt _ (by omega))))
            hi_seg
        have hle1 : ρ_C (p - c_par) ≤ 1 := by
          rw [hConvChar] at hp_conv
          rw [Finset.sup'_le_iff]
          intro m _
          dsimp only [s_fn]
          rw [div_le_one (hh_pos m.val m.isLt)]
          linarith [hp_conv m, hl_ident m.val p]
        rw [segment_eq_image] at hi_seg
        rcases hi_seg with ⟨α, _, hα_eq⟩
        dsimp only at hα_eq
        have hl0 : l_fn i.val p = 0 := by
          rw [← hα_eq, hl_comb i.val _ _ (1 - α) α (by ring), (hl_E i.val).1, (hl_E i.val).2]
          ring
        have hs1 : s_fn i.val (p - c_par) = 1 := by
          dsimp only [s_fn]
          rw [div_eq_one_iff_eq (ne_of_gt (hh_pos i.val hiM))]
          linarith [hl_ident i.val p]
        have hge1 : 1 ≤ ρ_C (p - c_par) := by
          calc (1 : ℝ) = s_fn (⟨i.val, hiM⟩ : Fin M).val (p - c_par) := hs1.symm
            _ ≤ ρ_C (p - c_par) :=
              Finset.le_sup' (fun m : Fin M => s_fn m.val (p - c_par)) (Finset.mem_univ _)
        exact le_antisymm hle1 hge1
      · rintro ⟨x, y⟩ hρ1
        change ρ_C ((x, y) - c_par) = 1 at hρ1
        have hp_all : ∀ r : ℕ, r < M → 0 ≤ l_fn r (x, y) := by
          intro r hrM
          have hle : s_fn r ((x, y) - c_par) ≤ 1 := by
            rw [← hρ1]
            exact Finset.le_sup' (fun m : Fin M => s_fn m.val _) (Finset.mem_univ (⟨r, hrM⟩ : Fin M))
          dsimp only [s_fn] at hle
          rw [div_le_one (hh_pos r hrM)] at hle
          linarith [hl_ident r (x, y)]
        have hm0 := hp_all 0 (by omega)
        rw [(hm_lt 0 (by omega)).2.2 (x, y)] at hm0
        simp only [Nat.cast_zero] at hm0
        have hmL := hp_all (M - 1) (by omega)
        rw [(hm_last (M - 1) rfl).2.2 (x, y)] at hmL
        have hmP := hp_all (M - 2) (by omega)
        rw [(hm_lt (M - 2) (by omega)).2.2 (x, y), hM2_cast] at hmP
        dsimp only at hm0 hmL hmP
        have hy_hi : y ≤ L * x := by nlinarith
        have hx0 : 0 ≤ x := by nlinarith
        have hxL : x ≤ L := by nlinarith
        obtain ⟨m, _, hm_sup⟩ :=
          Finset.exists_mem_eq_sup' hUnivNe (fun m : Fin M => s_fn m.val ((x, y) - c_par))
        have hs_m : s_fn m.val ((x, y) - c_par) = 1 := hm_sup.symm.trans hρ1
        have hl_m0 : l_fn m.val (x, y) = 0 := by
          dsimp only [s_fn] at hs_m
          have hdet_eq := (div_eq_one_iff_eq (ne_of_gt (hh_pos m.val m.isLt))).mp hs_m
          linarith [hl_ident m.val (x, y)]
        unfold polyEdgeSet2D
        rw [Set.mem_iUnion]
        refine ⟨⟨m.val, hClen.symm ▸ m.isLt⟩, ?_⟩
        have h1 : C[m.val]'(hClen.symm ▸ m.isLt) = E m.val := hCget m.val _
        have h2 : C[(m.val + 1) % C.length]'(Nat.mod_lt _ (by omega)) = E' m.val := by
          rw [hCget]; dsimp only [E']; rw [hClen]
        rw [h1, h2, segment_eq_image]
        by_cases hm : m.val < M - 1
        · have hmod : (m.val + 1) % M = m.val + 1 := Nat.mod_eq_of_lt (by omega)
          rw [(hm_lt m.val hm).2.2 (x, y)] at hl_m0
          dsimp only at hl_m0
          have hx_ge_m : (m.val : ℝ) ≤ x := by
            by_cases hm0_eq : m.val = 0
            · rw [hm0_eq, Nat.cast_zero]; exact hx0
            · have hprev := hp_all (m.val - 1) (by omega)
              rw [(hm_lt (m.val - 1) (by omega)).2.2 (x, y)] at hprev
              have hcast : ((m.val - 1 : ℕ) : ℝ) = (m.val : ℝ) - 1 := by
                rw [Nat.cast_sub (by omega), Nat.cast_one]
              rw [hcast] at hprev
              dsimp only at hprev
              nlinarith
          have hx_le_m1 : x ≤ (m.val : ℝ) + 1 := by
            by_cases hm1_eq : m.val + 1 = M - 1
            · have hcast : (m.val : ℝ) + 1 = L := by
                rw [← hML, ← hm1_eq, Nat.cast_add, Nat.cast_one]
              linarith
            · have hnext := hp_all (m.val + 1) (by omega)
              rw [(hm_lt (m.val + 1) (by omega)).2.2 (x, y)] at hnext
              simp only [Nat.cast_add, Nat.cast_one] at hnext
              nlinarith
          refine ⟨x - (m.val : ℝ), ⟨by linarith, by linarith⟩, ?_⟩
          ext <;> simp [E, E', pt, hmod, Nat.cast_add, Nat.cast_one]
          · ring
          · nlinarith
        · have hm' : m.val = M - 1 := by omega
          have hmod : (m.val + 1) % M = 0 := by
            rw [hm', Nat.sub_add_cancel (by omega), Nat.mod_self]
          have hmr : (m.val : ℝ) = L := by rw [hm', hML]
          rw [(hm_last m.val hm').2.2 (x, y)] at hl_m0
          dsimp only at hl_m0
          have hy_eq : y = L * x := by nlinarith
          refine ⟨1 - x / L, ⟨by linarith [(div_le_one hL_pos).mpr hxL],
            by linarith [div_nonneg hx0 (le_of_lt hL_pos)]⟩, ?_⟩
          dsimp only [E, E', pt]
          ext <;> simp only [hmod, hmr, hy_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
            Prod.smul_snd, smul_eq_mul, Nat.cast_zero] <;> field_simp [hL_ne] <;> ring
    · intro i
      change 0 < det2D ((C[i.val]'i.isLt) - c_par)
        ((C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) - c_par)
      have hiM : i.val < M := by simpa [C, parabolaPoly] using i.isLt
      have h1 : C[i.val]'i.isLt = E i.val := hCget i.val i.isLt
      have h2 : C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) = E' i.val := by
        rw [hCget]; dsimp only [E']; rw [hModClen]
      rw [h1, h2]
      exact hh_pos i.val hiM
  
  have hS3 : ∀ (K₁ K₂ : Set (ℝ × ℝ)) (c₁ c₂ : ℝ × ℝ)
      (P₁ P₂ : List (ℝ × ℝ)) (ρ₁ ρ₂ : ℝ × ℝ → ℝ),
      StarGaugePolyData K₁ c₁ P₁ ρ₁ →
      StarGaugePolyData K₂ c₂ P₂ ρ₂ →
      P₁.length = P₂.length →
      ∃ (fan₂ : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
        (Ψ Ψ_inv : ℝ × ℝ → ℝ × ℝ),
        IsPATriHomeoFrom2D K₂ K₁ fan₂ Ψ_inv Ψ ∧
        PolyBdryEdgeAffOn P₁ P₂ Ψ := by
    intro K₁ K₂ c₁ c₂ P₁ P₂ ρ₁ ρ₂ hStar₁ hStar₂ hLen12
    have hBaryRec : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
        ∀ p : ℝ × ℝ,
          pcr_bary0 T p • T.1 + pcr_bary1 T p • T.2.1 + pcr_bary2 T p • T.2.2 = p := by
      intro T hdet p
      have hd_ne : det2D (T.2.1 - T.1) (T.2.2 - T.1) ≠ 0 := ne_of_gt hdet
      dsimp only [pcr_bary0, pcr_bary1, pcr_bary2]
      generalize hd_var : det2D (T.2.1 - T.1) (T.2.2 - T.1) = d at hd_ne ⊢
      ext <;>
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
        field_simp [hd_ne] <;>
        subst hd_var <;>
        simp only [det2D, Prod.fst_sub, Prod.snd_sub] <;> ring
    have hBaryUniq : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
        ∀ (p : ℝ × ℝ) (a₀ a₁ a₂ : ℝ),
          a₀ + a₁ + a₂ = 1 →
          p = a₀ • T.1 + a₁ • T.2.1 + a₂ • T.2.2 →
          pcr_bary0 T p = a₀ ∧ pcr_bary1 T p = a₁ ∧ pcr_bary2 T p = a₂ := by
      intro T hdet p a₀ a₁ a₂ hsum hp
      have hd_ne : det2D (T.2.1 - T.1) (T.2.2 - T.1) ≠ 0 := ne_of_gt hdet
      have ha₀ : a₀ = 1 - a₁ - a₂ := by linarith
      subst hp
      subst ha₀
      have hb1 : pcr_bary1 T ((1 - a₁ - a₂) • T.1 + a₁ • T.2.1 + a₂ • T.2.2) = a₁ := by
        dsimp only [pcr_bary1]
        generalize hd_var : det2D (T.2.1 - T.1) (T.2.2 - T.1) = d at hd_ne ⊢
        field_simp [hd_ne]
        subst hd_var
        simp only [det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      have hb2 : pcr_bary2 T ((1 - a₁ - a₂) • T.1 + a₁ • T.2.1 + a₂ • T.2.2) = a₂ := by
        dsimp only [pcr_bary2]
        generalize hd_var : det2D (T.2.1 - T.1) (T.2.2 - T.1) = d at hd_ne ⊢
        field_simp [hd_ne]
        subst hd_var
        simp only [det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      refine ⟨?_, hb1, hb2⟩
      dsimp only [pcr_bary0]
      rw [hb1, hb2]
    have hHullBary : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
        ∀ p : ℝ × ℝ,
          p ∈ triHull2D T ↔ 0 ≤ pcr_bary0 T p ∧ 0 ≤ pcr_bary1 T p ∧ 0 ≤ pcr_bary2 T p := by
      intro T hdet p
      constructor
      · intro hp
        have hSub : triHull2D T ⊆
            {q : ℝ × ℝ | 0 ≤ pcr_bary0 T q ∧ 0 ≤ pcr_bary1 T q ∧ 0 ≤ pcr_bary2 T q} := by
          refine convexHull_min ?_ ?_
          · intro q hq
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
            rcases hq with rfl | rfl | rfl
            · obtain ⟨h0, h1, h2⟩ := hBaryUniq T hdet T.1 1 0 0 (by ring) (by simp)
              exact ⟨by linarith, by linarith, by linarith⟩
            · obtain ⟨h0, h1, h2⟩ := hBaryUniq T hdet T.2.1 0 1 0 (by ring) (by simp)
              exact ⟨by linarith, by linarith, by linarith⟩
            · obtain ⟨h0, h1, h2⟩ := hBaryUniq T hdet T.2.2 0 0 1 (by ring) (by simp)
              exact ⟨by linarith, by linarith, by linarith⟩
          · intro q₁ hq₁ q₂ hq₂ a b ha hb hab
            have hComb : a • q₁ + b • q₂ =
                (a * pcr_bary0 T q₁ + b * pcr_bary0 T q₂) • T.1 +
                (a * pcr_bary1 T q₁ + b * pcr_bary1 T q₂) • T.2.1 +
                (a * pcr_bary2 T q₁ + b * pcr_bary2 T q₂) • T.2.2 := by
              conv_lhs => rw [← hBaryRec T hdet q₁, ← hBaryRec T hdet q₂]
              ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
                smul_eq_mul] <;> ring
            have hSum :
                (a * pcr_bary0 T q₁ + b * pcr_bary0 T q₂) +
                (a * pcr_bary1 T q₁ + b * pcr_bary1 T q₂) +
                (a * pcr_bary2 T q₁ + b * pcr_bary2 T q₂) = 1 := by
              dsimp only [pcr_bary0]
              linarith
            obtain ⟨h0, h1, h2⟩ := hBaryUniq T hdet (a • q₁ + b • q₂) _ _ _ hSum hComb
            exact ⟨h0 ▸ add_nonneg (mul_nonneg ha hq₁.1) (mul_nonneg hb hq₂.1),
              h1 ▸ add_nonneg (mul_nonneg ha hq₁.2.1) (mul_nonneg hb hq₂.2.1),
              h2 ▸ add_nonneg (mul_nonneg ha hq₁.2.2) (mul_nonneg hb hq₂.2.2)⟩
        exact hSub hp
      · rintro ⟨hw0, hw1, hw2⟩
        have hv0 : T.1 ∈ triHull2D T := subset_convexHull ℝ _ (by simp)
        have hv1 : T.2.1 ∈ triHull2D T := subset_convexHull ℝ _ (by simp)
        have hv2 : T.2.2 ∈ triHull2D T := subset_convexHull ℝ _ (by simp)
        have hConvT : Convex ℝ (triHull2D T) := convex_convexHull ℝ _
        let s : ℝ := pcr_bary1 T p + pcr_bary2 T p
        rcases eq_or_lt_of_le (show 0 ≤ s by dsimp [s]; linarith) with hs0 | hs_pos
        · have hw1_0 : pcr_bary1 T p = 0 := by dsimp [s] at hs0; linarith
          have hw2_0 : pcr_bary2 T p = 0 := by dsimp [s] at hs0; linarith
          have hw0_1 : pcr_bary0 T p = 1 := by dsimp [pcr_bary0]; linarith
          have hp_eq : p = T.1 := by
            calc p = pcr_bary0 T p • T.1 + pcr_bary1 T p • T.2.1 + pcr_bary2 T p • T.2.2 :=
                  (hBaryRec T hdet p).symm
              _ = T.1 := by rw [hw0_1, hw1_0, hw2_0]; simp
          rwa [hp_eq]
        · have hs_ne : s ≠ 0 := ne_of_gt hs_pos
          let q : ℝ × ℝ := (pcr_bary1 T p / s) • T.2.1 + (pcr_bary2 T p / s) • T.2.2
          have hq_mem : q ∈ triHull2D T := by
            refine hConvT hv1 hv2 (div_nonneg hw1 (le_of_lt hs_pos))
              (div_nonneg hw2 (le_of_lt hs_pos)) ?_
            have hs_def : pcr_bary1 T p + pcr_bary2 T p = s := rfl
            generalize hs_var : s = s₀ at hs_ne hs_def ⊢
            field_simp [hs_ne]
            linarith
          have hp_eq : pcr_bary0 T p • T.1 + s • q = p := by
            calc pcr_bary0 T p • T.1 + s • q
                = pcr_bary0 T p • T.1 + pcr_bary1 T p • T.2.1 + pcr_bary2 T p • T.2.2 := by
                  dsimp only [q]
                  generalize hs_var : s = s₀ at hs_ne ⊢
                  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
                    smul_eq_mul] <;> field_simp [hs_ne] <;> ring
              _ = p := hBaryRec T hdet p
          rw [← hp_eq]
          exact hConvT hv0 hq_mem hw0 (le_of_lt hs_pos) (by dsimp [s, pcr_bary0]; ring)
    have hIntBaryPos : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
        ∀ x ∈ interior (triHull2D T),
          0 < pcr_bary0 T x ∧ 0 < pcr_bary1 T x ∧ 0 < pcr_bary2 T x := by
      intro T hdet x hx
      obtain ⟨r, hr_pos, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
      let D_norm : ℝ := 2 * (‖T.2.1 - T.1‖ + ‖T.2.2 - T.1‖ + 1)
      have hD_pos : 0 < D_norm := by
        dsimp [D_norm]; linarith [norm_nonneg (T.2.1 - T.1), norm_nonneg (T.2.2 - T.1)]
      let δ : ℝ := r / D_norm
      have hδ_pos : 0 < δ := div_pos hr_pos hD_pos
      have hδ_mul : δ * D_norm = r := div_mul_cancel₀ r (ne_of_gt hD_pos)
      have hPert1 : x - δ • (T.2.1 - T.1) ∈ triHull2D T := by
        refine interior_subset (hBall ?_)
        rw [Metric.mem_ball, dist_eq_norm,
          show x - δ • (T.2.1 - T.1) - x = (-δ) • (T.2.1 - T.1) by ext <;> simp,
          norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hδ_pos]
        dsimp [D_norm] at hδ_mul
        nlinarith [norm_nonneg (T.2.1 - T.1), norm_nonneg (T.2.2 - T.1)]
      have hPert2 : x - δ • (T.2.2 - T.1) ∈ triHull2D T := by
        refine interior_subset (hBall ?_)
        rw [Metric.mem_ball, dist_eq_norm,
          show x - δ • (T.2.2 - T.1) - x = (-δ) • (T.2.2 - T.1) by ext <;> simp,
          norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hδ_pos]
        dsimp [D_norm] at hδ_mul
        nlinarith [norm_nonneg (T.2.1 - T.1), norm_nonneg (T.2.2 - T.1)]
      have hPert0 : x + δ • (T.2.1 - T.1) ∈ triHull2D T := by
        refine interior_subset (hBall ?_)
        rw [Metric.mem_ball, dist_eq_norm,
          show x + δ • (T.2.1 - T.1) - x = δ • (T.2.1 - T.1) by ext <;> simp,
          norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos]
        dsimp [D_norm] at hδ_mul
        nlinarith [norm_nonneg (T.2.1 - T.1), norm_nonneg (T.2.2 - T.1)]
      have hEq1 : x - δ • (T.2.1 - T.1) =
          (pcr_bary0 T x + δ) • T.1 + (pcr_bary1 T x - δ) • T.2.1 + pcr_bary2 T x • T.2.2 := by
        conv_lhs => rw [← hBaryRec T hdet x]
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
      have hEq2 : x - δ • (T.2.2 - T.1) =
          (pcr_bary0 T x + δ) • T.1 + pcr_bary1 T x • T.2.1 + (pcr_bary2 T x - δ) • T.2.2 := by
        conv_lhs => rw [← hBaryRec T hdet x]
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
      have hEq0 : x + δ • (T.2.1 - T.1) =
          (pcr_bary0 T x - δ) • T.1 + (pcr_bary1 T x + δ) • T.2.1 + pcr_bary2 T x • T.2.2 := by
        conv_lhs => rw [← hBaryRec T hdet x]
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
      obtain ⟨_, hb1, _⟩ := hBaryUniq T hdet _ _ _ _ (by dsimp [pcr_bary0]; ring) hEq1
      obtain ⟨_, _, hb2⟩ := hBaryUniq T hdet _ _ _ _ (by dsimp [pcr_bary0]; ring) hEq2
      obtain ⟨hb0, _, _⟩ := hBaryUniq T hdet _ _ _ _ (by dsimp [pcr_bary0]; ring) hEq0
      have hnn1 := ((hHullBary T hdet _).mp hPert1).2.1
      have hnn2 := ((hHullBary T hdet _).mp hPert2).2.2
      have hnn0 := ((hHullBary T hdet _).mp hPert0).1
      exact ⟨by linarith, by linarith, by linarith⟩
    let triAff : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) →
        ((ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ)) := fun T T' =>
      let u := T.2.1 - T.1
      let v := T.2.2 - T.1
      let u' := T'.2.1 - T'.1
      let v' := T'.2.2 - T'.1
      let Δ := det2D u v
      let m00 := (v.2 * u'.1 - u.2 * v'.1) / Δ
      let m01 := (-v.1 * u'.1 + u.1 * v'.1) / Δ
      let m10 := (v.2 * u'.2 - u.2 * v'.2) / Δ
      let m11 := (-v.1 * u'.2 + u.1 * v'.2) / Δ
      pcr_mkAff2D m00 m01 m10 m11 (T'.1.1 - m00 * T.1.1 - m01 * T.1.2)
        (T'.1.2 - m10 * T.1.1 - m11 * T.1.2)
    have hTriAffEval : ∀ (T T' : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (p : ℝ × ℝ),
        0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
        triAff T T' p =
          pcr_bary0 T p • T'.1 + pcr_bary1 T p • T'.2.1 + pcr_bary2 T p • T'.2.2 := by
      intro T T' p hdet
      have hd_ne : det2D (T.2.1 - T.1) (T.2.2 - T.1) ≠ 0 := ne_of_gt hdet
      dsimp only [triAff, pcr_bary0, pcr_bary1, pcr_bary2]
      rw [hAffEval]
      generalize hd_var : det2D (T.2.1 - T.1) (T.2.2 - T.1) = d at hd_ne ⊢
      ext <;>
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
        field_simp [hd_ne] <;>
        subst hd_var <;>
        simp only [det2D, Prod.fst_sub, Prod.snd_sub] <;> ring
    have hTriAffPair : ∀ (T T' : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
        0 < det2D (T'.2.1 - T'.1) (T'.2.2 - T'.1) →
        IsOrientedAffInvPair2D (triAff T T') (triAff T' T) ∧
        (∀ p ∈ triHull2D T, triAff T T' p ∈ triHull2D T') := by
      intro T T' hdet hdet'
      have hd_ne : det2D (T.2.1 - T.1) (T.2.2 - T.1) ≠ 0 := ne_of_gt hdet
      have hInv : ∀ (U U' : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
          0 < det2D (U.2.1 - U.1) (U.2.2 - U.1) →
          0 < det2D (U'.2.1 - U'.1) (U'.2.2 - U'.1) →
          ∀ p : ℝ × ℝ, triAff U' U (triAff U U' p) = p := by
        intro U U' hU hU' p
        obtain ⟨hb0, hb1, hb2⟩ := hBaryUniq U' hU' (triAff U U' p)
          (pcr_bary0 U p) (pcr_bary1 U p) (pcr_bary2 U p)
          (by dsimp [pcr_bary0]; ring) (hTriAffEval U U' p hU)
        rw [hTriAffEval U' U (triAff U U' p) hU', hb0, hb1, hb2, hBaryRec U hU p]
      refine ⟨⟨?_, hInv T T' hdet hdet', hInv T' T hdet' hdet⟩, ?_⟩
      · have hEqDet :
            det2D (triAff T T' (1, 0) - triAff T T' (0, 0))
                  (triAff T T' (0, 1) - triAff T T' (0, 0)) =
              det2D (T'.2.1 - T'.1) (T'.2.2 - T'.1) / det2D (T.2.1 - T.1) (T.2.2 - T.1) := by
          dsimp only [triAff]
          rw [hAffEval, hAffEval, hAffEval]
          generalize hd_var : det2D (T.2.1 - T.1) (T.2.2 - T.1) = d at hd_ne ⊢
          simp only [det2D, Prod.fst_sub, Prod.snd_sub]
          field_simp [hd_ne]
          subst hd_var
          simp only [det2D, Prod.fst_sub, Prod.snd_sub]
          ring
        rw [hEqDet]
        exact div_pos hdet' hdet
      · intro p hp
        obtain ⟨hw0, hw1, hw2⟩ := (hHullBary T hdet p).mp hp
        obtain ⟨hb0, hb1, hb2⟩ := hBaryUniq T' hdet' (triAff T T' p)
          (pcr_bary0 T p) (pcr_bary1 T p) (pcr_bary2 T p)
          (by dsimp [pcr_bary0]; ring) (hTriAffEval T T' p hdet)
        exact (hHullBary T' hdet' _).mpr ⟨hb0 ▸ hw0, hb1 ▸ hw1, hb2 ▸ hw2⟩
    let fanTri : (P : List (ℝ × ℝ)) → (ℝ × ℝ) → (i : ℕ) → i < P.length →
        (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) :=
      fun P c i hi => (c, P[i]'hi, P[(i + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)))
    have hFanEngine : ∀ (K : Set (ℝ × ℝ)) (c : ℝ × ℝ) (P : List (ℝ × ℝ)) (ρ : ℝ × ℝ → ℝ),
        StarGaugePolyData K c P ρ →
        (∀ (i : ℕ) (hi : i < P.length), triHull2D (fanTri P c i hi) ⊆ K) ∧
        (∀ p ∈ K, ∃ i : Fin P.length, p ∈ triHull2D (fanTri P c i.val i.isLt)) ∧
        (∀ (i j : Fin P.length), i ≠ j →
          Disjoint (interior (triHull2D (fanTri P c i.val i.isLt)))
                   (interior (triHull2D (fanTri P c j.val j.isLt)))) ∧
        (∀ (P' : List (ℝ × ℝ)) (c' : ℝ × ℝ) (hLen : P.length = P'.length)
           (i j : Fin P.length) (p : ℝ × ℝ),
          p ∈ triHull2D (fanTri P c i.val i.isLt) →
          p ∈ triHull2D (fanTri P c j.val j.isLt) →
          triAff (fanTri P c i.val i.isLt) (fanTri P' c' i.val (hLen ▸ i.isLt)) p =
            triAff (fanTri P c j.val j.isLt) (fanTri P' c' j.val (hLen ▸ j.isLt)) p) := by
      intro K c P ρ ⟨hConvK, hSimpP, hρ_nn, hρ_zero, hρ_hom, hK_eq, hEdge_eq, hDetP⟩
      have hP0 : 0 < P.length := by have := hSimpP.1; omega
      have hDetFan : ∀ (i : ℕ) (hi : i < P.length),
          0 < det2D ((fanTri P c i hi).2.1 - (fanTri P c i hi).1)
                    ((fanTri P c i hi).2.2 - (fanTri P c i hi).1) :=
        fun i hi => hDetP ⟨i, hi⟩
      have hVertEdge : ∀ (i : ℕ) (hi : i < P.length),
          P[i]'hi ∈ polyEdgeSet2D P ∧
          P[(i + 1) % P.length]'(Nat.mod_lt _ hP0) ∈ polyEdgeSet2D P := by
        intro i hi
        refine ⟨?_, ?_⟩
        · unfold polyEdgeSet2D
          rw [Set.mem_iUnion]
          exact ⟨⟨i, hi⟩, left_mem_segment ℝ _ _⟩
        · unfold polyEdgeSet2D
          rw [Set.mem_iUnion]
          exact ⟨⟨i, hi⟩, right_mem_segment ℝ _ _⟩
      have hSubK : ∀ (i : ℕ) (hi : i < P.length), triHull2D (fanTri P c i hi) ⊆ K := by
        intro i hi
        refine convexHull_min ?_ hConvK
        intro p hp
        simp only [fanTri, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rw [hK_eq]
        simp only [Set.mem_ofPred_eq]
        rcases hp with rfl | rfl | rfl
        · rw [sub_self, show (0 : ℝ × ℝ) = (0, 0) from rfl, (hρ_zero (0, 0)).mpr rfl]; norm_num
        · have h1 := (hVertEdge i hi).1
          rw [hEdge_eq] at h1
          exact le_of_eq h1
        · have h2 := (hVertEdge i hi).2
          rw [hEdge_eq] at h2
          exact le_of_eq h2
      have hCovK : ∀ p ∈ K, ∃ i : Fin P.length, p ∈ triHull2D (fanTri P c i.val i.isLt) := by
        intro p hp
        have hr_le : ρ (p - c) ≤ 1 := by rwa [hK_eq] at hp
        let r : ℝ := ρ (p - c)
        rcases eq_or_lt_of_le (hρ_nn (p - c)) with hr0 | hr_pos
        · have hp_eq : p = c := sub_eq_zero.mp ((hρ_zero (p - c)).mp hr0.symm)
          refine ⟨⟨0, hP0⟩, ?_⟩
          rw [hp_eq]
          exact subset_convexHull ℝ _ (by simp [fanTri])
        · have hr_ne : r ≠ 0 := ne_of_gt hr_pos
          let q : ℝ × ℝ := c + r⁻¹ • (p - c)
          have hq_edge : q ∈ polyEdgeSet2D P := by
            rw [hEdge_eq]
            change ρ (q - c) = 1
            have hqc : q - c = r⁻¹ • (p - c) := by simp [q]
            rw [hqc, hρ_hom r⁻¹ (inv_nonneg.mpr (le_of_lt hr_pos)) (p - c)]
            exact inv_mul_cancel₀ hr_ne
          unfold polyEdgeSet2D at hq_edge
          rcases Set.mem_iUnion.mp hq_edge with ⟨i, hq_seg⟩
          rw [segment_eq_image] at hq_seg
          rcases hq_seg with ⟨α, ⟨hα0, hα1⟩, hq_eq⟩
          dsimp only at hq_eq
          let T := fanTri P c i.val i.isLt
          have hp_comb : p = (1 - r) • T.1 + (r * (1 - α)) • T.2.1 + (r * α) • T.2.2 := by
            have hq_sub : r • (q - c) = p - c := by
              have : q - c = r⁻¹ • (p - c) := by simp [q]
              rw [this, smul_smul, mul_inv_cancel₀ hr_ne, one_smul]
            have hp_rq : p = c + r • (q - c) := by
              rw [hq_sub]; ext <;> simp
            rw [hp_rq, ← hq_eq]
            dsimp only [T, fanTri]
            ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
              Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
          obtain ⟨hb0, hb1, hb2⟩ := hBaryUniq T (hDetFan i.val i.isLt) p
            (1 - r) (r * (1 - α)) (r * α) (by ring) hp_comb
          refine ⟨i, (hHullBary T (hDetFan i.val i.isLt) p).mpr ?_⟩
          exact ⟨hb0 ▸ by dsimp [r]; linarith,
            hb1 ▸ mul_nonneg (le_of_lt hr_pos) (by linarith),
            hb2 ▸ mul_nonneg (le_of_lt hr_pos) hα0⟩
      have hGaugeSum : ∀ (i : Fin P.length) (p : ℝ × ℝ),
          p ∈ triHull2D (fanTri P c i.val i.isLt) →
          pcr_bary1 (fanTri P c i.val i.isLt) p + pcr_bary2 (fanTri P c i.val i.isLt) p =
            ρ (p - c) := by
        intro i p hp
        let T := fanTri P c i.val i.isLt
        obtain ⟨hw0, hw1, hw2⟩ := (hHullBary T (hDetFan i.val i.isLt) p).mp hp
        let s : ℝ := pcr_bary1 T p + pcr_bary2 T p
        rcases eq_or_lt_of_le (show 0 ≤ s by dsimp [s]; linarith) with hs0 | hs_pos
        · have hw1_0 : pcr_bary1 T p = 0 := by dsimp [s] at hs0; linarith
          have hw2_0 : pcr_bary2 T p = 0 := by dsimp [s] at hs0; linarith
          have hw0_1 : pcr_bary0 T p = 1 := by dsimp [pcr_bary0]; linarith
          have hp_eq : p = c := by
            calc p = pcr_bary0 T p • T.1 + pcr_bary1 T p • T.2.1 + pcr_bary2 T p • T.2.2 :=
                  (hBaryRec T (hDetFan i.val i.isLt) p).symm
              _ = c := by rw [hw0_1, hw1_0, hw2_0]; simp [T, fanTri]
          rw [show pcr_bary1 (fanTri P c i.val i.isLt) p = 0 from hw1_0,
            show pcr_bary2 (fanTri P c i.val i.isLt) p = 0 from hw2_0,
            hp_eq, sub_self, show (0 : ℝ × ℝ) = (0, 0) from rfl, (hρ_zero (0, 0)).mpr rfl, add_zero]
        · have hs_ne : s ≠ 0 := ne_of_gt hs_pos
          let q : ℝ × ℝ := (pcr_bary1 T p / s) • T.2.1 + (pcr_bary2 T p / s) • T.2.2
          have hq_seg : q ∈ segment ℝ T.2.1 T.2.2 := by
            rw [segment_eq_image]
            refine ⟨pcr_bary2 T p / s, ⟨div_nonneg hw2 (le_of_lt hs_pos),
              (div_le_one hs_pos).mpr (by dsimp [s]; linarith)⟩, ?_⟩
            dsimp only [q]
            have hs_def : pcr_bary1 T p + pcr_bary2 T p = s := rfl
            generalize hs_var : s = s₀ at hs_ne hs_def ⊢
            ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
              smul_eq_mul] <;> field_simp [hs_ne] <;> rw [← hs_def] <;> ring
          have hq_edge : q ∈ polyEdgeSet2D P := by
            unfold polyEdgeSet2D
            rw [Set.mem_iUnion]
            exact ⟨i, hq_seg⟩
          have hρ_q : ρ (q - c) = 1 := by rwa [hEdge_eq] at hq_edge
          have hp_sub : p - c = s • (q - c) := by
            calc p - c = (pcr_bary0 T p • c + pcr_bary1 T p • T.2.1 + pcr_bary2 T p • T.2.2) - c := by
                  change p - c = (pcr_bary0 T p • T.1 + pcr_bary1 T p • T.2.1 + pcr_bary2 T p • T.2.2) - c
                  rw [hBaryRec T (hDetFan i.val i.isLt) p]
              _ = s • (q - c) := by
                  dsimp only [q, pcr_bary0]
                  have hs_def : pcr_bary1 T p + pcr_bary2 T p = s := rfl
                  generalize hs_var : s = s₀ at hs_ne hs_def ⊢
                  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
                    Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp [hs_ne] <;>
                    rw [← hs_def] <;> ring
          rw [hp_sub, hρ_hom s (le_of_lt hs_pos) (q - c), hρ_q, mul_one]
      have hSpokeOverlap : ∀ (i j : Fin P.length), i ≠ j →
          ∀ p ∈ triHull2D (fanTri P c i.val i.isLt),
          p ∈ triHull2D (fanTri P c j.val j.isLt) →
          let Ti := fanTri P c i.val i.isLt
          let Tj := fanTri P c j.val j.isLt
          let s := ρ (p - c)
          (s = 0 ∧ pcr_bary0 Ti p = 1 ∧ pcr_bary1 Ti p = 0 ∧ pcr_bary2 Ti p = 0 ∧
            pcr_bary0 Tj p = 1 ∧ pcr_bary1 Tj p = 0 ∧ pcr_bary2 Tj p = 0) ∨
          ((i.val + 1) % P.length = j.val ∧
            pcr_bary0 Ti p = 1 - s ∧ pcr_bary1 Ti p = 0 ∧ pcr_bary2 Ti p = s ∧
            pcr_bary0 Tj p = 1 - s ∧ pcr_bary1 Tj p = s ∧ pcr_bary2 Tj p = 0) ∨
          ((j.val + 1) % P.length = i.val ∧
            pcr_bary0 Ti p = 1 - s ∧ pcr_bary1 Ti p = s ∧ pcr_bary2 Ti p = 0 ∧
            pcr_bary0 Tj p = 1 - s ∧ pcr_bary1 Tj p = 0 ∧ pcr_bary2 Tj p = s) := by
        intro i j hij p hpi hpj Ti Tj s
        have hij_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
        obtain ⟨ha0, ha1, ha2⟩ := (hHullBary Ti (hDetFan i.val i.isLt) p).mp hpi
        obtain ⟨hb0, hb1, hb2⟩ := (hHullBary Tj (hDetFan j.val j.isLt) p).mp hpj
        have hsa : pcr_bary1 Ti p + pcr_bary2 Ti p = s := hGaugeSum i p hpi
        have hsb : pcr_bary1 Tj p + pcr_bary2 Tj p = s := hGaugeSum j p hpj
        rcases eq_or_lt_of_le (hρ_nn (p - c)) with hs0 | hs_pos
        · left
          have hs0' : s = 0 := hs0.symm
          exact ⟨hs0', by dsimp [pcr_bary0]; linarith, by linarith, by linarith,
            by dsimp [pcr_bary0]; linarith, by linarith, by linarith⟩
        · have hs_ne : s ≠ 0 := ne_of_gt hs_pos
          let qi : ℝ × ℝ := (pcr_bary1 Ti p / s) • Ti.2.1 + (pcr_bary2 Ti p / s) • Ti.2.2
          let qj : ℝ × ℝ := (pcr_bary1 Tj p / s) • Tj.2.1 + (pcr_bary2 Tj p / s) • Tj.2.2
          have hqi_seg : qi ∈ segment ℝ Ti.2.1 Ti.2.2 := by
            rw [segment_eq_image]
            refine ⟨pcr_bary2 Ti p / s, ⟨div_nonneg ha2 (le_of_lt hs_pos),
              (div_le_one hs_pos).mpr (by linarith)⟩, ?_⟩
            dsimp only [qi, s] at hsa hs_ne ⊢
            generalize hs_var : ρ (p - c) = s₀ at hsa hs_ne ⊢
            ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
              smul_eq_mul] <;> field_simp [hs_ne] <;> rw [← hsa] <;> ring
          have hqj_seg : qj ∈ segment ℝ Tj.2.1 Tj.2.2 := by
            rw [segment_eq_image]
            refine ⟨pcr_bary2 Tj p / s, ⟨div_nonneg hb2 (le_of_lt hs_pos),
              (div_le_one hs_pos).mpr (by linarith)⟩, ?_⟩
            dsimp only [qj, s] at hsb hs_ne ⊢
            generalize hs_var : ρ (p - c) = s₀ at hsb hs_ne ⊢
            ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
              smul_eq_mul] <;> field_simp [hs_ne] <;> rw [← hsb] <;> ring
          have hqi_eq : qi = c + s⁻¹ • (p - c) := by
            have hp_rec := (hBaryRec Ti (hDetFan i.val i.isLt) p).symm
            have ha0_eq : pcr_bary0 Ti p = 1 - s := by dsimp [pcr_bary0]; linarith
            have hc1 := congrArg Prod.fst hp_rec
            have hc2 := congrArg Prod.snd hp_rec
            have hT1 : Ti.1 = c := rfl
            rw [hT1, ha0_eq] at hc1 hc2
            simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
              smul_eq_mul] at hc1 hc2
            dsimp only [qi, s] at hc1 hc2 hs_ne ⊢
            generalize hs_var : ρ (p - c) = s₀ at hc1 hc2 hs_ne ⊢
            ext
            · simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul, inv_eq_one_div]
              field_simp [hs_ne]
              linarith
            · simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul, inv_eq_one_div]
              field_simp [hs_ne]
              linarith
          have hqj_eq : qj = c + s⁻¹ • (p - c) := by
            have hp_rec := (hBaryRec Tj (hDetFan j.val j.isLt) p).symm
            have hb0_eq : pcr_bary0 Tj p = 1 - s := by dsimp [pcr_bary0]; linarith
            have hc1 := congrArg Prod.fst hp_rec
            have hc2 := congrArg Prod.snd hp_rec
            have hT1 : Tj.1 = c := rfl
            rw [hT1, hb0_eq] at hc1 hc2
            simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
              smul_eq_mul] at hc1 hc2
            dsimp only [qj, s] at hc1 hc2 hs_ne ⊢
            generalize hs_var : ρ (p - c) = s₀ at hc1 hc2 hs_ne ⊢
            ext
            · simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul, inv_eq_one_div]
              field_simp [hs_ne]
              linarith
            · simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul, inv_eq_one_div]
              field_simp [hs_ne]
              linarith
          have hq_eq : qi = qj := hqi_eq.trans hqj_eq.symm
          have hEndLeft : ∀ (A B : ℝ × ℝ) (u v : ℝ),
              A ≠ B → u + v = s → u • A + v • B = s • A → u = s ∧ v = 0 := by
            intro A B u v hne huv hcomb
            have hv0 : v • (B - A) = (0, 0) := by
              have hu : u = s - v := by linarith
              subst hu
              have h1 := congrArg Prod.fst hcomb
              have h2 := congrArg Prod.snd hcomb
              simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
                smul_eq_mul] at h1 h2
              ext
              · simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul]; linarith
              · simp only [Prod.snd_sub, Prod.smul_snd, smul_eq_mul]; linarith
            rcases smul_eq_zero.mp hv0 with hv_z | hBA_z
            · exact ⟨by linarith, hv_z⟩
            · exfalso; exact hne (sub_eq_zero.mp hBA_z).symm
          have hEndRight : ∀ (A B : ℝ × ℝ) (u v : ℝ),
              A ≠ B → u + v = s → u • A + v • B = s • B → u = 0 ∧ v = s := by
            intro A B u v hne huv hcomb
            obtain ⟨hv_s, hu_0⟩ := hEndLeft B A v u hne.symm (by linarith)
              (by rw [add_comm]; exact hcomb)
            exact ⟨hu_0, hv_s⟩
          by_cases hij_adj : (i.val + 1) % P.length = j.val
          · right; left
            have hj2_eq : Tj.2.2 = P[(i.val + 2) % P.length]'(Nat.mod_lt _ hP0) := by
              dsimp only [Tj, fanTri]
              refine hGetEq P _ _ _ _ ?_
              rw [← hij_adj, Nat.mod_add_mod]
            have hj1_eq : Tj.2.1 = Ti.2.2 := by
              dsimp only [Ti, Tj, fanTri]
              exact hGetEq P _ _ _ _ hij_adj.symm
            have hq_inter : qi ∈ segment ℝ Ti.2.1 Ti.2.2 ∩
                segment ℝ Ti.2.2 (P[(i.val + 2) % P.length]'(Nat.mod_lt _ hP0)) := by
              refine ⟨hqi_seg, ?_⟩
              rw [hq_eq, ← hj1_eq, ← hj2_eq]
              exact hqj_seg
            have hqi_vert : qi = Ti.2.2 := Set.mem_singleton_iff.mp (hSimpP.2.2.1 i hq_inter)
            have hcomb_i : pcr_bary1 Ti p • Ti.2.1 + pcr_bary2 Ti p • Ti.2.2 = s • Ti.2.2 := by
              calc pcr_bary1 Ti p • Ti.2.1 + pcr_bary2 Ti p • Ti.2.2 = s • qi := by
                    dsimp only [qi, s] at hs_ne ⊢
                    generalize hs_var : ρ (p - c) = s₀ at hs_ne ⊢
                    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
                      smul_eq_mul] <;> field_simp [hs_ne]
                _ = s • Ti.2.2 := by rw [hqi_vert]
            have hcomb_j : pcr_bary1 Tj p • Tj.2.1 + pcr_bary2 Tj p • Tj.2.2 = s • Tj.2.1 := by
              calc pcr_bary1 Tj p • Tj.2.1 + pcr_bary2 Tj p • Tj.2.2 = s • qj := by
                    dsimp only [qj, s] at hs_ne ⊢
                    generalize hs_var : ρ (p - c) = s₀ at hs_ne ⊢
                    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
                      smul_eq_mul] <;> field_simp [hs_ne]
                _ = s • Tj.2.1 := by rw [← hq_eq, hqi_vert, hj1_eq]
            obtain ⟨ha1_0, ha2_s⟩ := hEndRight Ti.2.1 Ti.2.2 _ _ (hSimpP.2.1 i) hsa hcomb_i
            obtain ⟨hb1_s, hb2_0⟩ := hEndLeft Tj.2.1 Tj.2.2 _ _ (hSimpP.2.1 j) hsb hcomb_j
            exact ⟨hij_adj, by dsimp [pcr_bary0]; linarith, ha1_0, ha2_s,
              by dsimp [pcr_bary0]; linarith, hb1_s, hb2_0⟩
          · by_cases hji_adj : (j.val + 1) % P.length = i.val
            · right; right
              have hi2_eq : Ti.2.2 = P[(j.val + 2) % P.length]'(Nat.mod_lt _ hP0) := by
                dsimp only [Ti, fanTri]
                refine hGetEq P _ _ _ _ ?_
                rw [← hji_adj, Nat.mod_add_mod]
              have hi1_eq : Ti.2.1 = Tj.2.2 := by
                dsimp only [Ti, Tj, fanTri]
                exact hGetEq P _ _ _ _ hji_adj.symm
              have hq_inter : qj ∈ segment ℝ Tj.2.1 Tj.2.2 ∩
                  segment ℝ Tj.2.2 (P[(j.val + 2) % P.length]'(Nat.mod_lt _ hP0)) := by
                refine ⟨hqj_seg, ?_⟩
                rw [← hq_eq, ← hi1_eq, ← hi2_eq]
                exact hqi_seg
              have hqj_vert : qj = Tj.2.2 := Set.mem_singleton_iff.mp (hSimpP.2.2.1 j hq_inter)
              have hcomb_j : pcr_bary1 Tj p • Tj.2.1 + pcr_bary2 Tj p • Tj.2.2 = s • Tj.2.2 := by
                calc pcr_bary1 Tj p • Tj.2.1 + pcr_bary2 Tj p • Tj.2.2 = s • qj := by
                      dsimp only [qj, s] at hs_ne ⊢
                      generalize hs_var : ρ (p - c) = s₀ at hs_ne ⊢
                      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
                        smul_eq_mul] <;> field_simp [hs_ne]
                  _ = s • Tj.2.2 := by rw [hqj_vert]
              have hcomb_i : pcr_bary1 Ti p • Ti.2.1 + pcr_bary2 Ti p • Ti.2.2 = s • Ti.2.1 := by
                calc pcr_bary1 Ti p • Ti.2.1 + pcr_bary2 Ti p • Ti.2.2 = s • qi := by
                      dsimp only [qi, s] at hs_ne ⊢
                      generalize hs_var : ρ (p - c) = s₀ at hs_ne ⊢
                      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
                        smul_eq_mul] <;> field_simp [hs_ne]
                  _ = s • Ti.2.1 := by rw [hq_eq, hqj_vert, hi1_eq]
              obtain ⟨hb1_0, hb2_s⟩ := hEndRight Tj.2.1 Tj.2.2 _ _ (hSimpP.2.1 j) hsb hcomb_j
              obtain ⟨ha1_s, ha2_0⟩ := hEndLeft Ti.2.1 Ti.2.2 _ _ (hSimpP.2.1 i) hsa hcomb_i
              exact ⟨hji_adj, by dsimp [pcr_bary0]; linarith, ha1_s, ha2_0,
                by dsimp [pcr_bary0]; linarith, hb1_0, hb2_s⟩
            · exfalso
              exact Set.disjoint_left.mp (hSimpP.2.2.2 i j hij_val hij_adj hji_adj)
                hqi_seg (hq_eq ▸ hqj_seg)
      refine ⟨hSubK, hCovK, ?_, ?_⟩
      · intro i j hij
        rw [Set.disjoint_left]
        intro p hpi hpj
        obtain ⟨_, ha1_pos, ha2_pos⟩ := hIntBaryPos _ (hDetFan i.val i.isLt) p hpi
        rcases hSpokeOverlap i j hij p (interior_subset hpi) (interior_subset hpj) with
          ⟨_, _, ha1_0, _, _, _, _⟩ | ⟨_, _, ha1_0, _, _, _, _⟩ | ⟨_, _, _, ha2_0, _, _, _⟩
        · linarith
        · linarith
        · linarith
      · intro P' c' hLen i j p hpi hpj
        by_cases hij : i = j
        · subst hij; rfl
        · rw [hTriAffEval _ _ p (hDetFan i.val i.isLt), hTriAffEval _ _ p (hDetFan j.val j.isLt)]
          rcases hSpokeOverlap i j hij p hpi hpj with
            ⟨_, ha0, ha1, ha2, hb0, hb1, hb2⟩ |
            ⟨hadj, ha0, ha1, ha2, hb0, hb1, hb2⟩ |
            ⟨hadj, ha0, ha1, ha2, hb0, hb1, hb2⟩
          · rw [ha0, ha1, ha2, hb0, hb1, hb2]; simp [fanTri]
          · rw [ha0, ha1, ha2, hb0, hb1, hb2]
            have hVertEq : (fanTri P' c' i.val (hLen ▸ i.isLt)).2.2 =
                (fanTri P' c' j.val (hLen ▸ j.isLt)).2.1 := by
              dsimp only [fanTri]
              refine hGetEq P' _ _ _ _ ?_
              rwa [← hLen]
            rw [hVertEq]
            simp [fanTri]
          · rw [ha0, ha1, ha2, hb0, hb1, hb2]
            have hVertEq : (fanTri P' c' i.val (hLen ▸ i.isLt)).2.1 =
                (fanTri P' c' j.val (hLen ▸ j.isLt)).2.2 := by
              dsimp only [fanTri]
              refine (hGetEq P' _ _ _ _ ?_).symm
              rwa [← hLen]
            rw [hVertEq]
            simp [fanTri]
    obtain ⟨hSub₁, hCov₁, _, hAgree₁⟩ := hFanEngine K₁ c₁ P₁ ρ₁ hStar₁
    obtain ⟨hSub₂, hCov₂, hDisj₂, hAgree₂⟩ := hFanEngine K₂ c₂ P₂ ρ₂ hStar₂
    let fan₂ : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
      List.ofFn (fun j : Fin P₂.length => fanTri P₂ c₂ j.val j.isLt)
    let Ψ : ℝ × ℝ → ℝ × ℝ := fun p =>
      if hp : ∃ i : Fin P₁.length, p ∈ triHull2D (fanTri P₁ c₁ i.val i.isLt) then
        let i := Classical.choose hp
        triAff (fanTri P₁ c₁ i.val i.isLt) (fanTri P₂ c₂ i.val (hLen12 ▸ i.isLt)) p
      else c₂
    let Ψ_inv : ℝ × ℝ → ℝ × ℝ := fun q =>
      if hq : ∃ j : Fin P₂.length, q ∈ triHull2D (fanTri P₂ c₂ j.val j.isLt) then
        let j := Classical.choose hq
        triAff (fanTri P₂ c₂ j.val j.isLt) (fanTri P₁ c₁ j.val (hLen12.symm ▸ j.isLt)) q
      else c₁
    have hEqPsi : ∀ i : Fin P₁.length,
        Set.EqOn Ψ (triAff (fanTri P₁ c₁ i.val i.isLt)
          (fanTri P₂ c₂ i.val (hLen12 ▸ i.isLt))) (triHull2D (fanTri P₁ c₁ i.val i.isLt)) := by
      intro i p hp
      have hex : ∃ k : Fin P₁.length, p ∈ triHull2D (fanTri P₁ c₁ k.val k.isLt) := ⟨i, hp⟩
      simp only [Ψ, hex, ↓reduceDIte]
      exact hAgree₁ P₂ c₂ hLen12 (Classical.choose hex) i p (Classical.choose_spec hex) hp
    have hEqPsiInv : ∀ j : Fin P₂.length,
        Set.EqOn Ψ_inv (triAff (fanTri P₂ c₂ j.val j.isLt)
          (fanTri P₁ c₁ j.val (hLen12.symm ▸ j.isLt))) (triHull2D (fanTri P₂ c₂ j.val j.isLt)) := by
      intro j q hq
      have hex : ∃ k : Fin P₂.length, q ∈ triHull2D (fanTri P₂ c₂ k.val k.isLt) := ⟨j, hq⟩
      simp only [Ψ_inv, hex, ↓reduceDIte]
      exact hAgree₂ P₁ c₁ hLen12.symm (Classical.choose hex) j q (Classical.choose_spec hex) hq
    refine ⟨fan₂, Ψ, Ψ_inv, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro T hT
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hT
      simp only [fan₂, List.length_ofFn, List.getElem_ofFn] at hj ⊢
      exact hStar₂.2.2.2.2.2.2.2 ⟨j, hj⟩
    · intro i j hij
      have hi2 : i.val < P₂.length := by simpa [fan₂] using i.isLt
      have hj2 : j.val < P₂.length := by simpa [fan₂] using j.isLt
      simp only [fan₂, List.getElem_ofFn]
      exact hDisj₂ ⟨i.val, hi2⟩ ⟨j.val, hj2⟩ (fun h => hij (Fin.ext (Fin.mk.inj h)))
    · refine Set.Subset.antisymm ?_ ?_
      · intro q hq
        obtain ⟨j, hj_mem⟩ := hCov₂ q hq
        exact Set.mem_iUnion₂.mpr ⟨fanTri P₂ c₂ j.val j.isLt,
          List.mem_ofFn.mpr ⟨j, rfl⟩, hj_mem⟩
      · intro q hq
        rcases Set.mem_iUnion₂.mp hq with ⟨T, hT, hqT⟩
        rw [List.mem_ofFn] at hT
        rcases hT with ⟨j, rfl⟩
        exact hSub₂ j.val j.isLt hqT
    · intro q hq
      obtain ⟨j, hj_mem⟩ := hCov₂ q hq
      rw [hEqPsiInv j hj_mem]
      refine hSub₁ j.val (hLen12.symm ▸ j.isLt) ?_
      exact (hTriAffPair _ _ (hStar₂.2.2.2.2.2.2.2 j)
        (hStar₁.2.2.2.2.2.2.2 ⟨j.val, hLen12.symm ▸ j.isLt⟩)).2 q hj_mem
    · intro p hp
      obtain ⟨i, hi_mem⟩ := hCov₁ p hp
      rw [hEqPsi i hi_mem]
      refine hSub₂ i.val (hLen12 ▸ i.isLt) ?_
      exact (hTriAffPair _ _ (hStar₁.2.2.2.2.2.2.2 i)
        (hStar₂.2.2.2.2.2.2.2 ⟨i.val, hLen12 ▸ i.isLt⟩)).2 p hi_mem
    · intro q hq
      obtain ⟨j, hj_mem⟩ := hCov₂ q hq
      let j1 : Fin P₁.length := ⟨j.val, hLen12.symm ▸ j.isLt⟩
      obtain ⟨hPair, hMapsTri⟩ :=
        hTriAffPair (fanTri P₂ c₂ j.val j.isLt) (fanTri P₁ c₁ j1.val j1.isLt)
          (hStar₂.2.2.2.2.2.2.2 j) (hStar₁.2.2.2.2.2.2.2 j1)
      have hInvMem : triAff (fanTri P₂ c₂ j.val j.isLt) (fanTri P₁ c₁ j1.val j1.isLt) q ∈
          triHull2D (fanTri P₁ c₁ j1.val j1.isLt) := hMapsTri q hj_mem
      rw [hEqPsiInv j hj_mem, hEqPsi j1 hInvMem]
      exact hPair.2.1 q
    · intro p hp
      obtain ⟨i, hi_mem⟩ := hCov₁ p hp
      let i2 : Fin P₂.length := ⟨i.val, hLen12 ▸ i.isLt⟩
      obtain ⟨hPair, hMapsTri⟩ :=
        hTriAffPair (fanTri P₁ c₁ i.val i.isLt) (fanTri P₂ c₂ i2.val i2.isLt)
          (hStar₁.2.2.2.2.2.2.2 i) (hStar₂.2.2.2.2.2.2.2 i2)
      have hFwdMem : triAff (fanTri P₁ c₁ i.val i.isLt) (fanTri P₂ c₂ i2.val i2.isLt) p ∈
          triHull2D (fanTri P₂ c₂ i2.val i2.isLt) := hMapsTri p hi_mem
      rw [hEqPsi i hi_mem, hEqPsiInv i2 hFwdMem]
      exact hPair.2.1 p
    · intro T hT
      rw [List.mem_ofFn] at hT
      rcases hT with ⟨j, rfl⟩
      let j1 : Fin P₁.length := ⟨j.val, hLen12.symm ▸ j.isLt⟩
      obtain ⟨hPair, hMapsTri⟩ :=
        hTriAffPair (fanTri P₂ c₂ j.val j.isLt) (fanTri P₁ c₁ j1.val j1.isLt)
          (hStar₂.2.2.2.2.2.2.2 j) (hStar₁.2.2.2.2.2.2.2 j1)
      refine ⟨triAff (fanTri P₂ c₂ j.val j.isLt) (fanTri P₁ c₁ j1.val j1.isLt),
        triAff (fanTri P₁ c₁ j1.val j1.isLt) (fanTri P₂ c₂ j.val j.isLt),
        hPair, hEqPsiInv j, ?_⟩
      rintro p ⟨q, hq, rfl⟩
      exact hEqPsi j1 (hMapsTri q hq)
    · refine ⟨hLen12, ?_⟩
      intro i hp2 α ⟨hα0, hα1⟩
      dsimp only
      let T₁ := fanTri P₁ c₁ i.val i.isLt
      let T₂ := fanTri P₂ c₂ i.val hp2
      let p := (1 - α) • (P₁[i.val]'i.isLt) +
        α • (P₁[(i.val + 1) % P₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
      have hp_comb : p = (0 : ℝ) • T₁.1 + (1 - α) • T₁.2.1 + α • T₁.2.2 := by
        simp [p, T₁, fanTri]
      obtain ⟨hb0, hb1, hb2⟩ := hBaryUniq T₁ (hStar₁.2.2.2.2.2.2.2 i) p
        0 (1 - α) α (by ring) hp_comb
      have hp_mem : p ∈ triHull2D T₁ :=
        (hHullBary T₁ (hStar₁.2.2.2.2.2.2.2 i) p).mpr
          ⟨hb0 ▸ le_rfl, hb1 ▸ by linarith, hb2 ▸ hα0⟩
      change Ψ p = _
      rw [hEqPsi i hp_mem, hTriAffEval T₁ T₂ p (hStar₁.2.2.2.2.2.2.2 i), hb0, hb1, hb2]
      simp [T₂, fanTri]

  
  have hS4 : ∀ (K S D : Set (ℝ × ℝ)) (R₀ C₀ Q₀ : List (ℝ × ℝ))
      (tris₁ tris₂ : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
      (ψ ψ_inv φ φ_inv : ℝ × ℝ → ℝ × ℝ),
      IsPATriHomeoFrom2D K S tris₁ ψ_inv ψ →
      IsPATriHomeoFrom2D K D tris₂ φ φ_inv →
      PolyBdryEdgeAffOn R₀ C₀ ψ →
      PolyBdryEdgeAffOn C₀ Q₀ φ →
      ∃ (Φ_s Φ_s_inv : ℝ × ℝ → ℝ × ℝ)
        (domT tgtT : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
        SlabPLHomeoData S R₀ Q₀ D Φ_s Φ_s_inv domT tgtT := by
    intro K S D R₀ C₀ Q₀ tris₁ tris₂ ψ ψ_inv φ φ_inv hPA₁ hPA₂ hBdry₁ hBdry₂
    obtain ⟨hRefDet, hRefDisj, hRefCov, hRefSub⟩ :=
      hClip K tris₁ tris₂ hPA₁.1 hPA₁.2.1 hPA₁.2.2.1 hPA₂.1 hPA₂.2.1 hPA₂.2.2.1
    let refTris := tris₁.flatMap (fun T => tris₂.flatMap (fun U => clipTriPair2D T U))
    have hAffDetScale : ∀ (E : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ)) (a b c : ℝ × ℝ),
        det2D (E b - E a) (E c - E a) =
          det2D (E (1, 0) - E (0, 0)) (E (0, 1) - E (0, 0)) * det2D (b - a) (c - a) := by
      intro E a b c
      have hLin : ∀ x y : ℝ × ℝ, E x - E y = E.linear (x - y) :=
        fun x y => (AffineMap.linear_apply_vsub E x y).symm
      have hDecomp : ∀ u : ℝ × ℝ, E.linear u = u.1 • E.linear (1, 0) + u.2 • E.linear (0, 1) := by
        intro u
        conv_lhs => rw [show u = u.1 • ((1 : ℝ), (0 : ℝ)) + u.2 • ((0 : ℝ), (1 : ℝ)) by ext <;> simp]
        rw [map_add, map_smul, map_smul]
      have he1 : E (1, 0) - E (0, 0) = E.linear (1, 0) := by
        rw [hLin]; congr 1; ext <;> simp
      have he2 : E (0, 1) - E (0, 0) = E.linear (0, 1) := by
        rw [hLin]; congr 1; ext <;> simp
      rw [hLin b a, hLin c a, hDecomp (b - a), hDecomp (c - a), he1, he2]
      unfold det2D
      simp
      ring
    have hMapHull : ∀ (E : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ)) (τ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        triHull2D (mapTri2D E τ) = E '' triHull2D τ := by
      intro E τ
      dsimp only [triHull2D, mapTri2D]
      rw [AffineMap.image_convexHull]
      simp [Set.image_insert_eq, Set.image_singleton]
    have hPush : ∀ (X : Set (ℝ × ℝ)) (trisK : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
        (f f_inv : ℝ × ℝ → ℝ × ℝ),
        IsPATriHomeoFrom2D K X trisK f f_inv →
        (∀ τ ∈ refTris, ∃ T ∈ trisK, triHull2D τ ⊆ triHull2D T) →
        let outT := refTris.map (mapTri2D f)
        (∀ T' ∈ outT, 0 < det2D (T'.2.1 - T'.1) (T'.2.2 - T'.1)) ∧
        (∀ i j : Fin outT.length, i ≠ j →
          Disjoint (interior (triHull2D (outT[i.val]'i.isLt)))
                   (interior (triHull2D (outT[j.val]'j.isLt)))) ∧
        X = (⋃ T' ∈ outT, triHull2D T') ∧
        (∀ τ ∈ refTris, ∃ A B : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ),
          IsOrientedAffInvPair2D A B ∧
          triHull2D (mapTri2D f τ) = A '' triHull2D τ ∧
          Set.EqOn f A (triHull2D τ) ∧
          Set.EqOn f_inv B (triHull2D (mapTri2D f τ))) := by
      intro X trisK f f_inv hPA hSubK outT
      have hLocal : ∀ τ ∈ refTris, ∃ A B : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ),
          IsOrientedAffInvPair2D A B ∧
          mapTri2D f τ = mapTri2D A τ ∧
          triHull2D (mapTri2D f τ) = A '' triHull2D τ ∧
          Set.EqOn f A (triHull2D τ) ∧
          Set.EqOn f_inv B (triHull2D (mapTri2D f τ)) := by
        intro τ hτ
        obtain ⟨T, hT, hτT⟩ := hSubK τ hτ
        obtain ⟨A, B, hPair, hEqF, hEqFinv⟩ := hPA.2.2.2.2.2.2.2 T hT
        have hv1 : τ.1 ∈ triHull2D τ := subset_convexHull ℝ _ (by simp)
        have hv2 : τ.2.1 ∈ triHull2D τ := subset_convexHull ℝ _ (by simp)
        have hv3 : τ.2.2 ∈ triHull2D τ := subset_convexHull ℝ _ (by simp)
        have hMapEq : mapTri2D f τ = mapTri2D A τ := by
          simp only [mapTri2D, hEqF (hτT hv1), hEqF (hτT hv2), hEqF (hτT hv3)]
        have hHullEq : triHull2D (mapTri2D f τ) = A '' triHull2D τ := by
          rw [hMapEq, hMapHull A τ]
        refine ⟨A, B, hPair, hMapEq, hHullEq, hEqF.mono hτT, ?_⟩
        rw [hHullEq]
        exact hEqFinv.mono (Set.image_mono hτT)
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro T' hT'
        rcases List.mem_map.mp hT' with ⟨τ, hτ, rfl⟩
        obtain ⟨A, _, hPair, hMapEq, _, _, _⟩ := hLocal τ hτ
        rw [hMapEq]
        dsimp only [mapTri2D]
        rw [hAffDetScale A τ.1 τ.2.1 τ.2.2]
        exact mul_pos hPair.1 (hRefDet τ hτ)
      · intro i j hij
        have hi_ref : i.val < refTris.length := by simpa [outT] using i.isLt
        have hj_ref : j.val < refTris.length := by simpa [outT] using j.isLt
        have hPullInt : ∀ r : Fin refTris.length,
            ∀ x ∈ interior (triHull2D (mapTri2D f (refTris[r.val]'r.isLt))),
              f_inv x ∈ interior (triHull2D (refTris[r.val]'r.isLt)) := by
          intro r x hx
          let τ := refTris[r.val]'r.isLt
          obtain ⟨A, B, hPair, _, hHullEq, _, hEqFinv⟩ := hLocal τ (List.getElem_mem _)
          have hx_hull : x ∈ triHull2D (mapTri2D f τ) := interior_subset hx
          rw [hEqFinv hx_hull]
          have hOpenPre : IsOpen (A ⁻¹' interior (triHull2D (mapTri2D f τ))) :=
            isOpen_interior.preimage A.continuous_of_finiteDimensional
          have hSubPre : A ⁻¹' interior (triHull2D (mapTri2D f τ)) ⊆ triHull2D τ := by
            intro y hy
            have hAy : A y ∈ A '' triHull2D τ := hHullEq ▸ interior_subset hy
            rcases hAy with ⟨y', hy', hEqA⟩
            have hy_eq : y = y' := by
              calc y = B (A y) := (hPair.2.1 y).symm
                _ = B (A y') := by rw [hEqA]
                _ = y' := hPair.2.1 y'
            rwa [hy_eq]
          refine interior_maximal hSubPre hOpenPre ?_
          change A (B x) ∈ interior (triHull2D (mapTri2D f τ))
          rwa [hPair.2.2 x]
        rw [Set.disjoint_left]
        intro x hxi hxj
        rw [List.getElem_map] at hxi hxj
        exact Set.disjoint_left.mp
          (hRefDisj ⟨i.val, hi_ref⟩ ⟨j.val, hj_ref⟩ (fun h => hij (Fin.ext (Fin.mk.inj h))))
          (hPullInt ⟨i.val, hi_ref⟩ x hxi) (hPullInt ⟨j.val, hj_ref⟩ x hxj)
      · refine Set.Subset.antisymm ?_ ?_
        · intro x hx
          have hqK : f_inv x ∈ K := hPA.2.2.2.2.1 hx
          rw [hRefCov] at hqK
          rcases Set.mem_iUnion₂.mp hqK with ⟨τ, hτ, hq_τ⟩
          obtain ⟨A, _, _, _, hHullEq, hEqF, _⟩ := hLocal τ hτ
          refine Set.mem_biUnion (List.mem_map_of_mem hτ) ?_
          rw [hHullEq]
          refine ⟨f_inv x, hq_τ, ?_⟩
          rw [← hEqF hq_τ, hPA.2.2.2.2.2.2.1 x hx]
        · rintro x hx
          rcases Set.mem_iUnion₂.mp hx with ⟨T', hT', hxT'⟩
          rcases List.mem_map.mp hT' with ⟨τ, hτ, rfl⟩
          obtain ⟨A, _, _, _, hHullEq, hEqF, _⟩ := hLocal τ hτ
          rw [hHullEq] at hxT'
          rcases hxT' with ⟨q, hq_τ, rfl⟩
          rw [← hEqF hq_τ]
          refine hPA.2.2.2.1 ?_
          rw [hRefCov]
          exact Set.mem_biUnion hτ hq_τ
      · intro τ hτ
        obtain ⟨A, B, hPair, _, hHullEq, hEqF, hEqFinv⟩ := hLocal τ hτ
        exact ⟨A, B, hPair, hHullEq, hEqF, hEqFinv⟩
    obtain ⟨hDetDom, hDisjDom, hCovDom, hLocDom⟩ :=
      hPush S tris₁ ψ_inv ψ hPA₁ (fun τ hτ => (hRefSub τ hτ).1)
    obtain ⟨hDetTgt, hDisjTgt, hCovTgt, hLocTgt⟩ :=
      hPush D tris₂ φ φ_inv hPA₂ (fun τ hτ => (hRefSub τ hτ).2)
    let domT := refTris.map (mapTri2D ψ_inv)
    let tgtT := refTris.map (mapTri2D φ)
    let Φ_s : ℝ × ℝ → ℝ × ℝ := fun p => φ (ψ p)
    let Φ_s_inv : ℝ × ℝ → ℝ × ℝ := fun z => ψ_inv (φ_inv z)
    refine ⟨Φ_s, Φ_s_inv, domT, tgtT,
      ?_, hDetDom, hDisjDom, hCovDom, hDetTgt, hDisjTgt, hCovTgt,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨hBdry₁.1.trans hBdry₂.1, ?_⟩
      intro i hq α hα
      have hc : i.val < C₀.length := hBdry₁.1 ▸ i.isLt
      dsimp only [Φ_s]
      rw [hBdry₁.2 i hc α hα]
      exact hBdry₂.2 ⟨i.val, hc⟩ hq α hα
    · intro p hp
      exact hPA₂.2.2.2.1 (hPA₁.2.2.2.2.1 hp)
    · intro z hz
      exact hPA₁.2.2.2.1 (hPA₂.2.2.2.2.1 hz)
    · intro p hp
      dsimp only [Φ_s, Φ_s_inv]
      rw [hPA₂.2.2.2.2.2.1 (ψ p) (hPA₁.2.2.2.2.1 hp), hPA₁.2.2.2.2.2.2.1 p hp]
    · intro z hz
      dsimp only [Φ_s, Φ_s_inv]
      rw [hPA₁.2.2.2.2.2.1 (φ_inv z) (hPA₂.2.2.2.2.1 hz), hPA₂.2.2.2.2.2.2.1 z hz]
    · intro T' hT'
      rcases List.mem_map.mp hT' with ⟨τ, hτ, rfl⟩
      obtain ⟨B_T, A_T, hPair₁, hHullDom, _, hEqPsi⟩ := hLocDom τ hτ
      obtain ⟨F_U, _, _, _, hEqPhi, _⟩ := hLocTgt τ hτ
      refine ⟨F_U.comp A_T, ?_⟩
      intro p hp
      have hp' : p ∈ B_T '' triHull2D τ := hHullDom ▸ hp
      rcases hp' with ⟨q, hq_τ, rfl⟩
      have hψ : ψ (B_T q) = A_T (B_T q) := hEqPsi hp
      have hABq : A_T (B_T q) = q := hPair₁.2.1 q
      change φ (ψ (B_T q)) = F_U (A_T (B_T q))
      rw [hψ, hABq, hEqPhi hq_τ]
    · intro T' hT'
      rcases List.mem_map.mp hT' with ⟨τ, hτ, rfl⟩
      obtain ⟨B_T, _, _, _, hEqPsiInv, _⟩ := hLocDom τ hτ
      obtain ⟨F_U, G_U, hPair₂, hHullTgt, _, hEqPhiInv⟩ := hLocTgt τ hτ
      refine ⟨B_T.comp G_U, ?_⟩
      intro z hz
      have hz' : z ∈ F_U '' triHull2D τ := hHullTgt ▸ hz
      rcases hz' with ⟨q, hq_τ, rfl⟩
      have hφinv : φ_inv (F_U q) = G_U (F_U q) := hEqPhiInv hz
      have hGFq : G_U (F_U q) = q := hPair₂.2.1 q
      change ψ_inv (φ_inv (F_U q)) = B_T (G_U (F_U q))
      rw [hφinv, hGFq, hEqPsiInv hq_τ]

  
  intro hRect hLen hSimpQ hPT
  obtain ⟨hx_lt, hR4, hSimpR, hEdgeR, hDetR⟩ := hRect
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | x_lo ≤ p.1 ∧ p.1 ≤ x_hi ∧ |p.2| ≤ 1}
  let c_S : ℝ × ℝ := ((x_lo + x_hi) / 2, 0)
  let w : ℝ := (x_hi - x_lo) / 2
  have hw_pos : 0 < w := by dsimp [w]; linarith
  have hw_ne : w ≠ 0 := ne_of_gt hw_pos
  let ρ_S : ℝ × ℝ → ℝ := fun v => max (|v.1| / w) (|v.2|)
  have hS_char : S = {p : ℝ × ℝ | ρ_S (p - c_S) ≤ 1} := by
    ext p
    simp only [S, c_S, ρ_S, Set.mem_ofPred_eq, max_le_iff, div_le_one hw_pos]
    constructor
    · rintro ⟨hlo, hhi, hy⟩
      refine ⟨abs_le.mpr ⟨by dsimp [w]; linarith, by dsimp [w]; linarith⟩, by simpa using hy⟩
    · rintro ⟨hx_abs, hy⟩
      rcases abs_le.mp hx_abs with ⟨h1, h2⟩
      refine ⟨by dsimp [w] at h1; linarith, by dsimp [w] at h2; linarith, by simpa using hy⟩
  have hStarS : StarGaugePolyData S c_S R ρ_S := by
    refine ⟨?_, hSimpR, ?_, ?_, ?_, hS_char, ?_, hDetR⟩
    · intro x hx y hy a b ha hb hab
      rcases hx with ⟨hx1a, hx1b, hx2⟩
      rcases hy with ⟨hy1a, hy1b, hy2⟩
      rcases abs_le.mp hx2 with ⟨hx2a, hx2b⟩
      rcases abs_le.mp hy2 with ⟨hy2a, hy2b⟩
      refine ⟨?_, ?_, abs_le.mpr ⟨?_, ?_⟩⟩
      · change x_lo ≤ a * x.1 + b * y.1
        calc x_lo = (a + b) * x_lo := by rw [hab, one_mul]
          _ = a * x_lo + b * x_lo := by ring
          _ ≤ a * x.1 + b * y.1 :=
            add_le_add (mul_le_mul_of_nonneg_left hx1a ha) (mul_le_mul_of_nonneg_left hy1a hb)
      · change a * x.1 + b * y.1 ≤ x_hi
        calc a * x.1 + b * y.1
            ≤ a * x_hi + b * x_hi :=
              add_le_add (mul_le_mul_of_nonneg_left hx1b ha) (mul_le_mul_of_nonneg_left hy1b hb)
          _ = (a + b) * x_hi := by ring
          _ = x_hi := by rw [hab, one_mul]
      · change -1 ≤ a * x.2 + b * y.2; nlinarith
      · change a * x.2 + b * y.2 ≤ 1; nlinarith
    · intro v
      exact le_trans (abs_nonneg v.2) (le_max_right _ _)
    · intro v
      constructor
      · intro hv0
        have h1 : |v.1| / w ≤ 0 := by linarith [le_max_left (|v.1| / w) (|v.2|)]
        have h2 : |v.2| ≤ 0 := by linarith [le_max_right (|v.1| / w) (|v.2|)]
        have hv1_0 : |v.1| = 0 := by
          have hnn : 0 ≤ |v.1| / w := div_nonneg (abs_nonneg v.1) (le_of_lt hw_pos)
          have hdiv0 : |v.1| / w = 0 := le_antisymm h1 hnn
          exact (div_eq_zero_iff.mp hdiv0).resolve_right hw_ne
        have hv2_0 : |v.2| = 0 := le_antisymm h2 (abs_nonneg v.2)
        exact Prod.ext (abs_eq_zero.mp hv1_0) (abs_eq_zero.mp hv2_0)
      · rintro rfl
        simp [ρ_S]
    · intro t ht v
      dsimp only [ρ_S]
      have h1 : |(t • v).1| / w = t * (|v.1| / w) := by
        change |t * v.1| / w = t * (|v.1| / w)
        rw [abs_mul, abs_of_nonneg ht, mul_div_assoc]
      have h2 : |(t • v).2| = t * |v.2| := by
        change |t * v.2| = t * |v.2|
        rw [abs_mul, abs_of_nonneg ht]
      rw [h1, h2, ← mul_max_of_nonneg _ _ ht]
    · rw [hEdgeR]
      ext p
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hpS, hEq⟩
        have hle1 : ρ_S (p - c_S) ≤ 1 := by
          have hpS' : p ∈ {q : ℝ × ℝ | ρ_S (q - c_S) ≤ 1} := hS_char ▸ hpS
          exact hpS'
        have hge1 : 1 ≤ ρ_S (p - c_S) := by
          rcases hEq with hlo | hhi | hy1
          · have hval : |(p - c_S).1| / w = 1 := by
              have hsub : (p - c_S).1 = -w := by dsimp [c_S, w]; linarith
              rw [hsub, abs_neg, abs_of_pos hw_pos, div_self hw_ne]
            linarith [le_max_left (|(p - c_S).1| / w) (|(p - c_S).2|)]
          · have hval : |(p - c_S).1| / w = 1 := by
              have hsub : (p - c_S).1 = w := by dsimp [c_S, w]; linarith
              rw [hsub, abs_of_pos hw_pos, div_self hw_ne]
            linarith [le_max_left (|(p - c_S).1| / w) (|(p - c_S).2|)]
          · have hval : |(p - c_S).2| = 1 := by simpa [c_S] using hy1
            linarith [le_max_right (|(p - c_S).1| / w) (|(p - c_S).2|)]
        exact le_antisymm hle1 hge1
      · intro hρ1
        have hpS : p ∈ S := by
          rw [hS_char]
          exact le_of_eq hρ1
        refine ⟨hpS, ?_⟩
        dsimp only [ρ_S] at hρ1
        rcases max_choice (|(p - c_S).1| / w) (|(p - c_S).2|) with hch | hch
        · rw [hch] at hρ1
          have habs : |p.1 - (x_lo + x_hi) / 2| = w :=
            (div_eq_one_iff_eq hw_ne).mp hρ1
          rcases (abs_eq (le_of_lt hw_pos)).mp habs with hpos | hneg
          · exact Or.inr (Or.inl (by dsimp [w] at hpos; linarith))
          · exact Or.inl (by dsimp [w] at hneg; linarith)
        · rw [hch] at hρ1
          exact Or.inr (Or.inr (by simpa [c_S] using hρ1))
  have hQ4 : 4 ≤ Q.length := by omega
  have hLenRC : R.length = (parabolaPoly Q.length).length := by
    simp [parabolaPoly, hLen]
  obtain ⟨ρ_C, hStarC⟩ := hS2 Q.length hQ4
  obtain ⟨fanPar, Ψ_fan, Ψ_fan_inv, hPA_fan, hBdry_RC⟩ :=
    hS3 S (convexHull ℝ {p | p ∈ parabolaPoly Q.length})
      c_S ((1 : ℝ), (2 : ℝ)) R (parabolaPoly Q.length) ρ_S ρ_C
      hStarS hStarC hLenRC
  obtain ⟨uTris', Φ_par, Φ_par_inv, hPA_par, hBdry_CQ⟩ :=
    hS1 hSimpQ hPT
  exact hS4 (convexHull ℝ {p | p ∈ parabolaPoly Q.length}) S (⋃ t ∈ tris, triHull2D t)
    R (parabolaPoly Q.length) Q fanPar uTris' Ψ_fan Ψ_fan_inv Φ_par Φ_par_inv
    hPA_fan hPA_par hBdry_RC hBdry_CQ


theorem model_slab_polygons_fan_and_chain_edges (A₁_dir A₂_dir : List (ℝ × ℝ))
    (u_a1 u_b1 u_c2 u_d2 : ℝ) :
    IsProperSimpleArc2D A₁_dir →
    IsProperSimpleArc2D A₂_dir →
    0 ≤ u_a1 → u_a1 < 8 →
    u_a1 < u_b1 → u_b1 < u_c2 → u_c2 < u_d2 → u_d2 < u_a1 + 8 →
    (∀ h0 : 0 < A₁_dir.length,
      A₁_dir[0]'h0 = sqPerimParam 1 u_a1 ∧
      A₁_dir[A₁_dir.length - 1]'(Nat.sub_lt h0 Nat.zero_lt_one) = sqPerimParam 1 u_b1) →
    (∀ h0 : 0 < A₂_dir.length,
      A₂_dir[0]'h0 = sqPerimParam 1 u_d2 ∧
      A₂_dir[A₂_dir.length - 1]'(Nat.sub_lt h0 Nat.zero_lt_one) = sqPerimParam 1 u_c2) →
    let k_clean := (bdryParamList u_a1 u_b1).length - 1
    let k_top := (bdryParamList u_b1 u_c2).length - 1
    let k_far := (bdryParamList u_c2 u_d2).length - 1
    let k_bot := (bdryParamList u_d2 (u_a1 + 8)).length - 1
    let n₁ := A₁_dir.length - 1
    let n₂ := A₂_dir.length - 1
    let R_far := slabModelPolyFar k_far n₂
    let R_mid := slabModelPolyMid k_bot n₁ k_top n₂
    let R_clean := slabModelPolyClean k_clean n₁
    let Q_far := slabTargetPolyFar u_c2 u_d2 A₂_dir
    let Q_mid := slabTargetPolyMid u_a1 u_b1 u_c2 u_d2 A₁_dir A₂_dir
    let Q_clean := slabTargetPolyClean u_a1 u_b1 A₁_dir
    RectCenterFanData (-1) (-1 / 2) R_far ∧
    R_far.length = Q_far.length ∧
    RectCenterFanData (-1 / 2) (1 / 2) R_mid ∧
    R_mid.length = Q_mid.length ∧
    RectCenterFanData (1 / 2) 1 R_clean ∧
    R_clean.length = Q_clean.length ∧
    ∀ (Φ_far Φ_mid Φ_clean : ℝ × ℝ → ℝ × ℝ),
      PolyBdryEdgeAffOn R_far Q_far Φ_far →
      PolyBdryEdgeAffOn R_mid Q_mid Φ_mid →
      PolyBdryEdgeAffOn R_clean Q_clean Φ_clean →
      (∀ p ∈ closedSquare2 1, p.1 = -1 / 2 → Φ_far p = Φ_mid p) ∧
      (∀ p ∈ closedSquare2 1, p.1 = 1 / 2 → Φ_mid p = Φ_clean p) ∧
      Φ_far '' polyArcSet2D (vertArc2D (-1 / 2)) = polyArcSet2D A₂_dir ∧
      Φ_mid '' polyArcSet2D (vertArc2D (1 / 2)) = polyArcSet2D A₁_dir ∧
      ∃ (μs νs : List ℝ) (hμ2 : 2 ≤ μs.length) (hlenμν : μs.length = νs.length),
        List.Pairwise (· < ·) μs ∧
        List.Pairwise (· < ·) νs ∧
        μs[0]'(by omega) = -1 / 2 ∧
        μs[μs.length - 1]'(by omega) = 15 / 2 ∧
        νs[νs.length - 1]'(by omega) = νs[0]'(by omega) + 8 ∧
        ∀ (j : ℕ) (hj : j + 1 < μs.length) (α : ℝ),
          α ∈ Set.Icc (0 : ℝ) 1 →
          let s := (1 - α) * (μs[j]'(by omega)) + α * (μs[j + 1]'hj)
          let w := (1 - α) * (νs[j]'(by omega)) + α * (νs[j + 1]'(by omega))
          let p := sqPerimParam 1 s
          (if p.1 ≤ -1 / 2 then Φ_far p else if p.1 ≤ 1 / 2 then Φ_mid p else Φ_clean p) =
            sqPerimParam 1 w :=
by
  have hCalc :
      (∀ s : ℝ,
        sqPerimParam 1 s ∈ closedSquare2 1 ∧
        max (|(sqPerimParam 1 s).1|) (|(sqPerimParam 1 s).2|) = 1) ∧
      (∀ s : ℝ, ∀ k : ℤ, sqPerimParam 1 (s + 8 * (k : ℝ)) = sqPerimParam 1 s) ∧
      (∀ u₀ : ℝ, Set.InjOn (sqPerimParam 1) (Set.Ico u₀ (u₀ + 8))) := by
    let mod8 : ℝ → ℝ := fun s => s - 8 * (Int.floor (s / 8) : ℝ)
    let sqWave : ℝ → ℝ × ℝ := fun u =>
      if u < 2 then (1, -1 + u)
      else if u < 4 then (3 - u, 1)
      else if u < 6 then (-1, 5 - u)
      else (-7 + u, -1)
    have hParam_eq : ∀ s : ℝ, sqPerimParam 1 s = sqWave (mod8 s) := by
      intro s
      have h10 : ¬ ((1 : ℝ) ≤ 0) := by norm_num
      simp only [sqPerimParam, h10, ↓reduceIte, mul_one]
      rfl
    have hMod8_bounds : ∀ s : ℝ, 0 ≤ mod8 s ∧ mod8 s < 8 := by
      intro s
      have h1 : (Int.floor (s / 8) : ℝ) ≤ s / 8 := Int.floor_le (s / 8)
      have h2 : s / 8 < (Int.floor (s / 8) : ℝ) + 1 := Int.lt_floor_add_one (s / 8)
      dsimp only [mod8]
      constructor <;> linarith only [h1, h2]
    have hWave_bdry : ∀ u : ℝ, 0 ≤ u → u < 8 →
        sqWave u ∈ closedSquare2 1 ∧ max (|(sqWave u).1|) (|(sqWave u).2|) = 1 := by
      intro u hu0 hu8
      dsimp only [sqWave, closedSquare2]
      split_ifs with h2 h4 h6
      · have habs : |-1 + u| ≤ 1 := abs_le.mpr ⟨by linarith only [hu0], by linarith only [h2]⟩
        refine ⟨⟨by norm_num, habs⟩, ?_⟩
        rw [abs_one]
        exact max_eq_left habs
      · have habs : |3 - u| ≤ 1 := abs_le.mpr ⟨by linarith only [h4], by linarith only [h2]⟩
        refine ⟨⟨habs, by norm_num⟩, ?_⟩
        rw [abs_one]
        exact max_eq_right habs
      · have habs : |5 - u| ≤ 1 := abs_le.mpr ⟨by linarith only [h6], by linarith only [h4]⟩
        refine ⟨⟨by norm_num, habs⟩, ?_⟩
        rw [show |(-1 : ℝ)| = 1 by norm_num]
        exact max_eq_left habs
      · have habs : |-7 + u| ≤ 1 := abs_le.mpr ⟨by linarith only [h6], by linarith only [hu8]⟩
        refine ⟨⟨habs, by norm_num⟩, ?_⟩
        rw [show |(-1 : ℝ)| = 1 by norm_num]
        exact max_eq_right habs
    have hBdry : ∀ s : ℝ,
        sqPerimParam 1 s ∈ closedSquare2 1 ∧
        max (|(sqPerimParam 1 s).1|) (|(sqPerimParam 1 s).2|) = 1 := by
      intro s
      rw [hParam_eq s]
      exact hWave_bdry (mod8 s) (hMod8_bounds s).1 (hMod8_bounds s).2
    have hPer : ∀ s : ℝ, ∀ k : ℤ, sqPerimParam 1 (s + 8 * (k : ℝ)) = sqPerimParam 1 s := by
      intro s k
      rw [hParam_eq, hParam_eq]
      congr 1
      dsimp only [mod8]
      have hdiv : (s + 8 * (k : ℝ)) / 8 = s / 8 + (k : ℝ) := by ring
      rw [hdiv, Int.floor_add_intCast, Int.cast_add]
      ring
    let inv0 : ℝ × ℝ → ℝ := fun p =>
      if p.1 = 1 ∧ p.2 < 1 then 1 + p.2
      else if p.2 = 1 ∧ -1 < p.1 then 3 - p.1
      else if p.1 = -1 ∧ -1 < p.2 then 5 - p.2
      else 7 + p.1
    have hLeftInv : ∀ u : ℝ, 0 ≤ u → u < 8 → inv0 (sqWave u) = u := by
      intro u hu0 hu8
      by_cases hu2 : u < 2
      · have c1 : -1 + u < 1 := by linarith only [hu2]
        simp only [sqWave, inv0, hu2, c1, and_self, ↓reduceIte]
        ring
      · by_cases hu4 : u < 4
        · have nc1 : ¬ (3 - u = 1 ∧ (1 : ℝ) < 1) := by norm_num
          have c2 : -1 < 3 - u := by linarith only [hu4]
          simp only [sqWave, inv0, hu2, hu4, nc1, c2, and_self, ↓reduceIte]
          ring
        · by_cases hu6 : u < 6
          · have nc1 : ¬ ((-1 : ℝ) = 1 ∧ 5 - u < 1) := by norm_num
            have nc2 : ¬ (5 - u = 1 ∧ -1 < (-1 : ℝ)) := by norm_num
            have c3 : -1 < 5 - u := by linarith only [hu6]
            simp only [sqWave, inv0, hu2, hu4, hu6, nc1, nc2, c3, and_self, ↓reduceIte]
            ring
          · have nc1 : ¬ (-7 + u = 1 ∧ (-1 : ℝ) < 1) := fun h => by linarith only [hu8, h.1]
            have nc2 : ¬ ((-1 : ℝ) = 1 ∧ -1 < -7 + u) := by norm_num
            have nc3 : ¬ (-7 + u = -1 ∧ -1 < (-1 : ℝ)) := by norm_num
            simp only [sqWave, inv0, hu2, hu4, hu6, nc1, nc2, nc3, ↓reduceIte]
            ring
    have hInj : ∀ u₀ : ℝ, Set.InjOn (sqPerimParam 1) (Set.Ico u₀ (u₀ + 8)) := by
      intro u₀ s₁ hs₁ s₂ hs₂ hEq
      rw [hParam_eq s₁, hParam_eq s₂] at hEq
      have hm : mod8 s₁ = mod8 s₂ := by
        rw [← hLeftInv (mod8 s₁) (hMod8_bounds s₁).1 (hMod8_bounds s₁).2,
            ← hLeftInv (mod8 s₂) (hMod8_bounds s₂).1 (hMod8_bounds s₂).2, hEq]
      let k₁ : ℤ := Int.floor (s₁ / 8)
      let k₂ : ℤ := Int.floor (s₂ / 8)
      change s₁ - 8 * (k₁ : ℝ) = s₂ - 8 * (k₂ : ℝ) at hm
      have hdiff : 8 * ((k₁ - k₂ : ℤ) : ℝ) = s₁ - s₂ := by
        push_cast
        linarith only [hm]
      rcases hs₁ with ⟨hs₁_lo, hs₁_hi⟩
      rcases hs₂ with ⟨hs₂_lo, hs₂_hi⟩
      have hlt_lo : (-1 : ℝ) < ((k₁ - k₂ : ℤ) : ℝ) := by linarith only [hdiff, hs₁_lo, hs₂_hi]
      have hlt_hi : ((k₁ - k₂ : ℤ) : ℝ) < (1 : ℝ) := by linarith only [hdiff, hs₁_hi, hs₂_lo]
      have hk_lo : (-1 : ℤ) < k₁ - k₂ := by exact_mod_cast hlt_lo
      have hk_hi : k₁ - k₂ < (1 : ℤ) := by exact_mod_cast hlt_hi
      have hk_eq : k₁ = k₂ := by omega
      have hk_eq_r : (k₁ : ℝ) = (k₂ : ℝ) := by rw [hk_eq]
      linarith only [hm, hk_eq_r]
    exact ⟨hBdry, hPer, hInj⟩

  have hChain :
      (∀ L : List (ℝ × ℝ), IsSimpleChain2D L →
        IsSimpleChain2D L.reverse ∧ polyArcSet2D L.reverse = polyArcSet2D L) ∧
      (∀ L₁ L₂ : List (ℝ × ℝ),
        IsSimpleChain2D L₁ → IsSimpleChain2D L₂ →
        (∀ (h₁ : 0 < L₁.length) (h₂ : 0 < L₂.length),
          L₁[L₁.length - 1]'(Nat.sub_lt h₁ Nat.zero_lt_one) = L₂[0]'h₂ ∧
          L₁[0]'h₁ ≠ L₂[L₂.length - 1]'(Nat.sub_lt h₂ Nat.zero_lt_one) ∧
          polyArcSet2D L₁ ∩ polyArcSet2D L₂ ⊆ {L₂[0]'h₂}) →
        (L₁.dropLast ++ L₂).length = L₁.length + L₂.length - 1 ∧
        IsSimpleChain2D (L₁.dropLast ++ L₂) ∧
        (∀ (h₁ : 0 < L₁.length) (h₂ : 0 < L₂.length) (h : 0 < (L₁.dropLast ++ L₂).length),
          (L₁.dropLast ++ L₂)[0]'h = L₁[0]'h₁ ∧
          (L₁.dropLast ++ L₂)[(L₁.dropLast ++ L₂).length - 1]'(Nat.sub_lt h Nat.zero_lt_one) =
            L₂[L₂.length - 1]'(Nat.sub_lt h₂ Nat.zero_lt_one)) ∧
        polyArcSet2D (L₁.dropLast ++ L₂) = polyArcSet2D L₁ ∪ polyArcSet2D L₂) ∧
      (∀ L₁ L₂ : List (ℝ × ℝ),
        3 ≤ L₁.length → IsSimpleChain2D L₁ → IsSimpleChain2D L₂ →
        (∀ (h₁ : 0 < L₁.length) (h₂ : 0 < L₂.length),
          L₁[L₁.length - 1]'(Nat.sub_lt h₁ Nat.zero_lt_one) = L₂[0]'h₂ ∧
          L₂[L₂.length - 1]'(Nat.sub_lt h₂ Nat.zero_lt_one) = L₁[0]'h₁ ∧
          polyArcSet2D L₁ ∩ polyArcSet2D L₂ ⊆ {L₁[0]'h₁, L₂[0]'h₂}) →
        IsSimplePoly2D (L₁.dropLast ++ L₂.dropLast) ∧
        polyEdgeSet2D (L₁.dropLast ++ L₂.dropLast) = polyArcSet2D L₁ ∪ polyArcSet2D L₂) := by
    have hGetEq : ∀ (L : List (ℝ × ℝ)) (a b : ℕ) (ha : a < L.length) (hb : b < L.length),
        a = b → L[a]'ha = L[b]'hb := by
      intro L a b ha hb hab
      simp [hab]
    have hVertMemChain : ∀ (L : List (ℝ × ℝ)), 2 ≤ L.length →
        ∀ (k : ℕ) (hk : k < L.length), L[k]'hk ∈ polyArcSet2D L := by
      intro L hL2 k hk
      unfold polyArcSet2D
      rw [Set.mem_iUnion]
      by_cases hk_lt : k < L.length - 1
      · refine ⟨⟨k, hk_lt⟩, ?_⟩
        exact left_mem_segment ℝ _ _
      · refine ⟨⟨L.length - 2, by omega⟩, ?_⟩
        rw [hGetEq L k (L.length - 2 + 1) hk (by omega) (by omega)]
        exact right_mem_segment ℝ _ _
    have hEndUniq : ∀ (L : List (ℝ × ℝ)), IsSimpleChain2D L →
        ∀ (h0 : 0 < L.length) (i : Fin (L.length - 1)),
          (L[0]'h0 ∈ segment ℝ (L[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)))
              (L[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt)) → i.val = 0) ∧
          (L[L.length - 1]'(Nat.sub_lt h0 Nat.zero_lt_one) ∈
              segment ℝ (L[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)))
                (L[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt)) → i.val = L.length - 2) := by
      intro L hL h0 i
      have hL2 : 2 ≤ L.length := hL.1
      constructor
      · intro hMem
        by_cases hi0 : i.val = 0
        · exact hi0
        · by_cases hi1 : i.val = 1
          · exfalso
            let k : Fin (L.length - 2) := ⟨0, by omega⟩
            have hMem0 : L[0]'h0 ∈ segment ℝ (L[k.val]'(by dsimp [k]; omega))
                (L[k.val + 1]'(by dsimp [k]; omega)) := left_mem_segment ℝ _ _
            have hSegEq : segment ℝ (L[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)))
                (L[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt)) =
                segment ℝ (L[k.val + 1]'(by dsimp [k]; omega))
                  (L[k.val + 2]'(by dsimp [k]; omega)) := by
              rw [hGetEq L i.val (k.val + 1) _ _ (by dsimp [k]; omega),
                  hGetEq L (i.val + 1) (k.val + 2) _ _ (by dsimp [k]; omega)]
            rw [hSegEq] at hMem
            have hSing := hL.2.2.1 k ⟨hMem0, hMem⟩
            rw [Set.mem_singleton_iff] at hSing
            have hIdx := (hL.2.1.getElem_inj_iff (hi := h0) (hj := _)).mp hSing
            dsimp [k] at hIdx
            omega
          · exfalso
            let i₀ : Fin (L.length - 1) := ⟨0, by omega⟩
            have hDisj := hL.2.2.2 i₀ i (by dsimp [i₀]; omega)
              (by dsimp [i₀]; omega) (by dsimp [i₀]; omega)
            have hMem0 : L[0]'h0 ∈ segment ℝ (L[i₀.val]'(by dsimp [i₀]; omega))
                (L[i₀.val + 1]'(by dsimp [i₀]; omega)) := left_mem_segment ℝ _ _
            exact Set.disjoint_left.mp hDisj hMem0 hMem
      · intro hMem
        by_cases hiL : i.val = L.length - 2
        · exact hiL
        · have hMemLast : L[L.length - 1]'(Nat.sub_lt h0 Nat.zero_lt_one) ∈
              segment ℝ (L[L.length - 2]'(by omega)) (L[L.length - 2 + 1]'(by omega)) := by
            rw [hGetEq L (L.length - 1) (L.length - 2 + 1) _ _ (by omega)]
            exact right_mem_segment ℝ _ _
          by_cases hiPrev : i.val + 1 = L.length - 2
          · exfalso
            let k : Fin (L.length - 2) := ⟨i.val, by omega⟩
            have hSeg2 : segment ℝ (L[k.val + 1]'(by dsimp [k]; omega))
                (L[k.val + 2]'(by dsimp [k]; omega)) =
                segment ℝ (L[L.length - 2]'(by omega)) (L[L.length - 2 + 1]'(by omega)) := by
              rw [hGetEq L (k.val + 1) (L.length - 2) _ _ (by dsimp [k]; omega),
                  hGetEq L (k.val + 2) (L.length - 2 + 1) _ _ (by dsimp [k]; omega)]
            have hSing := hL.2.2.1 k ⟨hMem, by rw [hSeg2]; exact hMemLast⟩
            rw [Set.mem_singleton_iff] at hSing
            have hIdx := (hL.2.1.getElem_inj_iff (hi := _) (hj := _)).mp hSing
            dsimp [k] at hIdx
            omega
          · exfalso
            let iL : Fin (L.length - 1) := ⟨L.length - 2, by omega⟩
            have hDisj := hL.2.2.2 i iL hiL hiPrev (by dsimp [iL]; omega)
            exact Set.disjoint_left.mp hDisj hMem hMemLast
    refine ⟨?_, ?_, ?_⟩
    · intro L hL
      have hL2 : 2 ≤ L.length := hL.1
      have hLenRev : L.reverse.length = L.length := List.length_reverse
      have hRevPair : ∀ (k : ℕ) (hk : k < L.reverse.length - 1),
          L.reverse[k]'(Nat.lt_of_lt_of_le hk (Nat.sub_le _ _)) =
            L[(L.length - 2 - k) + 1]'(by omega) ∧
          L.reverse[k + 1]'(Nat.add_lt_of_lt_sub hk) =
            L[L.length - 2 - k]'(by omega) := by
        intro k hk
        constructor
        · rw [List.getElem_reverse]
          exact hGetEq L (L.length - 1 - k) ((L.length - 2 - k) + 1) _ _ (by omega)
        · rw [List.getElem_reverse]
          exact hGetEq L (L.length - 1 - (k + 1)) (L.length - 2 - k) _ _ (by omega)
      have hRevSeg : ∀ (k : ℕ) (hk : k < L.reverse.length - 1),
          segment ℝ (L.reverse[k]'(Nat.lt_of_lt_of_le hk (Nat.sub_le _ _)))
            (L.reverse[k + 1]'(Nat.add_lt_of_lt_sub hk)) =
          segment ℝ (L[L.length - 2 - k]'(by omega))
            (L[(L.length - 2 - k) + 1]'(by omega)) := by
        intro k hk
        obtain ⟨hA, hB⟩ := hRevPair k hk
        rw [hA, hB, segment_symm ℝ]
      have hArcEq : polyArcSet2D L.reverse = polyArcSet2D L := by
        ext p
        simp only [polyArcSet2D, Set.mem_iUnion]
        constructor
        · rintro ⟨i, hp⟩
          rw [hRevSeg i.val i.isLt] at hp
          exact ⟨⟨L.length - 2 - i.val, by omega⟩, hp⟩
        · rintro ⟨j, hp⟩
          let i : Fin (L.reverse.length - 1) := ⟨L.length - 2 - j.val, by omega⟩
          refine ⟨i, ?_⟩
          rw [hRevSeg i.val i.isLt]
          have hSegEq : segment ℝ (L[L.length - 2 - i.val]'(by omega))
              (L[(L.length - 2 - i.val) + 1]'(by omega)) =
              segment ℝ (L[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)))
                (L[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt)) := by
            rw [hGetEq L (L.length - 2 - i.val) j.val _ _ (by dsimp [i]; omega),
                hGetEq L ((L.length - 2 - i.val) + 1) (j.val + 1) _ _ (by dsimp [i]; omega)]
          rwa [hSegEq]
      refine ⟨⟨by omega, List.nodup_reverse.mpr hL.2.1, ?_, ?_⟩, hArcEq⟩
      · intro i
        let k : Fin (L.length - 2) := ⟨L.length - 3 - i.val, by omega⟩
        have h1 : segment ℝ (L.reverse[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)))
            (L.reverse[i.val + 1]'(by omega)) =
            segment ℝ (L[k.val + 1]'(by dsimp [k]; omega))
              (L[k.val + 2]'(by dsimp [k]; omega)) := by
          rw [hRevSeg i.val (by omega)]
          rw [hGetEq L (L.length - 2 - i.val) (k.val + 1) _ _ (by dsimp [k]; omega),
              hGetEq L ((L.length - 2 - i.val) + 1) (k.val + 2) _ _ (by dsimp [k]; omega)]
        have h2 : segment ℝ
            (L.reverse[i.val + 1]'(by omega))
            (L.reverse[i.val + 2]'(Nat.add_lt_of_lt_sub i.isLt)) =
            segment ℝ (L[k.val]'(by dsimp [k]; omega))
              (L[k.val + 1]'(by dsimp [k]; omega)) := by
          rw [hRevSeg (i.val + 1) (by omega)]
          rw [hGetEq L (L.length - 2 - (i.val + 1)) k.val _ _ (by dsimp [k]; omega),
              hGetEq L ((L.length - 2 - (i.val + 1)) + 1) (k.val + 1) _ _ (by dsimp [k]; omega)]
        have hMid : L.reverse[i.val + 1]'(by omega) =
            L[k.val + 1]'(by dsimp [k]; omega) := by
          rw [List.getElem_reverse]
          exact hGetEq L (L.length - 1 - (i.val + 1)) (k.val + 1) _ _ (by dsimp [k]; omega)
        rw [h1, h2, hMid, Set.inter_comm]
        exact hL.2.2.1 k
      · intro i j hij hij1 hji1
        let i' : Fin (L.length - 1) := ⟨L.length - 2 - i.val, by omega⟩
        let j' : Fin (L.length - 1) := ⟨L.length - 2 - j.val, by omega⟩
        rw [hRevSeg i.val i.isLt, hRevSeg j.val j.isLt]
        exact hL.2.2.2 i' j' (by dsimp [i', j']; omega)
          (by dsimp [i', j']; omega) (by dsimp [i', j']; omega)
    · intro L₁ L₂ hChain₁ hChain₂ hGlue
      have hN1 : 2 ≤ L₁.length := hChain₁.1
      have hN2 : 2 ≤ L₂.length := hChain₂.1
      have h₁ : 0 < L₁.length := by omega
      have h₂ : 0 < L₂.length := by omega
      obtain ⟨hJoin, _, hInterSub⟩ := hGlue h₁ h₂
      let n₁ : ℕ := L₁.length - 1
      let n₂ : ℕ := L₂.length - 1
      let C : List (ℝ × ℝ) := L₁.dropLast ++ L₂
      have hLenDL1 : L₁.dropLast.length = n₁ := List.length_dropLast
      have hLenC : C.length = L₁.length + L₂.length - 1 := by
        dsimp [C]
        rw [List.length_append, List.length_dropLast]
        omega
      have hGetLeft : ∀ (k : ℕ) (hk : k < C.length) (hkl : k < n₁),
          C[k]'hk = L₁[k]'(by omega) := by
        intro k hk hkl
        dsimp [C]
        rw [List.getElem_append_left (by rw [hLenDL1]; exact hkl), List.getElem_dropLast]
      have hGetRight : ∀ (k : ℕ) (hk : k < C.length) (hkr : n₁ ≤ k),
          C[k]'hk = L₂[k - n₁]'(by omega) := by
        intro k hk hkr
        dsimp [C]
        rw [List.getElem_append_right (by rw [hLenDL1]; exact hkr)]
        exact hGetEq L₂ (k - L₁.dropLast.length) (k - n₁) _ _ (by rw [hLenDL1])
      have hPairLeft : ∀ (k : ℕ) (hk : k < C.length - 1) (hkl : k < n₁),
          C[k]'(Nat.lt_of_lt_of_le hk (Nat.sub_le _ _)) = L₁[k]'(by omega) ∧
          C[k + 1]'(Nat.add_lt_of_lt_sub hk) = L₁[k + 1]'(by omega) := by
        intro k hk hkl
        refine ⟨hGetLeft k _ hkl, ?_⟩
        by_cases hk1 : k + 1 < n₁
        · exact hGetLeft (k + 1) _ hk1
        · rw [hGetRight (k + 1) _ (by omega)]
          have h0eq : L₂[(k + 1) - n₁]'(by omega) = L₂[0]'h₂ :=
            hGetEq L₂ ((k + 1) - n₁) 0 _ h₂ (by omega)
          have hLeq : L₁[L₁.length - 1]'(Nat.sub_lt h₁ Nat.zero_lt_one) = L₁[k + 1]'(by omega) :=
            hGetEq L₁ (L₁.length - 1) (k + 1) _ _ (by omega)
          exact h0eq.trans (hJoin.symm.trans hLeq)
      have hPairRight : ∀ (k : ℕ) (hk : k < C.length - 1) (hkr : n₁ ≤ k),
          C[k]'(Nat.lt_of_lt_of_le hk (Nat.sub_le _ _)) = L₂[k - n₁]'(by omega) ∧
          C[k + 1]'(Nat.add_lt_of_lt_sub hk) = L₂[(k - n₁) + 1]'(by omega) := by
        intro k hk hkr
        refine ⟨hGetRight k _ hkr, ?_⟩
        rw [hGetRight (k + 1) _ (by omega)]
        exact hGetEq L₂ ((k + 1) - n₁) ((k - n₁) + 1) _ _ (by omega)
      have hOuterEnds : ∀ (h₁' : 0 < L₁.length) (h₂' : 0 < L₂.length) (h : 0 < C.length),
          C[0]'h = L₁[0]'h₁' ∧
          C[C.length - 1]'(Nat.sub_lt h Nat.zero_lt_one) =
            L₂[L₂.length - 1]'(Nat.sub_lt h₂' Nat.zero_lt_one) := by
        intro h₁' h₂' h
        refine ⟨hGetLeft 0 h (by omega), ?_⟩
        rw [hGetRight (C.length - 1) _ (by omega)]
        exact hGetEq L₂ ((C.length - 1) - n₁) (L₂.length - 1) _ _ (by omega)
      have hArcUnion : polyArcSet2D C = polyArcSet2D L₁ ∪ polyArcSet2D L₂ := by
        ext p
        simp only [polyArcSet2D, Set.mem_iUnion, Set.mem_union]
        constructor
        · rintro ⟨k, hp⟩
          by_cases hkl : k.val < n₁
          · left
            obtain ⟨hA, hB⟩ := hPairLeft k.val k.isLt hkl
            rw [hA, hB] at hp
            exact ⟨⟨k.val, hkl⟩, hp⟩
          · right
            obtain ⟨hA, hB⟩ := hPairRight k.val k.isLt (Nat.le_of_not_lt hkl)
            rw [hA, hB] at hp
            exact ⟨⟨k.val - n₁, by omega⟩, hp⟩
        · rintro (⟨i, hp⟩ | ⟨j, hp⟩)
          · let k : Fin (C.length - 1) := ⟨i.val, by omega⟩
            obtain ⟨hA, hB⟩ := hPairLeft k.val k.isLt i.isLt
            exact ⟨k, by rwa [hA, hB]⟩
          · let k : Fin (C.length - 1) := ⟨n₁ + j.val, by omega⟩
            obtain ⟨hA, hB⟩ := hPairRight k.val k.isLt (by dsimp [k]; omega)
            refine ⟨k, ?_⟩
            rw [hA, hB]
            have hSegEq : segment ℝ (L₂[(n₁ + j.val) - n₁]'(by omega))
                (L₂[((n₁ + j.val) - n₁) + 1]'(by omega)) =
                segment ℝ (L₂[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)))
                  (L₂[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt)) := by
              rw [hGetEq L₂ ((n₁ + j.val) - n₁) j.val _ _ (by omega),
                  hGetEq L₂ (((n₁ + j.val) - n₁) + 1) (j.val + 1) _ _ (by omega)]
            rwa [hSegEq]
      have hNodupC : C.Nodup := by
        dsimp [C]
        refine List.nodup_append.mpr ⟨?_, hChain₂.2.1, ?_⟩
        · rw [List.dropLast_eq_take]
          exact hChain₁.2.1.sublist (List.take_sublist _ _)
        · intro a ha b hb hab
          rcases List.mem_iff_getElem.mp ha with ⟨i, hi, rfl⟩
          rcases List.mem_iff_getElem.mp hb with ⟨j, hj, rfl⟩
          rw [List.getElem_dropLast] at hab
          have hi_lt : i < n₁ := by rwa [hLenDL1] at hi
          have hMem1 : L₁[i]'(by omega) ∈ polyArcSet2D L₁ := hVertMemChain L₁ hN1 i (by omega)
          have hMem2 : L₂[j]'hj ∈ polyArcSet2D L₂ := hVertMemChain L₂ hN2 j hj
          have hInSing : L₁[i]'(by omega) ∈ ({L₂[0]'h₂} : Set (ℝ × ℝ)) :=
            hInterSub ⟨hMem1, hab.symm ▸ hMem2⟩
          rw [Set.mem_singleton_iff, ← hJoin] at hInSing
          have hIdx := (hChain₁.2.1.getElem_inj_iff (hi := _) (hj := _)).mp hInSing
          omega
      have hCrossDisjOpen : ∀ (i : Fin n₁) (j : Fin n₂),
          i.val + 1 ≠ n₁ + j.val →
          Disjoint
            (segment ℝ (L₁[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)))
              (L₁[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt)))
            (segment ℝ (L₂[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)))
              (L₂[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt))) := by
        intro i j hne
        rw [Set.disjoint_left]
        intro z hz1 hz2
        have hzArc1 : z ∈ polyArcSet2D L₁ := by
          unfold polyArcSet2D; rw [Set.mem_iUnion]; exact ⟨i, hz1⟩
        have hzArc2 : z ∈ polyArcSet2D L₂ := by
          unfold polyArcSet2D; rw [Set.mem_iUnion]; exact ⟨j, hz2⟩
        have hzEq : z = L₂[0]'h₂ := Set.mem_singleton_iff.mp (hInterSub ⟨hzArc1, hzArc2⟩)
        have hi_eq : i.val = L₁.length - 2 :=
          (hEndUniq L₁ hChain₁ h₁ i).2 (by rwa [hJoin, ← hzEq])
        have hj_eq : j.val = 0 :=
          (hEndUniq L₂ hChain₂ h₂ j).1 (by rwa [← hzEq])
        omega
      have hChainC : IsSimpleChain2D C := by
        refine ⟨by omega, hNodupC, ?_, ?_⟩
        · intro k
          by_cases hk1 : k.val + 1 < n₁
          · obtain ⟨hA0, hA1⟩ := hPairLeft k.val (by omega) (by omega)
            obtain ⟨_, hA2⟩ := hPairLeft (k.val + 1) (by omega) hk1
            rw [hA0, hA1, hA2]
            exact hChain₁.2.2.1 ⟨k.val, by omega⟩
          · by_cases hk_eq : k.val + 1 = n₁
            · obtain ⟨hA0, hA1⟩ := hPairLeft k.val (by omega) (by omega)
              obtain ⟨hB1, hB2⟩ := hPairRight (k.val + 1) (by omega) (by omega)
              intro z ⟨hz1, hz2⟩
              rw [hA0, hA1] at hz1
              rw [hB1, hB2] at hz2
              have hzArc1 : z ∈ polyArcSet2D L₁ := by
                unfold polyArcSet2D; rw [Set.mem_iUnion]; exact ⟨⟨k.val, by omega⟩, hz1⟩
              have hzArc2 : z ∈ polyArcSet2D L₂ := by
                unfold polyArcSet2D; rw [Set.mem_iUnion]
                exact ⟨⟨(k.val + 1) - n₁, by omega⟩, hz2⟩
              have hzSing := hInterSub ⟨hzArc1, hzArc2⟩
              have hMidEq : C[k.val + 1]'(by omega) = L₂[0]'h₂ := by
                rw [hB1]
                exact hGetEq L₂ ((k.val + 1) - n₁) 0 _ h₂ (by omega)
              rwa [hMidEq]
            · have hkr : n₁ ≤ k.val := by omega
              obtain ⟨hB0, hB1⟩ := hPairRight k.val (by omega) hkr
              obtain ⟨_, hB2⟩ := hPairRight (k.val + 1) (by omega) (by omega)
              have hC2 : C[k.val + 2]'(Nat.add_lt_of_lt_sub k.isLt) =
                  L₂[(k.val - n₁) + 2]'(by omega) :=
                hB2.trans (hGetEq L₂ (((k.val + 1) - n₁) + 1) ((k.val - n₁) + 2) _ _ (by omega))
              rw [hB0, hB1, hC2]
              exact hChain₂.2.2.1 ⟨k.val - n₁, by omega⟩
        · intro u v huv huv1 hvu1
          by_cases hu : u.val < n₁ <;> by_cases hv : v.val < n₁
          · obtain ⟨hu0, hu1⟩ := hPairLeft u.val u.isLt hu
            obtain ⟨hv0, hv1⟩ := hPairLeft v.val v.isLt hv
            rw [hu0, hu1, hv0, hv1]
            exact hChain₁.2.2.2 ⟨u.val, hu⟩ ⟨v.val, hv⟩ huv huv1 hvu1
          · obtain ⟨hu0, hu1⟩ := hPairLeft u.val u.isLt hu
            obtain ⟨hv0, hv1⟩ := hPairRight v.val v.isLt (Nat.le_of_not_lt hv)
            rw [hu0, hu1, hv0, hv1]
            exact hCrossDisjOpen ⟨u.val, hu⟩ ⟨v.val - n₁, by omega⟩ (by dsimp [n₁]; omega)
          · obtain ⟨hu0, hu1⟩ := hPairRight u.val u.isLt (Nat.le_of_not_lt hu)
            obtain ⟨hv0, hv1⟩ := hPairLeft v.val v.isLt hv
            rw [hu0, hu1, hv0, hv1]
            exact (hCrossDisjOpen ⟨v.val, hv⟩ ⟨u.val - n₁, by omega⟩ (by dsimp [n₁]; omega)).symm
          · obtain ⟨hu0, hu1⟩ := hPairRight u.val u.isLt (Nat.le_of_not_lt hu)
            obtain ⟨hv0, hv1⟩ := hPairRight v.val v.isLt (Nat.le_of_not_lt hv)
            rw [hu0, hu1, hv0, hv1]
            exact hChain₂.2.2.2 ⟨u.val - n₁, by omega⟩ ⟨v.val - n₁, by omega⟩
              (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
      exact ⟨hLenC, hChainC, hOuterEnds, hArcUnion⟩
    · intro L₁ L₂ hLen₁ hChain₁ hChain₂ hGlue
      have hN2 : 2 ≤ L₂.length := hChain₂.1
      have h₁ : 0 < L₁.length := by omega
      have h₂ : 0 < L₂.length := by omega
      obtain ⟨hJoin₁, hJoin₂, hInterSub⟩ := hGlue h₁ h₂
      let n₁ : ℕ := L₁.length - 1
      let n₂ : ℕ := L₂.length - 1
      let Q : List (ℝ × ℝ) := L₁.dropLast ++ L₂.dropLast
      let M : ℕ := Q.length
      have hLenDL1 : L₁.dropLast.length = n₁ := List.length_dropLast
      have hLenDL2 : L₂.dropLast.length = n₂ := List.length_dropLast
      have hLenQ : M = n₁ + n₂ := by
        dsimp [M, Q]
        rw [List.length_append, hLenDL1, hLenDL2]
      have hM3 : 3 ≤ M := by omega
      have hQLeft : ∀ (k : ℕ) (hk : k < M) (hkl : k < n₁),
          Q[k]'hk = L₁[k]'(by omega) := by
        intro k hk hkl
        dsimp [Q]
        rw [List.getElem_append_left (by rw [hLenDL1]; exact hkl), List.getElem_dropLast]
      have hQRight : ∀ (k : ℕ) (hk : k < M) (hkr : n₁ ≤ k),
          Q[k]'hk = L₂[k - n₁]'(by omega) := by
        intro k hk hkr
        dsimp [Q]
        rw [List.getElem_append_right (by rw [hLenDL1]; exact hkr), List.getElem_dropLast]
        exact hGetEq L₂ (k - L₁.dropLast.length) (k - n₁) _ _ (by rw [hLenDL1])
      have hCycLeft : ∀ (k : ℕ) (hk : k < M) (hkl : k < n₁),
          Q[k]'hk = L₁[k]'(by omega) ∧
          Q[(k + 1) % M]'(Nat.mod_lt _ (by omega)) = L₁[k + 1]'(by omega) := by
        intro k hk hkl
        refine ⟨hQLeft k hk hkl, ?_⟩
        have hMod : (k + 1) % M = k + 1 := Nat.mod_eq_of_lt (by omega)
        have hModGet : Q[(k + 1) % M]'(Nat.mod_lt _ (by omega)) = Q[k + 1]'(by omega) :=
          hGetEq Q ((k + 1) % M) (k + 1) _ _ hMod
        rw [hModGet]
        by_cases hk1 : k + 1 < n₁
        · exact hQLeft (k + 1) _ hk1
        · rw [hQRight (k + 1) _ (by omega)]
          have h0eq : L₂[(k + 1) - n₁]'(by omega) = L₂[0]'h₂ :=
            hGetEq L₂ ((k + 1) - n₁) 0 _ h₂ (by omega)
          have hLeq : L₁[L₁.length - 1]'(Nat.sub_lt h₁ Nat.zero_lt_one) = L₁[k + 1]'(by omega) :=
            hGetEq L₁ (L₁.length - 1) (k + 1) _ _ (by omega)
          exact h0eq.trans (hJoin₁.symm.trans hLeq)
      have hCycRight : ∀ (k : ℕ) (hk : k < M) (hkr : n₁ ≤ k),
          Q[k]'hk = L₂[k - n₁]'(by omega) ∧
          Q[(k + 1) % M]'(Nat.mod_lt _ (by omega)) = L₂[(k - n₁) + 1]'(by omega) := by
        intro k hk hkr
        refine ⟨hQRight k hk hkr, ?_⟩
        by_cases hk1 : k + 1 < M
        · have hMod : (k + 1) % M = k + 1 := Nat.mod_eq_of_lt hk1
          rw [hGetEq Q ((k + 1) % M) (k + 1) _ hk1 hMod, hQRight (k + 1) hk1 (by omega)]
          exact hGetEq L₂ ((k + 1) - n₁) ((k - n₁) + 1) _ _ (by omega)
        · have hkM : k + 1 = M := by omega
          have hMod0 : (k + 1) % M = 0 := by rw [hkM, Nat.mod_self]
          rw [hGetEq Q ((k + 1) % M) 0 _ (by omega) hMod0, hQLeft 0 (by omega) (by omega)]
          have hLeq : L₂[L₂.length - 1]'(Nat.sub_lt h₂ Nat.zero_lt_one) =
              L₂[(k - n₁) + 1]'(by omega) :=
            hGetEq L₂ (L₂.length - 1) ((k - n₁) + 1) _ _ (by omega)
          exact hJoin₂.symm.trans hLeq
      have hEdgeUnion : polyEdgeSet2D Q = polyArcSet2D L₁ ∪ polyArcSet2D L₂ := by
        ext p
        simp only [polyEdgeSet2D, polyArcSet2D, Set.mem_iUnion, Set.mem_union]
        constructor
        · rintro ⟨k, hp⟩
          by_cases hkl : k.val < n₁
          · left
            obtain ⟨hA, hB⟩ := hCycLeft k.val k.isLt hkl
            rw [hA, hB] at hp
            exact ⟨⟨k.val, hkl⟩, hp⟩
          · right
            obtain ⟨hA, hB⟩ := hCycRight k.val k.isLt (Nat.le_of_not_lt hkl)
            rw [hA, hB] at hp
            exact ⟨⟨k.val - n₁, by omega⟩, hp⟩
        · rintro (⟨i, hp⟩ | ⟨j, hp⟩)
          · let k : Fin M := ⟨i.val, by omega⟩
            obtain ⟨hA, hB⟩ := hCycLeft k.val k.isLt i.isLt
            exact ⟨k, by rwa [hA, hB]⟩
          · let k : Fin M := ⟨n₁ + j.val, by omega⟩
            obtain ⟨hA, hB⟩ := hCycRight k.val k.isLt (by dsimp [k]; omega)
            refine ⟨k, ?_⟩
            rw [hA, hB]
            have hSegEq : segment ℝ (L₂[(n₁ + j.val) - n₁]'(by omega))
                (L₂[((n₁ + j.val) - n₁) + 1]'(by omega)) =
                segment ℝ (L₂[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)))
                  (L₂[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt)) := by
              rw [hGetEq L₂ ((n₁ + j.val) - n₁) j.val _ _ (by omega),
                  hGetEq L₂ (((n₁ + j.val) - n₁) + 1) (j.val + 1) _ _ (by omega)]
            rwa [hSegEq]
      have hCrossDisjClosed : ∀ (u v : Fin M),
          u.val < n₁ → n₁ ≤ v.val →
          (u.val + 1) % M ≠ v.val → (v.val + 1) % M ≠ u.val →
          Disjoint
            (segment ℝ (Q[u.val]'u.isLt)
              (Q[(u.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt u.isLt))))
            (segment ℝ (Q[v.val]'v.isLt)
              (Q[(v.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt v.isLt)))) := by
        intro u v hu hv huv1 hvu1
        obtain ⟨hu0, hu1⟩ := hCycLeft u.val u.isLt hu
        obtain ⟨hv0, hv1⟩ := hCycRight v.val v.isLt hv
        rw [hu0, hu1, hv0, hv1, Set.disjoint_left]
        intro z hz1 hz2
        have hzArc1 : z ∈ polyArcSet2D L₁ := by
          unfold polyArcSet2D; rw [Set.mem_iUnion]; exact ⟨⟨u.val, hu⟩, hz1⟩
        have hzArc2 : z ∈ polyArcSet2D L₂ := by
          unfold polyArcSet2D; rw [Set.mem_iUnion]; exact ⟨⟨v.val - n₁, by omega⟩, hz2⟩
        rcases hInterSub ⟨hzArc1, hzArc2⟩ with rfl | hz_q
        · have hu_eq : u.val = 0 := (hEndUniq L₁ hChain₁ h₁ ⟨u.val, hu⟩).1 hz1
          have hv_eq : v.val - n₁ = L₂.length - 2 :=
            (hEndUniq L₂ hChain₂ h₂ ⟨v.val - n₁, by omega⟩).2 (by rwa [hJoin₂])
          have hvM : v.val + 1 = M := by omega
          have hMod0 : (v.val + 1) % M = 0 := by rw [hvM, Nat.mod_self]
          exact hvu1 (hMod0.trans hu_eq.symm)
        · rw [Set.mem_singleton_iff] at hz_q
          have hu_eq : u.val = L₁.length - 2 :=
            (hEndUniq L₁ hChain₁ h₁ ⟨u.val, hu⟩).2 (by rwa [hJoin₁, ← hz_q])
          have hv_eq : v.val - n₁ = 0 :=
            (hEndUniq L₂ hChain₂ h₂ ⟨v.val - n₁, by omega⟩).1 (by rwa [← hz_q])
          have hMod : (u.val + 1) % M = v.val := by
            rw [Nat.mod_eq_of_lt (by omega)]
            omega
          exact huv1 hMod
      have hSimpleQ : IsSimplePoly2D Q := by
        refine ⟨hM3, ?_, ?_, ?_⟩
        · intro i hEq
          by_cases hi : i.val < n₁
          · obtain ⟨hA, hB⟩ := hCycLeft i.val i.isLt hi
            rw [hA, hB] at hEq
            have hIdx := (hChain₁.2.1.getElem_inj_iff (hi := _) (hj := _)).mp hEq
            omega
          · obtain ⟨hA, hB⟩ := hCycRight i.val i.isLt (Nat.le_of_not_lt hi)
            rw [hA, hB] at hEq
            have hIdx := (hChain₂.2.1.getElem_inj_iff (hi := _) (hj := _)).mp hEq
            omega
        · intro i
          let i₁ : ℕ := (i.val + 1) % M
          have hi₁_lt : i₁ < M := Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)
          have hModStep : (i.val + 2) % M = (i₁ + 1) % M := by
            dsimp [i₁]
            by_cases hi1M : i.val + 1 < M
            · rw [Nat.mod_eq_of_lt hi1M]
            · have hiM : i.val + 1 = M := by omega
              have hi2M : i.val + 2 = 1 + M := by omega
              rw [hiM, Nat.mod_self, hi2M, Nat.add_mod_right]
          have hSeg2Eq : segment ℝ (Q[i₁]'hi₁_lt)
              (Q[(i.val + 2) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
              segment ℝ (Q[i₁]'hi₁_lt) (Q[(i₁ + 1) % M]'(Nat.mod_lt _ (by omega))) := by
            rw [hGetEq Q ((i.val + 2) % M) ((i₁ + 1) % M) _ _ hModStep]
          change segment ℝ (Q[i.val]'i.isLt) (Q[i₁]'hi₁_lt) ∩
              segment ℝ (Q[i₁]'hi₁_lt)
                (Q[(i.val + 2) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ⊆
              {Q[i₁]'hi₁_lt}
          rw [hSeg2Eq]
          by_cases hi_in1 : i.val + 1 < n₁
          · have hi₁_eq : i₁ = i.val + 1 := Nat.mod_eq_of_lt (by omega)
            obtain ⟨hA0, hA1⟩ := hCycLeft i.val i.isLt (by omega)
            obtain ⟨_, hB1⟩ := hCycLeft i₁ hi₁_lt (by omega)
            rw [hA0, hA1, hB1]
            have hSegSub := hChain₁.2.2.1 ⟨i.val, by omega⟩
            intro z ⟨hz1, hz2⟩
            have hz2' : z ∈ segment ℝ (L₁[i.val + 1]'(by omega)) (L₁[i.val + 2]'(by omega)) := by
              rwa [hGetEq L₁ (i₁ + 1) (i.val + 2) _ _ (by omega)] at hz2
            exact hSegSub ⟨hz1, hz2'⟩
          · by_cases hi_junc1 : i.val + 1 = n₁
            · have hi₁_eq : i₁ = n₁ := by dsimp [i₁]; rw [hi_junc1, Nat.mod_eq_of_lt (by omega)]
              obtain ⟨hA0, hA1⟩ := hCycLeft i.val i.isLt (by omega)
              obtain ⟨hB0, hB1⟩ := hCycRight i₁ hi₁_lt (by omega)
              intro z ⟨hz1, hz2⟩
              rw [hA0, hA1] at hz1
              rw [hB0, hB1] at hz2
              have hzArc1 : z ∈ polyArcSet2D L₁ := by
                unfold polyArcSet2D; rw [Set.mem_iUnion]; exact ⟨⟨i.val, by omega⟩, hz1⟩
              have hzArc2 : z ∈ polyArcSet2D L₂ := by
                unfold polyArcSet2D; rw [Set.mem_iUnion]; exact ⟨⟨i₁ - n₁, by omega⟩, hz2⟩
              rcases hInterSub ⟨hzArc1, hzArc2⟩ with rfl | hz_q
              · exfalso
                have hi0 := (hEndUniq L₁ hChain₁ h₁ ⟨i.val, by omega⟩).1 hz1
                dsimp [n₁] at hi0 hi_junc1
                omega
              · rw [hB0]
                rwa [hGetEq L₂ (i₁ - n₁) 0 _ h₂ (by omega)]
            · by_cases hi_in2 : i.val + 1 < M
              · have hi_ge : n₁ ≤ i.val := by omega
                have hi₁_eq : i₁ = i.val + 1 := Nat.mod_eq_of_lt hi_in2
                obtain ⟨hA0, hA1⟩ := hCycRight i.val i.isLt hi_ge
                obtain ⟨_, hB1⟩ := hCycRight i₁ hi₁_lt (by omega)
                rw [hA0, hA1, hB1]
                have hSegSub := hChain₂.2.2.1 ⟨i.val - n₁, by omega⟩
                intro z ⟨hz1, hz2⟩
                have hz2' : z ∈ segment ℝ (L₂[(i.val - n₁) + 1]'(by omega))
                    (L₂[(i.val - n₁) + 2]'(by omega)) := by
                  rwa [hGetEq L₂ ((i₁ - n₁) + 1) ((i.val - n₁) + 2) _ _ (by omega)] at hz2
                exact hSegSub ⟨hz1, hz2'⟩
              · have hi_last : i.val + 1 = M := by omega
                have hi₁_eq : i₁ = 0 := by dsimp [i₁]; rw [hi_last, Nat.mod_self]
                obtain ⟨hA0, hA1⟩ := hCycRight i.val i.isLt (by omega)
                obtain ⟨hB0, hB1⟩ := hCycLeft i₁ hi₁_lt (by omega)
                intro z ⟨hz1, hz2⟩
                rw [hA0, hA1] at hz1
                rw [hB0, hB1] at hz2
                have hzArc2 : z ∈ polyArcSet2D L₂ := by
                  unfold polyArcSet2D; rw [Set.mem_iUnion]; exact ⟨⟨i.val - n₁, by omega⟩, hz1⟩
                have hzArc1 : z ∈ polyArcSet2D L₁ := by
                  unfold polyArcSet2D; rw [Set.mem_iUnion]; exact ⟨⟨i₁, by omega⟩, hz2⟩
                rcases hInterSub ⟨hzArc1, hzArc2⟩ with rfl | hz_q
                · rw [hB0, Set.mem_singleton_iff]
                  exact (hGetEq L₁ i₁ 0 _ h₁ hi₁_eq).symm
                · exfalso
                  rw [Set.mem_singleton_iff, ← hJoin₁] at hz_q
                  have hi₁_last := (hEndUniq L₁ hChain₁ h₁ ⟨i₁, by omega⟩).2 (hz_q ▸ hz2)
                  change i₁ = L₁.length - 2 at hi₁_last
                  rw [hi₁_eq] at hi₁_last
                  omega
        · intro u v huv huv1 hvu1
          by_cases hu : u.val < n₁ <;> by_cases hv : v.val < n₁
          · obtain ⟨hu0, hu1⟩ := hCycLeft u.val u.isLt hu
            obtain ⟨hv0, hv1⟩ := hCycLeft v.val v.isLt hv
            rw [hu0, hu1, hv0, hv1]
            have hmu : (u.val + 1) % M = u.val + 1 := Nat.mod_eq_of_lt (by omega)
            have hmv : (v.val + 1) % M = v.val + 1 := Nat.mod_eq_of_lt (by omega)
            exact hChain₁.2.2.2 ⟨u.val, hu⟩ ⟨v.val, hv⟩ huv
              (by rw [← hmu]; exact huv1) (by rw [← hmv]; exact hvu1)
          · exact hCrossDisjClosed u v hu (Nat.le_of_not_lt hv) huv1 hvu1
          · exact (hCrossDisjClosed v u hv (Nat.le_of_not_lt hu) hvu1 huv1).symm
          · obtain ⟨hu0, hu1⟩ := hCycRight u.val u.isLt (Nat.le_of_not_lt hu)
            obtain ⟨hv0, hv1⟩ := hCycRight v.val v.isLt (Nat.le_of_not_lt hv)
            rw [hu0, hu1, hv0, hv1]
            have hju_ne : (u.val - n₁) + 1 ≠ v.val - n₁ := by
              intro hEq
              have hu1_lt : u.val + 1 < M := by omega
              have hMod : (u.val + 1) % M = v.val := by rw [Nat.mod_eq_of_lt hu1_lt]; omega
              exact huv1 hMod
            have hjv_ne : (v.val - n₁) + 1 ≠ u.val - n₁ := by
              intro hEq
              have hv1_lt : v.val + 1 < M := by omega
              have hMod : (v.val + 1) % M = u.val := by rw [Nat.mod_eq_of_lt hv1_lt]; omega
              exact hvu1 hMod
            exact hChain₂.2.2.2 ⟨u.val - n₁, by omega⟩ ⟨v.val - n₁, by omega⟩
              (by dsimp; omega) hju_ne hjv_ne
      exact ⟨hSimpleQ, hEdgeUnion⟩

  let ChainFanPosFrom : ℝ × ℝ → List (ℝ × ℝ) → Prop := fun c L =>
    ∀ (j : ℕ) (hj : j + 1 < L.length),
      0 < det2D ((L[j]'(Nat.lt_of_succ_lt hj)) - c) ((L[j + 1]'hj) - c)

  let ChainEdgeAffOn : List (ℝ × ℝ) → List (ℝ × ℝ) → (ℝ × ℝ → ℝ × ℝ) → Prop := fun L M Φ_s =>
    L.length = M.length ∧
    ∀ (j : ℕ) (hjL : j + 1 < L.length) (hjM : j + 1 < M.length),
      ∀ α ∈ Set.Icc (0 : ℝ) 1,
        Φ_s ((1 - α) • (L[j]'(Nat.lt_of_succ_lt hjL)) + α • (L[j + 1]'hjL)) =
          (1 - α) • (M[j]'(Nat.lt_of_succ_lt hjM)) + α • (M[j + 1]'hjM)

  let IsEvenFreeParamChain : ℝ → ℝ → List ℝ → Prop := fun a b us =>
    4 ≤ us.length ∧
    List.Pairwise (· < ·) us ∧
    (∀ h0 : 0 < us.length,
      us[0]'h0 = a ∧ us[us.length - 1]'(Nat.sub_lt h0 Nat.zero_lt_one) = b) ∧
    (∀ (j : ℕ) (hj : j + 1 < us.length),
      ∃ m : ℤ,
        2 * (m : ℝ) ≤ us[j]'(Nat.lt_of_succ_lt hj) ∧
        us[j + 1]'hj ≤ 2 * (m : ℝ) + 2)

  
  
  
  have hPillar1 :
      (∀ (a b : ℝ) (us : List ℝ) (C : List (ℝ × ℝ)),
        a < b → b < a + 8 → IsEvenFreeParamChain a b us →
        C = us.map (sqPerimParam 1) →
        4 ≤ C.length ∧
        IsSimpleChain2D C ∧
        (∀ h0 : 0 < C.length,
          C[0]'h0 = sqPerimParam 1 a ∧
          C[C.length - 1]'(Nat.sub_lt h0 Nat.zero_lt_one) = sqPerimParam 1 b) ∧
        polyArcSet2D C = sqPerimParam 1 '' Set.Icc a b ∧
        (∀ c_x : ℝ, |c_x| < 1 → ChainFanPosFrom (c_x, 0) C) ∧
        (∀ (j : ℕ) (hj : j + 1 < us.length) (hjC : j + 1 < C.length) (α : ℝ),
          α ∈ Set.Icc (0 : ℝ) 1 →
          sqPerimParam 1 ((1 - α) * (us[j]'(Nat.lt_of_succ_lt hj)) + α * (us[j + 1]'hj)) =
            (1 - α) • (C[j]'(Nat.lt_of_succ_lt hjC)) + α • (C[j + 1]'hjC))) ∧
      (∀ u₀ u₁ : ℝ, 0 ≤ u₀ → u₀ < u₁ → u₁ < 16 →
        IsEvenFreeParamChain u₀ u₁ (bdryParamList u₀ u₁)) ∧
      (sqPerimParam 1 (-1 / 2) = (1 / 2, -1) ∧
       sqPerimParam 1 (5 / 2) = (1 / 2, 1) ∧
       sqPerimParam 1 (7 / 2) = (-1 / 2, 1) ∧
       sqPerimParam 1 (13 / 2) = (-1 / 2, -1) ∧
       sqPerimParam 1 (15 / 2) = (1 / 2, -1)) ∧
      (∀ k : ℕ, 3 ≤ k →
        (modelParamClean k).length = k + 1 ∧
        IsEvenFreeParamChain (-1 / 2) (5 / 2) (modelParamClean k) ∧
        sqPerimParam 1 '' Set.Icc (-1 / 2) (5 / 2) =
          {p : ℝ × ℝ | 1 / 2 ≤ p.1 ∧ p.1 ≤ 1 ∧ |p.2| ≤ 1 ∧ (p.1 = 1 ∨ |p.2| = 1)} ∧
        ∀ s ∈ Set.Icc (-1 / 2 : ℝ) (5 / 2), 1 / 2 ≤ (sqPerimParam 1 s).1) ∧
      (∀ k : ℕ, 3 ≤ k →
        (modelParamTop k).length = k + 1 ∧
        IsEvenFreeParamChain (5 / 2) (7 / 2) (modelParamTop k) ∧
        sqPerimParam 1 '' Set.Icc (5 / 2) (7 / 2) =
          {p : ℝ × ℝ | -1 / 2 ≤ p.1 ∧ p.1 ≤ 1 / 2 ∧ p.2 = 1} ∧
        ∀ s ∈ Set.Icc (5 / 2 : ℝ) (7 / 2),
          -1 / 2 ≤ (sqPerimParam 1 s).1 ∧ (sqPerimParam 1 s).1 ≤ 1 / 2) ∧
      (∀ k : ℕ, 3 ≤ k →
        (modelParamFar k).length = k + 1 ∧
        IsEvenFreeParamChain (7 / 2) (13 / 2) (modelParamFar k) ∧
        sqPerimParam 1 '' Set.Icc (7 / 2) (13 / 2) =
          {p : ℝ × ℝ | -1 ≤ p.1 ∧ p.1 ≤ -1 / 2 ∧ |p.2| ≤ 1 ∧ (p.1 = -1 ∨ |p.2| = 1)} ∧
        ∀ s ∈ Set.Icc (7 / 2 : ℝ) (13 / 2), (sqPerimParam 1 s).1 ≤ -1 / 2) ∧
      (∀ k : ℕ, 3 ≤ k →
        (modelParamBot k).length = k + 1 ∧
        IsEvenFreeParamChain (13 / 2) (15 / 2) (modelParamBot k) ∧
        sqPerimParam 1 '' Set.Icc (13 / 2) (15 / 2) =
          {p : ℝ × ℝ | -1 / 2 ≤ p.1 ∧ p.1 ≤ 1 / 2 ∧ p.2 = -1} ∧
        ∀ s ∈ Set.Icc (13 / 2 : ℝ) (15 / 2),
          -1 / 2 ≤ (sqPerimParam 1 s).1 ∧ (sqPerimParam 1 s).1 ≤ 1 / 2) := by
    let sidePt : ℤ → ℝ → ℝ × ℝ := fun r t =>
      if r = 0 then (1, -1 + t)
      else if r = 1 then (1 - t, 1)
      else if r = 2 then (-1, 1 - t)
      else (-1 + t, -1)

    have hPerim08 : ∀ s : ℝ, 0 ≤ s → s < 8 →
        sqPerimParam 1 s =
          if s < 2 then (1, -1 + s)
          else if s < 4 then (3 - s, 1)
          else if s < 6 then (-1, 5 - s)
          else (-7 + s, -1) := by
      intro s hs0 hs8
      have hfl : Int.floor (s / 8) = 0 := by
        rw [Int.floor_eq_iff]
        constructor <;> norm_num <;> linarith
      have hnot : ¬ ((1 : ℝ) ≤ 0) := by norm_num
      unfold sqPerimParam
      simp only [hnot, ↓reduceIte, mul_one, hfl, Int.cast_zero, mul_zero, sub_zero]

    have hPerim8 : sqPerimParam 1 8 = (1, -1) := by
      have h1 := hCalc.2.1 0 1
      have harg : (0 : ℝ) + 8 * ((1 : ℤ) : ℝ) = 8 := by norm_num
      rw [harg] at h1
      rw [h1, hPerim08 0 (by norm_num) (by norm_num)]
      norm_num

    have hSideEq : ∀ (m : ℤ) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 2 →
        sqPerimParam 1 (2 * (m : ℝ) + t) = sidePt (m % 4) t := by
      intro m t ⟨ht0, ht2⟩
      let q : ℤ := m / 4
      let r : ℤ := m % 4
      have hmqr : m = 4 * q + r := by omega
      have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
      have hshift : 2 * (m : ℝ) + t = (2 * (r : ℝ) + t) + 8 * (q : ℝ) := by
        have hmqr_r : (m : ℝ) = 4 * (q : ℝ) + (r : ℝ) := by exact_mod_cast hmqr
        linarith
      rw [hshift, hCalc.2.1 (2 * (r : ℝ) + t) q]
      change sqPerimParam 1 (2 * (r : ℝ) + t) = sidePt r t
      rcases hr_cases with hr | hr | hr | hr <;> rw [hr] <;> push_cast
      · rcases lt_or_eq_of_le ht2 with hlt | rfl
        · rw [hPerim08 _ (by norm_num; linarith) (by norm_num; linarith)]
          split_ifs with h1 <;> [ (ext <;> dsimp [sidePt] <;> ring) ; linarith ; linarith ; linarith ]
        · rw [hPerim08 _ (by norm_num) (by norm_num)]
          norm_num [sidePt]
      · rcases lt_or_eq_of_le ht2 with hlt | rfl
        · rw [hPerim08 _ (by norm_num; linarith) (by norm_num; linarith)]
          split_ifs with h1 h2 <;> [ linarith ; (ext <;> dsimp [sidePt] <;> ring) ; linarith ; linarith ]
        · rw [hPerim08 _ (by norm_num) (by norm_num)]
          norm_num [sidePt]
      · rcases lt_or_eq_of_le ht2 with hlt | rfl
        · rw [hPerim08 _ (by norm_num; linarith) (by norm_num; linarith)]
          split_ifs with h1 h2 h3 <;> [ linarith ; linarith ; (ext <;> dsimp [sidePt] <;> ring) ; linarith ]
        · rw [hPerim08 _ (by norm_num) (by norm_num)]
          norm_num [sidePt]
      · rcases lt_or_eq_of_le ht2 with hlt | rfl
        · rw [hPerim08 _ (by norm_num; linarith) (by norm_num; linarith)]
          split_ifs with h1 h2 h3 <;> [ linarith ; linarith ; linarith ; (ext <;> dsimp [sidePt] <;> ring) ]
        · have h8 : (2 : ℝ) * 3 + 2 = 8 := by norm_num
          rw [h8, hPerim8]
          norm_num [sidePt]

    have hSideAff : ∀ (m : ℤ) (x y : ℝ),
        2 * (m : ℝ) ≤ x → x ≤ y → y ≤ 2 * (m : ℝ) + 2 →
        ∀ α ∈ Set.Icc (0 : ℝ) 1,
          sqPerimParam 1 ((1 - α) * x + α * y) =
            (1 - α) • sqPerimParam 1 x + α • sqPerimParam 1 y := by
      intro m x y hx hxy hy α ⟨hα0, hα1⟩
      let tx : ℝ := x - 2 * (m : ℝ)
      let ty : ℝ := y - 2 * (m : ℝ)
      let tα : ℝ := (1 - α) * tx + α * ty
      have htx : tx ∈ Set.Icc (0 : ℝ) 2 := ⟨by dsimp [tx]; linarith, by dsimp [tx]; linarith⟩
      have hty : ty ∈ Set.Icc (0 : ℝ) 2 := ⟨by dsimp [ty]; linarith, by dsimp [ty]; linarith⟩
      have htα : tα ∈ Set.Icc (0 : ℝ) 2 := by
        dsimp [tα]
        exact ⟨by nlinarith [htx.1, hty.1], by nlinarith [htx.2, hty.2]⟩
      have hx_eq : x = 2 * (m : ℝ) + tx := by dsimp [tx]; ring
      have hy_eq : y = 2 * (m : ℝ) + ty := by dsimp [ty]; ring
      have hα_eq : (1 - α) * x + α * y = 2 * (m : ℝ) + tα := by dsimp [tα, tx, ty]; ring
      rw [hα_eq, hx_eq, hy_eq, hSideEq m tα htα, hSideEq m tx htx, hSideEq m ty hty]
      have hr : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
      dsimp only [tα]
      rcases hr with hr | hr | hr | hr <;>
        (ext <;> simp only [sidePt, hr] <;> norm_num <;> (try dsimp) <;> ring)

    have hSideSeg : ∀ (m : ℤ) (x y : ℝ),
        2 * (m : ℝ) ≤ x → x ≤ y → y ≤ 2 * (m : ℝ) + 2 →
        segment ℝ (sqPerimParam 1 x) (sqPerimParam 1 y) = sqPerimParam 1 '' Set.Icc x y := by
      intro m x y hx hxy hy
      ext p
      constructor
      · intro hp
        rw [segment_eq_image] at hp
        rcases hp with ⟨α, hα, rfl⟩
        refine ⟨(1 - α) * x + α * y, ?_, hSideAff m x y hx hxy hy α hα⟩
        exact ⟨by nlinarith [hα.1, hα.2], by nlinarith [hα.1, hα.2]⟩
      · rintro ⟨s, ⟨hsx, hsy⟩, rfl⟩
        rcases eq_or_lt_of_le hxy with rfl | hlt
        · have hs : s = x := le_antisymm hsy hsx
          subst hs
          exact left_mem_segment ℝ _ _
        · rw [segment_eq_image]
          let α : ℝ := (s - x) / (y - x)
          have hyx_pos : 0 < y - x := by linarith
          have hyx_ne : y - x ≠ 0 := ne_of_gt hyx_pos
          have hα : α ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨div_nonneg (by linarith) (le_of_lt hyx_pos),
             (div_le_one hyx_pos).mpr (by linarith)⟩
          have hcomb : (1 - α) * x + α * y = s := by
            dsimp [α]
            field_simp [hyx_ne]
            ring
          refine ⟨α, hα, ?_⟩
          dsimp only
          rw [← hSideAff m x y hx hxy hy α hα, hcomb]

    have hSideDet : ∀ (m : ℤ) (x y c_x : ℝ),
        2 * (m : ℝ) ≤ x → x < y → y ≤ 2 * (m : ℝ) + 2 → |c_x| < 1 →
        0 < det2D (sqPerimParam 1 x - (c_x, 0)) (sqPerimParam 1 y - (c_x, 0)) := by
      intro m x y c_x hx hxy hy hcx
      rcases abs_lt.mp hcx with ⟨hcx_lo, hcx_hi⟩
      let tx : ℝ := x - 2 * (m : ℝ)
      let ty : ℝ := y - 2 * (m : ℝ)
      have htx : tx ∈ Set.Icc (0 : ℝ) 2 := ⟨by dsimp [tx]; linarith, by dsimp [tx]; linarith⟩
      have hty : ty ∈ Set.Icc (0 : ℝ) 2 := ⟨by dsimp [ty]; linarith, by dsimp [ty]; linarith⟩
      have htxy : tx < ty := by dsimp [tx, ty]; linarith
      have hx_eq : x = 2 * (m : ℝ) + tx := by dsimp [tx]; ring
      have hy_eq : y = 2 * (m : ℝ) + ty := by dsimp [ty]; ring
      rw [hx_eq, hy_eq, hSideEq m tx htx, hSideEq m ty hty]
      have hr : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
      rcases hr with hr | hr | hr | hr <;> simp only [sidePt, hr, det2D] <;> norm_num <;> nlinarith

    have hSortedLe : ∀ (us : List ℝ), List.Pairwise (· < ·) us →
        ∀ (i j : ℕ) (hi : i < us.length) (hj : j < us.length), i ≤ j → us[i]'hi ≤ us[j]'hj := by
      intro us hPair i j hi hj hij
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · exact le_of_lt (List.pairwise_iff_getElem.mp hPair i j hi hj hlt)

    have hSortedCov : ∀ (us : List ℝ) (h2 : 2 ≤ us.length),
        List.Pairwise (· < ·) us →
        (⋃ i : Fin (us.length - 1),
          Set.Icc (us[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)))
                  (us[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt))) =
        Set.Icc (us[0]'(by omega)) (us[us.length - 1]'(by omega)) := by
      intro us h2 hPair
      ext s
      simp only [Set.mem_iUnion, Set.mem_Icc]
      constructor
      · rintro ⟨i, hs_lo, hs_hi⟩
        refine ⟨le_trans (hSortedLe us hPair 0 i.val (by omega) _ (Nat.zero_le _)) hs_lo,
                le_trans hs_hi (hSortedLe us hPair (i.val + 1) (us.length - 1) _ (by omega) (by omega))⟩
      · rintro ⟨hs0, hsL⟩
        have hStep : ∀ k : ℕ, ∀ hk : k + 1 < us.length,
            s ≤ us[k + 1]'hk →
            ∃ i : Fin (us.length - 1),
              us[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)) ≤ s ∧
              s ≤ us[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt) := by
          intro k
          induction k with
          | zero =>
            intro hk hsk
            exact ⟨⟨0, by omega⟩, hs0, hsk⟩
          | succ k ih =>
            intro hk hsk
            by_cases hmid : s ≤ us[k + 1]'(by omega)
            · exact ih (by omega) hmid
            · exact ⟨⟨k + 1, by omega⟩, by linarith, hsk⟩
        exact hStep (us.length - 2) (by omega) (by simpa [show us.length - 2 + 1 = us.length - 1 by omega] using hsL)

    have hBridge : ∀ (a b : ℝ) (us : List ℝ) (C : List (ℝ × ℝ)),
        a < b → b < a + 8 → IsEvenFreeParamChain a b us →
        C = us.map (sqPerimParam 1) →
        4 ≤ C.length ∧
        IsSimpleChain2D C ∧
        (∀ h0 : 0 < C.length,
          C[0]'h0 = sqPerimParam 1 a ∧
          C[C.length - 1]'(Nat.sub_lt h0 Nat.zero_lt_one) = sqPerimParam 1 b) ∧
        polyArcSet2D C = sqPerimParam 1 '' Set.Icc a b ∧
        (∀ c_x : ℝ, |c_x| < 1 → ChainFanPosFrom (c_x, 0) C) ∧
        (∀ (j : ℕ) (hj : j + 1 < us.length) (hjC : j + 1 < C.length) (α : ℝ),
          α ∈ Set.Icc (0 : ℝ) 1 →
          sqPerimParam 1 ((1 - α) * (us[j]'(Nat.lt_of_succ_lt hj)) + α * (us[j + 1]'hj)) =
            (1 - α) • (C[j]'(Nat.lt_of_succ_lt hjC)) + α • (C[j + 1]'hjC)) := by
      intro a b us C hab hba8 ⟨h4, hPair, hEnds, hEven⟩ hC_def
      have hlenC : C.length = us.length := by rw [hC_def, List.length_map]
      have hGetC : ∀ (k : ℕ) (hkC : k < C.length) (hku : k < us.length),
          C[k]'hkC = sqPerimParam 1 (us[k]'hku) := by
        intro k hkC hku
        subst hC_def
        simp only [List.getElem_map]
      have h0_us : 0 < us.length := by omega
      obtain ⟨hu0_eq, huL_eq⟩ := hEnds h0_us
      have hus_in : ∀ (i : ℕ) (hi : i < us.length), us[i]'hi ∈ Set.Ico a (a + 8) := by
        intro i hi
        have hlo : a ≤ us[i]'hi := by
          rw [← hu0_eq]
          exact hSortedLe us hPair 0 i h0_us hi (Nat.zero_le _)
        have hhi : us[i]'hi ≤ b := by
          rw [← huL_eq]
          exact hSortedLe us hPair i (us.length - 1) hi (by omega) (by omega)
        exact ⟨hlo, by linarith⟩
      have hSegEq : ∀ (j : ℕ) (hj : j + 1 < us.length) (hjC : j + 1 < C.length),
          segment ℝ (C[j]'(Nat.lt_of_succ_lt hjC)) (C[j + 1]'hjC) =
            sqPerimParam 1 '' Set.Icc (us[j]'(Nat.lt_of_succ_lt hj)) (us[j + 1]'hj) := by
        intro j hj hjC
        obtain ⟨m, hm_lo, hm_hi⟩ := hEven j hj
        have hlt : us[j]'(Nat.lt_of_succ_lt hj) < us[j + 1]'hj :=
          List.pairwise_iff_getElem.mp hPair j (j + 1) (Nat.lt_of_succ_lt hj) hj (by omega)
        rw [hGetC j (Nat.lt_of_succ_lt hjC) (Nat.lt_of_succ_lt hj), hGetC (j + 1) hjC hj]
        exact hSideSeg m _ _ hm_lo (le_of_lt hlt) hm_hi
      have hInj : Set.InjOn (sqPerimParam 1) (Set.Ico a (a + 8)) := hCalc.2.2 a
      have hIccSub : ∀ (j : ℕ) (hj : j + 1 < us.length),
          Set.Icc (us[j]'(Nat.lt_of_succ_lt hj)) (us[j + 1]'hj) ⊆ Set.Ico a (a + 8) := by
        intro j hj s ⟨hs_lo, hs_hi⟩
        have h0 := hus_in j (Nat.lt_of_succ_lt hj)
        have h1 := hus_in (j + 1) hj
        exact ⟨le_trans h0.1 hs_lo, lt_of_le_of_lt hs_hi h1.2⟩
      refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
      · 
        refine ⟨by omega, ?_, ?_, ?_⟩
        · rw [List.nodup_iff_injective_getElem]
          intro ⟨i, hi⟩ ⟨j, hj⟩ heq
          have hi_u : i < us.length := by omega
          have hj_u : j < us.length := by omega
          dsimp only at heq
          rw [hGetC i hi hi_u, hGetC j hj hj_u] at heq
          have hus_eq : us[i]'hi_u = us[j]'hj_u := hInj (hus_in i hi_u) (hus_in j hj_u) heq
          rcases lt_trichotomy i j with hij | rfl | hji
          · exfalso
            linarith [List.pairwise_iff_getElem.mp hPair i j hi_u hj_u hij]
          · rfl
          · exfalso
            linarith [List.pairwise_iff_getElem.mp hPair j i hj_u hi_u hji]
        · intro ⟨i, hi⟩ p ⟨hp1, hp2⟩
          have hi2 : i + 2 < us.length := by omega
          have hi2C : i + 2 < C.length := by omega
          rw [hSegEq i (by omega) (by omega)] at hp1
          rw [hSegEq (i + 1) hi2 hi2C] at hp2
          rcases hp1 with ⟨s₁, hs₁, rfl⟩
          rcases hp2 with ⟨s₂, hs₂, hEq⟩
          have hs_eq : s₁ = s₂ :=
            hInj (hIccSub i (by omega) hs₁) (hIccSub (i + 1) hi2 hs₂) hEq.symm
          have hs₁_val : s₁ = us[i + 1]'(by omega) := by linarith [hs₁.2, hs₂.1]
          rw [Set.mem_singleton_iff, hGetC (i + 1) (Nat.lt_of_succ_lt hi2C) (by omega), ← hs₁_val]
        · intro ⟨i, hi⟩ ⟨j, hj⟩ hne hne1 hne2
          dsimp only at hne hne1 hne2
          rw [Set.disjoint_left]
          intro p hp1 hp2
          have hi1 : i + 1 < us.length := by omega
          have hj1 : j + 1 < us.length := by omega
          rw [hSegEq i hi1 (by omega)] at hp1
          rw [hSegEq j hj1 (by omega)] at hp2
          rcases hp1 with ⟨s₁, hs₁, rfl⟩
          rcases hp2 with ⟨s₂, hs₂, hEq⟩
          have hs_eq : s₁ = s₂ := hInj (hIccSub i hi1 hs₁) (hIccSub j hj1 hs₂) hEq.symm
          have hord : i + 1 < j ∨ j + 1 < i := by omega
          rcases hord with hij | hji
          · have hlt := List.pairwise_iff_getElem.mp hPair (i + 1) j hi1 (by omega) hij
            linarith [hs₁.2, hs₂.1]
          · have hlt := List.pairwise_iff_getElem.mp hPair (j + 1) i hj1 (by omega) hji
            linarith [hs₁.1, hs₂.2]
      · 
        intro h0C
        refine ⟨?_, ?_⟩
        · rw [hGetC 0 h0C h0_us, hu0_eq]
        · rw [hGetC (C.length - 1) (Nat.sub_lt h0C Nat.zero_lt_one) (by omega)]
          have hu_last : us[C.length - 1]'(by omega) = us[us.length - 1]'(by omega) := by
            congr 1; omega
          rw [hu_last, huL_eq]
      · 
        unfold polyArcSet2D
        have hEqUnion :
            (⋃ i : Fin (C.length - 1),
              segment ℝ (C[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)))
                (C[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt))) =
            (⋃ j : Fin (us.length - 1),
              sqPerimParam 1 '' Set.Icc
                (us[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)))
                (us[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt))) := by
          ext p
          simp only [Set.mem_iUnion]
          constructor
          · rintro ⟨i, hp⟩
            have hi1 : i.val + 1 < us.length := by omega
            refine ⟨⟨i.val, by omega⟩, ?_⟩
            rwa [← hSegEq i.val hi1 (Nat.add_lt_of_lt_sub i.isLt)]
          · rintro ⟨j, hp⟩
            have hj1 : j.val + 1 < us.length := by omega
            refine ⟨⟨j.val, by omega⟩, ?_⟩
            rwa [hSegEq j.val hj1 (by omega)]
        rw [hEqUnion, ← Set.image_iUnion, hSortedCov us (by omega) hPair, hu0_eq, huL_eq]
      · 
        intro c_x hcx j hjC
        have hj_u : j + 1 < us.length := by omega
        obtain ⟨m, hm_lo, hm_hi⟩ := hEven j hj_u
        have hlt : us[j]'(Nat.lt_of_succ_lt hj_u) < us[j + 1]'hj_u :=
          List.pairwise_iff_getElem.mp hPair j (j + 1) (Nat.lt_of_succ_lt hj_u) hj_u (by omega)
        rw [hGetC j (Nat.lt_of_succ_lt hjC) (Nat.lt_of_succ_lt hj_u), hGetC (j + 1) hjC hj_u]
        exact hSideDet m _ _ c_x hm_lo hlt hm_hi hcx
      · 
        intro j hj hjC α hα
        obtain ⟨m, hm_lo, hm_hi⟩ := hEven j hj
        have hlt : us[j]'(Nat.lt_of_succ_lt hj) < us[j + 1]'hj :=
          List.pairwise_iff_getElem.mp hPair j (j + 1) (Nat.lt_of_succ_lt hj) hj (by omega)
        rw [hGetC j (Nat.lt_of_succ_lt hjC) (Nat.lt_of_succ_lt hj), hGetC (j + 1) hjC hj]
        exact hSideAff m _ _ hm_lo (le_of_lt hlt) hm_hi α hα

    have hBdryEvenFree : ∀ u₀ u₁ : ℝ, 0 ≤ u₀ → u₀ < u₁ → u₁ < 16 →
        IsEvenFreeParamChain u₀ u₁ (bdryParamList u₀ u₁) := by
      have hPair4 : ∀ a b c d : ℝ, a < b → b < c → c < d → List.Pairwise (· < ·) [a, b, c, d] := by
        intro a b c d hab hbc hcd
        refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_,
          List.pairwise_cons.mpr ⟨?_, List.pairwise_singleton _ _⟩⟩⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hab
          · rcases List.mem_cons.mp hx with rfl | hx
            · linarith
            · rw [List.mem_singleton.mp hx]; linarith
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hbc
          · rw [List.mem_singleton.mp hx]; linarith
        · intro x hx
          rw [List.mem_singleton.mp hx]; exact hcd
      intro u₀ u₁ hu0 hu01 hu16
      let E_all : List ℝ := [2, 4, 6, 8, 10, 12, 14]
      let pred : ℝ → Bool := fun e => @decide (u₀ < e ∧ e < u₁) (Classical.propDecidable _)
      let evens : List ℝ := E_all.filter pred
      let mkChain : List ℝ → List ℝ := fun l =>
        match l with
        | [] => [u₀, u₀ + (u₁ - u₀) / 3, u₀ + 2 * (u₁ - u₀) / 3, u₁]
        | [e₁] => [u₀, (u₀ + e₁) / 2, e₁, u₁]
        | _ => [u₀] ++ l ++ [u₁]
      have hUsEq : bdryParamList u₀ u₁ = mkChain evens := rfl
      have hPairE : List.Pairwise (· < ·) E_all := by
        simp only [E_all, List.pairwise_cons, List.mem_cons, List.not_mem_nil,
          forall_eq_or_imp, List.Pairwise.nil]
        norm_num
      have hPairEv : List.Pairwise (· < ·) evens := hPairE.filter pred
      have hMemEv : ∀ e : ℝ, e ∈ evens ↔ e ∈ E_all ∧ u₀ < e ∧ e < u₁ := by
        intro e
        simp only [evens, pred, List.mem_filter, @decide_eq_true_eq _ (Classical.propDecidable _)]
      generalize hus_def : bdryParamList u₀ u₁ = us
      have hBase : 4 ≤ us.length ∧
          List.Pairwise (· < ·) us ∧
          (∀ h0 : 0 < us.length,
            us[0]'h0 = u₀ ∧ us[us.length - 1]'(Nat.sub_lt h0 Nat.zero_lt_one) = u₁) ∧
          (∀ e ∈ evens, e ∈ us) := by
        have hus_match : us = mkChain evens := hus_def.symm.trans hUsEq
        clear hus_def hUsEq
        subst hus_match
        generalize hEv : evens = ev_list
        rcases ev_list with _ | ⟨e₁, _ | ⟨e₂, rest⟩⟩
        · dsimp only [mkChain]
          refine ⟨by simp, hPair4 _ _ _ _ (by linarith) (by linarith) (by linarith), ?_, ?_⟩
          · intro _; simp
          · intro _ h; simp at h
        · have he₁_mem : e₁ ∈ evens := by simp [hEv]
          obtain ⟨_, hu0_e1, he1_u1⟩ := (hMemEv e₁).mp he₁_mem
          dsimp only [mkChain]
          refine ⟨by simp, hPair4 _ _ _ _ (by linarith) (by linarith) (by linarith), ?_, ?_⟩
          · intro _; simp
          · intro e he
            simp only [List.mem_singleton] at he
            subst he
            simp
        · let evs := e₁ :: e₂ :: rest
          have hPairEvs : List.Pairwise (· < ·) evs := by simpa [evs, hEv] using hPairEv
          have hBoundsEvs : ∀ e ∈ evs, u₀ < e ∧ e < u₁ := by
            intro e he
            have he' : e ∈ evens := by simpa [evs, hEv] using he
            exact ((hMemEv e).mp he').2
          dsimp only [mkChain]
          change 4 ≤ ([u₀] ++ evs ++ [u₁]).length ∧
            List.Pairwise (· < ·) ([u₀] ++ evs ++ [u₁]) ∧
            (∀ h0 : 0 < ([u₀] ++ evs ++ [u₁]).length,
              ([u₀] ++ evs ++ [u₁])[0]'h0 = u₀ ∧
              ([u₀] ++ evs ++ [u₁])[([u₀] ++ evs ++ [u₁]).length - 1]'(Nat.sub_lt h0 Nat.zero_lt_one) = u₁) ∧
            (∀ e ∈ evs, e ∈ [u₀] ++ evs ++ [u₁])
          refine ⟨by simp [evs], ?_, ?_, ?_⟩
          · rw [List.append_assoc, List.pairwise_append]
            refine ⟨List.pairwise_singleton _ _, ?_, ?_⟩
            · rw [List.pairwise_append]
              exact ⟨hPairEvs, List.pairwise_singleton _ _,
                fun a ha b hb => by rw [List.mem_singleton.mp hb]; exact (hBoundsEvs a ha).2⟩
            · intro a ha b hb
              rw [List.mem_singleton.mp ha]
              rcases List.mem_append.mp hb with hb1 | hb2
              · exact (hBoundsEvs b hb1).1
              · rw [List.mem_singleton.mp hb2]; exact hu01
          · intro h0
            exact ⟨by simp, by simp⟩
          · intro e he
            simp only [List.mem_append]
            exact Or.inl (Or.inr he)
      obtain ⟨h4, hPair, hEnds, hSubEv⟩ := hBase
      refine ⟨h4, hPair, hEnds, ?_⟩
      intro j hj
      have h0 : 0 < us.length := by omega
      obtain ⟨hu0_eq, huL_eq⟩ := hEnds h0
      have hj_lo : u₀ ≤ us[j]'(Nat.lt_of_succ_lt hj) := by
        rw [← hu0_eq]
        exact hSortedLe us hPair 0 j h0 (Nat.lt_of_succ_lt hj) (Nat.zero_le _)
      have hj_hi : us[j + 1]'hj ≤ u₁ := by
        rw [← huL_eq]
        exact hSortedLe us hPair (j + 1) (us.length - 1) hj (by omega) (by omega)
      let m : ℤ := Int.floor ((us[j]'(Nat.lt_of_succ_lt hj)) / 2)
      have hm_lo : 2 * (m : ℝ) ≤ us[j]'(Nat.lt_of_succ_lt hj) := by
        dsimp [m]; linarith [Int.floor_le ((us[j]'(Nat.lt_of_succ_lt hj)) / 2)]
      have hm_lt : us[j]'(Nat.lt_of_succ_lt hj) < 2 * (m : ℝ) + 2 := by
        dsimp [m]; linarith [Int.lt_floor_add_one ((us[j]'(Nat.lt_of_succ_lt hj)) / 2)]
      have hm0 : 0 ≤ m := Int.floor_nonneg.mpr (by linarith)
      refine ⟨m, hm_lo, ?_⟩
      by_contra hgt
      rw [not_le] at hgt
      let m1 : ℤ := m + 1
      let e : ℝ := 2 * (m1 : ℝ)
      have he_eq : e = 2 * (m : ℝ) + 2 := by dsimp [e, m1]; push_cast; ring
      have hm1_lt8 : m1 < 8 := by
        have hr : (m1 : ℝ) < (8 : ℤ) := by push_cast; linarith
        exact Int.cast_lt.mp hr
      have hm1_cases : m1 = 1 ∨ m1 = 2 ∨ m1 = 3 ∨ m1 = 4 ∨ m1 = 5 ∨ m1 = 6 ∨ m1 = 7 := by omega
      have he_in_E : e ∈ E_all := by
        rcases hm1_cases with h | h | h | h | h | h | h <;> simp [e, h, E_all] <;> norm_num
      have he_in_ev : e ∈ evens :=
        (hMemEv e).mpr ⟨he_in_E, by linarith, by linarith⟩
      have he_in_us : e ∈ us := hSubEv e he_in_ev
      obtain ⟨r, hr, hr_eq⟩ := List.getElem_of_mem he_in_us
      by_cases hrj : r ≤ j
      · have hle := hSortedLe us hPair r j hr (Nat.lt_of_succ_lt hj) hrj
        linarith
      · have hle := hSortedLe us hPair (j + 1) r hj hr (by omega)
        linarith

    have hPts5 :
        sqPerimParam 1 (-1 / 2) = (1 / 2, -1) ∧
        sqPerimParam 1 (5 / 2) = (1 / 2, 1) ∧
        sqPerimParam 1 (7 / 2) = (-1 / 2, 1) ∧
        sqPerimParam 1 (13 / 2) = (-1 / 2, -1) ∧
        sqPerimParam 1 (15 / 2) = (1 / 2, -1) := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [show (-1 / 2 : ℝ) = 2 * ((-1 : ℤ) : ℝ) + 3 / 2 by norm_num,
            hSideEq (-1) (3 / 2) ⟨by norm_num, by norm_num⟩]
        norm_num [sidePt]
      · rw [show (5 / 2 : ℝ) = 2 * ((1 : ℤ) : ℝ) + 1 / 2 by norm_num,
            hSideEq 1 (1 / 2) ⟨by norm_num, by norm_num⟩]
        norm_num [sidePt]
      · rw [show (7 / 2 : ℝ) = 2 * ((1 : ℤ) : ℝ) + 3 / 2 by norm_num,
            hSideEq 1 (3 / 2) ⟨by norm_num, by norm_num⟩]
        norm_num [sidePt]
      · rw [show (13 / 2 : ℝ) = 2 * ((3 : ℤ) : ℝ) + 1 / 2 by norm_num,
            hSideEq 3 (1 / 2) ⟨by norm_num, by norm_num⟩]
        norm_num [sidePt]
      · rw [show (15 / 2 : ℝ) = 2 * ((3 : ℤ) : ℝ) + 3 / 2 by norm_num,
            hSideEq 3 (3 / 2) ⟨by norm_num, by norm_num⟩]
        norm_num [sidePt]

    have hUniformParam : ∀ (a₀ b₀ : ℝ) (m : ℤ) (k : ℕ) (us : List ℝ),
        3 ≤ k → b₀ = a₀ + 1 → 2 * (m : ℝ) ≤ a₀ → a₀ + 1 ≤ 2 * (m : ℝ) + 2 →
        us = List.ofFn (fun j : Fin (k + 1) => a₀ + (j.val : ℝ) / (k : ℝ)) →
        us.length = k + 1 ∧ IsEvenFreeParamChain a₀ b₀ us := by
      intro a₀ b₀ m k us hk3 hb₀ hm_lo hm_hi hus
      subst hb₀
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
      have hlen : us.length = k + 1 := by rw [hus, List.length_ofFn]
      have hGetU : ∀ (idx : ℕ) (h1 : idx < us.length),
          us[idx]'h1 = a₀ + (idx : ℝ) / (k : ℝ) := by
        intro idx h1
        subst hus
        simp only [List.getElem_ofFn]
      refine ⟨hlen, by omega, ?_, ?_, ?_⟩
      · rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        rw [hGetU i hi, hGetU j hj]
        have hij_r : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
        linarith [div_lt_div_of_pos_right hij_r hk_pos]
      · intro h0
        refine ⟨?_, ?_⟩
        · rw [hGetU 0 h0]; norm_num
        · have hlast_eq : us[us.length - 1]'(Nat.sub_lt h0 Nat.zero_lt_one) = us[k]'(by omega) := by
            congr 1; omega
          rw [hlast_eq, hGetU k (by omega), div_self hk_ne]
      · intro j hj
        have hj1_le : (j + 1 : ℕ) ≤ k := by omega
        have hj_nonneg : (0 : ℝ) ≤ (j : ℝ) / (k : ℝ) :=
          div_nonneg (Nat.cast_nonneg j) (le_of_lt hk_pos)
        have hj1_le1 : ((j + 1 : ℕ) : ℝ) / (k : ℝ) ≤ 1 :=
          (div_le_one hk_pos).mpr (Nat.cast_le.mpr hj1_le)
        refine ⟨m, ?_, ?_⟩
        · rw [hGetU j (Nat.lt_of_succ_lt hj)]; linarith
        · rw [hGetU (j + 1) hj]; linarith

    have hThreeSideParam : ∀ (m₀ : ℤ) (a₀ b₀ : ℝ) (k : ℕ) (us : List ℝ),
        3 ≤ k → a₀ = 2 * (m₀ : ℝ) + 3 / 2 → b₀ = a₀ + 3 →
        us = List.ofFn (fun j : Fin (k - 1) =>
            a₀ + (1 / 2) * (j.val : ℝ) / ((k - 2 : ℕ) : ℝ)) ++
          ([a₀ + 5 / 2, a₀ + 3] : List ℝ) →
        us.length = k + 1 ∧ IsEvenFreeParamChain a₀ b₀ us := by
      intro m₀ a₀ b₀ k us hk3 ha₀ hb₀ hus
      subst hb₀
      let L₁ : List ℝ := List.ofFn (fun j : Fin (k - 1) =>
        a₀ + (1 / 2) * (j.val : ℝ) / ((k - 2 : ℕ) : ℝ))
      let L₂ : List ℝ := [a₀ + 5 / 2, a₀ + 3]
      have hus_eq : us = L₁ ++ L₂ := hus
      have hk2_pos : (0 : ℝ) < ((k - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hk2_ne : ((k - 2 : ℕ) : ℝ) ≠ 0 := ne_of_gt hk2_pos
      have hlen1 : L₁.length = k - 1 := List.length_ofFn
      have hlen2 : L₂.length = 2 := rfl
      have hlen : us.length = k + 1 := by
        rw [hus_eq, List.length_append, hlen1, hlen2]; omega
      have hGetUs : ∀ (idx : ℕ) (h1 : idx < us.length) (h2 : idx < (L₁ ++ L₂).length),
          us[idx]'h1 = (L₁ ++ L₂)[idx]'h2 := by
        intro idx h1 h2
        subst hus_eq
        rfl
      have hL1_bound : ∀ (i : ℕ) (hi : i < L₁.length),
          a₀ ≤ L₁[i]'hi ∧ L₁[i]'hi ≤ a₀ + 1 / 2 := by
        intro i hi
        have hi_le : i ≤ k - 2 := by omega
        have hdiv0 : 0 ≤ (1 / 2 : ℝ) * (i : ℝ) / ((k - 2 : ℕ) : ℝ) :=
          div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg i)) (le_of_lt hk2_pos)
        have hdiv1 : (1 / 2 : ℝ) * (i : ℝ) / ((k - 2 : ℕ) : ℝ) ≤ 1 / 2 := by
          have hle : (i : ℝ) / ((k - 2 : ℕ) : ℝ) ≤ 1 :=
            (div_le_one hk2_pos).mpr (Nat.cast_le.mpr hi_le)
          have hrew : (1 / 2 : ℝ) * (i : ℝ) / ((k - 2 : ℕ) : ℝ) =
              (1 / 2 : ℝ) * ((i : ℝ) / ((k - 2 : ℕ) : ℝ)) := by ring
          linarith
        simp only [L₁, List.getElem_ofFn]
        exact ⟨by linarith, by linarith⟩
      have hL1_last : L₁[k - 2]'(by omega) = a₀ + 1 / 2 := by
        simp only [L₁, List.getElem_ofFn]
        have h1 : (1 / 2 : ℝ) * ((k - 2 : ℕ) : ℝ) / ((k - 2 : ℕ) : ℝ) = 1 / 2 := by
          field_simp [hk2_ne]
        linarith
      refine ⟨hlen, by omega, ?_, ?_, ?_⟩
      · rw [hus_eq, List.pairwise_append]
        refine ⟨?_, ?_, ?_⟩
        · rw [List.pairwise_iff_getElem]
          intro i j hi hj hij
          simp only [L₁, List.getElem_ofFn]
          have hij_r : (1 / 2 : ℝ) * (i : ℝ) < (1 / 2 : ℝ) * (j : ℝ) := by
            have : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
            linarith
          linarith [div_lt_div_of_pos_right hij_r hk2_pos]
        · refine List.pairwise_cons.mpr ⟨?_, List.pairwise_singleton _ _⟩
          intro y hy
          rw [List.mem_singleton.mp hy]
          linarith
        · intro x hx y hy
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
          have hx_hi := (hL1_bound i hi).2
          rcases List.mem_cons.mp hy with rfl | hy
          · linarith
          · rw [List.mem_singleton.mp hy]; linarith
      · intro h0
        refine ⟨?_, ?_⟩
        · have h0_1 : 0 < L₁.length := by omega
          rw [hGetUs 0 h0 (by rw [List.length_append, hlen1, hlen2]; omega),
              List.getElem_append_left h0_1]
          simp [L₁]
        · have hge : L₁.length ≤ us.length - 1 := by omega
          rw [hGetUs (us.length - 1) (Nat.sub_lt h0 Nat.zero_lt_one)
                (by rw [List.length_append, hlen1, hlen2]; omega),
              List.getElem_append_right hge]
          have hL2_1 : L₂[us.length - 1 - L₁.length]'(by omega) = L₂[1]'(by omega) := by
            congr 1; omega
          rw [hL2_1]
          simp only [L₂, List.getElem_cons_succ, List.getElem_cons_zero]
      · intro j hj
        by_cases hj_lt : j < k - 2
        · have hj1_1 : j + 1 < L₁.length := by omega
          have hj_1 : j < L₁.length := by omega
          refine ⟨m₀, ?_, ?_⟩
          · rw [hGetUs j (Nat.lt_of_succ_lt hj) (by rw [List.length_append, hlen1, hlen2]; omega),
                List.getElem_append_left hj_1]
            linarith [(hL1_bound j hj_1).1]
          · rw [hGetUs (j + 1) hj (by rw [List.length_append, hlen1, hlen2]; omega),
                List.getElem_append_left hj1_1]
            linarith [(hL1_bound (j + 1) hj1_1).2]
        · by_cases hj_eq : j = k - 2
          · subst hj_eq
            have hj_1 : k - 2 < L₁.length := by omega
            have hj1_ge : L₁.length ≤ k - 2 + 1 := by omega
            refine ⟨m₀ + 1, ?_, ?_⟩
            · rw [hGetUs (k - 2) (Nat.lt_of_succ_lt hj)
                  (by rw [List.length_append, hlen1, hlen2]; omega),
                  List.getElem_append_left hj_1, hL1_last]
              push_cast; linarith
            · rw [hGetUs (k - 2 + 1) hj (by rw [List.length_append, hlen1, hlen2]; omega),
                  List.getElem_append_right hj1_ge]
              have hL2_0 : L₂[k - 2 + 1 - L₁.length]'(by omega) = L₂[0]'(by omega) := by
                congr 1; omega
              rw [hL2_0]
              simp only [L₂, List.getElem_cons_zero]
              push_cast; linarith
          · have hj_last : j = k - 1 := by omega
            subst hj_last
            have hj_ge : L₁.length ≤ k - 1 := by omega
            have hj1_ge : L₁.length ≤ k - 1 + 1 := by omega
            refine ⟨m₀ + 2, ?_, ?_⟩
            · rw [hGetUs (k - 1) (Nat.lt_of_succ_lt hj)
                  (by rw [List.length_append, hlen1, hlen2]; omega),
                  List.getElem_append_right hj_ge]
              have hL2_0 : L₂[k - 1 - L₁.length]'(by omega) = L₂[0]'(by omega) := by
                congr 1; omega
              rw [hL2_0]
              simp only [L₂, List.getElem_cons_zero]
              push_cast; linarith
            · rw [hGetUs (k - 1 + 1) hj (by rw [List.length_append, hlen1, hlen2]; omega),
                  List.getElem_append_right hj1_ge]
              have hL2_1 : L₂[k - 1 + 1 - L₁.length]'(by omega) = L₂[1]'(by omega) := by
                congr 1; omega
              rw [hL2_1]
              simp only [L₂, List.getElem_cons_succ, List.getElem_cons_zero]
              push_cast; linarith

    have hTopGeom :
        sqPerimParam 1 '' Set.Icc (5 / 2) (7 / 2) =
          {p : ℝ × ℝ | -1 / 2 ≤ p.1 ∧ p.1 ≤ 1 / 2 ∧ p.2 = 1} ∧
        ∀ s ∈ Set.Icc (5 / 2 : ℝ) (7 / 2),
          -1 / 2 ≤ (sqPerimParam 1 s).1 ∧ (sqPerimParam 1 s).1 ≤ 1 / 2 := by
      have hEval : ∀ s ∈ Set.Icc (5 / 2 : ℝ) (7 / 2), sqPerimParam 1 s = (3 - s, 1) := by
        intro s ⟨hs0, hs1⟩
        rw [show s = 2 * ((1 : ℤ) : ℝ) + (s - 2) by norm_num,
            hSideEq 1 (s - 2) ⟨by linarith, by linarith⟩]
        norm_num [sidePt]
        ring
      refine ⟨?_, ?_⟩
      · ext p
        constructor
        · rintro ⟨s, hs, rfl⟩
          rw [hEval s hs]
          exact ⟨by dsimp; linarith [hs.2], by dsimp; linarith [hs.1], rfl⟩
        · rintro ⟨hp1_lo, hp1_hi, hp2⟩
          refine ⟨3 - p.1, ⟨by linarith, by linarith⟩, ?_⟩
          rw [hEval (3 - p.1) ⟨by linarith, by linarith⟩]
          ext <;> dsimp <;> linarith
      · intro s hs
        rw [hEval s hs]
        exact ⟨by dsimp; linarith [hs.2], by dsimp; linarith [hs.1]⟩

    have hBotGeom :
        sqPerimParam 1 '' Set.Icc (13 / 2) (15 / 2) =
          {p : ℝ × ℝ | -1 / 2 ≤ p.1 ∧ p.1 ≤ 1 / 2 ∧ p.2 = -1} ∧
        ∀ s ∈ Set.Icc (13 / 2 : ℝ) (15 / 2),
          -1 / 2 ≤ (sqPerimParam 1 s).1 ∧ (sqPerimParam 1 s).1 ≤ 1 / 2 := by
      have hEval : ∀ s ∈ Set.Icc (13 / 2 : ℝ) (15 / 2), sqPerimParam 1 s = (-7 + s, -1) := by
        intro s ⟨hs0, hs1⟩
        rw [show s = 2 * ((3 : ℤ) : ℝ) + (s - 6) by norm_num,
            hSideEq 3 (s - 6) ⟨by linarith, by linarith⟩]
        norm_num [sidePt]
        ring
      refine ⟨?_, ?_⟩
      · ext p
        constructor
        · rintro ⟨s, hs, rfl⟩
          rw [hEval s hs]
          exact ⟨by dsimp; linarith [hs.1], by dsimp; linarith [hs.2], rfl⟩
        · rintro ⟨hp1_lo, hp1_hi, hp2⟩
          refine ⟨7 + p.1, ⟨by linarith, by linarith⟩, ?_⟩
          rw [hEval (7 + p.1) ⟨by linarith, by linarith⟩]
          ext <;> dsimp <;> linarith
      · intro s hs
        rw [hEval s hs]
        exact ⟨by dsimp; linarith [hs.1], by dsimp; linarith [hs.2]⟩

    have hCleanGeom :
        sqPerimParam 1 '' Set.Icc (-1 / 2) (5 / 2) =
          {p : ℝ × ℝ | 1 / 2 ≤ p.1 ∧ p.1 ≤ 1 ∧ |p.2| ≤ 1 ∧ (p.1 = 1 ∨ |p.2| = 1)} ∧
        ∀ s ∈ Set.Icc (-1 / 2 : ℝ) (5 / 2), 1 / 2 ≤ (sqPerimParam 1 s).1 := by
      have hEv1 : ∀ s ∈ Set.Icc (-1 / 2 : ℝ) 0, sqPerimParam 1 s = (1 + s, -1) := by
        intro s ⟨hs0, hs1⟩
        rw [show s = 2 * ((-1 : ℤ) : ℝ) + (s + 2) by norm_num,
            hSideEq (-1) (s + 2) ⟨by linarith, by linarith⟩]
        norm_num [sidePt]
        ring
      have hEv2 : ∀ s ∈ Set.Icc (0 : ℝ) 2, sqPerimParam 1 s = (1, -1 + s) := by
        intro s hs
        rw [show s = 2 * ((0 : ℤ) : ℝ) + s by norm_num, hSideEq 0 s hs]
        norm_num [sidePt]
      have hEv3 : ∀ s ∈ Set.Icc (2 : ℝ) (5 / 2), sqPerimParam 1 s = (3 - s, 1) := by
        intro s ⟨hs0, hs1⟩
        rw [show s = 2 * ((1 : ℤ) : ℝ) + (s - 2) by norm_num,
            hSideEq 1 (s - 2) ⟨by linarith, by linarith⟩]
        norm_num [sidePt]
        ring
      have hFwd : ∀ s ∈ Set.Icc (-1 / 2 : ℝ) (5 / 2),
          let p := sqPerimParam 1 s
          1 / 2 ≤ p.1 ∧ p.1 ≤ 1 ∧ |p.2| ≤ 1 ∧ (p.1 = 1 ∨ |p.2| = 1) := by
        intro s ⟨hs_lo, hs_hi⟩
        dsimp only
        by_cases h0 : s ≤ 0
        · rw [hEv1 s ⟨hs_lo, h0⟩]
          refine ⟨by dsimp; linarith, by dsimp; linarith, by norm_num, Or.inr (by norm_num)⟩
        · by_cases h2 : s ≤ 2
          · rw [hEv2 s ⟨by linarith, h2⟩]
            refine ⟨by norm_num, by norm_num, abs_le.mpr ⟨by dsimp; linarith, by dsimp; linarith⟩,
              Or.inl rfl⟩
          · rw [hEv3 s ⟨by linarith, hs_hi⟩]
            refine ⟨by dsimp; linarith, by dsimp; linarith, by norm_num, Or.inr (by norm_num)⟩
      refine ⟨?_, fun s hs => (hFwd s hs).1⟩
      ext p
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact hFwd s hs
      · rintro ⟨hp1_lo, hp1_hi, hp2_abs, hp_bdry⟩
        rcases abs_le.mp hp2_abs with ⟨hp2_lo, hp2_hi⟩
        rcases hp_bdry with hp1_eq | hp2_eq
        · refine ⟨1 + p.2, ⟨by linarith, by linarith⟩, ?_⟩
          rw [hEv2 (1 + p.2) ⟨by linarith, by linarith⟩]
          ext <;> dsimp <;> linarith
        · have hp2_cases : p.2 = 1 ∨ p.2 = -1 := eq_or_eq_neg_of_abs_eq hp2_eq
          rcases hp2_cases with hp2_pos | hp2_neg
          · refine ⟨3 - p.1, ⟨by linarith, by linarith⟩, ?_⟩
            rw [hEv3 (3 - p.1) ⟨by linarith, by linarith⟩]
            ext <;> dsimp <;> linarith
          · refine ⟨p.1 - 1, ⟨by linarith, by linarith⟩, ?_⟩
            rw [hEv1 (p.1 - 1) ⟨by linarith, by linarith⟩]
            ext <;> dsimp <;> linarith

    have hFarGeom :
        sqPerimParam 1 '' Set.Icc (7 / 2) (13 / 2) =
          {p : ℝ × ℝ | -1 ≤ p.1 ∧ p.1 ≤ -1 / 2 ∧ |p.2| ≤ 1 ∧ (p.1 = -1 ∨ |p.2| = 1)} ∧
        ∀ s ∈ Set.Icc (7 / 2 : ℝ) (13 / 2), (sqPerimParam 1 s).1 ≤ -1 / 2 := by
      have hEv1 : ∀ s ∈ Set.Icc (7 / 2 : ℝ) 4, sqPerimParam 1 s = (3 - s, 1) := by
        intro s ⟨hs0, hs1⟩
        rw [show s = 2 * ((1 : ℤ) : ℝ) + (s - 2) by norm_num,
            hSideEq 1 (s - 2) ⟨by linarith, by linarith⟩]
        norm_num [sidePt]
        ring
      have hEv2 : ∀ s ∈ Set.Icc (4 : ℝ) 6, sqPerimParam 1 s = (-1, 5 - s) := by
        intro s ⟨hs0, hs1⟩
        rw [show s = 2 * ((2 : ℤ) : ℝ) + (s - 4) by norm_num,
            hSideEq 2 (s - 4) ⟨by linarith, by linarith⟩]
        norm_num [sidePt]
        ring
      have hEv3 : ∀ s ∈ Set.Icc (6 : ℝ) (13 / 2), sqPerimParam 1 s = (-7 + s, -1) := by
        intro s ⟨hs0, hs1⟩
        rw [show s = 2 * ((3 : ℤ) : ℝ) + (s - 6) by norm_num,
            hSideEq 3 (s - 6) ⟨by linarith, by linarith⟩]
        norm_num [sidePt]
        ring
      have hFwd : ∀ s ∈ Set.Icc (7 / 2 : ℝ) (13 / 2),
          let p := sqPerimParam 1 s;
          (-1 : ℝ) ≤ p.1 ∧ p.1 ≤ -1 / 2 ∧ |p.2| ≤ 1 ∧ (p.1 = -1 ∨ |p.2| = 1) := by
        intro s ⟨hs_lo, hs_hi⟩
        dsimp only
        by_cases h4 : s ≤ 4
        · rw [hEv1 s ⟨hs_lo, h4⟩]
          refine ⟨by dsimp; linarith, by dsimp; linarith, by norm_num, Or.inr (by norm_num)⟩
        · by_cases h6 : s ≤ 6
          · rw [hEv2 s ⟨by linarith, h6⟩]
            refine ⟨by norm_num, by norm_num, abs_le.mpr ⟨by dsimp; linarith, by dsimp; linarith⟩,
              Or.inl rfl⟩
          · rw [hEv3 s ⟨by linarith, hs_hi⟩]
            refine ⟨by dsimp; linarith, by dsimp; linarith, by norm_num, Or.inr (by norm_num)⟩
      refine ⟨?_, fun s hs => (hFwd s hs).2.1⟩
      ext p
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact hFwd s hs
      · rintro ⟨hp1_lo, hp1_hi, hp2_abs, hp_bdry⟩
        rcases abs_le.mp hp2_abs with ⟨hp2_lo, hp2_hi⟩
        rcases hp_bdry with hp1_eq | hp2_eq
        · refine ⟨5 - p.2, ⟨by linarith, by linarith⟩, ?_⟩
          rw [hEv2 (5 - p.2) ⟨by linarith, by linarith⟩]
          ext <;> dsimp <;> linarith
        · have hp2_cases : p.2 = 1 ∨ p.2 = -1 := eq_or_eq_neg_of_abs_eq hp2_eq
          rcases hp2_cases with hp2_pos | hp2_neg
          · refine ⟨3 - p.1, ⟨by linarith, by linarith⟩, ?_⟩
            rw [hEv1 (3 - p.1) ⟨by linarith, by linarith⟩]
            ext <;> dsimp <;> linarith
          · refine ⟨7 + p.1, ⟨by linarith, by linarith⟩, ?_⟩
            rw [hEv3 (7 + p.1) ⟨by linarith, by linarith⟩]
            ext <;> dsimp <;> linarith

    refine ⟨hBridge, hBdryEvenFree, hPts5, ?_, ?_, ?_, ?_⟩
    · intro k hk3
      have h := hThreeSideParam (-1) (-1 / 2) (5 / 2) k (modelParamClean k) hk3
        (by norm_num) (by norm_num) (by unfold modelParamClean; norm_num)
      exact ⟨h.1, h.2, hCleanGeom.1, hCleanGeom.2⟩
    · intro k hk3
      have h := hUniformParam (5 / 2) (7 / 2) 1 k (modelParamTop k) hk3
        (by norm_num) (by norm_num) (by norm_num) rfl
      exact ⟨h.1, h.2, hTopGeom.1, hTopGeom.2⟩
    · intro k hk3
      have h := hThreeSideParam 1 (7 / 2) (13 / 2) k (modelParamFar k) hk3
        (by norm_num) (by norm_num) (by unfold modelParamFar; norm_num)
      exact ⟨h.1, h.2, hFarGeom.1, hFarGeom.2⟩
    · intro k hk3
      have h := hUniformParam (13 / 2) (15 / 2) 3 k (modelParamBot k) hk3
        (by norm_num) (by norm_num) (by norm_num) rfl
      exact ⟨h.1, h.2, hBotGeom.1, hBotGeom.2⟩

  
  
  
  have hPillar2 :
      (∀ (x₀ : ℝ) (n : ℕ) (V : List (ℝ × ℝ)), |x₀| ≤ 1 → 1 ≤ n →
        V = vertSubdiv2D x₀ n →
        V.length = n + 1 ∧
        IsSimpleChain2D V ∧
        (∀ h0 : 0 < V.length,
          V[0]'h0 = (x₀, -1) ∧
          V[V.length - 1]'(Nat.sub_lt h0 Nat.zero_lt_one) = (x₀, 1)) ∧
        polyArcSet2D V = polyArcSet2D (vertArc2D x₀) ∧
        polyArcSet2D (vertArc2D x₀) = {p ∈ closedSquare2 1 | p.1 = x₀} ∧
        (∀ c_x : ℝ, c_x < x₀ → ChainFanPosFrom (c_x, 0) V) ∧
        (∀ c_x : ℝ, x₀ < c_x → ChainFanPosFrom (c_x, 0) V.reverse)) ∧
      (∀ (x₀ : ℝ) (n : ℕ) (V A : List (ℝ × ℝ)) (Φ_up Φ_dn : ℝ × ℝ → ℝ × ℝ),
        |x₀| ≤ 1 → 2 ≤ A.length →
        n = A.length - 1 →
        V = vertSubdiv2D x₀ n →
        ChainEdgeAffOn V A Φ_up →
        ChainEdgeAffOn V.reverse A.reverse Φ_dn →
        (∀ p ∈ closedSquare2 1, p.1 = x₀ → Φ_up p = Φ_dn p) ∧
        Φ_up '' polyArcSet2D (vertArc2D x₀) = polyArcSet2D A) := by
    have hVertDecomp : ∀ (x₀ : ℝ) (n : ℕ) (V : List (ℝ × ℝ)), |x₀| ≤ 1 → 1 ≤ n →
        V = vertSubdiv2D x₀ n →
        (∀ p ∈ closedSquare2 1, p.1 = x₀ →
          ∃ (j : ℕ) (hj : j + 1 < V.length) (α : ℝ),
            α ∈ Set.Icc (0 : ℝ) 1 ∧
            p = (1 - α) • (V[j]'(Nat.lt_of_succ_lt hj)) + α • (V[j + 1]'hj)) ∧
        polyArcSet2D V = {p ∈ closedSquare2 1 | p.1 = x₀} := by
      intro x₀ n V hx₀ hn1 hV
      let y_fn : ℕ → ℝ := fun k => -1 + 2 * (k : ℝ) / (n : ℝ)
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
      have hlenV : V.length = n + 1 := by rw [hV]; exact List.length_ofFn
      have hGetV : ∀ (k : ℕ) (hk : k < V.length), V[k]'hk = (x₀, y_fn k) := by
        intro k hk
        subst hV
        simp only [vertSubdiv2D, List.getElem_ofFn, y_fn]
      have hy_step : ∀ k : ℕ, y_fn (k + 1) - y_fn k = 2 / (n : ℝ) := by
        intro k
        dsimp [y_fn]
        push_cast
        field_simp [hn_ne]
        ring
      have hDecomp : ∀ p ∈ closedSquare2 1, p.1 = x₀ →
          ∃ (j : ℕ) (hj : j + 1 < V.length) (α : ℝ),
            α ∈ Set.Icc (0 : ℝ) 1 ∧
            p = (1 - α) • (V[j]'(Nat.lt_of_succ_lt hj)) + α • (V[j + 1]'hj) := by
        intro p hp hp1
        rcases abs_le.mp hp.2 with ⟨hy_lo, hy_hi⟩
        let u : ℝ := (p.2 + 1) / 2 * (n : ℝ)
        have hu0 : 0 ≤ u := mul_nonneg (by linarith) (le_of_lt hn_pos)
        have hu_hi : u ≤ (n : ℝ) := by
          dsimp only [u]
          have h1 : (p.2 + 1) / 2 ≤ 1 := by linarith
          nlinarith
        let fl_nat : ℕ := (Int.floor u).toNat
        have hfl0 : 0 ≤ Int.floor u := Int.floor_nonneg.mpr hu0
        have hfl_cast : (fl_nat : ℝ) = (Int.floor u : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hfl0
        let j : ℕ := min (n - 1) fl_nat
        have hj_lt : j < n := Nat.lt_of_le_of_lt (min_le_left _ _) (by omega)
        have hjV : j + 1 < V.length := by omega
        have hy_in_j : y_fn j ≤ p.2 ∧ p.2 ≤ y_fn (j + 1) := by
          have hu_eq : p.2 = -1 + 2 * u / (n : ℝ) := by
            dsimp [u]
            field_simp [hn_ne]
            ring
          by_cases hcmp : fl_nat ≤ n - 1
          · have hj_eq : j = fl_nat := min_eq_right hcmp
            have hju_lo : (j : ℝ) ≤ u := by rw [hj_eq, hfl_cast]; exact Int.floor_le u
            have hju_hi : u ≤ ((j + 1 : ℕ) : ℝ) := by
              rw [hj_eq]; push_cast; rw [hfl_cast]; exact le_of_lt (Int.lt_floor_add_one u)
            rw [hu_eq]
            exact ⟨by dsimp [y_fn]; linarith [div_le_div_of_nonneg_right (by linarith : 2 * (j : ℝ) ≤ 2 * u) (le_of_lt hn_pos)],
                   by dsimp [y_fn]; linarith [div_le_div_of_nonneg_right (by linarith : 2 * u ≤ 2 * ((j + 1 : ℕ) : ℝ)) (le_of_lt hn_pos)]⟩
          · have hj_eq : j = n - 1 := min_eq_left (by omega)
            have hn_le_fl : n ≤ fl_nat := by omega
            have hn_le_u : (n : ℝ) ≤ u := by
              calc (n : ℝ) ≤ (fl_nat : ℝ) := Nat.cast_le.mpr hn_le_fl
                _ = (Int.floor u : ℝ) := hfl_cast
                _ ≤ u := Int.floor_le u
            have hu_eq_n : u = (n : ℝ) := le_antisymm hu_hi hn_le_u
            have hp2_eq : p.2 = 1 := by rw [hu_eq, hu_eq_n]; field_simp [hn_ne]; ring
            have hj1_eq : j + 1 = n := by omega
            have hy_j1 : y_fn (j + 1) = 1 := by
              rw [hj1_eq]; dsimp [y_fn]; field_simp [hn_ne]; ring
            have hy_j : y_fn j ≤ 1 := by linarith [hy_step j, div_pos (by norm_num : (0 : ℝ) < 2) hn_pos]
            exact ⟨by linarith, by linarith⟩
        let step : ℝ := 2 / (n : ℝ)
        have hstep_pos : 0 < step := div_pos (by norm_num) hn_pos
        have hstep_ne : step ≠ 0 := ne_of_gt hstep_pos
        let α : ℝ := (p.2 - y_fn j) / step
        have hα : α ∈ Set.Icc (0 : ℝ) 1 := by
          refine ⟨div_nonneg (by linarith [hy_in_j.1]) (le_of_lt hstep_pos), ?_⟩
          rw [div_le_one hstep_pos]
          linarith [hy_in_j.2, hy_step j]
        refine ⟨j, hjV, α, hα, ?_⟩
        rw [hGetV j (Nat.lt_of_succ_lt hjV), hGetV (j + 1) hjV]
        have hcomb_y : (1 - α) * y_fn j + α * y_fn (j + 1) = p.2 := by
          have hy1 : y_fn (j + 1) = y_fn j + step := by linarith [hy_step j]
          rw [hy1]
          dsimp [α]
          field_simp [hstep_ne]
          ring
        ext
        · dsimp; linarith
        · dsimp; exact hcomb_y.symm
      refine ⟨hDecomp, ?_⟩
      ext p
      constructor
      · intro hp
        unfold polyArcSet2D at hp
        rcases Set.mem_iUnion.mp hp with ⟨i, hi⟩
        have hi1 : i.val + 1 < V.length := Nat.add_lt_of_lt_sub i.isLt
        have hi0 : i.val < V.length := Nat.lt_of_succ_lt hi1
        rw [hGetV i.val hi0, hGetV (i.val + 1) hi1, segment_eq_image] at hi
        rcases hi with ⟨α, ⟨hα0, hα1⟩, rfl⟩
        have hy_i0 : -1 ≤ y_fn i.val := by
          dsimp [y_fn]
          have : 0 ≤ 2 * (i.val : ℝ) / (n : ℝ) :=
            div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (le_of_lt hn_pos)
          linarith
        have hy_i1 : y_fn (i.val + 1) ≤ 1 := by
          dsimp [y_fn]
          have hle : i.val + 1 ≤ n := by omega
          have : 2 * ((i.val + 1 : ℕ) : ℝ) / (n : ℝ) ≤ 2 := by
            have hdiv : ((i.val + 1 : ℕ) : ℝ) / (n : ℝ) ≤ 1 :=
              (div_le_one hn_pos).mpr (Nat.cast_le.mpr hle)
            have hrew : 2 * ((i.val + 1 : ℕ) : ℝ) / (n : ℝ) =
                2 * (((i.val + 1 : ℕ) : ℝ) / (n : ℝ)) := by ring
            linarith
          linarith
        have hy_le : y_fn i.val ≤ y_fn (i.val + 1) := by
          linarith [hy_step i.val, div_pos (by norm_num : (0 : ℝ) < 2) hn_pos]
        have hy_i0_hi : y_fn i.val ≤ 1 := le_trans hy_le hy_i1
        have hy_i1_lo : -1 ≤ y_fn (i.val + 1) := le_trans hy_i0 hy_le
        have hp1 : ((1 - α) • (x₀, y_fn i.val) + α • (x₀, y_fn (i.val + 1))).1 = x₀ := by
          dsimp; ring
        have hp2_val : ((1 - α) • (x₀, y_fn i.val) + α • (x₀, y_fn (i.val + 1))).2 =
            (1 - α) * y_fn i.val + α * y_fn (i.val + 1) := by dsimp
        refine ⟨⟨hp1.symm ▸ hx₀, ?_⟩, hp1⟩
        rw [hp2_val]
        have hlo_comb : -1 ≤ (1 - α) * y_fn i.val + α * y_fn (i.val + 1) := by
          have hA := mul_nonneg (sub_nonneg.mpr hα1) (by linarith : 0 ≤ y_fn i.val + 1)
          have hB := mul_nonneg hα0 (by linarith : 0 ≤ y_fn (i.val + 1) + 1)
          linarith
        have hhi_comb : (1 - α) * y_fn i.val + α * y_fn (i.val + 1) ≤ 1 := by
          have hA := mul_nonneg (sub_nonneg.mpr hα1) (by linarith : 0 ≤ 1 - y_fn i.val)
          have hB := mul_nonneg hα0 (by linarith : 0 ≤ 1 - y_fn (i.val + 1))
          linarith
        exact abs_le.mpr ⟨hlo_comb, hhi_comb⟩
      · rintro ⟨hp_sq, hp1⟩
        obtain ⟨j, hjV, α, hα, rfl⟩ := hDecomp p hp_sq hp1
        unfold polyArcSet2D
        rw [Set.mem_iUnion]
        refine ⟨⟨j, by omega⟩, ?_⟩
        rw [segment_eq_image]
        exact ⟨α, hα, rfl⟩

    have hVertArcEq : ∀ x₀ : ℝ, vertArc2D x₀ = vertSubdiv2D x₀ 1 := by
      intro x₀
      simp [vertArc2D, vertSubdiv2D, List.ofFn_succ]
      norm_num

    refine ⟨?_, ?_⟩
    · intro x₀ n V hx₀ hn1 hV
      let y_fn : ℕ → ℝ := fun k => -1 + 2 * (k : ℝ) / (n : ℝ)
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
      have hlenV : V.length = n + 1 := by rw [hV]; exact List.length_ofFn
      have hGetV : ∀ (k : ℕ) (hk : k < V.length), V[k]'hk = (x₀, y_fn k) := by
        intro k hk
        subst hV
        simp only [vertSubdiv2D, List.getElem_ofFn, y_fn]
      have hy_mono : ∀ {a b : ℕ}, a < b → y_fn a < y_fn b := by
        intro a b hab
        dsimp [y_fn]
        have hr : 2 * (a : ℝ) < 2 * (b : ℝ) := by
          have : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hab
          linarith
        linarith [div_lt_div_of_pos_right hr hn_pos]
      have hSegBnd : ∀ (k : ℕ) (hk : k + 1 < V.length) (p : ℝ × ℝ),
          p ∈ segment ℝ (V[k]'(Nat.lt_of_succ_lt hk)) (V[k + 1]'hk) →
          p.1 = x₀ ∧ y_fn k ≤ p.2 ∧ p.2 ≤ y_fn (k + 1) := by
        intro k hk p hp
        rw [hGetV k (Nat.lt_of_succ_lt hk), hGetV (k + 1) hk, segment_eq_image] at hp
        rcases hp with ⟨α, ⟨hα0, hα1⟩, rfl⟩
        have hlt := hy_mono (Nat.lt_succ_self k)
        exact ⟨by dsimp; ring, by dsimp; nlinarith, by dsimp; nlinarith⟩
      have hSetV := (hVertDecomp x₀ n V hx₀ hn1 hV).2
      have hSetArc : polyArcSet2D (vertArc2D x₀) = {p ∈ closedSquare2 1 | p.1 = x₀} :=
        (hVertDecomp x₀ 1 (vertArc2D x₀) hx₀ le_rfl (hVertArcEq x₀)).2
      refine ⟨hlenV, ?_, ?_, hSetV.trans hSetArc.symm, hSetArc, ?_, ?_⟩
      · 
        refine ⟨by omega, ?_, ?_, ?_⟩
        · rw [List.nodup_iff_injective_getElem]
          intro ⟨i, hi⟩ ⟨j, hj⟩ heq
          dsimp only at heq
          rw [hGetV i hi, hGetV j hj] at heq
          have hy_eq : y_fn i = y_fn j := congrArg Prod.snd heq
          rcases lt_trichotomy i j with hij | rfl | hji
          · exfalso; linarith [hy_mono hij]
          · rfl
          · exfalso; linarith [hy_mono hji]
        · intro ⟨i, hi⟩ p ⟨hp1, hp2⟩
          have hi2 : i + 2 < V.length := Nat.add_lt_of_lt_sub hi
          have hb1 := hSegBnd i (Nat.lt_of_succ_lt hi2) p hp1
          have hb2 := hSegBnd (i + 1) hi2 p hp2
          rw [Set.mem_singleton_iff, hGetV (i + 1) (Nat.lt_of_succ_lt hi2)]
          ext
          · exact hb1.1
          · linarith [hb1.2.2, hb2.2.1]
        · intro ⟨i, hi⟩ ⟨j, hj⟩ hne hne1 hne2
          dsimp only at hne hne1 hne2
          rw [Set.disjoint_left]
          intro p hp1 hp2
          have hb1 := hSegBnd i (Nat.add_lt_of_lt_sub hi) p hp1
          have hb2 := hSegBnd j (Nat.add_lt_of_lt_sub hj) p hp2
          have hord : i + 1 < j ∨ j + 1 < i := by omega
          rcases hord with hij | hji
          · linarith [hy_mono hij, hb1.2.2, hb2.2.1]
          · linarith [hy_mono hji, hb2.2.2, hb1.2.1]
      · 
        intro h0
        refine ⟨?_, ?_⟩
        · rw [hGetV 0 h0]; dsimp [y_fn]; norm_num
        · have hlast_eq : V[V.length - 1]'(Nat.sub_lt h0 Nat.zero_lt_one) = V[n]'(by omega) := by
            congr 1; omega
          rw [hlast_eq, hGetV n (by omega)]
          ext
          · rfl
          · dsimp [y_fn]; field_simp [hn_ne]; ring
      · 
        intro c_x hcx j hj
        rw [hGetV j (Nat.lt_of_succ_lt hj), hGetV (j + 1) hj]
        have hlt := hy_mono (Nat.lt_succ_self j)
        simp only [det2D]
        dsimp
        nlinarith
      · 
        intro c_x hcx j hj
        have hlenRev : V.reverse.length = n + 1 := by simp [hlenV]
        have hj0 : j < V.reverse.length := Nat.lt_of_succ_lt hj
        have h0_eq : V.reverse[j]'hj0 = V[n - j]'(by omega) := by
          rw [List.getElem_reverse hj0]; congr 1; omega
        have h1_eq : V.reverse[j + 1]'hj = V[n - 1 - j]'(by omega) := by
          rw [List.getElem_reverse hj]; congr 1; omega
        have hlt_idx : n - 1 - j < n - j := by omega
        rw [h0_eq, h1_eq, hGetV (n - j) (by omega), hGetV (n - 1 - j) (by omega)]
        have hlt_y := hy_mono hlt_idx
        simp only [det2D]
        dsimp
        nlinarith
    · 
      intro x₀ n V A Φ_up Φ_dn hx₀ hA2 hn_def hV ⟨hlen_up, hAff_up⟩ ⟨hlen_dn, hAff_dn⟩
      have hn1 : 1 ≤ n := by omega
      have hlenV : V.length = n + 1 := by rw [hV]; exact List.length_ofFn
      have hlenA : A.length = n + 1 := by omega
      obtain ⟨hDecomp, hSetV⟩ := hVertDecomp x₀ n V hx₀ hn1 hV
      have hSetArc : polyArcSet2D (vertArc2D x₀) = {p ∈ closedSquare2 1 | p.1 = x₀} :=
        (hVertDecomp x₀ 1 (vertArc2D x₀) hx₀ le_rfl (hVertArcEq x₀)).2
      refine ⟨?_, ?_⟩
      · intro p hp hp1
        obtain ⟨j, hjV, α, ⟨hα0, hα1⟩, rfl⟩ := hDecomp p hp hp1
        have hjA : j + 1 < A.length := by omega
        have hUp := hAff_up j hjV hjA α ⟨hα0, hα1⟩
        let j' : ℕ := n - 1 - j
        let α' : ℝ := 1 - α
        have hj'V : j' + 1 < V.reverse.length := by simp [hlenV]; omega
        have hj'A : j' + 1 < A.reverse.length := by simp [hlenA]; omega
        have hα' : α' ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [α']; linarith, by dsimp [α']; linarith⟩
        have hRevV0 : V.reverse[j']'(Nat.lt_of_succ_lt hj'V) = V[j + 1]'hjV := by
          rw [List.getElem_reverse]
          congr 1
          omega
        have hRevV1 : V.reverse[j' + 1]'hj'V = V[j]'(Nat.lt_of_succ_lt hjV) := by
          rw [List.getElem_reverse]
          congr 1
          omega
        have hRevA0 : A.reverse[j']'(Nat.lt_of_succ_lt hj'A) = A[j + 1]'hjA := by
          rw [List.getElem_reverse]
          congr 1
          omega
        have hRevA1 : A.reverse[j' + 1]'hj'A = A[j]'(Nat.lt_of_succ_lt hjA) := by
          rw [List.getElem_reverse]
          congr 1
          omega
        have hPtEq :
            (1 - α) • (V[j]'(Nat.lt_of_succ_lt hjV)) + α • (V[j + 1]'hjV) =
            (1 - α') • (V.reverse[j']'(Nat.lt_of_succ_lt hj'V)) + α' • (V.reverse[j' + 1]'hj'V) := by
          rw [hRevV0, hRevV1]
          dsimp [α']
          ext <;> dsimp <;> ring
        rw [hUp, hPtEq, hAff_dn j' hj'V hj'A α' hα', hRevA0, hRevA1]
        dsimp [α']
        ext <;> dsimp <;> ring
      · rw [hSetArc, ← hSetV]
        unfold polyArcSet2D
        rw [Set.image_iUnion]
        ext q
        simp only [Set.mem_iUnion]
        constructor
        · rintro ⟨i, hq⟩
          have hiV : i.val + 1 < V.length := Nat.add_lt_of_lt_sub i.isLt
          have hiA : i.val + 1 < A.length := by omega
          refine ⟨⟨i.val, by omega⟩, ?_⟩
          rw [segment_eq_image] at hq ⊢
          rcases hq with ⟨_, ⟨α, hα, rfl⟩, rfl⟩
          exact ⟨α, hα, (hAff_up i.val hiV hiA α hα).symm⟩
        · rintro ⟨i, hq⟩
          have hiA : i.val + 1 < A.length := Nat.add_lt_of_lt_sub i.isLt
          have hiV : i.val + 1 < V.length := by omega
          refine ⟨⟨i.val, by omega⟩, ?_⟩
          rw [segment_eq_image] at hq ⊢
          rcases hq with ⟨α, hα, rfl⟩
          exact ⟨_, ⟨α, hα, rfl⟩, hAff_up i.val hiV hiA α hα⟩

  
  
  
  have hOpenSpliceIdx : ∀ {α : Type} (A B S : List α),
      2 ≤ A.length → 2 ≤ B.length →
      (∀ hA : 0 < A.length, ∀ hB : 0 < B.length,
        A[A.length - 1]'(Nat.sub_lt hA Nat.zero_lt_one) = B[0]'hB) →
      S = A.dropLast ++ B →
      S.length = A.length + B.length - 1 ∧
      (∀ hS : 0 < S.length, ∀ hA : 0 < A.length, ∀ hB : 0 < B.length,
        S[0]'hS = A[0]'hA ∧
        S[S.length - 1]'(Nat.sub_lt hS Nat.zero_lt_one) =
          B[B.length - 1]'(Nat.sub_lt hB Nat.zero_lt_one)) ∧
      (∀ (j : ℕ) (hjA : j + 1 < A.length) (hjS : j + 1 < S.length),
        S[j]'(Nat.lt_of_succ_lt hjS) = A[j]'(Nat.lt_of_succ_lt hjA) ∧
        S[j + 1]'hjS = A[j + 1]'hjA) ∧
      (∀ (k j : ℕ) (hkB : k + 1 < B.length),
        j = (A.length - 1) + k →
        ∀ hjS : j + 1 < S.length,
          S[j]'(Nat.lt_of_succ_lt hjS) = B[k]'(Nat.lt_of_succ_lt hkB) ∧
          S[j + 1]'hjS = B[k + 1]'hkB) := by
    intro α A B S hA2 hB2 hMatch hS_def
    have hlenAd : A.dropLast.length = A.length - 1 := List.length_dropLast
    have hlenS : S.length = A.length + B.length - 1 := by
      rw [hS_def, List.length_append, hlenAd]; omega
    have hGetS : ∀ (idx : ℕ) (h1 : idx < S.length) (h2 : idx < (A.dropLast ++ B).length),
        S[idx]'h1 = (A.dropLast ++ B)[idx]'h2 := by
      intro idx h1 h2
      subst hS_def
      rfl
    refine ⟨hlenS, ?_, ?_, ?_⟩
    · intro hS hA hB
      refine ⟨?_, ?_⟩
      · have h0d : 0 < A.dropLast.length := by omega
        rw [hGetS 0 hS (by simp [hlenAd]; omega), List.getElem_append_left h0d, List.getElem_dropLast]
      · have hge : A.dropLast.length ≤ S.length - 1 := by omega
        rw [hGetS (S.length - 1) (Nat.sub_lt hS Nat.zero_lt_one) (by simp [hlenAd]; omega),
            List.getElem_append_right hge]
        congr 1
        omega
    · intro j hjA hjS
      have hjd : j < A.dropLast.length := by omega
      refine ⟨?_, ?_⟩
      · rw [hGetS j (Nat.lt_of_succ_lt hjS) (by simp [hlenAd]; omega),
            List.getElem_append_left hjd, List.getElem_dropLast]
      · by_cases hlt : j + 1 < A.length - 1
        · have hj1d : j + 1 < A.dropLast.length := by omega
          rw [hGetS (j + 1) hjS (by simp [hlenAd]; omega),
              List.getElem_append_left hj1d, List.getElem_dropLast]
        · have hge : A.dropLast.length ≤ j + 1 := by omega
          rw [hGetS (j + 1) hjS (by simp [hlenAd]; omega), List.getElem_append_right hge]
          have hB0 : B[j + 1 - A.dropLast.length]'(by omega) = B[0]'(by omega) := by
            congr 1; omega
          rw [hB0, ← hMatch (by omega) (by omega)]
          congr 1
          omega
    · intro k j hkB hj_eq hjS
      have hge0 : A.dropLast.length ≤ j := by omega
      have hge1 : A.dropLast.length ≤ j + 1 := by omega
      refine ⟨?_, ?_⟩
      · rw [hGetS j (Nat.lt_of_succ_lt hjS) (by simp [hlenAd]; omega),
            List.getElem_append_right hge0]
        congr 1
        omega
      · rw [hGetS (j + 1) hjS (by simp [hlenAd]; omega),
            List.getElem_append_right hge1]
        congr 1
        omega

  have hOpenFan : ∀ (c : ℝ × ℝ) (L₁ L₂ : List (ℝ × ℝ)),
      2 ≤ L₁.length → 2 ≤ L₂.length →
      (∀ h₁ : 0 < L₁.length, ∀ h₂ : 0 < L₂.length,
        L₁[L₁.length - 1]'(Nat.sub_lt h₁ Nat.zero_lt_one) = L₂[0]'h₂) →
      ChainFanPosFrom c L₁ → ChainFanPosFrom c L₂ →
      ChainFanPosFrom c (L₁.dropLast ++ L₂) := by
    intro c L₁ L₂ h1 h2 hMatch hFan1 hFan2 j hjS
    obtain ⟨hlenS, _, hLeft, hRight⟩ :=
      hOpenSpliceIdx L₁ L₂ (L₁.dropLast ++ L₂) h1 h2 hMatch rfl
    by_cases hj1 : j + 1 < L₁.length
    · obtain ⟨h0, h1'⟩ := hLeft j hj1 hjS
      rw [h0, h1']
      exact hFan1 j hj1
    · let k : ℕ := j - (L₁.length - 1)
      have hk : k + 1 < L₂.length := by omega
      obtain ⟨h0, h1'⟩ := hRight k j hk (by omega) hjS
      rw [h0, h1']
      exact hFan2 k hk

  have hOpenAffUnpack : ∀ (L₁ L₂ M₁ M₂ : List (ℝ × ℝ)) (Φ_s : ℝ × ℝ → ℝ × ℝ),
      2 ≤ L₁.length → 2 ≤ L₂.length → L₁.length = M₁.length → L₂.length = M₂.length →
      (∀ h₁ : 0 < L₁.length, ∀ h₂ : 0 < L₂.length,
        L₁[L₁.length - 1]'(Nat.sub_lt h₁ Nat.zero_lt_one) = L₂[0]'h₂) →
      (∀ h₁ : 0 < M₁.length, ∀ h₂ : 0 < M₂.length,
        M₁[M₁.length - 1]'(Nat.sub_lt h₁ Nat.zero_lt_one) = M₂[0]'h₂) →
      ChainEdgeAffOn (L₁.dropLast ++ L₂) (M₁.dropLast ++ M₂) Φ_s →
      ChainEdgeAffOn L₁ M₁ Φ_s ∧ ChainEdgeAffOn L₂ M₂ Φ_s := by
    intro L₁ L₂ M₁ M₂ Φ_s h1 h2 hlen1 hlen2 hMatchL hMatchM ⟨_, hAff⟩
    obtain ⟨hlenSL, _, hLeftL, hRightL⟩ :=
      hOpenSpliceIdx L₁ L₂ (L₁.dropLast ++ L₂) h1 h2 hMatchL rfl
    obtain ⟨hlenSM, _, hLeftM, hRightM⟩ :=
      hOpenSpliceIdx M₁ M₂ (M₁.dropLast ++ M₂) (by omega) (by omega) hMatchM rfl
    refine ⟨⟨hlen1, ?_⟩, ⟨hlen2, ?_⟩⟩
    · intro j hjL hjM α hα
      have hjSL : j + 1 < (L₁.dropLast ++ L₂).length := by omega
      have hjSM : j + 1 < (M₁.dropLast ++ M₂).length := by omega
      obtain ⟨hL0, hL1⟩ := hLeftL j hjL hjSL
      obtain ⟨hM0, hM1⟩ := hLeftM j hjM hjSM
      have h := hAff j hjSL hjSM α hα
      rwa [hL0, hL1, hM0, hM1] at h
    · intro k hkL hkM α hα
      let j := (L₁.length - 1) + k
      have hjSL : j + 1 < (L₁.dropLast ++ L₂).length := by omega
      have hjSM : j + 1 < (M₁.dropLast ++ M₂).length := by omega
      obtain ⟨hL0, hL1⟩ := hRightL k j hkL rfl hjSL
      obtain ⟨hM0, hM1⟩ := hRightM k j hkM (by dsimp [j]; omega) hjSM
      have h := hAff j hjSL hjSM α hα
      rwa [hL0, hL1, hM0, hM1] at h

  have hPairSpliceReal : ∀ (L₁ L₂ : List ℝ),
      2 ≤ L₁.length → 2 ≤ L₂.length →
      List.Pairwise (· < ·) L₁ → List.Pairwise (· < ·) L₂ →
      (∀ h₁ : 0 < L₁.length, ∀ h₂ : 0 < L₂.length,
        L₁[L₁.length - 1]'(Nat.sub_lt h₁ Nat.zero_lt_one) = L₂[0]'h₂) →
      List.Pairwise (· < ·) (L₁.dropLast ++ L₂) := by
    intro L₁ L₂ h1 h2 hP1 hP2 hMatch
    rw [List.pairwise_append]
    have hlen1d : L₁.dropLast.length = L₁.length - 1 := List.length_dropLast
    refine ⟨?_, hP2, ?_⟩
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      rw [List.getElem_dropLast hi, List.getElem_dropLast hj]
      exact List.pairwise_iff_getElem.mp hP1 i j (by omega) (by omega) hij
    · intro x hx y hy
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
      rw [List.getElem_dropLast hi]
      have hx_lt : L₁[i]'(by omega) < L₁[L₁.length - 1]'(by omega) :=
        List.pairwise_iff_getElem.mp hP1 i (L₁.length - 1) (by omega) (by omega) (by omega)
      rw [hMatch (by omega) (by omega)] at hx_lt
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · exact hx_lt
      · exact lt_trans hx_lt (List.pairwise_iff_getElem.mp hP2 0 k (by omega) hk hk_pos)

  have hParamPairSplice : ∀ (L₁ L₂ N₁ N₂ L N : List ℝ),
      2 ≤ L₁.length → 2 ≤ L₂.length → L₁.length = N₁.length → L₂.length = N₂.length →
      List.Pairwise (· < ·) L₁ → List.Pairwise (· < ·) L₂ →
      List.Pairwise (· < ·) N₁ → List.Pairwise (· < ·) N₂ →
      (∀ h₁ : 0 < L₁.length, ∀ h₂ : 0 < L₂.length,
        L₁[L₁.length - 1]'(Nat.sub_lt h₁ Nat.zero_lt_one) = L₂[0]'h₂) →
      (∀ h₁ : 0 < N₁.length, ∀ h₂ : 0 < N₂.length,
        N₁[N₁.length - 1]'(Nat.sub_lt h₁ Nat.zero_lt_one) = N₂[0]'h₂) →
      L = L₁.dropLast ++ L₂ →
      N = N₁.dropLast ++ N₂ →
      L.length = L₁.length + L₂.length - 1 ∧
      L.length = N.length ∧
      List.Pairwise (· < ·) L ∧
      List.Pairwise (· < ·) N ∧
      (∀ hL : 0 < L.length, ∀ h₁ : 0 < L₁.length, ∀ h₂ : 0 < L₂.length,
        L[0]'hL = L₁[0]'h₁ ∧
        L[L.length - 1]'(Nat.sub_lt hL Nat.zero_lt_one) =
          L₂[L₂.length - 1]'(Nat.sub_lt h₂ Nat.zero_lt_one)) ∧
      (∀ hN : 0 < N.length, ∀ h₁ : 0 < N₁.length, ∀ h₂ : 0 < N₂.length,
        N[0]'hN = N₁[0]'h₁ ∧
        N[N.length - 1]'(Nat.sub_lt hN Nat.zero_lt_one) =
          N₂[N₂.length - 1]'(Nat.sub_lt h₂ Nat.zero_lt_one)) ∧
      ∀ (j : ℕ) (hjL : j + 1 < L.length) (hjN : j + 1 < N.length),
        (∃ (hj₁ : j + 1 < L₁.length) (hn₁ : j + 1 < N₁.length),
          L[j]'(Nat.lt_of_succ_lt hjL) = L₁[j]'(Nat.lt_of_succ_lt hj₁) ∧
          L[j + 1]'hjL = L₁[j + 1]'hj₁ ∧
          N[j]'(Nat.lt_of_succ_lt hjN) = N₁[j]'(Nat.lt_of_succ_lt hn₁) ∧
          N[j + 1]'hjN = N₁[j + 1]'hn₁) ∨
        (∃ (k : ℕ) (hk₁ : k + 1 < L₂.length) (hk₂ : k + 1 < N₂.length),
          L[j]'(Nat.lt_of_succ_lt hjL) = L₂[k]'(Nat.lt_of_succ_lt hk₁) ∧
          L[j + 1]'hjL = L₂[k + 1]'hk₁ ∧
          N[j]'(Nat.lt_of_succ_lt hjN) = N₂[k]'(Nat.lt_of_succ_lt hk₂) ∧
          N[j + 1]'hjN = N₂[k + 1]'hk₂) := by
    intro L₁ L₂ N₁ N₂ L N h1 h2 hlen1 hlen2 hPL1 hPL2 hPN1 hPN2 hML hMN hL_def hN_def
    obtain ⟨hlenL, hEndsL, hLeftL, hRightL⟩ :=
      hOpenSpliceIdx L₁ L₂ L h1 h2 hML hL_def
    obtain ⟨hlenN, hEndsN, hLeftN, hRightN⟩ :=
      hOpenSpliceIdx N₁ N₂ N (by omega) (by omega) hMN hN_def
    have hPL : List.Pairwise (· < ·) L := by
      rw [hL_def]; exact hPairSpliceReal L₁ L₂ h1 h2 hPL1 hPL2 hML
    have hPN : List.Pairwise (· < ·) N := by
      rw [hN_def]; exact hPairSpliceReal N₁ N₂ (by omega) (by omega) hPN1 hPN2 hMN
    refine ⟨hlenL, by omega, hPL, hPN, hEndsL, hEndsN, ?_⟩
    intro j hjL hjN
    by_cases hj1 : j + 1 < L₁.length
    · have hn1 : j + 1 < N₁.length := by omega
      obtain ⟨hL0, hL1⟩ := hLeftL j hj1 hjL
      obtain ⟨hN0, hN1⟩ := hLeftN j hn1 hjN
      exact Or.inl ⟨hj1, hn1, hL0, hL1, hN0, hN1⟩
    · let k : ℕ := j - (L₁.length - 1)
      have hk1 : k + 1 < L₂.length := by omega
      have hk2 : k + 1 < N₂.length := by omega
      obtain ⟨hL0, hL1⟩ := hRightL k j hk1 (by omega) hjL
      obtain ⟨hN0, hN1⟩ := hRightN k j hk2 (by omega) hjN
      exact Or.inr ⟨k, hk1, hk2, hL0, hL1, hN0, hN1⟩

  have hClosedLoopIdx : ∀ {α : Type} (A B P : List α),
      2 ≤ A.length → 2 ≤ B.length →
      (∀ hA : 0 < A.length, ∀ hB : 0 < B.length,
        A[A.length - 1]'(Nat.sub_lt hA Nat.zero_lt_one) = B[0]'hB ∧
        B[B.length - 1]'(Nat.sub_lt hB Nat.zero_lt_one) = A[0]'hA) →
      P = A.dropLast ++ B.dropLast →
      P.length = (A.length - 1) + (B.length - 1) ∧
      (∀ (j : ℕ) (hjA : j + 1 < A.length) (hjP : j < P.length),
        P[j]'hjP = A[j]'(Nat.lt_of_succ_lt hjA) ∧
        P[(j + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hjP)) = A[j + 1]'hjA) ∧
      (∀ (k i : ℕ) (hkB : k + 1 < B.length),
        i = (A.length - 1) + k →
        ∀ hiP : i < P.length,
          P[i]'hiP = B[k]'(Nat.lt_of_succ_lt hkB) ∧
          P[(i + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hiP)) = B[k + 1]'hkB) := by
    intro α A B P hA2 hB2 hMatch hP_def
    have hlenAd : A.dropLast.length = A.length - 1 := List.length_dropLast
    have hlenBd : B.dropLast.length = B.length - 1 := List.length_dropLast
    have hlenP : P.length = (A.length - 1) + (B.length - 1) := by
      rw [hP_def, List.length_append, hlenAd, hlenBd]
    have hGetP : ∀ (idx : ℕ) (h1 : idx < P.length) (h2 : idx < (A.dropLast ++ B.dropLast).length),
        P[idx]'h1 = (A.dropLast ++ B.dropLast)[idx]'h2 := by
      intro idx h1 h2
      subst hP_def
      rfl
    obtain ⟨hAB, hBA⟩ := hMatch (by omega) (by omega)
    refine ⟨hlenP, ?_, ?_⟩
    · intro j hjA hjP
      have hjd : j < A.dropLast.length := by omega
      have hj1_lt : j + 1 < P.length := by omega
      have hmod : (j + 1) % P.length = j + 1 := Nat.mod_eq_of_lt hj1_lt
      have hP_mod : P[(j + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hjP)) =
          P[j + 1]'hj1_lt := by
        congr 1
      refine ⟨?_, ?_⟩
      · rw [hGetP j hjP (by simp [hlenAd, hlenBd]; omega),
            List.getElem_append_left hjd, List.getElem_dropLast]
      · rw [hP_mod]
        by_cases hlt : j + 1 < A.length - 1
        · have hj1d : j + 1 < A.dropLast.length := by omega
          rw [hGetP (j + 1) hj1_lt (by simp [hlenAd, hlenBd]; omega),
              List.getElem_append_left hj1d, List.getElem_dropLast]
        · have hge : A.dropLast.length ≤ j + 1 := by omega
          rw [hGetP (j + 1) hj1_lt (by simp [hlenAd, hlenBd]; omega),
              List.getElem_append_right hge, List.getElem_dropLast]
          have hB0 : B[j + 1 - A.dropLast.length]'(by omega) = B[0]'(by omega) := by
            congr 1; omega
          rw [hB0, ← hAB]
          congr 1; omega
    · intro k i hkB hi_eq hiP
      have hge : A.dropLast.length ≤ i := by omega
      refine ⟨?_, ?_⟩
      · rw [hGetP i hiP (by simp [hlenAd, hlenBd]; omega),
            List.getElem_append_right hge, List.getElem_dropLast]
        congr 1; omega
      · by_cases hlt : k + 1 < B.length - 1
        · have hi1_lt : i + 1 < P.length := by omega
          have hmod : (i + 1) % P.length = i + 1 := Nat.mod_eq_of_lt hi1_lt
          have hP_mod : P[(i + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hiP)) =
              P[i + 1]'hi1_lt := by
            congr 1
          have hge1 : A.dropLast.length ≤ i + 1 := by omega
          rw [hP_mod, hGetP (i + 1) hi1_lt (by simp [hlenAd, hlenBd]; omega),
              List.getElem_append_right hge1, List.getElem_dropLast]
          congr 1; omega
        · have hi1_eq : i + 1 = P.length := by omega
          have hmod : (i + 1) % P.length = 0 := by rw [hi1_eq, Nat.mod_self]
          have hP_mod : P[(i + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hiP)) =
              P[0]'(by omega) := by
            congr 1
          have h0d : 0 < A.dropLast.length := by omega
          rw [hP_mod, hGetP 0 (by omega) (by simp [hlenAd, hlenBd]; omega),
              List.getElem_append_left h0d, List.getElem_dropLast, ← hBA]
          congr 1; omega

  have hClosedFan : ∀ (x_lo x_hi : ℝ) (L₁ L₂ : List (ℝ × ℝ)),
      x_lo < x_hi → 4 ≤ L₁.length → 2 ≤ L₂.length →
      IsSimpleChain2D L₁ → IsSimpleChain2D L₂ →
      (∀ h₁ : 0 < L₁.length, ∀ h₂ : 0 < L₂.length,
        L₁[L₁.length - 1]'(Nat.sub_lt h₁ Nat.zero_lt_one) = L₂[0]'h₂ ∧
        L₂[L₂.length - 1]'(Nat.sub_lt h₂ Nat.zero_lt_one) = L₁[0]'h₁ ∧
        polyArcSet2D L₁ ∩ polyArcSet2D L₂ ⊆ {L₁[0]'h₁, L₂[0]'h₂}) →
      polyArcSet2D L₁ ∪ polyArcSet2D L₂ =
        {p : ℝ × ℝ | (x_lo ≤ p.1 ∧ p.1 ≤ x_hi ∧ |p.2| ≤ 1) ∧
          (p.1 = x_lo ∨ p.1 = x_hi ∨ |p.2| = 1)} →
      ChainFanPosFrom ((x_lo + x_hi) / 2, 0) L₁ →
      ChainFanPosFrom ((x_lo + x_hi) / 2, 0) L₂ →
      RectCenterFanData x_lo x_hi (L₁.dropLast ++ L₂.dropLast) := by
    intro x_lo x_hi L₁ L₂ hx h4 h2 hSC1 hSC2 hSplice hUnion hFan1 hFan2
    obtain ⟨hSimpP, hEdgeP⟩ :=
      hChain.2.2 L₁ L₂ (by omega) hSC1 hSC2 hSplice
    obtain ⟨hlenP, hLeftP, hRightP⟩ :=
      hClosedLoopIdx L₁ L₂ (L₁.dropLast ++ L₂.dropLast) (by omega) h2
        (fun h₁ h₂ => ⟨(hSplice h₁ h₂).1, (hSplice h₁ h₂).2.1⟩) rfl
    refine ⟨hx, by omega, hSimpP, hEdgeP.trans hUnion, ?_⟩
    intro i
    by_cases hi1 : i.val + 1 < L₁.length
    · obtain ⟨h0, h1⟩ := hLeftP i.val hi1 i.isLt
      rw [h0, h1]
      exact hFan1 i.val hi1
    · let k : ℕ := i.val - (L₁.length - 1)
      have hk : k + 1 < L₂.length := by omega
      obtain ⟨h0, h1⟩ := hRightP k i.val hk (by omega) i.isLt
      rw [h0, h1]
      exact hFan2 k hk

  have hClosedAffUnpack : ∀ (L₁ L₂ M₁ M₂ : List (ℝ × ℝ)) (Φ_s : ℝ × ℝ → ℝ × ℝ),
      2 ≤ L₁.length → 2 ≤ L₂.length → L₁.length = M₁.length → L₂.length = M₂.length →
      (∀ h₁ : 0 < L₁.length, ∀ h₂ : 0 < L₂.length,
        L₁[L₁.length - 1]'(Nat.sub_lt h₁ Nat.zero_lt_one) = L₂[0]'h₂ ∧
        L₂[L₂.length - 1]'(Nat.sub_lt h₂ Nat.zero_lt_one) = L₁[0]'h₁) →
      (∀ h₁ : 0 < M₁.length, ∀ h₂ : 0 < M₂.length,
        M₁[M₁.length - 1]'(Nat.sub_lt h₁ Nat.zero_lt_one) = M₂[0]'h₂ ∧
        M₂[M₂.length - 1]'(Nat.sub_lt h₂ Nat.zero_lt_one) = M₁[0]'h₁) →
      PolyBdryEdgeAffOn (L₁.dropLast ++ L₂.dropLast) (M₁.dropLast ++ M₂.dropLast) Φ_s →
      ChainEdgeAffOn L₁ M₁ Φ_s ∧ ChainEdgeAffOn L₂ M₂ Φ_s := by
    intro L₁ L₂ M₁ M₂ Φ_s h1 h2 hlen1 hlen2 hML hMM ⟨_, hPolyAff⟩
    obtain ⟨hlenPL, hLeftL, hRightL⟩ :=
      hClosedLoopIdx L₁ L₂ (L₁.dropLast ++ L₂.dropLast) h1 h2 hML rfl
    obtain ⟨hlenPM, hLeftM, hRightM⟩ :=
      hClosedLoopIdx M₁ M₂ (M₁.dropLast ++ M₂.dropLast) (by omega) (by omega) hMM rfl
    refine ⟨⟨hlen1, ?_⟩, ⟨hlen2, ?_⟩⟩
    · intro j hjL hjM α hα
      have hjPL : j < (L₁.dropLast ++ L₂.dropLast).length := by omega
      have hjPM : j < (M₁.dropLast ++ M₂.dropLast).length := by omega
      obtain ⟨hL0, hL1⟩ := hLeftL j hjL hjPL
      obtain ⟨hM0, hM1⟩ := hLeftM j hjM hjPM
      have h := hPolyAff ⟨j, hjPL⟩ hjPM α hα
      dsimp only at h
      rwa [hL0, hL1, hM0, hM1] at h
    · intro k hkL hkM α hα
      let i := (L₁.length - 1) + k
      have hiPL : i < (L₁.dropLast ++ L₂.dropLast).length := by omega
      have hiPM : i < (M₁.dropLast ++ M₂.dropLast).length := by omega
      obtain ⟨hL0, hL1⟩ := hRightL k i hkL rfl hiPL
      obtain ⟨hM0, hM1⟩ := hRightM k i hkM (by dsimp [i]; omega) hiPM
      have h := hPolyAff ⟨i, hiPL⟩ hiPM α hα
      dsimp only at h
      rwa [hL0, hL1, hM0, hM1] at h

  
  
  
  intro hProp₁ hProp₂ hu0 hu8 hub huc hud hua8 hEnd₁ hEnd₂
  intro k_clean k_top k_far k_bot n₁ n₂ R_far R_mid R_clean Q_far Q_mid Q_clean

  obtain ⟨hBridge, hBdryEF, ⟨hPt_m12, hPt_52, hPt_72, hPt_132, hPt_152⟩,
          hMClean, hMTop, hMFar, hMBot⟩ := hPillar1
  obtain ⟨hVert, hVertSeam⟩ := hPillar2

  have hA1_len : 2 ≤ A₁_dir.length := hProp₁.1
  have hA2_len : 2 ≤ A₂_dir.length := hProp₂.1
  have hn₁_def : n₁ = A₁_dir.length - 1 := rfl
  have hn₂_def : n₂ = A₂_dir.length - 1 := rfl
  have hn1_pos : 1 ≤ n₁ := by omega
  have hn2_pos : 1 ≤ n₂ := by omega

  
  let ν₁ := bdryParamList u_a1 u_b1
  let ν₂ := bdryParamList u_b1 u_c2
  let ν₃ := bdryParamList u_c2 u_d2
  let ν₄ := bdryParamList u_d2 (u_a1 + 8)

  have hEF_ν₁ : IsEvenFreeParamChain u_a1 u_b1 ν₁ :=
    hBdryEF u_a1 u_b1 hu0 hub (by linarith)
  have hEF_ν₂ : IsEvenFreeParamChain u_b1 u_c2 ν₂ :=
    hBdryEF u_b1 u_c2 (by linarith) huc (by linarith)
  have hEF_ν₃ : IsEvenFreeParamChain u_c2 u_d2 ν₃ :=
    hBdryEF u_c2 u_d2 (by linarith) hud (by linarith)
  have hEF_ν₄ : IsEvenFreeParamChain u_d2 (u_a1 + 8) ν₄ :=
    hBdryEF u_d2 (u_a1 + 8) (by linarith) hua8 (by linarith)

  have hk_clean_3 : 3 ≤ k_clean := by have := hEF_ν₁.1; dsimp [k_clean, ν₁] at *; omega
  have hk_top_3 : 3 ≤ k_top := by have := hEF_ν₂.1; dsimp [k_top, ν₂] at *; omega
  have hk_far_3 : 3 ≤ k_far := by have := hEF_ν₃.1; dsimp [k_far, ν₃] at *; omega
  have hk_bot_3 : 3 ≤ k_bot := by have := hEF_ν₄.1; dsimp [k_bot, ν₄] at *; omega

  have hν₁_len : ν₁.length = k_clean + 1 := by have := hEF_ν₁.1; dsimp [k_clean, ν₁] at *; omega
  have hν₂_len : ν₂.length = k_top + 1 := by have := hEF_ν₂.1; dsimp [k_top, ν₂] at *; omega
  have hν₃_len : ν₃.length = k_far + 1 := by have := hEF_ν₃.1; dsimp [k_far, ν₃] at *; omega
  have hν₄_len : ν₄.length = k_bot + 1 := by have := hEF_ν₄.1; dsimp [k_bot, ν₄] at *; omega

  let B_clean := bdryChain2D u_a1 u_b1
  let B_top := bdryChain2D u_b1 u_c2
  let B_far := bdryChain2D u_c2 u_d2
  let B_bot := bdryChain2D u_d2 (u_a1 + 8)

  obtain ⟨_, _, hEnds_Bc, _, _, hAff_Bc⟩ :=
    hBridge u_a1 u_b1 ν₁ B_clean hub (by linarith) hEF_ν₁ rfl
  obtain ⟨_, _, hEnds_Bt, _, _, hAff_Bt⟩ :=
    hBridge u_b1 u_c2 ν₂ B_top huc (by linarith) hEF_ν₂ rfl
  obtain ⟨_, _, hEnds_Bf, _, _, hAff_Bf⟩ :=
    hBridge u_c2 u_d2 ν₃ B_far hud (by linarith) hEF_ν₃ rfl
  obtain ⟨_, _, hEnds_Bb, _, _, hAff_Bb⟩ :=
    hBridge u_d2 (u_a1 + 8) ν₄ B_bot hua8 (by linarith) hEF_ν₄ rfl

  have hBc_len : B_clean.length = k_clean + 1 := by
    change (ν₁.map (sqPerimParam 1)).length = k_clean + 1
    rw [List.length_map, hν₁_len]
  have hBt_len : B_top.length = k_top + 1 := by
    change (ν₂.map (sqPerimParam 1)).length = k_top + 1
    rw [List.length_map, hν₂_len]
  have hBf_len : B_far.length = k_far + 1 := by
    change (ν₃.map (sqPerimParam 1)).length = k_far + 1
    rw [List.length_map, hν₃_len]
  have hBb_len : B_bot.length = k_bot + 1 := by
    change (ν₄.map (sqPerimParam 1)).length = k_bot + 1
    rw [List.length_map, hν₄_len]

  have hua1_8 : sqPerimParam 1 (u_a1 + 8) = sqPerimParam 1 u_a1 := by
    simpa using hCalc.2.1 u_a1 1

  
  let μ₁ := modelParamClean k_clean
  let μ₂ := modelParamTop k_top
  let μ₃ := modelParamFar k_far
  let μ₄ := modelParamBot k_bot

  obtain ⟨hμ₁_len_raw, hEF_μ₁_raw, hSet_Mc, hX_Mc⟩ := hMClean k_clean hk_clean_3
  obtain ⟨hμ₂_len_raw, hEF_μ₂_raw, hSet_Mt, hX_Mt⟩ := hMTop k_top hk_top_3
  obtain ⟨hμ₃_len_raw, hEF_μ₃_raw, hSet_Mf, hX_Mf⟩ := hMFar k_far hk_far_3
  obtain ⟨hμ₄_len_raw, hEF_μ₄_raw, hSet_Mb, hX_Mb⟩ := hMBot k_bot hk_bot_3

  have hμ₁_len : μ₁.length = k_clean + 1 := hμ₁_len_raw
  have hμ₂_len : μ₂.length = k_top + 1 := hμ₂_len_raw
  have hμ₃_len : μ₃.length = k_far + 1 := hμ₃_len_raw
  have hμ₄_len : μ₄.length = k_bot + 1 := hμ₄_len_raw

  have hEF_μ₁ : IsEvenFreeParamChain (-1 / 2) (5 / 2) μ₁ := hEF_μ₁_raw
  have hEF_μ₂ : IsEvenFreeParamChain (5 / 2) (7 / 2) μ₂ := hEF_μ₂_raw
  have hEF_μ₃ : IsEvenFreeParamChain (7 / 2) (13 / 2) μ₃ := hEF_μ₃_raw
  have hEF_μ₄ : IsEvenFreeParamChain (13 / 2) (15 / 2) μ₄ := hEF_μ₄_raw

  let M_clean := μ₁.map (sqPerimParam 1)
  let M_top := μ₂.map (sqPerimParam 1)
  let M_far := μ₃.map (sqPerimParam 1)
  let M_bot := μ₄.map (sqPerimParam 1)

  obtain ⟨h4_Mc, hSC_Mc, hEnds_Mc, hArc_Mc, hFan_Mc, hAff_Mc⟩ :=
    hBridge (-1 / 2) (5 / 2) μ₁ M_clean (by norm_num) (by norm_num) hEF_μ₁ rfl
  obtain ⟨h4_Mt, hSC_Mt, hEnds_Mt, hArc_Mt, hFan_Mt, hAff_Mt⟩ :=
    hBridge (5 / 2) (7 / 2) μ₂ M_top (by norm_num) (by norm_num) hEF_μ₂ rfl
  obtain ⟨h4_Mf, hSC_Mf, hEnds_Mf, hArc_Mf, hFan_Mf, hAff_Mf⟩ :=
    hBridge (7 / 2) (13 / 2) μ₃ M_far (by norm_num) (by norm_num) hEF_μ₃ rfl
  obtain ⟨h4_Mb, hSC_Mb, hEnds_Mb, hArc_Mb, hFan_Mb, hAff_Mb⟩ :=
    hBridge (13 / 2) (15 / 2) μ₄ M_bot (by norm_num) (by norm_num) hEF_μ₄ rfl

  have hMc_len : M_clean.length = k_clean + 1 := by
    change (μ₁.map (sqPerimParam 1)).length = k_clean + 1
    rw [List.length_map, hμ₁_len]
  have hMt_len : M_top.length = k_top + 1 := by
    change (μ₂.map (sqPerimParam 1)).length = k_top + 1
    rw [List.length_map, hμ₂_len]
  have hMf_len : M_far.length = k_far + 1 := by
    change (μ₃.map (sqPerimParam 1)).length = k_far + 1
    rw [List.length_map, hμ₃_len]
  have hMb_len : M_bot.length = k_bot + 1 := by
    change (μ₄.map (sqPerimParam 1)).length = k_bot + 1
    rw [List.length_map, hμ₄_len]

  
  let V₁ := vertSubdiv2D (1 / 2) n₁
  let V₂ := vertSubdiv2D (-1 / 2) n₂

  obtain ⟨hV₁_len, hSC_V₁, hEnds_V₁, hArc_V₁_eq, hArc_vert1, hFanUp_V₁, hFanDn_V₁⟩ :=
    hVert (1 / 2) n₁ V₁ (by norm_num) hn1_pos rfl
  obtain ⟨hV₂_len, hSC_V₂, hEnds_V₂, hArc_V₂_eq, hArc_vert2, hFanUp_V₂, hFanDn_V₂⟩ :=
    hVert (-1 / 2) n₂ V₂ (by norm_num) hn2_pos rfl

  have hArc_V₁ : polyArcSet2D V₁ = {p ∈ closedSquare2 1 | p.1 = 1 / 2} :=
    hArc_V₁_eq.trans hArc_vert1
  have hArc_V₂ : polyArcSet2D V₂ = {p ∈ closedSquare2 1 | p.1 = -1 / 2} :=
    hArc_V₂_eq.trans hArc_vert2

  obtain ⟨hSC_V₁r, hArc_V₁r_eq⟩ := hChain.1 V₁ hSC_V₁
  obtain ⟨hSC_V₂r, hArc_V₂r_eq⟩ := hChain.1 V₂ hSC_V₂

  have hEnds_Rev : ∀ (L : List (ℝ × ℝ)) (a b : ℝ × ℝ),
      2 ≤ L.length →
      (∀ h0 : 0 < L.length, L[0]'h0 = a ∧ L[L.length - 1]'(Nat.sub_lt h0 Nat.zero_lt_one) = b) →
      ∀ h0r : 0 < L.reverse.length,
        L.reverse[0]'h0r = b ∧
        L.reverse[L.reverse.length - 1]'(Nat.sub_lt h0r Nat.zero_lt_one) = a := by
    intro L a b hL2 hEnds h0r
    obtain ⟨h0a, hLb⟩ := hEnds (by omega)
    refine ⟨?_, ?_⟩
    · rw [List.getElem_reverse h0r]
      simpa using hLb
    · rw [List.getElem_reverse]
      have hidx : L.length - 1 - (L.reverse.length - 1) = 0 := by simp
      simpa [hidx] using h0a

  have hEnds_V₁r := hEnds_Rev V₁ (1 / 2, -1) (1 / 2, 1) (by omega) hEnds_V₁
  have hEnds_V₂r := hEnds_Rev V₂ (-1 / 2, -1) (-1 / 2, 1) (by omega) hEnds_V₂
  have hEnds_A₁r := hEnds_Rev A₁_dir (sqPerimParam 1 u_a1) (sqPerimParam 1 u_b1) hA1_len hEnd₁
  have hEnds_A₂r := hEnds_Rev A₂_dir (sqPerimParam 1 u_d2) (sqPerimParam 1 u_c2) hA2_len hEnd₂

  
  have hRect_far : RectCenterFanData (-1) (-1 / 2) R_far := by
    have hc : ((-1 : ℝ) + (-1 / 2)) / 2 = -3 / 4 := by norm_num
    refine hClosedFan (-1) (-1 / 2) M_far V₂ (by norm_num) h4_Mf (by omega)
      hSC_Mf hSC_V₂ ?_ ?_ ?_ ?_
    · intro h1 h2
      obtain ⟨hMf0, hMfL⟩ := hEnds_Mf h1
      obtain ⟨hV20, hV2L⟩ := hEnds_V₂ h2
      rw [hPt_72] at hMf0
      rw [hPt_132] at hMfL
      refine ⟨hMfL.trans hV20.symm, hV2L.trans hMf0.symm, ?_⟩
      intro p ⟨hpM, hpV⟩
      rw [hArc_Mf, hSet_Mf] at hpM
      rw [hArc_V₂] at hpV
      rcases hpM with ⟨_, _, _, hp_or⟩
      rcases hpV with ⟨_, hp1⟩
      rw [hMf0, hV20, Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases hp_or with h_m1 | hp2_abs
      · linarith
      · rcases eq_or_eq_neg_of_abs_eq hp2_abs with hp2 | hp2
        · left; ext <;> dsimp <;> linarith
        · right; ext <;> dsimp <;> linarith
    · rw [hArc_Mf, hSet_Mf, hArc_V₂]
      ext p
      simp only [closedSquare2, Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro (⟨hlo, hhi, h2, h_or⟩ | ⟨⟨_, h2⟩, heq⟩)
        · refine ⟨⟨hlo, hhi, h2⟩, ?_⟩
          rcases h_or with h1 | h2'
          · exact Or.inl h1
          · exact Or.inr (Or.inr h2')
        · exact ⟨⟨by linarith, by linarith, h2⟩, Or.inr (Or.inl heq)⟩
      · rintro ⟨⟨hlo, hhi, h2⟩, h1 | h1 | h2'⟩
        · exact Or.inl ⟨hlo, hhi, h2, Or.inl h1⟩
        · exact Or.inr ⟨⟨abs_le.mpr ⟨by linarith, by linarith⟩, h2⟩, h1⟩
        · exact Or.inl ⟨hlo, hhi, h2, Or.inr h2'⟩
    · rw [hc]; exact hFan_Mf (-3 / 4) (by norm_num)
    · rw [hc]; exact hFanUp_V₂ (-3 / 4) (by norm_num)

  have hLen_far : R_far.length = Q_far.length := by
    change (M_far.dropLast ++ V₂.dropLast).length = (B_far.dropLast ++ A₂_dir.dropLast).length
    simp only [List.length_append, List.length_dropLast, hMf_len, hV₂_len, hBf_len]
    omega

  
  have hRect_clean : RectCenterFanData (1 / 2) 1 R_clean := by
    have hc : ((1 / 2 : ℝ) + 1) / 2 = 3 / 4 := by norm_num
    refine hClosedFan (1 / 2) 1 M_clean V₁.reverse (by norm_num) h4_Mc
      (by rw [List.length_reverse]; omega) hSC_Mc hSC_V₁r ?_ ?_ ?_ ?_
    · intro h1 h2
      obtain ⟨hMc0, hMcL⟩ := hEnds_Mc h1
      obtain ⟨hVr0, hVrL⟩ := hEnds_V₁r h2
      rw [hPt_m12] at hMc0
      rw [hPt_52] at hMcL
      refine ⟨hMcL.trans hVr0.symm, hVrL.trans hMc0.symm, ?_⟩
      intro p ⟨hpM, hpV⟩
      rw [hArc_Mc, hSet_Mc] at hpM
      rw [hArc_V₁r_eq, hArc_V₁] at hpV
      rcases hpM with ⟨_, _, _, hp_or⟩
      rcases hpV with ⟨_, hp1⟩
      rw [hMc0, hVr0, Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases hp_or with h_p1 | hp2_abs
      · linarith
      · rcases eq_or_eq_neg_of_abs_eq hp2_abs with hp2 | hp2
        · right; ext <;> dsimp <;> linarith
        · left; ext <;> dsimp <;> linarith
    · rw [hArc_Mc, hSet_Mc, hArc_V₁r_eq, hArc_V₁]
      ext p
      simp only [closedSquare2, Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro (⟨hlo, hhi, h2, h_or⟩ | ⟨⟨_, h2⟩, heq⟩)
        · refine ⟨⟨hlo, hhi, h2⟩, ?_⟩
          rcases h_or with h1 | h2'
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr h2')
        · exact ⟨⟨by linarith, by linarith, h2⟩, Or.inl heq⟩
      · rintro ⟨⟨hlo, hhi, h2⟩, h1 | h1 | h2'⟩
        · exact Or.inr ⟨⟨abs_le.mpr ⟨by linarith, by linarith⟩, h2⟩, h1⟩
        · exact Or.inl ⟨hlo, hhi, h2, Or.inl h1⟩
        · exact Or.inl ⟨hlo, hhi, h2, Or.inr h2'⟩
    · rw [hc]; exact hFan_Mc (3 / 4) (by norm_num)
    · rw [hc]; exact hFanDn_V₁ (3 / 4) (by norm_num)

  have hLen_clean : R_clean.length = Q_clean.length := by
    change (M_clean.dropLast ++ V₁.reverse.dropLast).length =
      (B_clean.dropLast ++ A₁_dir.reverse.dropLast).length
    simp only [List.length_append, List.length_dropLast, List.length_reverse,
      hMc_len, hV₁_len, hBc_len]
    omega

  
  let C_br := M_bot.dropLast ++ V₁
  let C_brt := C_br.dropLast ++ M_top

  have hR_mid_eq : C_brt.dropLast ++ V₂.reverse.dropLast = R_mid := by
    have hV1_ne : V₁ ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hMt_ne : M_top ≠ [] := List.ne_nil_of_length_pos (by omega)
    dsimp only [C_brt, C_br, R_mid, slabModelPolyMid, M_bot, M_top, V₁, V₂, μ₂, μ₄]
    rw [List.dropLast_append_of_ne_nil hMt_ne, List.dropLast_append_of_ne_nil hV1_ne]

  have hSplice_br :
      C_br.length = M_bot.length + V₁.length - 1 ∧
      IsSimpleChain2D C_br ∧
      (∀ (h₁ : 0 < M_bot.length) (h₂ : 0 < V₁.length) (h : 0 < C_br.length),
        C_br[0]'h = M_bot[0]'h₁ ∧
        C_br[C_br.length - 1]'(Nat.sub_lt h Nat.zero_lt_one) =
          V₁[V₁.length - 1]'(Nat.sub_lt h₂ Nat.zero_lt_one)) ∧
      polyArcSet2D C_br = polyArcSet2D M_bot ∪ polyArcSet2D V₁ := by
    exact hChain.2.1 M_bot V₁ hSC_Mb hSC_V₁ (by
      intro h₁ h₂
      obtain ⟨hMb0, hMbL⟩ := hEnds_Mb h₁
      obtain ⟨hV10, hV1L⟩ := hEnds_V₁ h₂
      rw [hPt_132] at hMb0
      rw [hPt_152] at hMbL
      refine ⟨hMbL.trans hV10.symm, ?_, ?_⟩
      · rw [hMb0, hV1L]; intro heq; have := congrArg Prod.fst heq; norm_num at this
      · intro p ⟨hpB, hpV⟩
        rw [hArc_Mb, hSet_Mb] at hpB
        rw [hArc_V₁] at hpV
        rw [hV10, Set.mem_singleton_iff]
        ext <;> [ exact hpV.2 ; exact hpB.2.2 ])

  have hC_br_len : C_br.length = k_bot + n₁ + 1 := by
    have h1 : C_br.length = M_bot.length + V₁.length - 1 := hSplice_br.1
    omega

  have hC_br_ends : ∀ h0 : 0 < C_br.length,
      C_br[0]'h0 = (-1 / 2, -1) ∧
      C_br[C_br.length - 1]'(Nat.sub_lt h0 Nat.zero_lt_one) = (1 / 2, 1) := by
    intro h0
    obtain ⟨h0_eq, hL_eq⟩ := hSplice_br.2.2.1 (by omega) (by omega) h0
    obtain ⟨hMb0, _⟩ := hEnds_Mb (by omega)
    obtain ⟨_, hV1L⟩ := hEnds_V₁ (by omega)
    rw [hPt_132] at hMb0
    exact ⟨h0_eq.trans hMb0, hL_eq.trans hV1L⟩

  have hFan_br : ChainFanPosFrom (0, 0) C_br :=
    hOpenFan (0, 0) M_bot V₁ (by omega) (by omega)
      (fun h₁ h₂ => (hEnds_Mb h₁).2.trans (hPt_152.trans (hEnds_V₁ h₂).1.symm))
      (hFan_Mb 0 (by norm_num))
      (hFanUp_V₁ 0 (by norm_num))

  have hSplice_brt :
      C_brt.length = C_br.length + M_top.length - 1 ∧
      IsSimpleChain2D C_brt ∧
      (∀ (h₁ : 0 < C_br.length) (h₂ : 0 < M_top.length) (h : 0 < C_brt.length),
        C_brt[0]'h = C_br[0]'h₁ ∧
        C_brt[C_brt.length - 1]'(Nat.sub_lt h Nat.zero_lt_one) =
          M_top[M_top.length - 1]'(Nat.sub_lt h₂ Nat.zero_lt_one)) ∧
      polyArcSet2D C_brt = polyArcSet2D C_br ∪ polyArcSet2D M_top := by
    exact hChain.2.1 C_br M_top hSplice_br.2.1 hSC_Mt (by
      intro h₁ h₂
      obtain ⟨hC0, hCL⟩ := hC_br_ends h₁
      obtain ⟨hMt0, hMtL⟩ := hEnds_Mt h₂
      rw [hPt_52] at hMt0
      rw [hPt_72] at hMtL
      refine ⟨hCL.trans hMt0.symm, ?_, ?_⟩
      · rw [hC0, hMtL]; intro heq; have := congrArg Prod.snd heq; norm_num at this
      · intro p ⟨hpC, hpT⟩
        rw [hSplice_br.2.2.2] at hpC
        rw [hArc_Mt, hSet_Mt] at hpT
        rw [hMt0, Set.mem_singleton_iff]
        rcases hpC with hpB | hpV
        · rw [hArc_Mb, hSet_Mb] at hpB
          exfalso; linarith [hpB.2.2, hpT.2.2]
        · rw [hArc_V₁] at hpV
          ext <;> [ exact hpV.2 ; exact hpT.2.2 ])

  have hC_brt_len : C_brt.length = k_bot + n₁ + k_top + 1 := by
    have h1 : C_brt.length = C_br.length + M_top.length - 1 := hSplice_brt.1
    omega

  have hC_brt_ends : ∀ h0 : 0 < C_brt.length,
      C_brt[0]'h0 = (-1 / 2, -1) ∧
      C_brt[C_brt.length - 1]'(Nat.sub_lt h0 Nat.zero_lt_one) = (-1 / 2, 1) := by
    intro h0
    obtain ⟨h0_eq, hL_eq⟩ := hSplice_brt.2.2.1 (by omega) (by omega) h0
    obtain ⟨hC0, _⟩ := hC_br_ends (by omega)
    obtain ⟨_, hMtL⟩ := hEnds_Mt (by omega)
    rw [hPt_72] at hMtL
    exact ⟨h0_eq.trans hC0, hL_eq.trans hMtL⟩

  have hFan_brt : ChainFanPosFrom (0, 0) C_brt :=
    hOpenFan (0, 0) C_br M_top (by omega) (by omega)
      (fun h₁ h₂ => (hC_br_ends h₁).2.trans (hPt_52.symm.trans (hEnds_Mt h₂).1.symm))
      hFan_br
      (hFan_Mt 0 (by norm_num))

  have hRect_mid : RectCenterFanData (-1 / 2) (1 / 2) R_mid := by
    rw [← hR_mid_eq]
    have hc : ((-1 / 2 : ℝ) + 1 / 2) / 2 = 0 := by norm_num
    refine hClosedFan (-1 / 2) (1 / 2) C_brt V₂.reverse (by norm_num) (by omega)
      (by rw [List.length_reverse]; omega) hSplice_brt.2.1 hSC_V₂r ?_ ?_ ?_ ?_
    · intro h1 h2
      obtain ⟨hC0, hCL⟩ := hC_brt_ends h1
      obtain ⟨hVr0, hVrL⟩ := hEnds_V₂r h2
      refine ⟨hCL.trans hVr0.symm, hVrL.trans hC0.symm, ?_⟩
      intro p ⟨hpC, hpV⟩
      rw [hSplice_brt.2.2.2, hSplice_br.2.2.2] at hpC
      rw [hArc_V₂r_eq, hArc_V₂] at hpV
      rw [hC0, hVr0, Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases hpC with (hpB | hpV1) | hpT
      · rw [hArc_Mb, hSet_Mb] at hpB
        left; ext <;> [ exact hpV.2 ; exact hpB.2.2 ]
      · rw [hArc_V₁] at hpV1
        exfalso; linarith [hpV.2, hpV1.2]
      · rw [hArc_Mt, hSet_Mt] at hpT
        right; ext <;> [ exact hpV.2 ; exact hpT.2.2 ]
    · rw [hSplice_brt.2.2.2, hSplice_br.2.2.2, hArc_Mb, hSet_Mb, hArc_V₁,
          hArc_Mt, hSet_Mt, hArc_V₂r_eq, hArc_V₂]
      ext p
      simp only [closedSquare2, Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro (((⟨hlo, hhi, h2⟩ | ⟨⟨_, h2⟩, h1⟩) | ⟨hlo, hhi, h2⟩) | ⟨⟨_, h2⟩, h1⟩)
        · exact ⟨⟨hlo, hhi, by rw [h2]; norm_num⟩, Or.inr (Or.inr (by rw [h2]; norm_num))⟩
        · exact ⟨⟨by linarith, by linarith, h2⟩, Or.inr (Or.inl h1)⟩
        · exact ⟨⟨hlo, hhi, by rw [h2]; norm_num⟩, Or.inr (Or.inr (by rw [h2]; norm_num))⟩
        · exact ⟨⟨by linarith, by linarith, h2⟩, Or.inl h1⟩
      · rintro ⟨⟨hlo, hhi, h2⟩, h1 | h1 | h2_eq⟩
        · exact Or.inr ⟨⟨abs_le.mpr ⟨by linarith, by linarith⟩, h2⟩, h1⟩
        · exact Or.inl (Or.inl (Or.inr ⟨⟨abs_le.mpr ⟨by linarith, by linarith⟩, h2⟩, h1⟩))
        · rcases eq_or_eq_neg_of_abs_eq h2_eq with hp2 | hp2
          · exact Or.inl (Or.inr ⟨hlo, hhi, hp2⟩)
          · exact Or.inl (Or.inl (Or.inl ⟨hlo, hhi, hp2⟩))
    · rw [hc]; exact hFan_brt
    · rw [hc]; exact hFanDn_V₂ 0 (by norm_num)

  have hLen_mid : R_mid.length = Q_mid.length := by
    change (M_bot.dropLast ++ V₁.dropLast ++ M_top.dropLast ++ V₂.reverse.dropLast).length =
      (B_bot.dropLast ++ A₁_dir.dropLast ++ B_top.dropLast ++ A₂_dir.reverse.dropLast).length
    simp only [List.length_append, List.length_dropLast, List.length_reverse,
      hMb_len, hV₁_len, hMt_len, hV₂_len, hBb_len, hBt_len]
    omega

  refine ⟨hRect_far, hLen_far, hRect_mid, hLen_mid, hRect_clean, hLen_clean, ?_⟩

  
  intro Φ_far Φ_mid Φ_clean hAffPoly_far hAffPoly_mid hAffPoly_clean

  
  obtain ⟨hCE_far, hCE_V₂_up⟩ :=
    hClosedAffUnpack M_far V₂ B_far A₂_dir Φ_far
      (by omega) (by omega) (by omega) (by omega)
      (fun h₁ h₂ => ⟨(hEnds_Mf h₁).2.trans (hPt_132.trans (hEnds_V₂ h₂).1.symm),
                     (hEnds_V₂ h₂).2.trans (hPt_72.symm.trans (hEnds_Mf h₁).1.symm)⟩)
      (fun h₁ h₂ => ⟨(hEnds_Bf h₁).2.trans (hEnd₂ h₂).1.symm,
                     (hEnd₂ h₂).2.trans (hEnds_Bf h₁).1.symm⟩)
      hAffPoly_far

  
  obtain ⟨hCE_clean, hCE_V₁_dn⟩ :=
    hClosedAffUnpack M_clean V₁.reverse B_clean A₁_dir.reverse Φ_clean
      (by omega) (by rw [List.length_reverse]; omega) (by omega)
      (by rw [List.length_reverse, List.length_reverse]; omega)
      (fun h₁ h₂ => ⟨(hEnds_Mc h₁).2.trans (hPt_52.trans (hEnds_V₁r h₂).1.symm),
                     (hEnds_V₁r h₂).2.trans (hPt_m12.symm.trans (hEnds_Mc h₁).1.symm)⟩)
      (fun h₁ h₂ => ⟨(hEnds_Bc h₁).2.trans (hEnds_A₁r h₂).1.symm,
                     (hEnds_A₁r h₂).2.trans (hEnds_Bc h₁).1.symm⟩)
      hAffPoly_clean

  
  let T_br := B_bot.dropLast ++ A₁_dir
  let T_brt := T_br.dropLast ++ B_top

  have hQ_mid_eq : T_brt.dropLast ++ A₂_dir.reverse.dropLast = Q_mid := by
    have hA1_ne : A₁_dir ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hBt_ne : B_top ≠ [] := List.ne_nil_of_length_pos (by omega)
    dsimp only [T_brt, T_br, Q_mid, slabTargetPolyMid, B_bot, B_top]
    rw [List.dropLast_append_of_ne_nil hBt_ne, List.dropLast_append_of_ne_nil hA1_ne]

  have hMatch_Tbr : ∀ h₁ : 0 < B_bot.length, ∀ h₂ : 0 < A₁_dir.length,
      B_bot[B_bot.length - 1]'(Nat.sub_lt h₁ Nat.zero_lt_one) = A₁_dir[0]'h₂ :=
    fun h₁ h₂ => (hEnds_Bb h₁).2.trans (hua1_8.trans (hEnd₁ h₂).1.symm)

  obtain ⟨hT_br_len_eq, hT_br_ends, _, _⟩ :=
    hOpenSpliceIdx B_bot A₁_dir T_br (by omega) hA1_len hMatch_Tbr rfl

  have hT_br_len : T_br.length = k_bot + n₁ + 1 := by omega

  have hMatch_Tbrt : ∀ h₁ : 0 < T_br.length, ∀ h₂ : 0 < B_top.length,
      T_br[T_br.length - 1]'(Nat.sub_lt h₁ Nat.zero_lt_one) = B_top[0]'h₂ := by
    intro h₁ h₂
    obtain ⟨_, hL⟩ := hT_br_ends h₁ (by omega) (by omega)
    exact hL.trans ((hEnd₁ (by omega)).2.trans (hEnds_Bt h₂).1.symm)

  obtain ⟨hT_brt_len_eq, hT_brt_ends, _, _⟩ :=
    hOpenSpliceIdx T_br B_top T_brt (by omega) (by omega) hMatch_Tbrt rfl

  have hT_brt_len : T_brt.length = k_bot + n₁ + k_top + 1 := by omega

  have hAffPoly_mid' :
      PolyBdryEdgeAffOn (C_brt.dropLast ++ V₂.reverse.dropLast)
                        (T_brt.dropLast ++ A₂_dir.reverse.dropLast) Φ_mid := by
    rwa [hR_mid_eq, hQ_mid_eq]

  obtain ⟨hCE_brt, hCE_V₂_dn⟩ :=
    hClosedAffUnpack C_brt V₂.reverse T_brt A₂_dir.reverse Φ_mid
      (by omega) (by rw [List.length_reverse]; omega) (by omega)
      (by rw [List.length_reverse, List.length_reverse]; omega)
      (fun h₁ h₂ => ⟨(hC_brt_ends h₁).2.trans (hEnds_V₂r h₂).1.symm,
                     (hEnds_V₂r h₂).2.trans (hC_brt_ends h₁).1.symm⟩)
      (fun h₁ h₂ => by
        obtain ⟨hT0, hTL⟩ := hT_brt_ends h₁ (by omega) (by omega)
        obtain ⟨hTbr0, _⟩ := hT_br_ends (by omega) (by omega) (by omega)
        exact ⟨hTL.trans ((hEnds_Bt (by omega)).2.trans (hEnds_A₂r h₂).1.symm),
               (hEnds_A₂r h₂).2.trans
                 ((hEnds_Bb (by omega)).1.symm.trans (hTbr0.symm.trans hT0.symm))⟩)
      hAffPoly_mid'

  obtain ⟨hCE_br, hCE_top⟩ :=
    hOpenAffUnpack C_br M_top T_br B_top Φ_mid
      (by omega) (by omega) (by omega) (by omega)
      (fun h₁ h₂ => (hC_br_ends h₁).2.trans (hPt_52.symm.trans (hEnds_Mt h₂).1.symm))
      hMatch_Tbrt
      hCE_brt

  obtain ⟨hCE_bot, hCE_V₁_up⟩ :=
    hOpenAffUnpack M_bot V₁ B_bot A₁_dir Φ_mid
      (by omega) (by omega) (by omega) (by omega)
      (fun h₁ h₂ => (hEnds_Mb h₁).2.trans (hPt_152.trans (hEnds_V₁ h₂).1.symm))
      hMatch_Tbr
      hCE_br

  
  obtain ⟨hSeam_fm, hImg_v2⟩ :=
    hVertSeam (-1 / 2) n₂ V₂ A₂_dir Φ_far Φ_mid
      (by norm_num) hA2_len hn₂_def rfl hCE_V₂_up hCE_V₂_dn
  obtain ⟨hSeam_mc, hImg_v1⟩ :=
    hVertSeam (1 / 2) n₁ V₁ A₁_dir Φ_mid Φ_clean
      (by norm_num) hA1_len hn₁_def rfl hCE_V₁_up hCE_V₁_dn

  refine ⟨hSeam_fm, hSeam_mc, hImg_v2, hImg_v1, ?_⟩

  
  have hDisp_far : ∀ p ∈ closedSquare2 1, p.1 ≤ -1 / 2 →
      (if p.1 ≤ -1 / 2 then Φ_far p else if p.1 ≤ 1 / 2 then Φ_mid p else Φ_clean p) =
        Φ_far p := by
    intro p _ hp1
    simp [hp1]

  have hDisp_mid : ∀ p ∈ closedSquare2 1, -1 / 2 ≤ p.1 → p.1 ≤ 1 / 2 →
      (if p.1 ≤ -1 / 2 then Φ_far p else if p.1 ≤ 1 / 2 then Φ_mid p else Φ_clean p) =
        Φ_mid p := by
    intro p hp hlo hhi
    by_cases hle : p.1 ≤ -1 / 2
    · simp only [hle, ↓reduceIte]
      exact hSeam_fm p hp (le_antisymm hle hlo)
    · simp only [hle, hhi, ↓reduceIte]

  have hDisp_clean : ∀ p ∈ closedSquare2 1, 1 / 2 ≤ p.1 →
      (if p.1 ≤ -1 / 2 then Φ_far p else if p.1 ≤ 1 / 2 then Φ_mid p else Φ_clean p) =
        Φ_clean p := by
    intro p hp hlo
    have hnot1 : ¬ p.1 ≤ -1 / 2 := by linarith
    by_cases hle2 : p.1 ≤ 1 / 2
    · simp only [hnot1, hle2, ↓reduceIte]
      exact hSeam_mc p hp (le_antisymm hle2 hlo)
    · simp only [hnot1, hle2, ↓reduceIte]

  
  let μ₁₂ := μ₁.dropLast ++ μ₂
  let ν₁₂ := ν₁.dropLast ++ ν₂
  obtain ⟨hμ₁₂_len, hlen₁₂, hPμ₁₂, hPν₁₂, hEndμ₁₂, hEndν₁₂, hStep₁₂⟩ :=
    hParamPairSplice μ₁ μ₂ ν₁ ν₂ μ₁₂ ν₁₂
      (by omega) (by omega) (by omega) (by omega)
      hEF_μ₁.2.1 hEF_μ₂.2.1 hEF_ν₁.2.1 hEF_ν₂.2.1
      (fun h₁ h₂ => (hEF_μ₁.2.2.1 h₁).2.trans (hEF_μ₂.2.2.1 h₂).1.symm)
      (fun h₁ h₂ => (hEF_ν₁.2.2.1 h₁).2.trans (hEF_ν₂.2.2.1 h₂).1.symm)
      rfl rfl

  let μ₁₂₃ := μ₁₂.dropLast ++ μ₃
  let ν₁₂₃ := ν₁₂.dropLast ++ ν₃
  obtain ⟨hμ₁₂₃_len, hlen₁₂₃, hPμ₁₂₃, hPν₁₂₃, hEndμ₁₂₃, hEndν₁₂₃, hStep₁₂₃⟩ :=
    hParamPairSplice μ₁₂ μ₃ ν₁₂ ν₃ μ₁₂₃ ν₁₂₃
      (by omega) (by omega) hlen₁₂ (by omega)
      hPμ₁₂ hEF_μ₃.2.1 hPν₁₂ hEF_ν₃.2.1
      (fun h₁ h₂ => (hEndμ₁₂ h₁ (by omega) (by omega)).2.trans
        ((hEF_μ₂.2.2.1 (by omega)).2.trans (hEF_μ₃.2.2.1 h₂).1.symm))
      (fun h₁ h₂ => (hEndν₁₂ h₁ (by omega) (by omega)).2.trans
        ((hEF_ν₂.2.2.1 (by omega)).2.trans (hEF_ν₃.2.2.1 h₂).1.symm))
      rfl rfl

  let μs := μ₁₂₃.dropLast ++ μ₄
  let νs := ν₁₂₃.dropLast ++ ν₄
  obtain ⟨hμs_len, hlenμν, hPμs, hPνs, hEndμs, hEndνs, hSteps⟩ :=
    hParamPairSplice μ₁₂₃ μ₄ ν₁₂₃ ν₄ μs νs
      (by omega) (by omega) hlen₁₂₃ (by omega)
      hPμ₁₂₃ hEF_μ₄.2.1 hPν₁₂₃ hEF_ν₄.2.1
      (fun h₁ h₂ => (hEndμ₁₂₃ h₁ (by omega) (by omega)).2.trans
        ((hEF_μ₃.2.2.1 (by omega)).2.trans (hEF_μ₄.2.2.1 h₂).1.symm))
      (fun h₁ h₂ => (hEndν₁₂₃ h₁ (by omega) (by omega)).2.trans
        ((hEF_ν₃.2.2.1 (by omega)).2.trans (hEF_ν₄.2.2.1 h₂).1.symm))
      rfl rfl

  have hμs_ge2 : 2 ≤ μs.length := by omega
  have hμs_0 : μs[0]'(by omega) = -1 / 2 := by
    rw [(hEndμs (by omega) (by omega) (by omega)).1,
        (hEndμ₁₂₃ (by omega) (by omega) (by omega)).1,
        (hEndμ₁₂ (by omega) (by omega) (by omega)).1,
        (hEF_μ₁.2.2.1 (by omega)).1]
  have hμs_last : μs[μs.length - 1]'(by omega) = 15 / 2 := by
    rw [(hEndμs (by omega) (by omega) (by omega)).2,
        (hEF_μ₄.2.2.1 (by omega)).2]
  have hνs_0 : νs[0]'(by omega) = u_a1 := by
    rw [(hEndνs (by omega) (by omega) (by omega)).1,
        (hEndν₁₂₃ (by omega) (by omega) (by omega)).1,
        (hEndν₁₂ (by omega) (by omega) (by omega)).1,
        (hEF_ν₁.2.2.1 (by omega)).1]
  have hνs_last : νs[νs.length - 1]'(by omega) = νs[0]'(by omega) + 8 := by
    rw [hνs_0, (hEndνs (by omega) (by omega) (by omega)).2,
        (hEF_ν₄.2.2.1 (by omega)).2]

  have hParamIcc : ∀ (a b : ℝ) (us : List ℝ), IsEvenFreeParamChain a b us →
      ∀ (k : ℕ) (hk : k + 1 < us.length) (α : ℝ), α ∈ Set.Icc (0 : ℝ) 1 →
      (1 - α) * (us[k]'(Nat.lt_of_succ_lt hk)) + α * (us[k + 1]'hk) ∈ Set.Icc a b := by
    intro a b us ⟨h4, hPair, hEnds, _⟩ k hk α ⟨hα0, hα1⟩
    obtain ⟨h0_eq, hL_eq⟩ := hEnds (by omega)
    have hk_lo : a ≤ us[k]'(Nat.lt_of_succ_lt hk) := by
      rw [← h0_eq]
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · exact le_rfl
      · exact le_of_lt (List.pairwise_iff_getElem.mp hPair 0 k (by omega) _ hpos)
    have hk1_hi : us[k + 1]'hk ≤ b := by
      rw [← hL_eq]
      rcases eq_or_lt_of_le (show k + 1 ≤ us.length - 1 by omega) with heq | hlt
      · have h_eq : us[k + 1]'hk = us[us.length - 1]'(by omega) := by congr 1
        rw [h_eq]
      · exact le_of_lt (List.pairwise_iff_getElem.mp hPair (k + 1) (us.length - 1) hk (by omega) hlt)
    have hk_lt : us[k]'(Nat.lt_of_succ_lt hk) < us[k + 1]'hk :=
      List.pairwise_iff_getElem.mp hPair k (k + 1) _ hk (by omega)
    have hlo_comb : a ≤ (1 - α) * (us[k]'(Nat.lt_of_succ_lt hk)) + α * (us[k + 1]'hk) := by
      have hA := mul_nonneg (sub_nonneg.mpr hα1) (by linarith : 0 ≤ us[k]'(Nat.lt_of_succ_lt hk) - a)
      have hB := mul_nonneg hα0 (by linarith : 0 ≤ us[k + 1]'hk - a)
      linarith
    have hhi_comb : (1 - α) * (us[k]'(Nat.lt_of_succ_lt hk)) + α * (us[k + 1]'hk) ≤ b := by
      have hA := mul_nonneg (sub_nonneg.mpr hα1) (by linarith : 0 ≤ b - us[k]'(Nat.lt_of_succ_lt hk))
      have hB := mul_nonneg hα0 (by linarith : 0 ≤ b - us[k + 1]'hk)
      linarith
    exact ⟨hlo_comb, hhi_comb⟩

  refine ⟨μs, νs, hμs_ge2, hlenμν, hPμs, hPνs, hμs_0, hμs_last, hνs_last, ?_⟩
  intro j hj α hα
  dsimp only
  have hjN : j + 1 < νs.length := by omega
  rcases hSteps j hj hjN with ⟨hj123, hn123, hμ0, hμ1, hν0, hν1⟩ | ⟨k, hkμ, hkν, hμ0, hμ1, hν0, hν1⟩
  · rcases hStep₁₂₃ j hj123 hn123 with ⟨hj12, hn12, hμ0', hμ1', hν0', hν1'⟩ | ⟨k, hkμ, hkν, hμ0', hμ1', hν0', hν1'⟩
    · rcases hStep₁₂ j hj12 hn12 with ⟨hkμ, hkν, hμ0'', hμ1'', hν0'', hν1''⟩ | ⟨k, hkμ, hkν, hμ0'', hμ1'', hν0'', hν1''⟩
      · 
        rw [hμ0, hμ1, hν0, hν1, hμ0', hμ1', hν0', hν1', hμ0'', hμ1'', hν0'', hν1'']
        let s := (1 - α) * (μ₁[j]'(Nat.lt_of_succ_lt hkμ)) + α * (μ₁[j + 1]'hkμ)
        have hs_mem : s ∈ Set.Icc (-1 / 2 : ℝ) (5 / 2) :=
          hParamIcc (-1 / 2) (5 / 2) μ₁ hEF_μ₁ j hkμ α hα
        have hp_sq : sqPerimParam 1 s ∈ closedSquare2 1 := (hCalc.1 s).1
        rw [hDisp_clean (sqPerimParam 1 s) hp_sq (hX_Mc s hs_mem),
            hAff_Mc j hkμ (by omega) α hα,
            hCE_clean.2 j (by omega) (by omega) α hα,
            ← hAff_Bc j hkν (by omega) α hα]
      · 
        rw [hμ0, hμ1, hν0, hν1, hμ0', hμ1', hν0', hν1', hμ0'', hμ1'', hν0'', hν1'']
        let s := (1 - α) * (μ₂[k]'(Nat.lt_of_succ_lt hkμ)) + α * (μ₂[k + 1]'hkμ)
        have hs_mem : s ∈ Set.Icc (5 / 2 : ℝ) (7 / 2) :=
          hParamIcc (5 / 2) (7 / 2) μ₂ hEF_μ₂ k hkμ α hα
        have hp_sq : sqPerimParam 1 s ∈ closedSquare2 1 := (hCalc.1 s).1
        obtain ⟨hx_lo, hx_hi⟩ := hX_Mt s hs_mem
        rw [hDisp_mid (sqPerimParam 1 s) hp_sq hx_lo hx_hi,
            hAff_Mt k hkμ (by omega) α hα,
            hCE_top.2 k (by omega) (by omega) α hα,
            ← hAff_Bt k hkν (by omega) α hα]
    · 
      rw [hμ0, hμ1, hν0, hν1, hμ0', hμ1', hν0', hν1']
      let s := (1 - α) * (μ₃[k]'(Nat.lt_of_succ_lt hkμ)) + α * (μ₃[k + 1]'hkμ)
      have hs_mem : s ∈ Set.Icc (7 / 2 : ℝ) (13 / 2) :=
        hParamIcc (7 / 2) (13 / 2) μ₃ hEF_μ₃ k hkμ α hα
      have hp_sq : sqPerimParam 1 s ∈ closedSquare2 1 := (hCalc.1 s).1
      rw [hDisp_far (sqPerimParam 1 s) hp_sq (hX_Mf s hs_mem),
          hAff_Mf k hkμ (by omega) α hα,
          hCE_far.2 k (by omega) (by omega) α hα,
          ← hAff_Bf k hkν (by omega) α hα]
  · 
    rw [hμ0, hμ1, hν0, hν1]
    let s := (1 - α) * (μ₄[k]'(Nat.lt_of_succ_lt hkμ)) + α * (μ₄[k + 1]'hkμ)
    have hs_mem : s ∈ Set.Icc (13 / 2 : ℝ) (15 / 2) :=
      hParamIcc (13 / 2) (15 / 2) μ₄ hEF_μ₄ k hkμ α hα
    have hp_sq : sqPerimParam 1 s ∈ closedSquare2 1 := (hCalc.1 s).1
    obtain ⟨hx_lo, hx_hi⟩ := hX_Mb s hs_mem
    rw [hDisp_mid (sqPerimParam 1 s) hp_sq hx_lo hx_hi,
        hAff_Mb k hkμ (by omega) α hα,
        hCE_bot.2 k (by omega) (by omega) α hα,
        ← hAff_Bb k hkν (by omega) α hα]


theorem perim_quasiperiodic_lift_and_arc_empty_interior : (∀ A : List (ℝ × ℝ), interior (polyArcSet2D A) = ∅) ∧
    ∀ (μs νs : List ℝ) (hμ2 : 2 ≤ μs.length) (hLen : μs.length = νs.length)
      (Φ Φ_inv : ℝ × ℝ → ℝ × ℝ),
      List.Pairwise (· < ·) μs →
      List.Pairwise (· < ·) νs →
      μs[0]'(by omega) = -1 / 2 →
      μs[μs.length - 1]'(by omega) = 15 / 2 →
      νs[νs.length - 1]'(by omega) = νs[0]'(by omega) + 8 →
      Set.MapsTo Φ (closedSquare2 1) (closedSquare2 1) →
      (∀ p ∈ closedSquare2 1, Φ_inv (Φ p) = p) →
      (∀ (j : ℕ) (hj : j + 1 < μs.length) (α : ℝ), α ∈ Set.Icc (0 : ℝ) 1 →
        Φ (sqPerimParam 1 ((1 - α) * (μs[j]'(by omega)) + α * (μs[j + 1]'hj))) =
        sqPerimParam 1 ((1 - α) * (νs[j]'(by omega)) + α * (νs[j + 1]'(by omega)))) →
      (∃ θ : ℝ → ℝ,
        ContinuousOn θ (Set.Icc (0 : ℝ) 1) ∧
        θ 1 = θ 0 + 1 ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, Φ (sqPerimParam 1 (8 * t)) = sqPerimParam 1 (8 * θ t)) ∧
      (∀ p ∈ closedSquare2 1, max (|(Φ p).1|) (|(Φ p).2|) = 1 ↔ max (|p.1|) (|p.2|) = 1) :=
by
  constructor
  · have hSegClosed : ∀ u v : ℝ × ℝ, IsClosed (segment ℝ u v) := by
      intro u v
      rw [segment_eq_image]
      have hCont : Continuous (fun θ : ℝ => (1 - θ) • u + θ • v) :=
        ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      exact (isCompact_Icc.image hCont).isClosed
    have hSegIntEmpty : ∀ u v : ℝ × ℝ, interior (segment ℝ u v) = ∅ := by
      intro u v
      rw [Set.eq_empty_iff_forall_notMem]
      intro p hp
      let n : ℝ × ℝ := if u = v then (1, 0) else (-(v.2 - u.2), v.1 - u.1)
      let φ : ℝ → ℝ × ℝ := fun t => p + t • n
      have hCont_φ : Continuous φ :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hOpen_U : IsOpen (φ ⁻¹' interior (segment ℝ u v)) :=
        isOpen_interior.preimage hCont_φ
      have h0_mem : (0 : ℝ) ∈ φ ⁻¹' interior (segment ℝ u v) := by
        change p + (0 : ℝ) • n ∈ interior (segment ℝ u v)
        simpa using hp
      obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp hOpen_U 0 h0_mem
      let δ : ℝ := ε / 2
      have hδ_pos : 0 < δ := by dsimp [δ]; linarith
      have hδ_ball : δ ∈ Metric.ball (0 : ℝ) ε := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
        dsimp [δ]; linarith
      have hp_seg : p ∈ segment ℝ u v := interior_subset hp
      have hq_seg : p + δ • n ∈ segment ℝ u v := interior_subset (hBall hδ_ball)
      by_cases huv : u = v
      · subst huv
        have hn_eq : n = (1, 0) := by simp [n]
        rw [segment_same] at hp_seg hq_seg
        have hp_eq : p = u := hp_seg
        have hq_eq : p + δ • n = u := hq_seg
        rw [hp_eq, hn_eq] at hq_eq
        have h1 : (u + δ • ((1 : ℝ), (0 : ℝ))).1 = u.1 := congrArg Prod.fst hq_eq
        simp at h1
        linarith
      · have hn_eq : n = (-(v.2 - u.2), v.1 - u.1) := by simp [n, huv]
        have hDetZero : ∀ x ∈ segment ℝ u v, det2D (v - u) (x - u) = 0 := by
          intro x hx
          rw [segment_eq_image] at hx
          rcases hx with ⟨θ, _, rfl⟩
          simp [det2D]
          ring
        have hd1 : det2D (v - u) (p - u) = 0 := hDetZero p hp_seg
        have hd2 : det2D (v - u) (p + δ • n - u) = 0 := hDetZero (p + δ • n) hq_seg
        have hdiff : det2D (v - u) (p + δ • n - u) - det2D (v - u) (p - u) =
            δ * ((v.1 - u.1) ^ 2 + (v.2 - u.2) ^ 2) := by
          rw [hn_eq]
          simp [det2D]
          ring
        rw [hd1, hd2, sub_zero] at hdiff
        have hsq_zero : (v.1 - u.1) ^ 2 + (v.2 - u.2) ^ 2 = 0 := by
          rcases mul_eq_zero.mp hdiff.symm with hδ0 | hsq
          · linarith
          · exact hsq
        have hv1 : v.1 - u.1 = 0 := by
          have hle : (v.1 - u.1) ^ 2 ≤ 0 := by linarith [sq_nonneg (v.2 - u.2)]
          exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
        have hv2 : v.2 - u.2 = 0 := by
          have hle : (v.2 - u.2) ^ 2 ≤ 0 := by linarith [sq_nonneg (v.1 - u.1)]
          exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
        apply huv
        ext <;> linarith
    have hCons2 : ∀ (u v : ℝ × ℝ) (rest : List (ℝ × ℝ)),
        polyArcSet2D (u :: v :: rest) = segment ℝ u v ∪ polyArcSet2D (v :: rest) := by
      intro u v rest
      ext x
      simp only [polyArcSet2D, Set.mem_iUnion, Set.mem_union]
      constructor
      · rintro ⟨⟨i, hi⟩, hx⟩
        cases i with
        | zero =>
          left
          simpa using hx
        | succ k =>
          right
          have hk : k < (v :: rest).length - 1 := by
            simp at hi ⊢
            omega
          refine ⟨⟨k, hk⟩, ?_⟩
          simpa using hx
      · rintro (hx | ⟨⟨k, hk⟩, hx⟩)
        · have h0 : 0 < (u :: v :: rest).length - 1 := by simp
          refine ⟨⟨0, h0⟩, ?_⟩
          simpa using hx
        · have hk' : k + 1 < (u :: v :: rest).length - 1 := by
            simp at hk ⊢
            omega
          refine ⟨⟨k + 1, hk'⟩, ?_⟩
          simpa using hx
    intro A
    induction A with
    | nil =>
      have hEmp : polyArcSet2D [] = ∅ := by
        ext x
        simp [polyArcSet2D]
      rw [hEmp, interior_empty]
    | cons u tail ih =>
      cases tail with
      | nil =>
        have hEmp : polyArcSet2D [u] = ∅ := by
          ext x
          simp [polyArcSet2D]
        rw [hEmp, interior_empty]
      | cons v rest =>
        rw [hCons2 u v rest,
          interior_union_isClosed_of_interior_empty (hSegClosed u v) ih,
          hSegIntEmpty u v]
  · intro μs νs hμ2 hLen Φ Φ_inv hPair_μ _hPair_ν hμ0 hμL hνL _hMaps hLeftInv hStep
    have hSqEval : ∀ u : ℝ, 0 ≤ u → u < 8 →
        sqPerimParam 1 u =
          if u < 2 then (1, -1 + u)
          else if u < 4 then (3 - u, 1)
          else if u < 6 then (-1, 5 - u)
          else (-7 + u, -1) := by
      intro u hu0 hu8
      have hfl : Int.floor (u / 8) = 0 := by
        rw [Int.floor_eq_iff]
        norm_num
        exact ⟨by linarith, by linarith⟩
      have hr : ¬ ((1 : ℝ) ≤ 0) := by norm_num
      simp only [sqPerimParam, hr, ↓reduceIte, mul_one, hfl, Int.cast_zero, mul_zero, sub_zero]
    have hSqPer : ∀ s : ℝ, ∀ k : ℤ, sqPerimParam 1 (s + 8 * (k : ℝ)) = sqPerimParam 1 s := by
      intro s k
      have hr : ¬ ((1 : ℝ) ≤ 0) := by norm_num
      have hfl : Int.floor ((s + 8 * (k : ℝ)) / (8 * (1 : ℝ))) =
          Int.floor (s / (8 * (1 : ℝ))) + k := by
        rw [Int.floor_eq_iff]
        have hlo := Int.floor_le (s / (8 * (1 : ℝ)))
        have hhi := Int.lt_floor_add_one (s / (8 * (1 : ℝ)))
        push_cast
        constructor <;> linarith
      have hu_eq :
          (s + 8 * (k : ℝ)) -
              (8 * (1 : ℝ)) * (Int.floor ((s + 8 * (k : ℝ)) / (8 * (1 : ℝ))) : ℝ) =
            s - (8 * (1 : ℝ)) * (Int.floor (s / (8 * (1 : ℝ))) : ℝ) := by
        rw [hfl]
        push_cast
        ring
      dsimp only [sqPerimParam]
      simp only [hr, ↓reduceIte, hu_eq]
    have hSqMem : ∀ s : ℝ, sqPerimParam 1 s ∈ closedSquare2 1 ∧
        max (|(sqPerimParam 1 s).1|) (|(sqPerimParam 1 s).2|) = 1 := by
      intro s
      let k : ℤ := Int.floor (s / 8)
      let u : ℝ := s - 8 * (k : ℝ)
      have hu0 : 0 ≤ u := by
        dsimp [u, k]
        linarith [Int.floor_le (s / 8)]
      have hu8 : u < 8 := by
        dsimp [u, k]
        linarith [Int.lt_floor_add_one (s / 8)]
      have hs_eq : s = u + 8 * (k : ℝ) := by dsimp [u]; ring
      rw [hs_eq, hSqPer u k, hSqEval u hu0 hu8]
      by_cases h2 : u < 2
      · simp only [h2, ↓reduceIte]
        have habs : |-1 + u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        refine ⟨⟨by norm_num, habs⟩, ?_⟩
        rw [abs_one]
        exact max_eq_left habs
      · by_cases h4 : u < 4
        · simp only [h2, h4, ↓reduceIte]
          have habs : |3 - u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
          refine ⟨⟨habs, by norm_num⟩, ?_⟩
          rw [abs_one]
          exact max_eq_right habs
        · by_cases h6 : u < 6
          · simp only [h2, h4, h6, ↓reduceIte]
            have habs : |5 - u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
            have habs1 : |(-1 : ℝ)| = 1 := by norm_num
            refine ⟨⟨by norm_num, habs⟩, ?_⟩
            rw [habs1]
            exact max_eq_left habs
          · simp only [h2, h4, h6, ↓reduceIte]
            have habs : |-7 + u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
            have habs1 : |(-1 : ℝ)| = 1 := by norm_num
            refine ⟨⟨habs, by norm_num⟩, ?_⟩
            rw [habs1]
            exact max_eq_right habs
    have hSqSurj : ∀ u₀ : ℝ, ∀ p : ℝ × ℝ, max (|p.1|) (|p.2|) = 1 →
        ∃ s ∈ Set.Ico u₀ (u₀ + 8), sqPerimParam 1 s = p := by
      intro u₀ p hp
      have hp1_abs : |p.1| ≤ 1 := le_trans (le_max_left _ _) (le_of_eq hp)
      have hp2_abs : |p.2| ≤ 1 := le_trans (le_max_right _ _) (le_of_eq hp)
      rcases abs_le.mp hp1_abs with ⟨hp1_lo, hp1_hi⟩
      rcases abs_le.mp hp2_abs with ⟨hp2_lo, hp2_hi⟩
      have hmax_ge : 1 ≤ max (|p.1|) (|p.2|) := le_of_eq hp.symm
      have hex_u : ∃ u : ℝ, sqPerimParam 1 u = p := by
        rcases le_max_iff.mp hmax_ge with h1_ge | h2_ge
        · have h1_eq : |p.1| = 1 := le_antisymm hp1_abs h1_ge
          rcases eq_or_eq_neg_of_abs_eq h1_eq with hp1 | hp1
          · by_cases hp2_lt : p.2 < 1
            · refine ⟨1 + p.2, ?_⟩
              have h2y : 1 + p.2 < 2 := by linarith
              rw [hSqEval (1 + p.2) (by linarith) (by linarith)]
              simp only [h2y, ↓reduceIte]
              ext <;> dsimp <;> linarith
            · have hp2 : p.2 = 1 := by linarith
              refine ⟨2, ?_⟩
              rw [hSqEval 2 (by norm_num) (by norm_num)]
              norm_num
              ext <;> dsimp <;> linarith
          · by_cases hp2_gt : -1 < p.2
            · refine ⟨5 - p.2, ?_⟩
              have h2n : ¬ (5 - p.2 < 2) := by linarith
              have h4n : ¬ (5 - p.2 < 4) := by linarith
              have h6y : 5 - p.2 < 6 := by linarith
              rw [hSqEval (5 - p.2) (by linarith) (by linarith)]
              simp only [h2n, h4n, h6y, ↓reduceIte]
              ext <;> dsimp <;> linarith
            · have hp2 : p.2 = -1 := by linarith
              refine ⟨6, ?_⟩
              rw [hSqEval 6 (by norm_num) (by norm_num)]
              norm_num
              ext <;> dsimp <;> linarith
        · have h2_eq : |p.2| = 1 := le_antisymm hp2_abs h2_ge
          rcases eq_or_eq_neg_of_abs_eq h2_eq with hp2 | hp2
          · by_cases hp1_gt : -1 < p.1
            · refine ⟨3 - p.1, ?_⟩
              have h2n : ¬ (3 - p.1 < 2) := by linarith
              have h4y : 3 - p.1 < 4 := by linarith
              rw [hSqEval (3 - p.1) (by linarith) (by linarith)]
              simp only [h2n, h4y, ↓reduceIte]
              ext <;> dsimp <;> linarith
            · have hp1 : p.1 = -1 := by linarith
              refine ⟨4, ?_⟩
              rw [hSqEval 4 (by norm_num) (by norm_num)]
              norm_num
              ext <;> dsimp <;> linarith
          · by_cases hp1_lt : p.1 < 1
            · refine ⟨7 + p.1, ?_⟩
              have h2n : ¬ (7 + p.1 < 2) := by linarith
              have h4n : ¬ (7 + p.1 < 4) := by linarith
              have h6n : ¬ (7 + p.1 < 6) := by linarith
              rw [hSqEval (7 + p.1) (by linarith) (by linarith)]
              simp only [h2n, h4n, h6n, ↓reduceIte]
              ext <;> dsimp <;> linarith
            · have hp1 : p.1 = 1 := by linarith
              refine ⟨0, ?_⟩
              rw [hSqEval 0 (by norm_num) (by norm_num)]
              norm_num
              ext <;> dsimp <;> linarith
      obtain ⟨u, hu_eq⟩ := hex_u
      let k : ℤ := -Int.floor ((u - u₀) / 8)
      let s : ℝ := u + 8 * (k : ℝ)
      have hs_lo : u₀ ≤ s := by
        have hlo := Int.floor_le ((u - u₀) / 8)
        dsimp [s, k]
        push_cast
        linarith
      have hs_hi : s < u₀ + 8 := by
        have hhi := Int.lt_floor_add_one ((u - u₀) / 8)
        dsimp [s, k]
        push_cast
        linarith
      refine ⟨s, ⟨hs_lo, hs_hi⟩, ?_⟩
      dsimp [s]
      rw [hSqPer u k, hu_eq]
    let N : ℕ := μs.length - 1
    have hN_pos : 1 ≤ N := by dsimp [N]; omega
    have hN_len : N + 1 = μs.length := by dsimp [N]; omega
    let μ : ℕ → ℝ := fun k => if hk : k < μs.length then μs[k]'hk else 0
    let ν : ℕ → ℝ := fun k => if hk : k < νs.length then νs[k]'hk else 0
    have hμ_eq : ∀ (k : ℕ) (hk : k < μs.length), μ k = μs[k]'hk := by
      intro k hk
      simp [μ, hk]
    have hν_eq : ∀ (k : ℕ) (hk : k < νs.length), ν k = νs[k]'hk := by
      intro k hk
      simp [ν, hk]
    have hPairGet := List.pairwise_iff_getElem.mp hPair_μ
    have hμ_lt : ∀ {i j : ℕ}, i < j → j < μs.length → μ i < μ j := by
      intro i j hij hj
      have hi : i < μs.length := Nat.lt_trans hij hj
      rw [hμ_eq i hi, hμ_eq j hj]
      exact hPairGet i j hi hj hij
    have hμ_le : ∀ {i j : ℕ}, i ≤ j → j < μs.length → μ i ≤ μ j := by
      intro i j hij hj
      rcases lt_or_eq_of_le hij with hlt | rfl
      · exact le_of_lt (hμ_lt hlt hj)
      · exact le_rfl
    have hμ_diff_pos : ∀ {j : ℕ}, j < N → 0 < μ (j + 1) - μ j := by
      intro j hj
      have hj1 : j + 1 < μs.length := by omega
      linarith [hμ_lt (Nat.lt_succ_self j) hj1]
    let τ : ℕ → ℝ → ℝ := fun j s =>
      max 0 (min 1 ((s - μ j) / (μ (j + 1) - μ j)))
    let Θ₀ : ℝ → ℝ := fun s =>
      ν 0 + ∑ j ∈ Finset.range N, τ j s * (ν (j + 1) - ν j)
    have hCont_τ : ∀ j : ℕ, Continuous (τ j) := by
      intro j
      exact continuous_const.max
        (continuous_const.min ((continuous_id.sub continuous_const).div_const _))
    have hCont_Θ₀ : Continuous Θ₀ :=
      continuous_const.add
        (continuous_finsetSum (Finset.range N) (fun j _ => (hCont_τ j).mul continuous_const))
    have hΘ₀_seg : ∀ (k : ℕ) (hk : k + 1 < μs.length) (α : ℝ), α ∈ Set.Icc (0 : ℝ) 1 →
        Θ₀ ((1 - α) * (μs[k]'(by omega)) + α * (μs[k + 1]'hk)) =
          (1 - α) * (νs[k]'(by omega)) + α * (νs[k + 1]'(by omega)) := by
      intro k hk α hα
      rcases hα with ⟨hα0, hα1⟩
      have h1α0 : 0 ≤ 1 - α := by linarith
      have hkN : k < N := by omega
      have hk_μ : k < μs.length := by omega
      have hk_ν : k < νs.length := by omega
      have hk1_ν : k + 1 < νs.length := by omega
      rw [← hμ_eq k hk_μ, ← hμ_eq (k + 1) hk, ← hν_eq k hk_ν, ← hν_eq (k + 1) hk1_ν]
      let s : ℝ := (1 - α) * μ k + α * μ (k + 1)
      change Θ₀ s = (1 - α) * ν k + α * ν (k + 1)
      have hpos_k : 0 < μ (k + 1) - μ k := hμ_diff_pos hkN
      have hs_lo : μ k ≤ s := by
        have hdiff : s - μ k = α * (μ (k + 1) - μ k) := by dsimp [s]; ring
        have hnn : 0 ≤ α * (μ (k + 1) - μ k) := mul_nonneg hα0 (le_of_lt hpos_k)
        linarith
      have hs_hi : s ≤ μ (k + 1) := by
        have hdiff : μ (k + 1) - s = (1 - α) * (μ (k + 1) - μ k) := by dsimp [s]; ring
        have hnn : 0 ≤ (1 - α) * (μ (k + 1) - μ k) := mul_nonneg h1α0 (le_of_lt hpos_k)
        linarith
      have hτ_lt : ∀ {j : ℕ}, j < k → τ j s = 1 := by
        intro j hj
        have hjN : j < N := Nat.lt_trans hj hkN
        have hpos_j : 0 < μ (j + 1) - μ j := hμ_diff_pos hjN
        have hμ_jk : μ (j + 1) ≤ μ k := hμ_le (by omega) hk_μ
        have hle_num : μ (j + 1) - μ j ≤ s - μ j := by linarith
        have h1_le : 1 ≤ (s - μ j) / (μ (j + 1) - μ j) := (one_le_div hpos_j).mpr hle_num
        dsimp [τ]
        rw [min_eq_left h1_le]
        norm_num
      have hτ_eq : τ k s = α := by
        have hnum : s - μ k = α * (μ (k + 1) - μ k) := by dsimp [s]; ring
        have hquot : (s - μ k) / (μ (k + 1) - μ k) = α := by
          rw [hnum]
          exact mul_div_cancel_right₀ α (ne_of_gt hpos_k)
        dsimp [τ]
        rw [hquot, min_eq_right hα1, max_eq_right hα0]
      have hτ_gt : ∀ {j : ℕ}, k < j → j < N → τ j s = 0 := by
        intro j hkj hjN
        have hpos_j : 0 < μ (j + 1) - μ j := hμ_diff_pos hjN
        have hj_μ : j < μs.length := by omega
        have hμ_kj : μ (k + 1) ≤ μ j := hμ_le (by omega) hj_μ
        have hnum_le : s - μ j ≤ 0 := by linarith
        have hquot_le : (s - μ j) / (μ (j + 1) - μ j) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg hnum_le (le_of_lt hpos_j)
        have hmin_le : min 1 ((s - μ j) / (μ (j + 1) - μ j)) ≤ 0 :=
          le_trans (min_le_right _ _) hquot_le
        dsimp [τ]
        exact max_eq_left hmin_le
      have hN_split : N = (k + 1) + (N - 1 - k) := by omega
      dsimp [Θ₀]
      rw [hN_split, Finset.sum_range_add, Finset.sum_range_succ]
      have hSumPre :
          (∑ j ∈ Finset.range k, τ j s * (ν (j + 1) - ν j)) = ν k - ν 0 := by
        have hCongr :
            (∑ j ∈ Finset.range k, τ j s * (ν (j + 1) - ν j)) =
              ∑ j ∈ Finset.range k, (ν (j + 1) - ν j) := by
          refine Finset.sum_congr rfl ?_
          intro j hj
          rw [hτ_lt (Finset.mem_range.mp hj), one_mul]
        rw [hCongr, Finset.sum_range_sub ν k]
      have hSumSuf :
          (∑ r ∈ Finset.range (N - 1 - k),
            τ (k + 1 + r) s * (ν (k + 1 + r + 1) - ν (k + 1 + r))) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro r hr
        have hr_lt : r < N - 1 - k := Finset.mem_range.mp hr
        rw [hτ_gt (by omega) (by omega), zero_mul]
      rw [hSumPre, hτ_eq, hSumSuf]
      ring
    have hΘ₀_m12 : Θ₀ (-1 / 2) = νs[0]'(by omega) := by
      have h := hΘ₀_seg 0 (by omega) 0 ⟨le_rfl, zero_le_one⟩
      rw [hμ0] at h
      simpa only [sub_zero, one_mul, zero_mul, add_zero] using h
    have hΘ₀_p152 : Θ₀ (15 / 2) = (νs[0]'(by omega)) + 8 := by
      let k_last : ℕ := μs.length - 2
      have hk_last : k_last + 1 < μs.length := by dsimp [k_last]; omega
      have h := hΘ₀_seg k_last hk_last 1 ⟨zero_le_one, le_rfl⟩
      have hidx_μ : k_last + 1 = μs.length - 1 := by dsimp [k_last]; omega
      have hidx_ν : k_last + 1 = νs.length - 1 := by dsimp [k_last]; omega
      have hμ_end : μs[k_last + 1]'hk_last = 15 / 2 := by
        simpa [hidx_μ] using hμL
      have hν_end : νs[k_last + 1]'(by omega) = (νs[0]'(by omega)) + 8 := by
        simpa [hidx_ν] using hνL
      rw [hμ_end, hν_end] at h
      simpa only [sub_self, zero_mul, one_mul, zero_add] using h
    have hCovInd : ∀ m : ℕ, 1 ≤ m → m ≤ N →
        ∀ s ∈ Set.Icc (μ 0) (μ m), ∃ j < m, s ∈ Set.Icc (μ j) (μ (j + 1)) := by
      intro m
      induction m with
      | zero =>
        intro hm
        omega
      | succ m' ih =>
        intro _ hm_le s hs
        cases m' with
        | zero =>
          exact ⟨0, Nat.zero_lt_one, hs⟩
        | succ m'' =>
          rcases le_total s (μ (m'' + 1)) with hs_left | hs_right
          · obtain ⟨j, hj, hjs⟩ := ih (by omega) (by omega) s ⟨hs.1, hs_left⟩
            exact ⟨j, Nat.lt_succ_of_lt hj, hjs⟩
          · exact ⟨m'' + 1, Nat.lt_succ_self _, ⟨hs_right, hs.2⟩⟩
    have hΘ₀_cov : ∀ s ∈ Set.Icc (-1 / 2 : ℝ) (15 / 2),
        ∃ (j : ℕ) (hj : j + 1 < μs.length) (α : ℝ),
          α ∈ Set.Icc (0 : ℝ) 1 ∧
          s = (1 - α) * (μs[j]'(by omega)) + α * (μs[j + 1]'hj) := by
      intro s hs
      have hμ0_val : μ 0 = -1 / 2 := by
        rw [hμ_eq 0 (by omega), hμ0]
      have hμN_val : μ N = 15 / 2 := by
        have hN_lt : N < μs.length := by omega
        rw [hμ_eq N hN_lt]
        exact hμL
      have hs_μ : s ∈ Set.Icc (μ 0) (μ N) := by rwa [hμ0_val, hμN_val]
      obtain ⟨j, hjN, hjs⟩ := hCovInd N hN_pos le_rfl s hs_μ
      have hj1 : j + 1 < μs.length := by omega
      have hj0 : j < μs.length := by omega
      have hpos : 0 < μ (j + 1) - μ j := hμ_diff_pos hjN
      let α : ℝ := (s - μ j) / (μ (j + 1) - μ j)
      have hα0 : 0 ≤ α := div_nonneg (by linarith [hjs.1]) (le_of_lt hpos)
      have hα1 : α ≤ 1 := (div_le_one hpos).mpr (by linarith [hjs.2])
      have hs_comb : s = (1 - α) * μ j + α * μ (j + 1) := by
        have hmul : α * (μ (j + 1) - μ j) = s - μ j :=
          div_mul_cancel₀ (s - μ j) (ne_of_gt hpos)
        linarith
      rw [hμ_eq j hj0, hμ_eq (j + 1) hj1] at hs_comb
      exact ⟨j, hj1, α, ⟨hα0, hα1⟩, hs_comb⟩
    have hΘ₀_map : ∀ s ∈ Set.Icc (-1 / 2 : ℝ) (15 / 2),
        Φ (sqPerimParam 1 s) = sqPerimParam 1 (Θ₀ s) := by
      intro s hs
      obtain ⟨j, hj, α, hα, hs_eq⟩ := hΘ₀_cov s hs
      rw [hs_eq, hStep j hj α hα, hΘ₀_seg j hj α hα]
    let Θ : ℝ → ℝ := fun s => if s ≤ 15 / 2 then Θ₀ s else Θ₀ (s - 8) + 8
    let θ : ℝ → ℝ := fun t => Θ (8 * t) / 8
    have hEqOn_Iic : Set.EqOn Θ Θ₀ (Set.Iic (15 / 2 : ℝ)) := by
      intro s hs
      have hs_le : s ≤ 15 / 2 := hs
      simp [Θ, hs_le]
    have hEqOn_Ici : Set.EqOn Θ (fun s => Θ₀ (s - 8) + 8) (Set.Ici (15 / 2 : ℝ)) := by
      intro s hs
      have hs_ge : (15 / 2 : ℝ) ≤ s := hs
      dsimp [Θ]
      split_ifs with hs_le
      · have hs_eq : s = 15 / 2 := le_antisymm hs_le hs_ge
        subst hs_eq
        rw [show (15 / 2 : ℝ) - 8 = -1 / 2 by ring, hΘ₀_p152, hΘ₀_m12]
      · rfl
    have hContOn_Iic : ContinuousOn Θ (Set.Iic (15 / 2 : ℝ)) :=
      hCont_Θ₀.continuousOn.congr hEqOn_Iic
    have hCont_shift : Continuous (fun s : ℝ => Θ₀ (s - 8) + 8) :=
      (hCont_Θ₀.comp (continuous_id.sub continuous_const)).add continuous_const
    have hContOn_Ici : ContinuousOn Θ (Set.Ici (15 / 2 : ℝ)) :=
      hCont_shift.continuousOn.congr hEqOn_Ici
    have hCont_Θ : Continuous Θ := by
      rw [← continuousOn_univ, ← Set.Iic_union_Ici (a := (15 / 2 : ℝ))]
      exact hContOn_Iic.union_of_isClosed hContOn_Ici isClosed_Iic isClosed_Ici
    have hCont_θ : Continuous θ :=
      (hCont_Θ.comp (continuous_const.mul continuous_id)).div_const 8
    refine ⟨⟨θ, hCont_θ.continuousOn, ?_, ?_⟩, ?_⟩
    · have h0_le : (8 : ℝ) * 0 ≤ 15 / 2 := by norm_num
      have h1_nle : ¬ ((8 : ℝ) * 1 ≤ 15 / 2) := by norm_num
      dsimp [θ, Θ]
      simp only [h0_le, h1_nle, ↓reduceIte]
      rw [show (8 : ℝ) * 0 = 0 by ring, show (8 : ℝ) * 1 - 8 = 0 by ring]
      ring
    · intro t ht
      have h8θ : 8 * θ t = Θ (8 * t) := by dsimp [θ]; ring
      rw [h8θ]
      by_cases ht_le : 8 * t ≤ 15 / 2
      · have hs_mem : 8 * t ∈ Set.Icc (-1 / 2 : ℝ) (15 / 2) := ⟨by linarith [ht.1], ht_le⟩
        have hΘ_eq : Θ (8 * t) = Θ₀ (8 * t) := by simp [Θ, ht_le]
        rw [hΘ_eq]
        exact hΘ₀_map (8 * t) hs_mem
      · let s₀ : ℝ := 8 * t - 8
        have hs₀_mem : s₀ ∈ Set.Icc (-1 / 2 : ℝ) (15 / 2) :=
          ⟨by dsimp [s₀]; linarith, by dsimp [s₀]; linarith [ht.2]⟩
        have hΘ_eq : Θ (8 * t) = Θ₀ s₀ + 8 := by simp [Θ, ht_le, s₀]
        have hPer_in : sqPerimParam 1 (8 * t) = sqPerimParam 1 s₀ := by
          have h1 : 8 * t = s₀ + 8 * ((1 : ℤ) : ℝ) := by dsimp [s₀]; push_cast; ring
          rw [h1]
          exact hSqPer s₀ 1
        have hPer_out : sqPerimParam 1 (Θ₀ s₀ + 8) = sqPerimParam 1 (Θ₀ s₀) := by
          have h2 : Θ₀ s₀ + 8 = Θ₀ s₀ + 8 * ((1 : ℤ) : ℝ) := by push_cast; ring
          rw [h2]
          exact hSqPer (Θ₀ s₀) 1
        rw [hPer_in, hΘ_eq, hPer_out]
        exact hΘ₀_map s₀ hs₀_mem
    · intro p hp
      constructor
      · intro hΦ_bdry
        obtain ⟨w, hw_mem, hw_eq⟩ := hSqSurj (νs[0]'(by omega)) (Φ p) hΦ_bdry
        have hw_Icc : w ∈ Set.Icc (Θ₀ (-1 / 2)) (Θ₀ (15 / 2)) := by
          rw [hΘ₀_m12, hΘ₀_p152]
          exact ⟨hw_mem.1, le_of_lt hw_mem.2⟩
        have hIVT : w ∈ Θ₀ '' Set.Icc (-1 / 2 : ℝ) (15 / 2) :=
          intermediate_value_Icc (by norm_num : (-1 / 2 : ℝ) ≤ 15 / 2) hCont_Θ₀.continuousOn hw_Icc
        rcases hIVT with ⟨s₀, hs₀_mem, hs₀_eq⟩
        let p' : ℝ × ℝ := sqPerimParam 1 s₀
        have hp'_sq : p' ∈ closedSquare2 1 := (hSqMem s₀).1
        have hp'_bdry : max (|p'.1|) (|p'.2|) = 1 := (hSqMem s₀).2
        have hΦ_eq : Φ p' = Φ p := by
          dsimp [p']
          rw [hΘ₀_map s₀ hs₀_mem, hs₀_eq, hw_eq]
        have hp_eq : p = p' := by
          calc p = Φ_inv (Φ p) := (hLeftInv p hp).symm
            _ = Φ_inv (Φ p') := by rw [hΦ_eq]
            _ = p' := hLeftInv p' hp'_sq
        rw [hp_eq]
        exact hp'_bdry
      · intro hp_bdry
        obtain ⟨s, hs_mem, hs_eq⟩ := hSqSurj (-1 / 2) p hp_bdry
        have hs_Icc : s ∈ Set.Icc (-1 / 2 : ℝ) (15 / 2) :=
          ⟨hs_mem.1, by linarith [hs_mem.2]⟩
        rw [← hs_eq, hΘ₀_map s hs_Icc]
        exact (hSqMem (Θ₀ s)).2


theorem three_slab_jordan_pl_homeo (hWind : WindingEngineSpec)
    (hMeisters : MeistersParabolaProp)
    (A₁_dir A₂_dir : List (ℝ × ℝ))
    (u_a1 u_b1 u_c2 u_d2 : ℝ)
    (tris_far tris_mid tris_clean : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
    (hProp₁ : IsProperSimpleArc2D A₁_dir)
    (hProp₂ : IsProperSimpleArc2D A₂_dir)
    (hu0 : 0 ≤ u_a1) (hu8 : u_a1 < 8)
    (hub : u_a1 < u_b1) (huc : u_b1 < u_c2) (hud : u_c2 < u_d2) (hua8 : u_d2 < u_a1 + 8)
    (hEnd₁ : ∀ h0 : 0 < A₁_dir.length,
      A₁_dir[0]'h0 = sqPerimParam 1 u_a1 ∧
      A₁_dir[A₁_dir.length - 1]'(Nat.sub_lt h0 Nat.zero_lt_one) = sqPerimParam 1 u_b1)
    (hEnd₂ : ∀ h0 : 0 < A₂_dir.length,
      A₂_dir[0]'h0 = sqPerimParam 1 u_d2 ∧
      A₂_dir[A₂_dir.length - 1]'(Nat.sub_lt h0 Nat.zero_lt_one) = sqPerimParam 1 u_c2) :
    let Q_far := slabTargetPolyFar u_c2 u_d2 A₂_dir
    let Q_mid := slabTargetPolyMid u_a1 u_b1 u_c2 u_d2 A₁_dir A₂_dir
    let Q_clean := slabTargetPolyClean u_a1 u_b1 A₁_dir
    let D_far := ⋃ t ∈ tris_far, triHull2D t
    let D_mid := ⋃ t ∈ tris_mid, triHull2D t
    let D_clean := ⋃ t ∈ tris_clean, triHull2D t
    IsSimplePoly2D Q_far →
    PolyTriangulationData Q_far 1 tris_far →
    IsSimplePoly2D Q_mid →
    PolyTriangulationData Q_mid 1 tris_mid →
    IsSimplePoly2D Q_clean →
    PolyTriangulationData Q_clean 1 tris_clean →
    D_far ∪ D_mid ∪ D_clean = closedSquare2 1 →
    D_far ∩ D_mid = polyArcSet2D A₂_dir →
    D_mid ∩ D_clean = polyArcSet2D A₁_dir →
    Disjoint D_far D_clean →
    ∃ Φ Φ_inv : ℝ × ℝ → ℝ × ℝ,
      IsOrientPreservingSq2PLHomeo Φ Φ_inv ∧
      Φ '' polyArcSet2D (vertArc2D (1 / 2)) = polyArcSet2D A₁_dir ∧
      Φ '' polyArcSet2D (vertArc2D (-1 / 2)) = polyArcSet2D A₂_dir ∧
      Φ '' {p ∈ closedSquare2 1 | p.1 ≤ -1 / 2} = D_far ∧
      Φ '' {p ∈ closedSquare2 1 | -1 / 2 ≤ p.1 ∧ p.1 ≤ 1 / 2} = D_mid ∧
      Φ '' {p ∈ closedSquare2 1 | 1 / 2 ≤ p.1} = D_clean :=
by
  intro Q_far Q_mid Q_clean D_far D_mid D_clean
    hSimp_far hPT_far hSimp_mid hPT_mid hSimp_clean hPT_clean
    hUnion_D hInter_fm hInter_mc hDisj_fc

  let S_far : Set (ℝ × ℝ) := {p : ℝ × ℝ | -1 ≤ p.1 ∧ p.1 ≤ -1 / 2 ∧ |p.2| ≤ 1}
  let S_mid : Set (ℝ × ℝ) := {p : ℝ × ℝ | -1 / 2 ≤ p.1 ∧ p.1 ≤ 1 / 2 ∧ |p.2| ≤ 1}
  let S_clean : Set (ℝ × ℝ) := {p : ℝ × ℝ | 1 / 2 ≤ p.1 ∧ p.1 ≤ 1 ∧ |p.2| ≤ 1}

  have hS_far_eq : {p ∈ closedSquare2 1 | p.1 ≤ -1 / 2} = S_far := by
    ext p
    simp only [closedSquare2, S_far, Set.mem_ofPred_eq, abs_le]
    constructor
    · rintro ⟨⟨⟨h1lo, _⟩, h2⟩, hle⟩
      exact ⟨h1lo, hle, h2⟩
    · rintro ⟨h1lo, hle, h2⟩
      exact ⟨⟨⟨h1lo, by linarith⟩, h2⟩, hle⟩

  have hS_mid_eq : {p ∈ closedSquare2 1 | -1 / 2 ≤ p.1 ∧ p.1 ≤ 1 / 2} = S_mid := by
    ext p
    simp only [closedSquare2, S_mid, Set.mem_ofPred_eq, abs_le]
    constructor
    · rintro ⟨⟨_, h2⟩, hlo, hhi⟩
      exact ⟨hlo, hhi, h2⟩
    · rintro ⟨hlo, hhi, h2⟩
      exact ⟨⟨⟨by linarith, by linarith⟩, h2⟩, hlo, hhi⟩

  have hS_clean_eq : {p ∈ closedSquare2 1 | 1 / 2 ≤ p.1} = S_clean := by
    ext p
    simp only [closedSquare2, S_clean, Set.mem_ofPred_eq, abs_le]
    constructor
    · rintro ⟨⟨⟨_, h1hi⟩, h2⟩, hge⟩
      exact ⟨hge, h1hi, h2⟩
    · rintro ⟨hge, h1hi, h2⟩
      exact ⟨⟨⟨by linarith, h1hi⟩, h2⟩, hge⟩

  have hS_far_sub : S_far ⊆ closedSquare2 1 := by
    rw [← hS_far_eq]
    intro p hp
    exact hp.1
  have hS_mid_sub : S_mid ⊆ closedSquare2 1 := by
    rw [← hS_mid_eq]
    intro p hp
    exact hp.1
  have hS_clean_sub : S_clean ⊆ closedSquare2 1 := by
    rw [← hS_clean_eq]
    intro p hp
    exact hp.1

  have hUnion_S : S_far ∪ S_mid ∪ S_clean = closedSquare2 1 := by
    refine Set.Subset.antisymm
      (Set.union_subset (Set.union_subset hS_far_sub hS_mid_sub) hS_clean_sub) ?_
    intro p hp
    rcases abs_le.mp hp.1 with ⟨h1lo, h1hi⟩
    by_cases hle : p.1 ≤ -1 / 2
    · exact Or.inl (Or.inl ⟨h1lo, hle, hp.2⟩)
    · by_cases hmid : p.1 ≤ 1 / 2
      · exact Or.inl (Or.inr ⟨by linarith, hmid, hp.2⟩)
      · exact Or.inr ⟨by linarith, h1hi, hp.2⟩

  have hD_far_sub : D_far ⊆ closedSquare2 1 := by
    intro q hq
    rw [← hUnion_D]
    exact Or.inl (Or.inl hq)
  have hD_mid_sub : D_mid ⊆ closedSquare2 1 := by
    intro q hq
    rw [← hUnion_D]
    exact Or.inl (Or.inr hq)
  have hD_clean_sub : D_clean ⊆ closedSquare2 1 := by
    intro q hq
    rw [← hUnion_D]
    exact Or.inr hq

  have hVertSet : ∀ x₀ : ℝ, |x₀| ≤ 1 →
      polyArcSet2D (vertArc2D x₀) = {p ∈ closedSquare2 1 | p.1 = x₀} := by
    intro x₀ hx₀
    ext p
    constructor
    · intro hp
      unfold polyArcSet2D at hp
      rcases Set.mem_iUnion.mp hp with ⟨i, hi⟩
      have hi0 : i.val = 0 := by
        have hlt := i.isLt
        simp [vertArc2D] at hlt
        omega
      have hseg : p ∈ segment ℝ (x₀, (-1 : ℝ)) (x₀, (1 : ℝ)) := by
        simpa [vertArc2D, hi0] using hi
      rw [segment_eq_image] at hseg
      rcases hseg with ⟨α, ⟨hα0, hα1⟩, rfl⟩
      have hp1 : ((1 - α) • (x₀, (-1 : ℝ)) + α • (x₀, (1 : ℝ))).1 = x₀ := by
        simp
        ring
      have hp2 : |((1 - α) • (x₀, (-1 : ℝ)) + α • (x₀, (1 : ℝ))).2| ≤ 1 := by
        have hval : ((1 - α) • (x₀, (-1 : ℝ)) + α • (x₀, (1 : ℝ))).2 = 2 * α - 1 := by
          simp
          ring
        rw [hval]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      exact ⟨⟨hp1.symm ▸ hx₀, hp2⟩, hp1⟩
    · rintro ⟨⟨_, hp2⟩, hp1⟩
      rcases abs_le.mp hp2 with ⟨h2lo, h2hi⟩
      have hseg : p ∈ segment ℝ (x₀, (-1 : ℝ)) (x₀, (1 : ℝ)) := by
        rw [segment_eq_image]
        refine ⟨(p.2 + 1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
        ext <;> dsimp
        · linarith
        · ring
      unfold polyArcSet2D vertArc2D
      rw [Set.mem_iUnion]
      refine ⟨⟨0, by simp⟩, ?_⟩
      simpa using hseg

  have hVert_m12 :
      polyArcSet2D (vertArc2D (-1 / 2)) = {p ∈ closedSquare2 1 | p.1 = -1 / 2} :=
    hVertSet (-1 / 2) (by norm_num)
  have hVert_p12 :
      polyArcSet2D (vertArc2D (1 / 2)) = {p ∈ closedSquare2 1 | p.1 = 1 / 2} :=
    hVertSet (1 / 2) (by norm_num)

  have hInter_S_fm : S_far ∩ S_mid = polyArcSet2D (vertArc2D (-1 / 2)) := by
    rw [hVert_m12]
    ext p
    simp only [S_far, S_mid, closedSquare2, Set.mem_inter_iff, Set.mem_ofPred_eq, abs_le]
    constructor
    · rintro ⟨⟨h1lo, h1hi, h2⟩, ⟨h2lo, _, _⟩⟩
      exact ⟨⟨⟨h1lo, by linarith⟩, h2⟩, le_antisymm h1hi h2lo⟩
    · rintro ⟨⟨_, h2⟩, heq⟩
      exact ⟨⟨by linarith, by linarith, h2⟩, ⟨by linarith, by linarith, h2⟩⟩

  have hInter_S_mc : S_mid ∩ S_clean = polyArcSet2D (vertArc2D (1 / 2)) := by
    rw [hVert_p12]
    ext p
    simp only [S_mid, S_clean, closedSquare2, Set.mem_inter_iff, Set.mem_ofPred_eq, abs_le]
    constructor
    · rintro ⟨⟨_, h1hi, h2⟩, ⟨h2lo, h2hi, _⟩⟩
      exact ⟨⟨⟨by linarith, h2hi⟩, h2⟩, le_antisymm h1hi h2lo⟩
    · rintro ⟨⟨_, h2⟩, heq⟩
      exact ⟨⟨by linarith, by linarith, h2⟩, ⟨by linarith, by linarith, h2⟩⟩

  have hInter_S_fc : S_far ∩ S_clean = ∅ := by
    ext p
    simp only [S_far, S_clean, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
      iff_false]
    rintro ⟨⟨_, hhi, _⟩, ⟨hlo, _, _⟩⟩
    linarith

  have hClip : CommonTriRefinementProp := clip_pair_common_triangulation_refinement
  obtain ⟨hArcEmptyInt, hPerimEngine⟩ := perim_quasiperiodic_lift_and_arc_empty_interior

  let k_clean := (bdryParamList u_a1 u_b1).length - 1
  let k_top := (bdryParamList u_b1 u_c2).length - 1
  let k_far := (bdryParamList u_c2 u_d2).length - 1
  let k_bot := (bdryParamList u_d2 (u_a1 + 8)).length - 1
  let n₁ := A₁_dir.length - 1
  let n₂ := A₂_dir.length - 1
  let R_far := slabModelPolyFar k_far n₂
  let R_mid := slabModelPolyMid k_bot n₁ k_top n₂
  let R_clean := slabModelPolyClean k_clean n₁

  obtain ⟨hRect_far, hLen_far, hRect_mid, hLen_mid, hRect_clean, hLen_clean, hTransfer⟩ :=
    model_slab_polygons_fan_and_chain_edges A₁_dir A₂_dir u_a1 u_b1 u_c2 u_d2
      hProp₁ hProp₂ hu0 hu8 hub huc hud hua8 hEnd₁ hEnd₂

  obtain ⟨Φ_far, Φ_far_inv, domT_far, tgtT_far, hSlab_far⟩ :=
    rect_slab_parabola_pl_homeo hWind hMeisters hClip (-1) (-1 / 2)
      R_far Q_far tris_far hRect_far hLen_far hSimp_far hPT_far

  obtain ⟨Φ_mid, Φ_mid_inv, domT_mid, tgtT_mid, hSlab_mid⟩ :=
    rect_slab_parabola_pl_homeo hWind hMeisters hClip (-1 / 2) (1 / 2)
      R_mid Q_mid tris_mid hRect_mid hLen_mid hSimp_mid hPT_mid

  obtain ⟨Φ_clean, Φ_clean_inv, domT_clean, tgtT_clean, hSlab_clean⟩ :=
    rect_slab_parabola_pl_homeo hWind hMeisters hClip (1 / 2) 1
      R_clean Q_clean tris_clean hRect_clean hLen_clean hSimp_clean hPT_clean

  obtain ⟨hBdry_far, hDetDom_far, hDisjDom_far, hCovDom_far,
      hDetTgt_far, hDisjTgt_far, hCovTgt_far,
      hMaps_far, hMapsInv_far, hLeft_far, hRight_far, hAffDom_far, hAffTgt_far⟩ := hSlab_far

  obtain ⟨hBdry_mid, hDetDom_mid, hDisjDom_mid, hCovDom_mid,
      hDetTgt_mid, hDisjTgt_mid, hCovTgt_mid,
      hMaps_mid, hMapsInv_mid, hLeft_mid, hRight_mid, hAffDom_mid, hAffTgt_mid⟩ := hSlab_mid

  obtain ⟨hBdry_clean, hDetDom_clean, hDisjDom_clean, hCovDom_clean,
      hDetTgt_clean, hDisjTgt_clean, hCovTgt_clean,
      hMaps_clean, hMapsInv_clean, hLeft_clean, hRight_clean, hAffDom_clean, hAffTgt_clean⟩ :=
    hSlab_clean

  obtain ⟨hSeam_fm, hSeam_mc, hImg_v2_far, hImg_v1_mid,
      μs, νs, hμ2, hlenμν, hPair_μ, hPair_ν, hμ0, hμL, hνL, hPerimStep⟩ :=
    hTransfer Φ_far Φ_mid Φ_clean hBdry_far hBdry_mid hBdry_clean

  let Φ : ℝ × ℝ → ℝ × ℝ := fun p =>
    if p.1 ≤ -1 / 2 then Φ_far p
    else if p.1 ≤ 1 / 2 then Φ_mid p
    else Φ_clean p

  let Φ_inv : ℝ × ℝ → ℝ × ℝ := fun q =>
    if @decide (q ∈ D_far) (Classical.propDecidable _) then Φ_far_inv q
    else if @decide (q ∈ D_mid) (Classical.propDecidable _) then Φ_mid_inv q
    else Φ_clean_inv q

  have hEq_Φ_far : Set.EqOn Φ Φ_far S_far := by
    intro p hp
    dsimp only [Φ]
    simp only [hp.2.1, ↓reduceIte]

  have hEq_Φ_mid : Set.EqOn Φ Φ_mid S_mid := by
    intro p hp
    dsimp only [Φ]
    by_cases h1 : p.1 ≤ -1 / 2
    · simp only [h1, ↓reduceIte]
      exact hSeam_fm p (hS_mid_sub hp) (le_antisymm h1 hp.1)
    · simp only [h1, hp.2.1, ↓reduceIte]

  have hEq_Φ_clean : Set.EqOn Φ Φ_clean S_clean := by
    intro p hp
    dsimp only [Φ]
    have hnot1 : ¬ p.1 ≤ -1 / 2 := by linarith [hp.1]
    by_cases h2 : p.1 ≤ 1 / 2
    · simp only [hnot1, h2, ↓reduceIte]
      exact hSeam_mc p (hS_clean_sub hp) (le_antisymm h2 hp.1)
    · simp only [hnot1, h2, ↓reduceIte]

  have hEq_inv_far : Set.EqOn Φ_inv Φ_far_inv D_far := by
    intro q hq
    simp only [Φ_inv, decide_eq_true_eq, hq, ↓reduceIte]

  have hEq_inv_mid : Set.EqOn Φ_inv Φ_mid_inv D_mid := by
    intro q hq
    by_cases hqf : q ∈ D_far
    · simp only [Φ_inv, decide_eq_true_eq, hqf, ↓reduceIte]
      have hq_arc : q ∈ Φ_far '' polyArcSet2D (vertArc2D (-1 / 2)) := by
        rw [hImg_v2_far, ← hInter_fm]
        exact ⟨hqf, hq⟩
      rcases hq_arc with ⟨p, hp_vert, rfl⟩
      have hp_inter : p ∈ S_far ∩ S_mid := by rwa [hInter_S_fm]
      have hp_eq : p.1 = -1 / 2 := by
        rw [hVert_m12] at hp_vert
        exact hp_vert.2
      have hΦeq : Φ_far p = Φ_mid p := hSeam_fm p (hS_far_sub hp_inter.1) hp_eq
      calc Φ_far_inv (Φ_far p) = p := hLeft_far p hp_inter.1
        _ = Φ_mid_inv (Φ_mid p) := (hLeft_mid p hp_inter.2).symm
        _ = Φ_mid_inv (Φ_far p) := by rw [hΦeq]
    · simp only [Φ_inv, decide_eq_true_eq, hqf, hq, ↓reduceIte]

  have hEq_inv_clean : Set.EqOn Φ_inv Φ_clean_inv D_clean := by
    intro q hq
    have hq_not_far : q ∉ D_far := fun hqf => Set.disjoint_left.mp hDisj_fc hqf hq
    by_cases hqm : q ∈ D_mid
    · simp only [Φ_inv, decide_eq_true_eq, hq_not_far, hqm, ↓reduceIte]
      have hq_arc : q ∈ Φ_mid '' polyArcSet2D (vertArc2D (1 / 2)) := by
        rw [hImg_v1_mid, ← hInter_mc]
        exact ⟨hqm, hq⟩
      rcases hq_arc with ⟨p, hp_vert, rfl⟩
      have hp_inter : p ∈ S_mid ∩ S_clean := by rwa [hInter_S_mc]
      have hp_eq : p.1 = 1 / 2 := by
        rw [hVert_p12] at hp_vert
        exact hp_vert.2
      have hΦeq : Φ_mid p = Φ_clean p := hSeam_mc p (hS_mid_sub hp_inter.1) hp_eq
      calc Φ_mid_inv (Φ_mid p) = p := hLeft_mid p hp_inter.1
        _ = Φ_clean_inv (Φ_clean p) := (hLeft_clean p hp_inter.2).symm
        _ = Φ_clean_inv (Φ_mid p) := by rw [hΦeq]
    · simp only [Φ_inv, decide_eq_true_eq, hq_not_far, hqm, ↓reduceIte]

  have hImg_S_far : Φ '' {p ∈ closedSquare2 1 | p.1 ≤ -1 / 2} = D_far := by
    rw [hS_far_eq, hEq_Φ_far.image_eq]
    refine Set.Subset.antisymm hMaps_far.image_subset ?_
    intro q hq
    exact ⟨Φ_far_inv q, hMapsInv_far hq, hRight_far q hq⟩

  have hImg_S_mid : Φ '' {p ∈ closedSquare2 1 | -1 / 2 ≤ p.1 ∧ p.1 ≤ 1 / 2} = D_mid := by
    rw [hS_mid_eq, hEq_Φ_mid.image_eq]
    refine Set.Subset.antisymm hMaps_mid.image_subset ?_
    intro q hq
    exact ⟨Φ_mid_inv q, hMapsInv_mid hq, hRight_mid q hq⟩

  have hImg_S_clean : Φ '' {p ∈ closedSquare2 1 | 1 / 2 ≤ p.1} = D_clean := by
    rw [hS_clean_eq, hEq_Φ_clean.image_eq]
    refine Set.Subset.antisymm hMaps_clean.image_subset ?_
    intro q hq
    exact ⟨Φ_clean_inv q, hMapsInv_clean hq, hRight_clean q hq⟩

  have hVert_m12_sub_far : polyArcSet2D (vertArc2D (-1 / 2)) ⊆ S_far := by
    rw [← hInter_S_fm]
    exact Set.inter_subset_left
  have hVert_p12_sub_mid : polyArcSet2D (vertArc2D (1 / 2)) ⊆ S_mid := by
    rw [← hInter_S_mc]
    exact Set.inter_subset_left

  have hImg_v1 : Φ '' polyArcSet2D (vertArc2D (1 / 2)) = polyArcSet2D A₁_dir := by
    rw [(hEq_Φ_mid.mono hVert_p12_sub_mid).image_eq, hImg_v1_mid]

  have hImg_v2 : Φ '' polyArcSet2D (vertArc2D (-1 / 2)) = polyArcSet2D A₂_dir := by
    rw [(hEq_Φ_far.mono hVert_m12_sub_far).image_eq, hImg_v2_far]

  have hMaps_Φ : Set.MapsTo Φ (closedSquare2 1) (closedSquare2 1) := by
    intro p hp
    rw [← hUnion_S] at hp
    rcases hp with (hp_f | hp_m) | hp_c
    · rw [hEq_Φ_far hp_f]; exact hD_far_sub (hMaps_far hp_f)
    · rw [hEq_Φ_mid hp_m]; exact hD_mid_sub (hMaps_mid hp_m)
    · rw [hEq_Φ_clean hp_c]; exact hD_clean_sub (hMaps_clean hp_c)

  have hMaps_Φinv : Set.MapsTo Φ_inv (closedSquare2 1) (closedSquare2 1) := by
    intro q hq
    rw [← hUnion_D] at hq
    rcases hq with (hq_f | hq_m) | hq_c
    · rw [hEq_inv_far hq_f]; exact hS_far_sub (hMapsInv_far hq_f)
    · rw [hEq_inv_mid hq_m]; exact hS_mid_sub (hMapsInv_mid hq_m)
    · rw [hEq_inv_clean hq_c]; exact hS_clean_sub (hMapsInv_clean hq_c)

  have hLeftInv : ∀ p ∈ closedSquare2 1, Φ_inv (Φ p) = p := by
    intro p hp
    rw [← hUnion_S] at hp
    rcases hp with (hp_f | hp_m) | hp_c
    · rw [hEq_Φ_far hp_f, hEq_inv_far (hMaps_far hp_f), hLeft_far p hp_f]
    · rw [hEq_Φ_mid hp_m, hEq_inv_mid (hMaps_mid hp_m), hLeft_mid p hp_m]
    · rw [hEq_Φ_clean hp_c, hEq_inv_clean (hMaps_clean hp_c), hLeft_clean p hp_c]

  have hRightInv : ∀ q ∈ closedSquare2 1, Φ (Φ_inv q) = q := by
    intro q hq
    rw [← hUnion_D] at hq
    rcases hq with (hq_f | hq_m) | hq_c
    · rw [hEq_inv_far hq_f, hEq_Φ_far (hMapsInv_far hq_f), hRight_far q hq_f]
    · rw [hEq_inv_mid hq_m, hEq_Φ_mid (hMapsInv_mid hq_m), hRight_mid q hq_m]
    · rw [hEq_inv_clean hq_c, hEq_Φ_clean (hMapsInv_clean hq_c), hRight_clean q hq_c]

  have hAppendTri : ∀ {X₁ X₂ : Set (ℝ × ℝ)}
      {L₁ L₂ : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))},
      (∀ T ∈ L₁, 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1)) →
      (∀ i j : Fin L₁.length, i ≠ j →
        Disjoint (interior (triHull2D (L₁[i.val]'i.isLt)))
                 (interior (triHull2D (L₁[j.val]'j.isLt)))) →
      X₁ = (⋃ T ∈ L₁, triHull2D T) →
      (∀ T ∈ L₂, 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1)) →
      (∀ i j : Fin L₂.length, i ≠ j →
        Disjoint (interior (triHull2D (L₂[i.val]'i.isLt)))
                 (interior (triHull2D (L₂[j.val]'j.isLt)))) →
      X₂ = (⋃ T ∈ L₂, triHull2D T) →
      Disjoint (interior X₁) (interior X₂) →
      (∀ T ∈ L₁ ++ L₂, 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1)) ∧
      (∀ i j : Fin (L₁ ++ L₂).length, i ≠ j →
        Disjoint (interior (triHull2D ((L₁ ++ L₂)[i.val]'i.isLt)))
                 (interior (triHull2D ((L₁ ++ L₂)[j.val]'j.isLt)))) ∧
      X₁ ∪ X₂ = (⋃ T ∈ L₁ ++ L₂, triHull2D T) := by
    intro X₁ X₂ L₁ L₂ hDet₁ hDisj₁ hCov₁ hDet₂ hDisj₂ hCov₂ hDisjInt
    have hSub₁ : ∀ T ∈ L₁, triHull2D T ⊆ X₁ := by
      intro T hT p hp
      rw [hCov₁]
      exact Set.mem_biUnion hT hp
    have hSub₂ : ∀ T ∈ L₂, triHull2D T ⊆ X₂ := by
      intro T hT p hp
      rw [hCov₂]
      exact Set.mem_biUnion hT hp
    refine ⟨?_, ?_, ?_⟩
    · intro T hT
      rcases List.mem_append.mp hT with h1 | h2
      · exact hDet₁ T h1
      · exact hDet₂ T h2
    · intro i j hij
      have hi_len : i.val < L₁.length + L₂.length := by
        simpa only [List.length_append] using i.isLt
      have hj_len : j.val < L₁.length + L₂.length := by
        simpa only [List.length_append] using j.isLt
      by_cases hi : i.val < L₁.length <;> by_cases hj : j.val < L₁.length
      · rw [List.getElem_append_left hi, List.getElem_append_left hj]
        refine hDisj₁ ⟨i.val, hi⟩ ⟨j.val, hj⟩ ?_
        intro h
        exact hij (Fin.ext (Fin.mk.inj h))
      · rw [List.getElem_append_left hi, List.getElem_append_right (Nat.le_of_not_lt hj)]
        exact hDisjInt.mono (interior_mono (hSub₁ _ (List.getElem_mem _)))
          (interior_mono (hSub₂ _ (List.getElem_mem _)))
      · rw [List.getElem_append_right (Nat.le_of_not_lt hi), List.getElem_append_left hj]
        exact hDisjInt.symm.mono (interior_mono (hSub₂ _ (List.getElem_mem _)))
          (interior_mono (hSub₁ _ (List.getElem_mem _)))
      · have hi2 : i.val - L₁.length < L₂.length := by omega
        have hj2 : j.val - L₁.length < L₂.length := by omega
        rw [List.getElem_append_right (Nat.le_of_not_lt hi),
          List.getElem_append_right (Nat.le_of_not_lt hj)]
        refine hDisj₂ ⟨i.val - L₁.length, hi2⟩ ⟨j.val - L₁.length, hj2⟩ ?_
        intro h
        have hval : i.val - L₁.length = j.val - L₁.length := Fin.mk.inj h
        exact hij (Fin.ext (by omega))
    · ext p
      simp only [Set.mem_union, Set.mem_iUnion, List.mem_append, hCov₁, hCov₂]
      constructor
      · rintro (⟨T, hT, hp⟩ | ⟨T, hT, hp⟩)
        · exact ⟨T, Or.inl hT, hp⟩
        · exact ⟨T, Or.inr hT, hp⟩
      · rintro ⟨T, hT | hT, hp⟩
        · exact Or.inl ⟨T, hT, hp⟩
        · exact Or.inr ⟨T, hT, hp⟩

  have hDisjInt_S_fm : Disjoint (interior S_far) (interior S_mid) := by
    rw [Set.disjoint_iff_inter_eq_empty, ← interior_inter, hInter_S_fm]
    exact hArcEmptyInt (vertArc2D (-1 / 2))

  have hDisjInt_S_fmc : Disjoint (interior (S_far ∪ S_mid)) (interior S_clean) := by
    rw [Set.disjoint_iff_inter_eq_empty, ← interior_inter]
    have hEq : (S_far ∪ S_mid) ∩ S_clean = polyArcSet2D (vertArc2D (1 / 2)) := by
      rw [Set.union_inter_distrib_right, hInter_S_fc, hInter_S_mc, Set.empty_union]
    rw [hEq]
    exact hArcEmptyInt (vertArc2D (1 / 2))

  have hDisjInt_D_fm : Disjoint (interior D_far) (interior D_mid) := by
    rw [Set.disjoint_iff_inter_eq_empty, ← interior_inter, hInter_fm]
    exact hArcEmptyInt A₂_dir

  have hDisjInt_D_fmc : Disjoint (interior (D_far ∪ D_mid)) (interior D_clean) := by
    rw [Set.disjoint_iff_inter_eq_empty, ← interior_inter]
    have hEq : (D_far ∪ D_mid) ∩ D_clean = polyArcSet2D A₁_dir := by
      rw [Set.union_inter_distrib_right, Set.disjoint_iff_inter_eq_empty.mp hDisj_fc,
        hInter_mc, Set.empty_union]
    rw [hEq]
    exact hArcEmptyInt A₁_dir

  let domTris := (domT_far ++ domT_mid) ++ domT_clean
  let tgtTris := (tgtT_far ++ tgtT_mid) ++ tgtT_clean

  obtain ⟨hDetDom_fm, hDisjDom_fm, hCovDom_fm⟩ :=
    hAppendTri hDetDom_far hDisjDom_far hCovDom_far
      hDetDom_mid hDisjDom_mid hCovDom_mid hDisjInt_S_fm

  obtain ⟨hDetDom_all, hDisjDom_all, hCovDom_all⟩ :=
    hAppendTri hDetDom_fm hDisjDom_fm hCovDom_fm
      hDetDom_clean hDisjDom_clean hCovDom_clean hDisjInt_S_fmc

  obtain ⟨hDetTgt_fm, hDisjTgt_fm, hCovTgt_fm⟩ :=
    hAppendTri hDetTgt_far hDisjTgt_far hCovTgt_far
      hDetTgt_mid hDisjTgt_mid hCovTgt_mid hDisjInt_D_fm

  obtain ⟨hDetTgt_all, hDisjTgt_all, hCovTgt_all⟩ :=
    hAppendTri hDetTgt_fm hDisjTgt_fm hCovTgt_fm
      hDetTgt_clean hDisjTgt_clean hCovTgt_clean hDisjInt_D_fmc

  have hSqTri_dom : IsSquareTri2 domTris := by
    refine ⟨hDetDom_all, hDisjDom_all, ?_⟩
    rw [← hUnion_S]
    dsimp only [S_far, S_mid, S_clean, domTris]
    rw [hCovDom_all]
    ext p
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]

  have hSqTri_tgt : IsSquareTri2 tgtTris := by
    refine ⟨hDetTgt_all, hDisjTgt_all, ?_⟩
    rw [← hUnion_D]
    dsimp only [D_far, D_mid, D_clean, tgtTris]
    rw [hCovTgt_all]
    ext q
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]

  have hAff_Φ : ∀ T ∈ domTris, ∃ A : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ), Set.EqOn Φ A (triHull2D T) := by
    intro T hT
    rcases List.mem_append.mp hT with hFM | hC
    · rcases List.mem_append.mp hFM with hF | hM
      · obtain ⟨A, hA⟩ := hAffDom_far T hF
        refine ⟨A, (hEq_Φ_far.mono ?_).trans hA⟩
        intro p hp
        dsimp only [S_far]
        rw [hCovDom_far]
        exact Set.mem_biUnion hF hp
      · obtain ⟨A, hA⟩ := hAffDom_mid T hM
        refine ⟨A, (hEq_Φ_mid.mono ?_).trans hA⟩
        intro p hp
        dsimp only [S_mid]
        rw [hCovDom_mid]
        exact Set.mem_biUnion hM hp
    · obtain ⟨A, hA⟩ := hAffDom_clean T hC
      refine ⟨A, (hEq_Φ_clean.mono ?_).trans hA⟩
      intro p hp
      dsimp only [S_clean]
      rw [hCovDom_clean]
      exact Set.mem_biUnion hC hp

  have hAff_Φinv :
      ∀ T ∈ tgtTris, ∃ B : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ), Set.EqOn Φ_inv B (triHull2D T) := by
    intro T hT
    rcases List.mem_append.mp hT with hFM | hC
    · rcases List.mem_append.mp hFM with hF | hM
      · obtain ⟨B, hB⟩ := hAffTgt_far T hF
        refine ⟨B, (hEq_inv_far.mono ?_).trans hB⟩
        intro q hq
        dsimp only [D_far]
        rw [hCovTgt_far]
        exact Set.mem_biUnion hF hq
      · obtain ⟨B, hB⟩ := hAffTgt_mid T hM
        refine ⟨B, (hEq_inv_mid.mono ?_).trans hB⟩
        intro q hq
        dsimp only [D_mid]
        rw [hCovTgt_mid]
        exact Set.mem_biUnion hM hq
    · obtain ⟨B, hB⟩ := hAffTgt_clean T hC
      refine ⟨B, (hEq_inv_clean.mono ?_).trans hB⟩
      intro q hq
      dsimp only [D_clean]
      rw [hCovTgt_clean]
      exact Set.mem_biUnion hC hq

  have hTriClosed : ∀ T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ), IsClosed (triHull2D T) := by
    intro T
    have hFin : ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)).Finite :=
      ((Set.finite_singleton T.2.2).insert T.2.1).insert T.1
    exact (Set.Finite.isCompact_convexHull ℝ hFin).isClosed

  have hContOfAffList :
      ∀ (f : ℝ × ℝ → ℝ × ℝ) (L : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
        (∀ T ∈ L, ∃ A : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ), Set.EqOn f A (triHull2D T)) →
        IsClosed (⋃ T ∈ L, triHull2D T) ∧ ContinuousOn f (⋃ T ∈ L, triHull2D T) := by
    intro f L
    induction L with
    | nil =>
      intro _
      have hEmp : (⋃ T ∈ ([] : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))), triHull2D T) = ∅ := by
        simp
      rw [hEmp]
      exact ⟨isClosed_empty, continuousOn_empty f⟩
    | cons T₀ rest ih =>
      intro hAff
      have hSplit :
          (⋃ T ∈ (T₀ :: rest), triHull2D T) =
            triHull2D T₀ ∪ (⋃ T ∈ rest, triHull2D T) := by
        ext p
        simp only [List.mem_cons, Set.mem_iUnion, Set.mem_union, exists_prop]
        constructor
        · rintro ⟨T, rfl | hrest, hp⟩
          · exact Or.inl hp
          · exact Or.inr ⟨T, hrest, hp⟩
        · rintro (hp | ⟨T, hrest, hp⟩)
          · exact ⟨T₀, Or.inl rfl, hp⟩
          · exact ⟨T, Or.inr hrest, hp⟩
      obtain ⟨A₀, hA₀⟩ := hAff T₀ List.mem_cons_self
      have hCont₀ : ContinuousOn f (triHull2D T₀) :=
        A₀.continuous_of_finiteDimensional.continuousOn.congr hA₀
      obtain ⟨hClosed_rest, hCont_rest⟩ :=
        ih (fun T hT => hAff T (List.mem_cons_of_mem T₀ hT))
      rw [hSplit]
      exact ⟨(hTriClosed T₀).union hClosed_rest,
        hCont₀.union_of_isClosed hCont_rest (hTriClosed T₀) hClosed_rest⟩

  have hCont_Φ : ContinuousOn Φ (closedSquare2 1) := by
    rw [← hUnion_S]
    dsimp only [S_far, S_mid, S_clean]
    rw [hCovDom_all]
    exact (hContOfAffList Φ domTris hAff_Φ).2

  have hCont_Φinv : ContinuousOn Φ_inv (closedSquare2 1) := by
    rw [← hUnion_D]
    dsimp only [D_far, D_mid, D_clean]
    rw [hCovTgt_all]
    exact (hContOfAffList Φ_inv tgtTris hAff_Φinv).2

  obtain ⟨hLift_θ, hBdry_iff⟩ :=
    hPerimEngine μs νs hμ2 hlenμν Φ Φ_inv
      hPair_μ hPair_ν hμ0 hμL hνL hMaps_Φ hLeftInv hPerimStep

  have hPL : IsOrientPreservingSq2PLHomeo Φ Φ_inv :=
    ⟨hCont_Φ, hCont_Φinv, hMaps_Φ, hMaps_Φinv, hLeftInv, hRightInv, hBdry_iff,
      ⟨domTris, hSqTri_dom, hAff_Φ⟩, ⟨tgtTris, hSqTri_tgt, hAff_Φinv⟩, hLift_θ⟩

  exact ⟨Φ, Φ_inv, hPL, hImg_v1, hImg_v2, hImg_S_far, hImg_S_mid, hImg_S_clean⟩

