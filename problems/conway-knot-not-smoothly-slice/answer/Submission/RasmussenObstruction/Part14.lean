import ChallengeDeps
import Mathlib
import Submission.RasmussenObstruction.Part12
import Submission.RasmussenObstruction.Part13

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem preserving_corner_local_crossing_sync (polys₁ polys₂ : List (List R3)) (scs : List ℕ) (q : ℕ)
    (i : Fin polys₁.length) (L₁ : List R3) (A B C : R3) (L₂ : List R3)
    (hCom : CommonTriRegular polys₁ polys₂ i L₁ A B C L₂)
    (hSync : TriCommonSync polys₁ polys₂ scs q i L₁ A B C L₂)
    (hPrev : polyEdgeSeg2D polys₁ i.val (L₁.length - 1) ∩
      triHull2D (projXY A, projXY B, projXY C) = {projXY A})
    (hNext : polyEdgeSeg2D polys₁ i.val (L₁.length + 1) ∩
      triHull2D (projXY A, projXY B, projXY C) = {projXY C})
    (hCorner : IsPreservingTriCorner polys₁ i L₁ A B C) :
    PreservingCornerCatalogSync polys₁ polys₂ i L₁ A B C :=
by
  
  
  
  have h_opt_fwd : ∀ (polys : List (List R3)) (cU kU cO kO : ℕ),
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
      ∀ (s t : ℝ), 0 < s → s < 1 → 0 < t → t < 1 →
        (1 - s) • a1 + s • a2 = (1 - t) • b1 + t • b2 →
        det2D (a2 - a1) (b2 - b1) ≠ 0 →
        projZ p1 + s * (projZ p2 - projZ p1) < projZ q1 + t * (projZ q2 - projZ q1) →
        ∃ cr : RawPolyCrossing,
          edgePairCrossingOpt polys cU kU cO kO = some cr ∧
          (cr.cU, cr.kU, cr.sU) = (cU, kU, s) ∧
          (cr.cO, cr.kO, cr.sO) = (cO, kO, t) ∧
          cr.pt = (1 - s) • a1 + s • a2 ∧
          (cr.isPos = true ↔ 0 < det2D (b2 - b1) (a2 - a1)) := by
    clear hCom hSync hPrev hNext hCorner polys₁ polys₂ scs q i L₁ A B C L₂
    intro polys cU kU cO kO PU PO p1 p2 q1 q2 a1 a2 b1 b2 s t hs0 hs1 ht0 ht1 hpt hdet hz
    have hpt1 : (1 - s) * a1.1 + s * a2.1 = (1 - t) * b1.1 + t * b2.1 := by
      simpa [smul_eq_mul] using congrArg Prod.fst hpt
    have hpt2 : (1 - s) * a1.2 + s * a2.2 = (1 - t) * b1.2 + t * b2.2 := by
      simpa [smul_eq_mul] using congrArg Prod.snd hpt
    set dx1 := a2.1 - a1.1
    set dy1 := a2.2 - a1.2
    set dx2 := b2.1 - b1.1
    set dy2 := b2.2 - b1.2
    set det := dx1 * dy2 - dy1 * dx2
    have hdet' : det ≠ 0 := by
      simpa [det, dx1, dy1, dx2, dy2, det2D] using hdet
    set rx := b1.1 - a1.1
    set ry := b1.2 - a1.2
    have hrx : rx = s * dx1 - t * dx2 := by dsimp only [rx, dx1, dx2]; linarith
    have hry : ry = s * dy1 - t * dy2 := by dsimp only [ry, dy1, dy2]; linarith
    have hs_num : rx * dy2 - ry * dx2 = s * det := by
      rw [hrx, hry]; dsimp only [det]; ring
    have ht_num : rx * dy1 - ry * dx1 = t * det := by
      rw [hrx, hry]; dsimp only [det]; ring
    have hs_eq : (rx * dy2 - ry * dx2) / det = s := by
      rw [hs_num, mul_div_cancel_right₀ _ hdet']
    have ht_eq : (rx * dy1 - ry * dx1) / det = t := by
      rw [ht_num, mul_div_cancel_right₀ _ hdet']
    unfold edgePairCrossingOpt
    have hdec1 : @decide (det = 0) (Classical.propDecidable _) = false := by simp [hdet']
    change ∃ cr, (if @decide (det = 0) (Classical.propDecidable _) then none else
      let s' := (rx * dy2 - ry * dx2) / det
      let t' := (rx * dy1 - ry * dx1) / det
      let zU := projZ p1 + s' * (projZ p2 - projZ p1)
      let zO := projZ q1 + t' * (projZ q2 - projZ q1)
      if @decide (0 < s' ∧ s' < 1 ∧ 0 < t' ∧ t' < 1 ∧ zU < zO) (Classical.propDecidable _) then
        some ({ cU := cU, kU := kU, sU := s', cO := cO, kO := kO, sO := t',
                pt := (a1.1 + s' * dx1, a1.2 + s' * dy1), du := (dx1, dy1), doVec := (dx2, dy2),
                isPos := @decide (0 < dx2 * dy1 - dy2 * dx1) (Classical.propDecidable _) } : RawPolyCrossing)
      else none) = some cr ∧ _
    rw [hdec1]
    simp only [Bool.false_eq_true, ↓reduceIte, hs_eq, ht_eq]
    rw [if_pos (by simp [hs0, hs1, ht0, ht1, hz])]
    refine ⟨_, rfl, rfl, rfl, ?_, ?_⟩
    · apply Prod.ext <;> simp [dx1, dy1, smul_eq_mul] <;> ring
    · simp [det2D, dx1, dy1, dx2, dy2]

  have h_opt_bwd : ∀ (polys : List (List R3)) (cU kU cO kO : ℕ) (cr : RawPolyCrossing),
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
      edgePairCrossingOpt polys cU kU cO kO = some cr →
        cr.cU = cU ∧ cr.kU = kU ∧ cr.cO = cO ∧ cr.kO = kO ∧
        0 < cr.sU ∧ cr.sU < 1 ∧ 0 < cr.sO ∧ cr.sO < 1 ∧
        cr.pt = (1 - cr.sU) • a1 + cr.sU • a2 ∧
        cr.pt = (1 - cr.sO) • b1 + cr.sO • b2 ∧
        edgePairCrossingOpt polys cO kO cU kU = none := by
    clear h_opt_fwd hCom hSync hPrev hNext hCorner polys₁ polys₂ scs q i L₁ A B C L₂
    intro polys cU kU cO kO cr PU PO p1 p2 q1 q2 a1 a2 b1 b2 hsome
    set dx1 := a2.1 - a1.1
    set dy1 := a2.2 - a1.2
    set dx2 := b2.1 - b1.1
    set dy2 := b2.2 - b1.2
    set det := dx1 * dy2 - dy1 * dx2
    set rx := b1.1 - a1.1
    set ry := b1.2 - a1.2
    set s := (rx * dy2 - ry * dx2) / det
    set t := (rx * dy1 - ry * dx1) / det
    set zU := projZ p1 + s * (projZ p2 - projZ p1)
    set zO := projZ q1 + t * (projZ q2 - projZ q1)
    unfold edgePairCrossingOpt at hsome
    change (if @decide (det = 0) (Classical.propDecidable _) then none else
      if @decide (0 < s ∧ s < 1 ∧ 0 < t ∧ t < 1 ∧ zU < zO) (Classical.propDecidable _) then
        some { cU := cU, kU := kU, sU := s, cO := cO, kO := kO, sO := t,
               pt := (a1.1 + s * dx1, a1.2 + s * dy1), du := (dx1, dy1), doVec := (dx2, dy2),
               isPos := @decide (0 < dx2 * dy1 - dy2 * dx1) (Classical.propDecidable _) }
      else none) = some cr at hsome
    by_cases hdet : det = 0
    · have hd : @decide (det = 0) (Classical.propDecidable _) = true := by simp [hdet]
      rw [hd] at hsome; simp at hsome
    · have hd : @decide (det = 0) (Classical.propDecidable _) = false := by simp [hdet]
      rw [hd] at hsome; simp only [Bool.false_eq_true, ↓reduceIte] at hsome
      by_cases hcond : 0 < s ∧ s < 1 ∧ 0 < t ∧ t < 1 ∧ zU < zO
      · have hc : @decide (0 < s ∧ s < 1 ∧ 0 < t ∧ t < 1 ∧ zU < zO) (Classical.propDecidable _) = true := by
          simp [hcond]
        rw [hc] at hsome; simp only [↓reduceIte, Option.some.injEq] at hsome
        rcases hcond with ⟨hs0, hs1, ht0, ht1, hz⟩
        subst hsome
        refine ⟨rfl, rfl, rfl, rfl, hs0, hs1, ht0, ht1, ?_, ?_, ?_⟩
        · apply Prod.ext <;> simp [dx1, dy1, smul_eq_mul] <;> ring
        · apply Prod.ext
          · change a1.1 + s * dx1 = (1 - t) * b1.1 + t * b2.1
            dsimp only [s, t, rx, ry, dx1, dy1, dx2, dy2]
            field_simp [hdet]
            dsimp only [det, dx1, dy1, dx2, dy2]
            ring
          · change a1.2 + s * dy1 = (1 - t) * b1.2 + t * b2.2
            dsimp only [s, t, rx, ry, dx1, dy1, dx2, dy2]
            field_simp [hdet]
            dsimp only [det, dx1, dy1, dx2, dy2]
            ring
        · unfold edgePairCrossingOpt
          set det' := dx2 * dy1 - dy2 * dx1
          have hdet' : det' ≠ 0 := by
            have : det' = -det := by dsimp only [det', det]; ring
            rw [this]; exact neg_ne_zero.mpr hdet
          set rx' := a1.1 - b1.1
          set ry' := a1.2 - b1.2
          set s' := (rx' * dy1 - ry' * dx1) / det'
          set t' := (rx' * dy2 - ry' * dx2) / det'
          set zU' := projZ q1 + s' * (projZ q2 - projZ q1)
          set zO' := projZ p1 + t' * (projZ p2 - projZ p1)
          change (if @decide (det' = 0) (Classical.propDecidable _) then none else
            if @decide (0 < s' ∧ s' < 1 ∧ 0 < t' ∧ t' < 1 ∧ zU' < zO') (Classical.propDecidable _) then
              some _ else none) = none
          have hd' : @decide (det' = 0) (Classical.propDecidable _) = false := by simp [hdet']
          rw [hd']; simp only [Bool.false_eq_true, ↓reduceIte]
          have hs'_eq : s' = t := by
            dsimp only [s', t, rx', ry', rx, ry, det']
            have hneg : dx2 * dy1 - dy2 * dx1 = -det := by dsimp only [det]; ring
            rw [hneg]; field_simp [hdet]; ring
          have ht'_eq : t' = s := by
            dsimp only [t', s, rx', ry', rx, ry, det']
            have hneg : dx2 * dy1 - dy2 * dx1 = -det := by dsimp only [det]; ring
            rw [hneg]; field_simp [hdet]; ring
          have hz_not : ¬ (0 < s' ∧ s' < 1 ∧ 0 < t' ∧ t' < 1 ∧ zU' < zO') := by
            rintro ⟨_, _, _, _, hz'⟩
            dsimp only [zU', zO'] at hz'
            rw [hs'_eq, ht'_eq] at hz'
            exact lt_asymm hz hz'
          have hc' : @decide (0 < s' ∧ s' < 1 ∧ 0 < t' ∧ t' < 1 ∧ zU' < zO')
              (Classical.propDecidable _) = false := by simp [hz_not]
          rw [hc']; rfl
      · have hc : @decide (0 < s ∧ s < 1 ∧ 0 < t ∧ t < 1 ∧ zU < zO) (Classical.propDecidable _) = false := by
          simp [hcond]
        rw [hc] at hsome; simp at hsome

  have h_opt_shared : ∀ (polys : List (List R3)) (cU kU cO kO : ℕ),
      let PU := polys.getD cU []
      let PO := polys.getD cO []
      let a1 := projXY (PU.getD kU 0)
      let a2 := projXY (PU.getD ((kU + 1) % PU.length) 0)
      let b1 := projXY (PO.getD kO 0)
      let b2 := projXY (PO.getD ((kO + 1) % PO.length) 0)
      (a1 = b1 ∨ a1 = b2 ∨ a2 = b1 ∨ a2 = b2) →
      edgePairCrossingOpt polys cU kU cO kO = none := by
    clear h_opt_fwd h_opt_bwd hCom hSync hPrev hNext hCorner polys₁ polys₂ scs q i L₁ A B C L₂
    intro polys cU kU cO kO PU PO a1 a2 b1 b2 hsh
    set p1 := PU.getD kU 0
    set p2 := PU.getD ((kU + 1) % PU.length) 0
    set q1 := PO.getD kO 0
    set q2 := PO.getD ((kO + 1) % PO.length) 0
    set dx1 := a2.1 - a1.1
    set dy1 := a2.2 - a1.2
    set dx2 := b2.1 - b1.1
    set dy2 := b2.2 - b1.2
    set det := dx1 * dy2 - dy1 * dx2
    set rx := b1.1 - a1.1
    set ry := b1.2 - a1.2
    set s := (rx * dy2 - ry * dx2) / det
    set t := (rx * dy1 - ry * dx1) / det
    set zU := projZ p1 + s * (projZ p2 - projZ p1)
    set zO := projZ q1 + t * (projZ q2 - projZ q1)
    unfold edgePairCrossingOpt
    change (if @decide (det = 0) (Classical.propDecidable _) then none else
      if @decide (0 < s ∧ s < 1 ∧ 0 < t ∧ t < 1 ∧ zU < zO) (Classical.propDecidable _) then
        some _ else none) = none
    by_cases hdet : det = 0
    · have hd : @decide (det = 0) (Classical.propDecidable _) = true := by simp [hdet]
      rw [hd]; rfl
    · have hd : @decide (det = 0) (Classical.propDecidable _) = false := by simp [hdet]
      rw [hd]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hs_bad : ¬ (0 < s ∧ s < 1) := by
        rcases hsh with hab | hab | hab | hab
        · have hs0 : s = 0 := by
            dsimp only [s, rx, ry]; rw [hab]; ring
          rw [hs0]; intro h; exact lt_irrefl 0 h.1
        · have hs0 : s = 0 := by
            have hnum : rx * dy2 - ry * dx2 = 0 := by
              dsimp only [rx, ry, dx2, dy2]; rw [hab]; ring
            dsimp only [s]; rw [hnum, zero_div]
          rw [hs0]; intro h; exact lt_irrefl 0 h.1
        · have hs1 : s = 1 := by
            have hnum : rx * dy2 - ry * dx2 = det := by
              dsimp only [rx, ry, det, dx1, dy1]; rw [← hab]
            dsimp only [s]; rw [hnum, div_self hdet]
          rw [hs1]; intro h; exact lt_irrefl 1 h.2
        · have hs1 : s = 1 := by
            have hnum : rx * dy2 - ry * dx2 = det := by
              dsimp only [rx, ry, det, dx1, dy1, dx2, dy2]; rw [hab]; ring
            dsimp only [s]; rw [hnum, div_self hdet]
          rw [hs1]; intro h; exact lt_irrefl 1 h.2
      have hcond : ¬ (0 < s ∧ s < 1 ∧ 0 < t ∧ t < 1 ∧ zU < zO) := by
        rintro ⟨h1, h2, _⟩; exact hs_bad ⟨h1, h2⟩
      have hc : @decide (0 < s ∧ s < 1 ∧ 0 < t ∧ t < 1 ∧ zU < zO)
          (Classical.propDecidable _) = false := by simp [hcond]
      rw [hc]; rfl

  
  
  
  have h_six_pt : ∀ (P_in V P_out : R3),
      det2XY A B C ≠ 0 →
      projXY V ∈ triInt2D (projXY A, projXY B, projXY C) →
      projXY P_in ∉ triHull2D (projXY A, projXY B, projXY C) →
      projXY P_out ∉ triHull2D (projXY A, projXY B, projXY C) →
      Disjoint (segment ℝ P_in V) (convexHull ℝ ({A, B, C} : Set R3)) →
      Disjoint (segment ℝ V P_out) (convexHull ℝ ({A, B, C} : Set R3)) →
      (((segment ℝ (projXY P_in) (projXY V) ∩ openSegment ℝ (projXY A) (projXY C)).Nonempty ∧
        (segment ℝ (projXY V) (projXY P_out) ∩
          (openSegment ℝ (projXY A) (projXY B) ∪ openSegment ℝ (projXY B) (projXY C))).Nonempty) ∨
       ((segment ℝ (projXY V) (projXY P_out) ∩ openSegment ℝ (projXY A) (projXY C)).Nonempty ∧
        (segment ℝ (projXY P_in) (projXY V) ∩
          (openSegment ℝ (projXY A) (projXY B) ∪ openSegment ℝ (projXY B) (projXY C))).Nonempty)) →
      ∃ (branch1 sideAB cornerUnder : Bool) (s_in s_out u₁ u₂ : ℝ),
        let a := projXY A
        let b := projXY B
        let c := projXY C
        let T2D := triHull2D (a, b, c)
        let p_in := projXY P_in
        let v := projXY V
        let p_out := projXY P_out
        let P_cor₁ := if branch1 then P_in else V
        let Q_cor₁ := if branch1 then V else P_out
        let s_cor₁ := if branch1 then s_in else s_out
        let P_cor₂ := if branch1 then V else P_in
        let Q_cor₂ := if branch1 then P_out else V
        let s_cor₂ := if branch1 then s_out else s_in
        let P_tri₂ := if sideAB then A else B
        let Q_tri₂ := if sideAB then B else C
        let P_other₂ := if sideAB then B else A
        let Q_other₂ := if sideAB then C else B
        let d_cor₁ := projXY Q_cor₁ - projXY P_cor₁
        let d_tri₁ := c - a
        let d_cor₂ := projXY Q_cor₂ - projXY P_cor₂
        let d_tri₂ := projXY Q_tri₂ - projXY P_tri₂
        let z_cor₁ := projZ P_cor₁ + s_cor₁ * (projZ Q_cor₁ - projZ P_cor₁)
        let z_tri₁ := projZ A + u₁ * (projZ C - projZ A)
        let z_cor₂ := projZ P_cor₂ + s_cor₂ * (projZ Q_cor₂ - projZ P_cor₂)
        let z_tri₂ := projZ P_tri₂ + u₂ * (projZ Q_tri₂ - projZ P_tri₂)
        0 < s_in ∧ s_in < 1 ∧ 0 < s_out ∧ s_out < 1 ∧
        0 < u₁ ∧ u₁ < 1 ∧ 0 < u₂ ∧ u₂ < 1 ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, (1 - s) • p_in + s • v ∈ T2D ↔ s_in ≤ s) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, (1 - s) • v + s • p_out ∈ T2D ↔ s ≤ s_out) ∧
        (1 - s_cor₁) • projXY P_cor₁ + s_cor₁ • projXY Q_cor₁ = (1 - u₁) • a + u₁ • c ∧
        (1 - s_cor₂) • projXY P_cor₂ + s_cor₂ • projXY Q_cor₂ =
          (1 - u₂) • projXY P_tri₂ + u₂ • projXY Q_tri₂ ∧
        Disjoint (segment ℝ (projXY P_cor₁) (projXY Q_cor₁)) (segment ℝ a b) ∧
        Disjoint (segment ℝ (projXY P_cor₁) (projXY Q_cor₁)) (segment ℝ b c) ∧
        Disjoint (segment ℝ (projXY P_cor₂) (projXY Q_cor₂)) (segment ℝ a c) ∧
        Disjoint (segment ℝ (projXY P_cor₂) (projXY Q_cor₂))
          (segment ℝ (projXY P_other₂) (projXY Q_other₂)) ∧
        det2D d_cor₁ d_tri₁ ≠ 0 ∧
        det2D d_cor₂ d_tri₂ ≠ 0 ∧
        (0 < det2D d_tri₁ d_cor₁ ↔ 0 < det2D d_tri₂ d_cor₂) ∧
        (0 < det2D d_cor₁ d_tri₁ ↔ 0 < det2D d_cor₂ d_tri₂) ∧
        (if cornerUnder then z_cor₁ < z_tri₁ ∧ z_cor₂ < z_tri₂
         else z_tri₁ < z_cor₁ ∧ z_tri₂ < z_cor₂) := by
    clear h_opt_fwd h_opt_bwd h_opt_shared hCom hSync hPrev hNext hCorner polys₁ polys₂ scs q i L₁ L₂
    intro P_in V P_out hDet hv_int hpin_out hpout_out hDisj_in hDisj_out hBranches
    set a := projXY A
    set b := projXY B
    set c := projXY C
    set T2D := triHull2D (a, b, c)
    set p_in := projXY P_in
    set v := projXY V
    set p_out := projXY P_out
    set D := det2D (b - a) (c - a)
    have hD : D ≠ 0 := by simpa [D, a, b, c, det2D, det2XY] using hDet
    let β_fn : ℝ × ℝ → ℝ := fun x => det2D (x - a) (c - a) / D
    let γ_fn : ℝ × ℝ → ℝ := fun x => det2D (b - a) (x - a) / D
    let α_fn : ℝ × ℝ → ℝ := fun x => 1 - β_fn x - γ_fn x
    have h_bary_eq : ∀ x, triBary2D a b c x = (α_fn x, β_fn x, γ_fn x) := fun _ => rfl
    have h_bary_sum : ∀ x, α_fn x + β_fn x + γ_fn x = 1 := fun x => by dsimp only [α_fn]; ring
    have h_bary_rec : ∀ x, α_fn x • a + β_fn x • b + γ_fn x • c = x := by
      intro x
      apply Prod.ext
      · change α_fn x * a.1 + β_fn x * b.1 + γ_fn x * c.1 = x.1
        dsimp only [α_fn, β_fn, γ_fn]
        field_simp [hD]
        dsimp only [det2D, D]
        simp only [Prod.fst_sub, Prod.snd_sub]
        ring
      · change α_fn x * a.2 + β_fn x * b.2 + γ_fn x * c.2 = x.2
        dsimp only [α_fn, β_fn, γ_fn]
        field_simp [hD]
        dsimp only [det2D, D]
        simp only [Prod.fst_sub, Prod.snd_sub]
        ring
    have h_bary_uniq : ∀ (x : ℝ × ℝ) (α₁ β₁ γ₁ : ℝ),
        α₁ + β₁ + γ₁ = 1 → α₁ • a + β₁ • b + γ₁ • c = x →
        α₁ = α_fn x ∧ β₁ = β_fn x ∧ γ₁ = γ_fn x := by
      intro x α₁ β₁ γ₁ hsum hrec
      have hα₁ : α₁ = 1 - β₁ - γ₁ := by linarith
      have hβ₁ : β₁ = β_fn x := by
        dsimp only [β_fn]
        rw [eq_div_iff hD, ← hrec, hα₁]
        simp [D, det2D, smul_eq_mul]
        ring
      have hγ₁ : γ₁ = γ_fn x := by
        dsimp only [γ_fn]
        rw [eq_div_iff hD, ← hrec, hα₁]
        simp [D, det2D, smul_eq_mul]
        ring
      exact ⟨by dsimp only [α_fn]; linarith, hβ₁, hγ₁⟩
    have h_bary_a : α_fn a = 1 ∧ β_fn a = 0 ∧ γ_fn a = 0 := by
      have h := h_bary_uniq a 1 0 0 (by ring) (by simp)
      exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
    have h_bary_b : α_fn b = 0 ∧ β_fn b = 1 ∧ γ_fn b = 0 := by
      have h := h_bary_uniq b 0 1 0 (by ring) (by simp)
      exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
    have h_bary_c : α_fn c = 0 ∧ β_fn c = 0 ∧ γ_fn c = 1 := by
      have h := h_bary_uniq c 0 0 1 (by ring) (by simp)
      exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
    have h_bary_aff : ∀ (x₁ x₂ : ℝ × ℝ) (p q : ℝ), p + q = 1 →
        α_fn (p • x₁ + q • x₂) = p * α_fn x₁ + q * α_fn x₂ ∧
        β_fn (p • x₁ + q • x₂) = p * β_fn x₁ + q * β_fn x₂ ∧
        γ_fn (p • x₁ + q • x₂) = p * γ_fn x₁ + q * γ_fn x₂ := by
      intro x₁ x₂ p q hpq
      have h := h_bary_uniq (p • x₁ + q • x₂)
        (p * α_fn x₁ + q * α_fn x₂) (p * β_fn x₁ + q * β_fn x₂) (p * γ_fn x₁ + q * γ_fn x₂)
        (by
          have hs1 := h_bary_sum x₁
          have hs2 := h_bary_sum x₂
          calc (p * α_fn x₁ + q * α_fn x₂) + (p * β_fn x₁ + q * β_fn x₂) + (p * γ_fn x₁ + q * γ_fn x₂)
              = p * (α_fn x₁ + β_fn x₁ + γ_fn x₁) + q * (α_fn x₂ + β_fn x₂ + γ_fn x₂) := by ring
            _ = p * 1 + q * 1 := by rw [hs1, hs2]
            _ = 1 := by linarith)
        (by
          have hr1 := h_bary_rec x₁
          have hr2 := h_bary_rec x₂
          conv_rhs => rw [← hr1, ← hr2]
          apply Prod.ext <;> simp [smul_eq_mul] <;> ring)
      exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
    have h_mem_T2D : ∀ x, x ∈ T2D ↔ 0 ≤ α_fn x ∧ 0 ≤ β_fn x ∧ 0 ≤ γ_fn x := by
      intro x
      constructor
      · intro hx
        have hsub : T2D ⊆ {y : ℝ × ℝ | 0 ≤ α_fn y ∧ 0 ≤ β_fn y ∧ 0 ≤ γ_fn y} := by
          apply convexHull_min
          · intro y hy
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
            rcases hy with rfl | rfl | rfl
            · exact ⟨by linarith [h_bary_a.1], by linarith [h_bary_a.2.1], by linarith [h_bary_a.2.2]⟩
            · exact ⟨by linarith [h_bary_b.1], by linarith [h_bary_b.2.1], by linarith [h_bary_b.2.2]⟩
            · exact ⟨by linarith [h_bary_c.1], by linarith [h_bary_c.2.1], by linarith [h_bary_c.2.2]⟩
          · intro x₁ hx₁ x₂ hx₂ p q hp hq hpq
            rcases hx₁ with ⟨hα1, hβ1, hγ1⟩
            rcases hx₂ with ⟨hα2, hβ2, hγ2⟩
            obtain ⟨hα, hβ, hγ⟩ := h_bary_aff x₁ x₂ p q hpq
            exact ⟨by rw [hα]; nlinarith, by rw [hβ]; nlinarith, by rw [hγ]; nlinarith⟩
        exact hsub hx
      · rintro ⟨hα, hβ, hγ⟩
        have hA_mem : a ∈ T2D := subset_convexHull ℝ _ (by simp)
        have hB_mem : b ∈ T2D := subset_convexHull ℝ _ (by simp)
        have hC_mem : c ∈ T2D := subset_convexHull ℝ _ (by simp)
        have hconv := convex_convexHull ℝ ({a, b, c} : Set (ℝ × ℝ))
        rw [← h_bary_rec x]
        have hsum := h_bary_sum x
        by_cases hbg : β_fn x + γ_fn x = 0
        · have hb0 : β_fn x = 0 := by linarith
          have hc0 : γ_fn x = 0 := by linarith
          have ha1 : α_fn x = 1 := by linarith
          rw [ha1, hb0, hc0]; simpa using hA_mem
        · have hbg_pos : 0 < β_fn x + γ_fn x := lt_of_le_of_ne (by linarith) (Ne.symm hbg)
          have hBC : (β_fn x / (β_fn x + γ_fn x)) • b + (γ_fn x / (β_fn x + γ_fn x)) • c ∈ T2D := by
            apply hconv hB_mem hC_mem (div_nonneg hβ hbg_pos.le) (div_nonneg hγ hbg_pos.le)
            field_simp [hbg_pos.ne']
          have hABC : α_fn x • a + (β_fn x + γ_fn x) •
              ((β_fn x / (β_fn x + γ_fn x)) • b + (γ_fn x / (β_fn x + γ_fn x)) • c) ∈ T2D :=
            hconv hA_mem hBC hα hbg_pos.le (by linarith)
          have heq : α_fn x • a + (β_fn x + γ_fn x) •
              ((β_fn x / (β_fn x + γ_fn x)) • b + (γ_fn x / (β_fn x + γ_fn x)) • c) =
              α_fn x • a + β_fn x • b + γ_fn x • c := by
            rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hbg_pos.ne',
              mul_div_cancel₀ _ hbg_pos.ne', ← add_assoc]
          rwa [← heq]
    have h_seg_ab : ∀ x, x ∈ segment ℝ a b ↔ 0 ≤ α_fn x ∧ 0 ≤ β_fn x ∧ γ_fn x = 0 := by
      intro x; rw [segment_eq_image ℝ]
      constructor
      · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
        obtain ⟨hα, hβ, hγ⟩ := h_bary_aff a b (1 - u) u (by ring)
        rw [hα, hβ, hγ, h_bary_a.1, h_bary_a.2.1, h_bary_a.2.2,
          h_bary_b.1, h_bary_b.2.1, h_bary_b.2.2]
        exact ⟨by linarith, by linarith, by ring⟩
      · rintro ⟨hα, hβ, hγ⟩
        have hsum := h_bary_sum x
        refine ⟨β_fn x, ⟨hβ, by linarith⟩, ?_⟩
        dsimp only []
        have hrec := h_bary_rec x
        have hα' : α_fn x = 1 - β_fn x := by linarith
        rw [← hα']; conv_rhs => rw [← hrec]
        rw [hγ]; simp
    have h_seg_bc : ∀ x, x ∈ segment ℝ b c ↔ α_fn x = 0 ∧ 0 ≤ β_fn x ∧ 0 ≤ γ_fn x := by
      intro x; rw [segment_eq_image ℝ]
      constructor
      · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
        obtain ⟨hα, hβ, hγ⟩ := h_bary_aff b c (1 - u) u (by ring)
        rw [hα, hβ, hγ, h_bary_b.1, h_bary_b.2.1, h_bary_b.2.2,
          h_bary_c.1, h_bary_c.2.1, h_bary_c.2.2]
        exact ⟨by ring, by linarith, by linarith⟩
      · rintro ⟨hα, hβ, hγ⟩
        have hsum := h_bary_sum x
        refine ⟨γ_fn x, ⟨hγ, by linarith⟩, ?_⟩
        dsimp only []
        have hrec := h_bary_rec x
        have hβ' : β_fn x = 1 - γ_fn x := by linarith
        rw [← hβ']; conv_rhs => rw [← hrec]
        rw [hα]; simp
    have h_seg_ac : ∀ x, x ∈ segment ℝ a c ↔ 0 ≤ α_fn x ∧ β_fn x = 0 ∧ 0 ≤ γ_fn x := by
      intro x; rw [segment_eq_image ℝ]
      constructor
      · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
        obtain ⟨hα, hβ, hγ⟩ := h_bary_aff a c (1 - u) u (by ring)
        rw [hα, hβ, hγ, h_bary_a.1, h_bary_a.2.1, h_bary_a.2.2,
          h_bary_c.1, h_bary_c.2.1, h_bary_c.2.2]
        exact ⟨by linarith, by ring, by linarith⟩
      · rintro ⟨hα, hβ, hγ⟩
        have hsum := h_bary_sum x
        refine ⟨γ_fn x, ⟨hγ, by linarith⟩, ?_⟩
        dsimp only []
        have hrec := h_bary_rec x
        have hα' : α_fn x = 1 - γ_fn x := by linarith
        rw [← hα']; conv_rhs => rw [← hrec]
        rw [hβ]; simp
    have h_mem_int : ∀ x, x ∈ triInt2D (a, b, c) ↔ 0 < α_fn x ∧ 0 < β_fn x ∧ 0 < γ_fn x := by
      intro x
      unfold triInt2D triEdges2D
      have hca : segment ℝ c a = segment ℝ a c := segment_symm ℝ c a
      simp only [Set.mem_diff, Set.mem_union, hca]
      change (x ∈ T2D ∧ ¬ ((x ∈ segment ℝ a b ∨ x ∈ segment ℝ b c) ∨ x ∈ segment ℝ a c)) ↔ _
      rw [h_mem_T2D, h_seg_ab, h_seg_bc, h_seg_ac]
      constructor
      · rintro ⟨⟨hα, hβ, hγ⟩, hnot⟩
        refine ⟨lt_of_le_of_ne hα (fun h => hnot (Or.inl (Or.inr ⟨h.symm, hβ, hγ⟩))),
                lt_of_le_of_ne hβ (fun h => hnot (Or.inr ⟨hα, h.symm, hγ⟩)),
                lt_of_le_of_ne hγ (fun h => hnot (Or.inl (Or.inl ⟨hα, hβ, h.symm⟩)))⟩
      · rintro ⟨hα, hβ, hγ⟩
        refine ⟨⟨hα.le, hβ.le, hγ.le⟩, ?_⟩
        rintro ((⟨_, _, hc0⟩ | ⟨ha0, _, _⟩) | ⟨_, hb0, _⟩) <;> linarith
    obtain ⟨hαv, hβv, hγv⟩ := (h_mem_int v).mp hv_int
    
    have h_ray_exit : ∀ (p q : ℝ × ℝ) (lam : ℝ × ℝ → ℝ),
        p ∉ T2D →
        q ∈ segment ℝ v p →
        q ∈ T2D →
        (∀ (x₁ x₂ : ℝ × ℝ) (c₁ c₂ : ℝ), c₁ + c₂ = 1 → lam (c₁ • x₁ + c₂ • x₂) = c₁ * lam x₁ + c₂ * lam x₂) →
        (∀ x ∈ T2D, 0 ≤ lam x) →
        0 < lam v →
        lam q = 0 →
        ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ (1 - θ) • v + θ • p = q ∧
          (∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • v + t • p ∈ T2D ↔ t ≤ θ) ∧
          (∀ t ∈ Set.Icc (0 : ℝ) 1, t ≠ θ → (1 - t) • v + t • p ∉ triEdges2D (a, b, c)) := by
      intro p q lam hp_out hq_seg hq_T2D hlam_aff hlam_nonneg hlam_v hlam_q
      rw [segment_eq_image ℝ] at hq_seg
      rcases hq_seg with ⟨θ, ⟨hθ0, hθ1⟩, hθ_eq⟩
      dsimp only [] at hθ_eq
      have hθ_ne0 : θ ≠ 0 := by
        intro h0; subst h0; simp only [sub_zero, one_smul, zero_smul, add_zero] at hθ_eq
        subst hθ_eq; linarith
      have hθ_ne1 : θ ≠ 1 := by
        intro h1; subst h1; simp only [sub_self, zero_smul, one_smul, zero_add] at hθ_eq
        subst hθ_eq; exact hp_out hq_T2D
      have hθ_pos : 0 < θ := lt_of_le_of_ne hθ0 hθ_ne0.symm
      have hθ_lt1 : θ < 1 := lt_of_le_of_ne hθ1 hθ_ne1
      have hlam_rel : (1 - θ) * lam v + θ * lam p = 0 := by
        have h := hlam_aff v p (1 - θ) θ (by ring)
        rw [hθ_eq, hlam_q] at h; exact h.symm
      have hlam_diff_pos : 0 < lam v - lam p := by
        have hmul : θ * (lam v - lam p) = lam v := by linarith
        nlinarith
      obtain ⟨hαq, hβq, hγq⟩ := (h_mem_T2D q).mp hq_T2D
      have h_lt_int : ∀ t : ℝ, 0 ≤ t → t < θ → (1 - t) • v + t • p ∈ triInt2D (a, b, c) := by
        intro t ht0 ht_lt
        let τ := t / θ
        have hτ0 : 0 ≤ τ := div_nonneg ht0 hθ_pos.le
        have hτ1 : τ < 1 := (div_lt_one hθ_pos).mpr ht_lt
        have hphi_eq : (1 - t) • v + t • p = (1 - τ) • v + τ • q := by
          rw [← hθ_eq]
          have hτθ : τ * θ = t := div_mul_cancel₀ t hθ_pos.ne'
          rw [← hτθ]
          apply Prod.ext <;> simp [smul_eq_mul] <;> ring
        rw [hphi_eq, h_mem_int]
        obtain ⟨hα, hβ, hγ⟩ := h_bary_aff v q (1 - τ) τ (by ring)
        rw [hα, hβ, hγ]
        exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
      have h_gt_out : ∀ t : ℝ, θ < t → (1 - t) • v + t • p ∉ T2D := by
        intro t ht_gt hmem
        have hnonneg := hlam_nonneg _ hmem
        have hval : lam ((1 - t) • v + t • p) = lam v - t * (lam v - lam p) := by
          rw [hlam_aff v p (1 - t) t (by ring)]; ring
        have htheta_val : lam v - θ * (lam v - lam p) = 0 := by linarith
        nlinarith
      refine ⟨θ, hθ_pos, hθ_lt1, hθ_eq, ?_, ?_⟩
      · intro t ht
        constructor
        · intro hmem
          by_contra hnot_le
          exact h_gt_out t (lt_of_not_ge hnot_le) hmem
        · intro hle
          rcases lt_or_eq_of_le hle with hlt | rfl
          · exact (h_lt_int t ht.1 hlt).1
          · rwa [hθ_eq]
      · intro t ht hne hedg
        rcases lt_trichotomy t θ with hlt | rfl | hgt
        · exact (h_lt_int t ht.1 hlt).2 hedg
        · exact hne rfl
        · apply h_gt_out t hgt
          unfold triEdges2D at hedg
          have hca : segment ℝ c a = segment ℝ a c := segment_symm ℝ c a
          rcases hedg with (hab | hbc) | hca_mem
          · obtain ⟨h1, h2, h3⟩ := (h_seg_ab _).mp hab
            exact (h_mem_T2D _).mpr ⟨h1, h2, by linarith⟩
          · obtain ⟨h1, h2, h3⟩ := (h_seg_bc _).mp hbc
            exact (h_mem_T2D _).mpr ⟨by linarith, h2, h3⟩
          · rw [hca] at hca_mem
            obtain ⟨h1, h2, h3⟩ := (h_seg_ac _).mp hca_mem
            exact (h_mem_T2D _).mpr ⟨h1, by linarith, h3⟩
    
    have h_exit_ac : ∀ p : ℝ × ℝ, p ∉ T2D →
        (segment ℝ v p ∩ openSegment ℝ a c).Nonempty →
        ∃ θ u₁ : ℝ, 0 < θ ∧ θ < 1 ∧ 0 < u₁ ∧ u₁ < 1 ∧
          (1 - θ) • v + θ • p = (1 - u₁) • a + u₁ • c ∧
          (∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • v + t • p ∈ T2D ↔ t ≤ θ) ∧
          Disjoint (segment ℝ v p) (segment ℝ a b) ∧
          Disjoint (segment ℝ v p) (segment ℝ b c) := by
      intro p hp_out ⟨q, hq_seg, hq_ac⟩
      rw [openSegment_eq_image ℝ] at hq_ac
      rcases hq_ac with ⟨u₁, ⟨hu₁0, hu₁1⟩, hq_eq⟩
      dsimp only [] at hq_eq
      obtain ⟨hαq, hβq, hγq⟩ := h_bary_aff a c (1 - u₁) u₁ (by ring)
      rw [hq_eq] at hαq hβq hγq
      simp only [h_bary_a.1, h_bary_a.2.1, h_bary_a.2.2, h_bary_c.1, h_bary_c.2.1, h_bary_c.2.2] at hαq hβq hγq
      have hαq' : α_fn q = 1 - u₁ := by linarith
      have hβq' : β_fn q = 0 := by linarith
      have hγq' : γ_fn q = u₁ := by linarith
      have hq_T2D : q ∈ T2D := (h_mem_T2D q).mpr ⟨by linarith, by linarith, by linarith⟩
      obtain ⟨θ, hθ0, hθ1, hθ_eq, hcut, hno_edg⟩ := h_ray_exit p q β_fn hp_out hq_seg hq_T2D
        (fun x₁ x₂ c₁ c₂ hc => (h_bary_aff x₁ x₂ c₁ c₂ hc).2.1)
        (fun x hx => ((h_mem_T2D x).mp hx).2.1) hβv hβq'
      refine ⟨θ, u₁, hθ0, hθ1, hu₁0, hu₁1, hθ_eq.trans hq_eq.symm, hcut, ?_, ?_⟩
      · rw [Set.disjoint_left]
        intro x hx_vp hx_ab
        rw [segment_eq_image ℝ] at hx_vp
        rcases hx_vp with ⟨t, ht, rfl⟩
        by_cases hteq : t = θ
        · subst hteq; dsimp only [] at hx_ab; rw [hθ_eq] at hx_ab
          have hγ0 := ((h_seg_ab q).mp hx_ab).2.2
          linarith
        · exact hno_edg t ht hteq (Or.inl (Or.inl hx_ab))
      · rw [Set.disjoint_left]
        intro x hx_vp hx_bc
        rw [segment_eq_image ℝ] at hx_vp
        rcases hx_vp with ⟨t, ht, rfl⟩
        by_cases hteq : t = θ
        · subst hteq; dsimp only [] at hx_bc; rw [hθ_eq] at hx_bc
          have hα0 := ((h_seg_bc q).mp hx_bc).1
          linarith
        · exact hno_edg t ht hteq (Or.inl (Or.inr hx_bc))
    
    have h_exit_ab_bc : ∀ p : ℝ × ℝ, p ∉ T2D →
        (segment ℝ v p ∩ (openSegment ℝ a b ∪ openSegment ℝ b c)).Nonempty →
        ∃ (sideAB : Bool) (θ u₂ : ℝ), 0 < θ ∧ θ < 1 ∧ 0 < u₂ ∧ u₂ < 1 ∧
          let P_tri₂ := if sideAB then A else B
          let Q_tri₂ := if sideAB then B else C
          let P_other₂ := if sideAB then B else A
          let Q_other₂ := if sideAB then C else B
          (1 - θ) • v + θ • p = (1 - u₂) • projXY P_tri₂ + u₂ • projXY Q_tri₂ ∧
          (∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • v + t • p ∈ T2D ↔ t ≤ θ) ∧
          Disjoint (segment ℝ v p) (segment ℝ a c) ∧
          Disjoint (segment ℝ v p) (segment ℝ (projXY P_other₂) (projXY Q_other₂)) := by
      intro p hp_out ⟨q, hq_seg, hq_side⟩
      have hca_eq : segment ℝ a c = segment ℝ c a := segment_symm ℝ a c
      rcases hq_side with hq_ab | hq_bc
      · rw [openSegment_eq_image ℝ] at hq_ab
        rcases hq_ab with ⟨u₂, ⟨hu₂0, hu₂1⟩, hq_eq⟩
        dsimp only [] at hq_eq
        obtain ⟨hαq, hβq, hγq⟩ := h_bary_aff a b (1 - u₂) u₂ (by ring)
        rw [hq_eq] at hαq hβq hγq
        simp only [h_bary_a.1, h_bary_a.2.1, h_bary_a.2.2, h_bary_b.1, h_bary_b.2.1, h_bary_b.2.2] at hαq hβq hγq
        have hαq' : α_fn q = 1 - u₂ := by linarith
        have hβq' : β_fn q = u₂ := by linarith
        have hγq' : γ_fn q = 0 := by linarith
        have hq_T2D : q ∈ T2D := (h_mem_T2D q).mpr ⟨by linarith, by linarith, by linarith⟩
        obtain ⟨θ, hθ0, hθ1, hθ_eq, hcut, hno_edg⟩ := h_ray_exit p q γ_fn hp_out hq_seg hq_T2D
          (fun x₁ x₂ c₁ c₂ hc => (h_bary_aff x₁ x₂ c₁ c₂ hc).2.2)
          (fun x hx => ((h_mem_T2D x).mp hx).2.2) hγv hγq'
        refine ⟨true, θ, u₂, hθ0, hθ1, hu₂0, hu₂1, ?_, hcut, ?_, ?_⟩
        · simpa [a, b] using hθ_eq.trans hq_eq.symm
        · rw [Set.disjoint_left]
          intro x hx_vp hx_ac
          rw [segment_eq_image ℝ] at hx_vp
          rcases hx_vp with ⟨t, ht, rfl⟩
          by_cases hteq : t = θ
          · subst hteq; dsimp only [] at hx_ac; rw [hθ_eq] at hx_ac
            have hβ0 := ((h_seg_ac q).mp hx_ac).2.1
            linarith
          · exact hno_edg t ht hteq (Or.inr (hca_eq ▸ hx_ac))
        · simp only [↓reduceIte]
          rw [Set.disjoint_left]
          intro x hx_vp hx_bc
          rw [segment_eq_image ℝ] at hx_vp
          rcases hx_vp with ⟨t, ht, rfl⟩
          by_cases hteq : t = θ
          · subst hteq; dsimp only [] at hx_bc; rw [hθ_eq] at hx_bc
            have hα0 := ((h_seg_bc q).mp hx_bc).1
            linarith
          · exact hno_edg t ht hteq (Or.inl (Or.inr hx_bc))
      · rw [openSegment_eq_image ℝ] at hq_bc
        rcases hq_bc with ⟨u₂, ⟨hu₂0, hu₂1⟩, hq_eq⟩
        dsimp only [] at hq_eq
        obtain ⟨hαq, hβq, hγq⟩ := h_bary_aff b c (1 - u₂) u₂ (by ring)
        rw [hq_eq] at hαq hβq hγq
        simp only [h_bary_b.1, h_bary_b.2.1, h_bary_b.2.2, h_bary_c.1, h_bary_c.2.1, h_bary_c.2.2] at hαq hβq hγq
        have hαq' : α_fn q = 0 := by linarith
        have hβq' : β_fn q = 1 - u₂ := by linarith
        have hγq' : γ_fn q = u₂ := by linarith
        have hq_T2D : q ∈ T2D := (h_mem_T2D q).mpr ⟨by linarith, by linarith, by linarith⟩
        obtain ⟨θ, hθ0, hθ1, hθ_eq, hcut, hno_edg⟩ := h_ray_exit p q α_fn hp_out hq_seg hq_T2D
          (fun x₁ x₂ c₁ c₂ hc => (h_bary_aff x₁ x₂ c₁ c₂ hc).1)
          (fun x hx => ((h_mem_T2D x).mp hx).1) hαv hαq'
        refine ⟨false, θ, u₂, hθ0, hθ1, hu₂0, hu₂1, ?_, hcut, ?_, ?_⟩
        · simpa [b, c] using hθ_eq.trans hq_eq.symm
        · rw [Set.disjoint_left]
          intro x hx_vp hx_ac
          rw [segment_eq_image ℝ] at hx_vp
          rcases hx_vp with ⟨t, ht, rfl⟩
          by_cases hteq : t = θ
          · subst hteq; dsimp only [] at hx_ac; rw [hθ_eq] at hx_ac
            have hβ0 := ((h_seg_ac q).mp hx_ac).2.1
            linarith
          · exact hno_edg t ht hteq (Or.inr (hca_eq ▸ hx_ac))
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [Set.disjoint_left]
          intro x hx_vp hx_ab
          rw [segment_eq_image ℝ] at hx_vp
          rcases hx_vp with ⟨t, ht, rfl⟩
          by_cases hteq : t = θ
          · subst hteq; dsimp only [] at hx_ab; rw [hθ_eq] at hx_ab
            have hγ0 := ((h_seg_ab q).mp hx_ab).2.2
            linarith
          · exact hno_edg t ht hteq (Or.inl (Or.inl hx_ab))
    
    have h_lift_3D : ∀ (P : R3), projXY P ∈ T2D → projZ P = triPlaneZ A B C (projXY P) →
        P ∈ convexHull ℝ ({A, B, C} : Set R3) := by
      intro P hP_xy hP_z
      set x := projXY P
      obtain ⟨hα, hβ, hγ⟩ := (h_mem_T2D x).mp hP_xy
      have hsum := h_bary_sum x
      let W : R3 := α_fn x • A + β_fn x • B + γ_fn x • C
      have hW_mem : W ∈ convexHull ℝ ({A, B, C} : Set R3) := by
        have hA_m : A ∈ convexHull ℝ ({A, B, C} : Set R3) := subset_convexHull ℝ _ (by simp)
        have hB_m : B ∈ convexHull ℝ ({A, B, C} : Set R3) := subset_convexHull ℝ _ (by simp)
        have hC_m : C ∈ convexHull ℝ ({A, B, C} : Set R3) := subset_convexHull ℝ _ (by simp)
        have hconv := convex_convexHull ℝ ({A, B, C} : Set R3)
        dsimp only [W]
        by_cases hbg : β_fn x + γ_fn x = 0
        · have hb0 : β_fn x = 0 := by linarith
          have hc0 : γ_fn x = 0 := by linarith
          have ha1 : α_fn x = 1 := by linarith
          rw [ha1, hb0, hc0]; simpa using hA_m
        · have hbg_pos : 0 < β_fn x + γ_fn x := lt_of_le_of_ne (by linarith) (Ne.symm hbg)
          have hBC : (β_fn x / (β_fn x + γ_fn x)) • B + (γ_fn x / (β_fn x + γ_fn x)) • C ∈
              convexHull ℝ ({A, B, C} : Set R3) := by
            apply hconv hB_m hC_m (div_nonneg hβ hbg_pos.le) (div_nonneg hγ hbg_pos.le)
            field_simp [hbg_pos.ne']
          have hABC : α_fn x • A + (β_fn x + γ_fn x) •
              ((β_fn x / (β_fn x + γ_fn x)) • B + (γ_fn x / (β_fn x + γ_fn x)) • C) ∈
              convexHull ℝ ({A, B, C} : Set R3) :=
            hconv hA_m hBC hα hbg_pos.le (by linarith)
          have heq : α_fn x • A + (β_fn x + γ_fn x) •
              ((β_fn x / (β_fn x + γ_fn x)) • B + (γ_fn x / (β_fn x + γ_fn x)) • C) =
              α_fn x • A + β_fn x • B + γ_fn x • C := by
            rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hbg_pos.ne',
              mul_div_cancel₀ _ hbg_pos.ne', ← add_assoc]
          rwa [← heq]
      have hPW : P = W := by
        have hrec := h_bary_rec x
        have hx0 := congrArg Prod.fst hrec
        have hx1 := congrArg Prod.snd hrec
        apply PiLp.ext
        intro j; fin_cases j
        · simpa [W, x, a, b, c, projXY, smul_eq_mul] using hx0.symm
        · simpa [W, x, a, b, c, projXY, smul_eq_mul] using hx1.symm
        · change P 2 = α_fn x * A 2 + β_fn x * B 2 + γ_fn x * C 2 at hP_z
          simpa [W, smul_eq_mul] using hP_z
      rwa [hPW]
    have h_aff_sign : ∀ (g : ℝ → ℝ) (s₀ s₁ : ℝ), s₀ ≤ s₁ →
        (∀ μ : ℝ, g ((1 - μ) * s₀ + μ * s₁) = (1 - μ) * g s₀ + μ * g s₁) →
        (∀ s ∈ Set.Icc s₀ s₁, g s ≠ 0) →
        g s₀ ≠ 0 ∧ g s₁ ≠ 0 ∧ (0 < g s₀ ↔ 0 < g s₁) := by
      intro g s₀ s₁ hs01 haff hnz
      have hg0 : g s₀ ≠ 0 := hnz s₀ ⟨le_rfl, hs01⟩
      have hg1 : g s₁ ≠ 0 := hnz s₁ ⟨hs01, le_rfl⟩
      refine ⟨hg0, hg1, ?_⟩
      constructor
      · intro hpos0
        by_contra hnot1
        have hneg1 : g s₁ < 0 := lt_of_le_of_ne (not_lt.mp hnot1) hg1
        let μ := g s₀ / (g s₀ - g s₁)
        have hden : 0 < g s₀ - g s₁ := by linarith
        have hμ0 : 0 ≤ μ := div_nonneg hpos0.le hden.le
        have hμ1 : μ ≤ 1 := (div_le_one hden).mpr (by linarith)
        let s_star := (1 - μ) * s₀ + μ * s₁
        have hs_mem : s_star ∈ Set.Icc s₀ s₁ := ⟨by dsimp only [s_star]; nlinarith, by dsimp only [s_star]; nlinarith⟩
        have hzero : g s_star = 0 := by
          dsimp only [s_star]
          rw [haff μ]
          dsimp only [μ]; field_simp [hden.ne']; ring
        exact hnz s_star hs_mem hzero
      · intro hpos1
        by_contra hnot0
        have hneg0 : g s₀ < 0 := lt_of_le_of_ne (not_lt.mp hnot0) hg0
        let μ := (-g s₀) / (g s₁ - g s₀)
        have hden : 0 < g s₁ - g s₀ := by linarith
        have hμ0 : 0 ≤ μ := div_nonneg (by linarith) hden.le
        have hμ1 : μ ≤ 1 := (div_le_one hden).mpr (by linarith)
        let s_star := (1 - μ) * s₀ + μ * s₁
        have hs_mem : s_star ∈ Set.Icc s₀ s₁ := ⟨by dsimp only [s_star]; nlinarith, by dsimp only [s_star]; nlinarith⟩
        have hzero : g s_star = 0 := by
          dsimp only [s_star]
          rw [haff μ]
          dsimp only [μ]; field_simp [hden.ne']; ring
        exact hnz s_star hs_mem hzero
    
    have h_det_ac : ∀ u₁ : ℝ, det2D (c - a) (((1 - u₁) • a + u₁ • c) - v) = β_fn v * D := by
      intro u₁
      have hv_rec := h_bary_rec v
      have hαv_eq : α_fn v = 1 - β_fn v - γ_fn v := rfl
      conv_lhs => rw [← hv_rec]
      rw [hαv_eq]
      simp [det2D, D, smul_eq_mul]
      ring
    have h_det_ab : ∀ u₂ : ℝ, det2D (b - a) (((1 - u₂) • a + u₂ • b) - v) = -γ_fn v * D := by
      intro u₂
      have hv_rec := h_bary_rec v
      have hαv_eq : α_fn v = 1 - β_fn v - γ_fn v := rfl
      conv_lhs => rw [← hv_rec]
      rw [hαv_eq]
      simp [det2D, D, smul_eq_mul]
      ring
    have h_det_bc : ∀ u₂ : ℝ, det2D (c - b) (((1 - u₂) • b + u₂ • c) - v) = -α_fn v * D := by
      intro u₂
      have hv_rec := h_bary_rec v
      have hγv_eq : γ_fn v = 1 - α_fn v - β_fn v := by linarith [h_bary_sum v]
      conv_lhs => rw [← hv_rec]
      rw [hγv_eq]
      simp [det2D, D, smul_eq_mul]
      ring
    
    have h_plane_aff : ∀ (x₀ x₁ : ℝ × ℝ) (μ : ℝ),
        triPlaneZ A B C ((1 - μ) • x₀ + μ • x₁) =
          (1 - μ) * triPlaneZ A B C x₀ + μ * triPlaneZ A B C x₁ := by
      intro x₀ x₁ μ
      obtain ⟨hα, hβ, hγ⟩ := h_bary_aff x₀ x₁ (1 - μ) μ (by ring)
      simp only [triPlaneZ, h_bary_eq, a, b, c]
      rw [hα, hβ, hγ]; ring
    have h_plane_ac : ∀ u : ℝ, triPlaneZ A B C ((1 - u) • a + u • c) =
        projZ A + u * (projZ C - projZ A) := by
      intro u
      rw [h_plane_aff]
      simp only [triPlaneZ, h_bary_eq, a, b, c,
        h_bary_a.1, h_bary_a.2.1, h_bary_a.2.2, h_bary_c.1, h_bary_c.2.1, h_bary_c.2.2]
      ring
    have h_plane_side2 : ∀ (sideAB : Bool) (u : ℝ),
        let P_tri₂ := if sideAB then A else B
        let Q_tri₂ := if sideAB then B else C
        triPlaneZ A B C ((1 - u) • projXY P_tri₂ + u • projXY Q_tri₂) =
          projZ P_tri₂ + u * (projZ Q_tri₂ - projZ P_tri₂) := by
      intro sideAB u
      cases sideAB
      · simp only [Bool.false_eq_true, ↓reduceIte]
        change triPlaneZ A B C ((1 - u) • b + u • c) = projZ B + u * (projZ C - projZ B)
        rw [h_plane_aff]
        simp only [triPlaneZ, h_bary_eq, a, b, c,
          h_bary_b.1, h_bary_b.2.1, h_bary_b.2.2, h_bary_c.1, h_bary_c.2.1, h_bary_c.2.2]
        ring
      · simp only [↓reduceIte]
        change triPlaneZ A B C ((1 - u) • a + u • b) = projZ A + u * (projZ B - projZ A)
        rw [h_plane_aff]
        simp only [triPlaneZ, h_bary_eq, a, b, c,
          h_bary_a.1, h_bary_a.2.1, h_bary_a.2.2, h_bary_b.1, h_bary_b.2.1, h_bary_b.2.2]
        ring
    
    have hseg_sym_in : segment ℝ p_in v = segment ℝ v p_in := segment_symm ℝ p_in v
    rcases hBranches with ⟨h_in_ac, h_out_side⟩ | ⟨h_out_ac, h_in_side⟩
    · 
      rw [hseg_sym_in] at h_in_ac
      obtain ⟨θ_in, u₁, hθ_in0, hθ_in1, hu₁0, hu₁1, hq_in_eq, hcut_in_raw, hdisj_in_ab, hdisj_in_bc⟩ :=
        h_exit_ac p_in hpin_out h_in_ac
      obtain ⟨sideAB, s_out, u₂, hs_out0, hs_out1, hu₂0, hu₂1, hq_out_eq, hcut_out, hdisj_out_ac, hdisj_out_oth⟩ :=
        h_exit_ab_bc p_out hpout_out h_out_side
      let s_in := 1 - θ_in
      have hs_in0 : 0 < s_in := by dsimp only [s_in]; linarith
      have hs_in1 : s_in < 1 := by dsimp only [s_in]; linarith
      have hcut_in : ∀ s ∈ Set.Icc (0 : ℝ) 1, (1 - s) • p_in + s • v ∈ T2D ↔ s_in ≤ s := by
        intro s hs
        have hswap : (1 - s) • p_in + s • v = (1 - (1 - s)) • v + (1 - s) • p_in := by
          apply Prod.ext <;> simp [smul_eq_mul] <;> ring
        rw [hswap, hcut_in_raw (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩]
        dsimp only [s_in]; constructor <;> intro h <;> linarith
      have hq_in_eq' : (1 - s_in) • p_in + s_in • v = (1 - u₁) • a + u₁ • c := by
        have hswap : (1 - s_in) • p_in + s_in • v = (1 - θ_in) • v + θ_in • p_in := by
          dsimp only [s_in]; apply Prod.ext <;> simp [smul_eq_mul] <;> ring
        exact hswap.trans hq_in_eq
      
      let g_in : ℝ → ℝ := fun s =>
        triPlaneZ A B C ((1 - s) • p_in + s • v) - (projZ P_in + s * (projZ V - projZ P_in))
      let g_out : ℝ → ℝ := fun s =>
        triPlaneZ A B C ((1 - s) • v + s • p_out) - (projZ V + s * (projZ P_out - projZ V))
      have hg_in_aff : ∀ μ : ℝ, g_in ((1 - μ) * s_in + μ * 1) = (1 - μ) * g_in s_in + μ * g_in 1 := by
        intro μ
        have hx : (1 - ((1 - μ) * s_in + μ * 1)) • p_in + ((1 - μ) * s_in + μ * 1) • v =
            (1 - μ) • ((1 - s_in) • p_in + s_in • v) + μ • ((1 - 1) • p_in + 1 • v) := by
          apply Prod.ext <;> simp [smul_eq_mul] <;> ring
        dsimp only [g_in]; rw [hx, h_plane_aff]
        simp only [sub_self, zero_smul, one_smul, zero_add]
        ring
      have hg_in_nz : ∀ s ∈ Set.Icc s_in 1, g_in s ≠ 0 := by
        intro s hs hzero
        let P_s : R3 := (1 - s) • P_in + s • V
        have hPs_seg : P_s ∈ segment ℝ P_in V := by
          rw [segment_eq_image ℝ]; exact ⟨s, ⟨by linarith [hs.1], hs.2⟩, rfl⟩
        have hPs_xy : projXY P_s = (1 - s) • p_in + s • v := by
          apply Prod.ext <;> simp [P_s, p_in, v, projXY, smul_eq_mul]
        have hPs_T2D : projXY P_s ∈ T2D := by
          rw [hPs_xy]; exact (hcut_in s ⟨by linarith [hs.1], hs.2⟩).mpr hs.1
        have hPs_z : projZ P_s = triPlaneZ A B C (projXY P_s) := by
          have hz0 : projZ P_s = projZ P_in + s * (projZ V - projZ P_in) := by
            simp [P_s, projZ, smul_eq_mul]; ring
          rw [hz0, hPs_xy]; dsimp only [g_in] at hzero; linarith
        exact Set.disjoint_left.mp hDisj_in hPs_seg (h_lift_3D P_s hPs_T2D hPs_z)
      have hg_out_aff : ∀ μ : ℝ, g_out ((1 - μ) * 0 + μ * s_out) = (1 - μ) * g_out 0 + μ * g_out s_out := by
        intro μ
        have hx : (1 - ((1 - μ) * 0 + μ * s_out)) • v + ((1 - μ) * 0 + μ * s_out) • p_out =
            (1 - μ) • ((1 - 0) • v + 0 • p_out) + μ • ((1 - s_out) • v + s_out • p_out) := by
          apply Prod.ext <;> simp [smul_eq_mul] <;> ring
        dsimp only [g_out]; rw [hx, h_plane_aff]
        simp only [sub_zero, one_smul, zero_smul, add_zero]
        ring
      have hg_out_nz : ∀ s ∈ Set.Icc 0 s_out, g_out s ≠ 0 := by
        intro s hs hzero
        let P_s : R3 := (1 - s) • V + s • P_out
        have hPs_seg : P_s ∈ segment ℝ V P_out := by
          rw [segment_eq_image ℝ]; exact ⟨s, ⟨hs.1, by linarith [hs.2]⟩, rfl⟩
        have hPs_xy : projXY P_s = (1 - s) • v + s • p_out := by
          apply Prod.ext <;> simp [P_s, v, p_out, projXY, smul_eq_mul]
        have hPs_T2D : projXY P_s ∈ T2D := by
          rw [hPs_xy]; exact (hcut_out s ⟨hs.1, by linarith [hs.2]⟩).mpr hs.2
        have hPs_z : projZ P_s = triPlaneZ A B C (projXY P_s) := by
          have hz0 : projZ P_s = projZ V + s * (projZ P_out - projZ V) := by
            simp [P_s, projZ, smul_eq_mul]; ring
          rw [hz0, hPs_xy]; dsimp only [g_out] at hzero; linarith
        exact Set.disjoint_left.mp hDisj_out hPs_seg (h_lift_3D P_s hPs_T2D hPs_z)
      obtain ⟨hgin_ne, hg1_ne, hgin_sign⟩ := h_aff_sign g_in s_in 1 hs_in1.le hg_in_aff hg_in_nz
      obtain ⟨_, hgout_ne, hgout_sign⟩ := h_aff_sign g_out 0 s_out hs_out0.le hg_out_aff hg_out_nz
      have hg_v_eq : g_in 1 = g_out 0 := by
        dsimp only [g_in, g_out]
        have h1 : (1 - (1 : ℝ)) • p_in + (1 : ℝ) • v = v := by simp
        have h0 : (1 - (0 : ℝ)) • v + (0 : ℝ) • p_out = v := by simp
        rw [h1, h0]; ring
      let cornerUnder := @decide (0 < g_in 1) (Classical.propDecidable _)
      
      set P_tri₂ := if sideAB then A else B
      set Q_tri₂ := if sideAB then B else C
      have hdet1_rel : (1 - s_in) * det2D (c - a) (v - p_in) = -β_fn v * D := by
        have hd : ((1 - u₁) • a + u₁ • c) - v = -(1 - s_in) • (v - p_in) := by
          rw [← hq_in_eq']; apply Prod.ext <;> simp [smul_eq_mul] <;> ring
        have h1 := h_det_ac u₁
        rw [hd] at h1
        have hlin : det2D (c - a) (-(1 - s_in) • (v - p_in)) = -(1 - s_in) * det2D (c - a) (v - p_in) := by
          dsimp only [det2D]; simp [smul_eq_mul]; ring
        linarith
      have hdet2_rel : ∃ η > 0, s_out * det2D (projXY Q_tri₂ - projXY P_tri₂) (p_out - v) = -η * D := by
        have hd : ((1 - u₂) • projXY P_tri₂ + u₂ • projXY Q_tri₂) - v = s_out • (p_out - v) := by
          rw [← hq_out_eq]; apply Prod.ext <;> simp [smul_eq_mul] <;> ring
        have hlin : det2D (projXY Q_tri₂ - projXY P_tri₂) (s_out • (p_out - v)) =
            s_out * det2D (projXY Q_tri₂ - projXY P_tri₂) (p_out - v) := by
          dsimp only [det2D]; simp [smul_eq_mul]; ring
        cases sideAB
        · refine ⟨α_fn v, hαv, ?_⟩
          have h2 := h_det_bc u₂
          simp only [P_tri₂, Q_tri₂, a, b, c, Bool.false_eq_true, ↓reduceIte] at hd hlin ⊢
          rw [hd] at h2; linarith
        · refine ⟨γ_fn v, hγv, ?_⟩
          have h2 := h_det_ab u₂
          simp only [P_tri₂, Q_tri₂, a, b, c, ↓reduceIte] at hd hlin ⊢
          rw [hd] at h2; linarith
      rcases hdet2_rel with ⟨η, hη, hdet2_eq⟩
      have h1ms_pos : 0 < 1 - s_in := by linarith
      have hdet_anti : ∀ x y : ℝ × ℝ, det2D x y = -det2D y x := fun x y => by dsimp only [det2D]; ring
      have hdet1_ne : det2D (v - p_in) (c - a) ≠ 0 := by
        rw [hdet_anti]; intro h0
        have h0' : det2D (c - a) (v - p_in) = 0 := by linarith
        have : -β_fn v * D = 0 := by rw [← hdet1_rel, h0', mul_zero]
        rcases mul_eq_zero.mp this with hb0 | hd0
        · linarith
        · exact hD hd0
      have hdet2_ne : det2D (p_out - v) (projXY Q_tri₂ - projXY P_tri₂) ≠ 0 := by
        rw [hdet_anti]; intro h0
        have h0' : det2D (projXY Q_tri₂ - projXY P_tri₂) (p_out - v) = 0 := by linarith
        have : -η * D = 0 := by rw [← hdet2_eq, h0', mul_zero]
        rcases mul_eq_zero.mp this with he0 | hd0
        · linarith
        · exact hD hd0
      have hdet_iff1 : 0 < det2D (c - a) (v - p_in) ↔ 0 < det2D (projXY Q_tri₂ - projXY P_tri₂) (p_out - v) := by
        have hs1_iff : 0 < det2D (c - a) (v - p_in) ↔ D < 0 := by
          constructor
          · intro hp; nlinarith
          · intro hn; nlinarith
        have hs2_iff : 0 < det2D (projXY Q_tri₂ - projXY P_tri₂) (p_out - v) ↔ D < 0 := by
          constructor
          · intro hp; nlinarith
          · intro hn; nlinarith
        exact hs1_iff.trans hs2_iff.symm
      have hdet_iff2 : 0 < det2D (v - p_in) (c - a) ↔ 0 < det2D (p_out - v) (projXY Q_tri₂ - projXY P_tri₂) := by
        rw [hdet_anti (v - p_in), hdet_anti (p_out - v)]
        have hs1_iff : 0 < -det2D (c - a) (v - p_in) ↔ 0 < D := by
          constructor <;> intro h <;> nlinarith
        have hs2_iff : 0 < -det2D (projXY Q_tri₂ - projXY P_tri₂) (p_out - v) ↔ 0 < D := by
          constructor <;> intro h <;> nlinarith
        exact hs1_iff.trans hs2_iff.symm
      refine ⟨true, sideAB, cornerUnder, s_in, s_out, u₁, u₂,
        hs_in0, hs_in1, hs_out0, hs_out1, hu₁0, hu₁1, hu₂0, hu₂1,
        hcut_in, hcut_out, hq_in_eq', hq_out_eq,
        by simp only [↓reduceIte]; rwa [hseg_sym_in],
        by simp only [↓reduceIte]; rwa [hseg_sym_in],
        hdisj_out_ac, hdisj_out_oth,
        hdet1_ne, hdet2_ne, hdet_iff1, hdet_iff2, ?_⟩
      simp only [↓reduceIte]
      have hz1_eq : (projZ A + u₁ * (projZ C - projZ A)) - (projZ P_in + s_in * (projZ V - projZ P_in)) = g_in s_in := by
        dsimp only [g_in]; rw [hq_in_eq', h_plane_ac]
      have hz2_eq : (projZ P_tri₂ + u₂ * (projZ Q_tri₂ - projZ P_tri₂)) - (projZ V + s_out * (projZ P_out - projZ V)) = g_out s_out := by
        dsimp only [g_out, P_tri₂, Q_tri₂]; rw [hq_out_eq, h_plane_side2 sideAB u₂]
      by_cases hcu : 0 < g_in 1
      · have hcu_t : cornerUnder = true := by simp [cornerUnder, hcu]
        rw [hcu_t]; simp only [↓reduceIte]
        have hp1 : 0 < g_in s_in := hgin_sign.mpr hcu
        have hp2 : 0 < g_out s_out := hgout_sign.mp (hg_v_eq ▸ hcu)
        exact ⟨by linarith, by linarith⟩
      · have hcu_f : cornerUnder = false := by simp [cornerUnder, hcu]
        rw [hcu_f]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hn1 : g_in s_in < 0 := lt_of_le_of_ne (not_lt.mp (fun h => hcu (hgin_sign.mp h))) hgin_ne
        have hn2 : g_out s_out < 0 := lt_of_le_of_ne (not_lt.mp (fun h => hcu (hg_v_eq.symm ▸ hgout_sign.mpr h))) hgout_ne
        exact ⟨by linarith, by linarith⟩
    · 
      rw [hseg_sym_in] at h_in_side
      obtain ⟨s_out, u₁, hs_out0, hs_out1, hu₁0, hu₁1, hq_out_eq, hcut_out, hdisj_out_ab, hdisj_out_bc⟩ :=
        h_exit_ac p_out hpout_out h_out_ac
      obtain ⟨sideAB, θ_in, u₂, hθ_in0, hθ_in1, hu₂0, hu₂1, hq_in_eq, hcut_in_raw, hdisj_in_ac, hdisj_in_oth⟩ :=
        h_exit_ab_bc p_in hpin_out h_in_side
      let s_in := 1 - θ_in
      have hs_in0 : 0 < s_in := by dsimp only [s_in]; linarith
      have hs_in1 : s_in < 1 := by dsimp only [s_in]; linarith
      have hcut_in : ∀ s ∈ Set.Icc (0 : ℝ) 1, (1 - s) • p_in + s • v ∈ T2D ↔ s_in ≤ s := by
        intro s hs
        have hswap : (1 - s) • p_in + s • v = (1 - (1 - s)) • v + (1 - s) • p_in := by
          apply Prod.ext <;> simp [smul_eq_mul] <;> ring
        rw [hswap, hcut_in_raw (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩]
        dsimp only [s_in]; constructor <;> intro h <;> linarith
      have hq_in_eq' : (1 - s_in) • p_in + s_in • v =
          (1 - u₂) • projXY (if sideAB then A else B) + u₂ • projXY (if sideAB then B else C) := by
        have hswap : (1 - s_in) • p_in + s_in • v = (1 - θ_in) • v + θ_in • p_in := by
          dsimp only [s_in]; apply Prod.ext <;> simp [smul_eq_mul] <;> ring
        exact hswap.trans hq_in_eq
      
      let g_in : ℝ → ℝ := fun s =>
        triPlaneZ A B C ((1 - s) • p_in + s • v) - (projZ P_in + s * (projZ V - projZ P_in))
      let g_out : ℝ → ℝ := fun s =>
        triPlaneZ A B C ((1 - s) • v + s • p_out) - (projZ V + s * (projZ P_out - projZ V))
      have hg_in_aff : ∀ μ : ℝ, g_in ((1 - μ) * s_in + μ * 1) = (1 - μ) * g_in s_in + μ * g_in 1 := by
        intro μ
        have hx : (1 - ((1 - μ) * s_in + μ * 1)) • p_in + ((1 - μ) * s_in + μ * 1) • v =
            (1 - μ) • ((1 - s_in) • p_in + s_in • v) + μ • ((1 - 1) • p_in + 1 • v) := by
          apply Prod.ext <;> simp [smul_eq_mul] <;> ring
        dsimp only [g_in]; rw [hx, h_plane_aff]
        simp only [sub_self, zero_smul, one_smul, zero_add]
        ring
      have hg_in_nz : ∀ s ∈ Set.Icc s_in 1, g_in s ≠ 0 := by
        intro s hs hzero
        let P_s : R3 := (1 - s) • P_in + s • V
        have hPs_seg : P_s ∈ segment ℝ P_in V := by
          rw [segment_eq_image ℝ]; exact ⟨s, ⟨by linarith [hs.1], hs.2⟩, rfl⟩
        have hPs_xy : projXY P_s = (1 - s) • p_in + s • v := by
          apply Prod.ext <;> simp [P_s, p_in, v, projXY, smul_eq_mul]
        have hPs_T2D : projXY P_s ∈ T2D := by
          rw [hPs_xy]; exact (hcut_in s ⟨by linarith [hs.1], hs.2⟩).mpr hs.1
        have hPs_z : projZ P_s = triPlaneZ A B C (projXY P_s) := by
          have hz0 : projZ P_s = projZ P_in + s * (projZ V - projZ P_in) := by
            simp [P_s, projZ, smul_eq_mul]; ring
          rw [hz0, hPs_xy]; dsimp only [g_in] at hzero; linarith
        exact Set.disjoint_left.mp hDisj_in hPs_seg (h_lift_3D P_s hPs_T2D hPs_z)
      have hg_out_aff : ∀ μ : ℝ, g_out ((1 - μ) * 0 + μ * s_out) = (1 - μ) * g_out 0 + μ * g_out s_out := by
        intro μ
        have hx : (1 - ((1 - μ) * 0 + μ * s_out)) • v + ((1 - μ) * 0 + μ * s_out) • p_out =
            (1 - μ) • ((1 - 0) • v + 0 • p_out) + μ • ((1 - s_out) • v + s_out • p_out) := by
          apply Prod.ext <;> simp [smul_eq_mul] <;> ring
        dsimp only [g_out]; rw [hx, h_plane_aff]
        simp only [sub_zero, one_smul, zero_smul, add_zero]
        ring
      have hg_out_nz : ∀ s ∈ Set.Icc 0 s_out, g_out s ≠ 0 := by
        intro s hs hzero
        let P_s : R3 := (1 - s) • V + s • P_out
        have hPs_seg : P_s ∈ segment ℝ V P_out := by
          rw [segment_eq_image ℝ]; exact ⟨s, ⟨hs.1, by linarith [hs.2]⟩, rfl⟩
        have hPs_xy : projXY P_s = (1 - s) • v + s • p_out := by
          apply Prod.ext <;> simp [P_s, v, p_out, projXY, smul_eq_mul]
        have hPs_T2D : projXY P_s ∈ T2D := by
          rw [hPs_xy]; exact (hcut_out s ⟨hs.1, by linarith [hs.2]⟩).mpr hs.2
        have hPs_z : projZ P_s = triPlaneZ A B C (projXY P_s) := by
          have hz0 : projZ P_s = projZ V + s * (projZ P_out - projZ V) := by
            simp [P_s, projZ, smul_eq_mul]; ring
          rw [hz0, hPs_xy]; dsimp only [g_out] at hzero; linarith
        exact Set.disjoint_left.mp hDisj_out hPs_seg (h_lift_3D P_s hPs_T2D hPs_z)
      obtain ⟨hgin_ne, _, hgin_sign⟩ := h_aff_sign g_in s_in 1 hs_in1.le hg_in_aff hg_in_nz
      obtain ⟨_, hgout_ne, hgout_sign⟩ := h_aff_sign g_out 0 s_out hs_out0.le hg_out_aff hg_out_nz
      have hg_v_eq : g_in 1 = g_out 0 := by
        dsimp only [g_in, g_out]
        have h1 : (1 - (1 : ℝ)) • p_in + (1 : ℝ) • v = v := by simp
        have h0 : (1 - (0 : ℝ)) • v + (0 : ℝ) • p_out = v := by simp
        rw [h1, h0]; ring
      let cornerUnder := @decide (0 < g_in 1) (Classical.propDecidable _)
      
      set P_tri₂ := if sideAB then A else B
      set Q_tri₂ := if sideAB then B else C
      have hdet1_rel : s_out * det2D (c - a) (p_out - v) = β_fn v * D := by
        have hd : ((1 - u₁) • a + u₁ • c) - v = s_out • (p_out - v) := by
          rw [← hq_out_eq]; apply Prod.ext <;> simp [smul_eq_mul] <;> ring
        have h1 := h_det_ac u₁
        rw [hd] at h1
        have hlin : det2D (c - a) (s_out • (p_out - v)) = s_out * det2D (c - a) (p_out - v) := by
          dsimp only [det2D]; simp [smul_eq_mul]; ring
        linarith
      have hdet2_rel : ∃ η > 0, (1 - s_in) * det2D (projXY Q_tri₂ - projXY P_tri₂) (v - p_in) = η * D := by
        have hd : ((1 - u₂) • projXY P_tri₂ + u₂ • projXY Q_tri₂) - v = -(1 - s_in) • (v - p_in) := by
          dsimp only [P_tri₂, Q_tri₂]; rw [← hq_in_eq']; apply Prod.ext <;> simp [smul_eq_mul] <;> ring
        have hlin : det2D (projXY Q_tri₂ - projXY P_tri₂) (-(1 - s_in) • (v - p_in)) =
            -(1 - s_in) * det2D (projXY Q_tri₂ - projXY P_tri₂) (v - p_in) := by
          dsimp only [det2D]; simp [smul_eq_mul]; ring
        cases sideAB
        · refine ⟨α_fn v, hαv, ?_⟩
          have h2 := h_det_bc u₂
          simp only [P_tri₂, Q_tri₂, a, b, c, Bool.false_eq_true, ↓reduceIte] at hd hlin ⊢
          rw [hd] at h2; linarith
        · refine ⟨γ_fn v, hγv, ?_⟩
          have h2 := h_det_ab u₂
          simp only [P_tri₂, Q_tri₂, a, b, c, ↓reduceIte] at hd hlin ⊢
          rw [hd] at h2; linarith
      rcases hdet2_rel with ⟨η, hη, hdet2_eq⟩
      have h1ms_pos : 0 < 1 - s_in := by linarith
      have hdet_anti : ∀ x y : ℝ × ℝ, det2D x y = -det2D y x := fun x y => by dsimp only [det2D]; ring
      have hdet1_ne : det2D (p_out - v) (c - a) ≠ 0 := by
        rw [hdet_anti]; intro h0
        have h0' : det2D (c - a) (p_out - v) = 0 := by linarith
        have : β_fn v * D = 0 := by rw [← hdet1_rel, h0', mul_zero]
        rcases mul_eq_zero.mp this with hb0 | hd0
        · linarith
        · exact hD hd0
      have hdet2_ne : det2D (v - p_in) (projXY Q_tri₂ - projXY P_tri₂) ≠ 0 := by
        rw [hdet_anti]; intro h0
        have h0' : det2D (projXY Q_tri₂ - projXY P_tri₂) (v - p_in) = 0 := by linarith
        have : η * D = 0 := by rw [← hdet2_eq, h0', mul_zero]
        rcases mul_eq_zero.mp this with he0 | hd0
        · linarith
        · exact hD hd0
      have hdet_iff1 : 0 < det2D (c - a) (p_out - v) ↔ 0 < det2D (projXY Q_tri₂ - projXY P_tri₂) (v - p_in) := by
        have hs1_iff : 0 < det2D (c - a) (p_out - v) ↔ 0 < D := by
          constructor <;> intro h <;> nlinarith
        have hs2_iff : 0 < det2D (projXY Q_tri₂ - projXY P_tri₂) (v - p_in) ↔ 0 < D := by
          constructor <;> intro h <;> nlinarith
        exact hs1_iff.trans hs2_iff.symm
      have hdet_iff2 : 0 < det2D (p_out - v) (c - a) ↔ 0 < det2D (v - p_in) (projXY Q_tri₂ - projXY P_tri₂) := by
        rw [hdet_anti (p_out - v), hdet_anti (v - p_in)]
        have hs1_iff : 0 < -det2D (c - a) (p_out - v) ↔ D < 0 := by
          constructor <;> intro h <;> nlinarith
        have hs2_iff : 0 < -det2D (projXY Q_tri₂ - projXY P_tri₂) (v - p_in) ↔ D < 0 := by
          constructor <;> intro h <;> nlinarith
        exact hs1_iff.trans hs2_iff.symm
      refine ⟨false, sideAB, cornerUnder, s_in, s_out, u₁, u₂,
        hs_in0, hs_in1, hs_out0, hs_out1, hu₁0, hu₁1, hu₂0, hu₂1,
        hcut_in, hcut_out, hq_out_eq, hq_in_eq',
        hdisj_out_ab, hdisj_out_bc,
        by simp only [Bool.false_eq_true, ↓reduceIte]; rwa [hseg_sym_in],
        by simp only [Bool.false_eq_true, ↓reduceIte]; rwa [hseg_sym_in],
        hdet1_ne, hdet2_ne, hdet_iff1, hdet_iff2, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hz1_eq : (projZ A + u₁ * (projZ C - projZ A)) - (projZ V + s_out * (projZ P_out - projZ V)) = g_out s_out := by
        dsimp only [g_out]; rw [hq_out_eq, h_plane_ac]
      have hz2_eq : (projZ P_tri₂ + u₂ * (projZ Q_tri₂ - projZ P_tri₂)) - (projZ P_in + s_in * (projZ V - projZ P_in)) = g_in s_in := by
        dsimp only [g_in, P_tri₂, Q_tri₂]; rw [hq_in_eq', h_plane_side2 sideAB u₂]
      by_cases hcu : 0 < g_in 1
      · have hcu_t : cornerUnder = true := by simp [cornerUnder, hcu]
        rw [hcu_t]; simp only [↓reduceIte]
        have hp1 : 0 < g_out s_out := hgout_sign.mp (hg_v_eq ▸ hcu)
        have hp2 : 0 < g_in s_in := hgin_sign.mpr hcu
        exact ⟨by linarith, by linarith⟩
      · have hcu_f : cornerUnder = false := by simp [cornerUnder, hcu]
        rw [hcu_f]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hn1 : g_out s_out < 0 := lt_of_le_of_ne (not_lt.mp (fun h => hcu (hg_v_eq.symm ▸ hgout_sign.mpr h))) hgout_ne
        have hn2 : g_in s_in < 0 := lt_of_le_of_ne (not_lt.mp (fun h => hcu (hgin_sign.mp h))) hgin_ne
        exact ⟨by linarith, by linarith⟩

  
  
  
  rcases hCom with ⟨hReg₁, hReg₂, hm, hDet, ⟨hlen, hOtherComp, hPi₁_eq, hPi₂_eq⟩, _, _, _⟩
  rcases hSync with ⟨_, _, hCat₁, hCat₂, _, _, hGermOut, _, hShiftEdge, hSurjEdge, hDisj3D, hExt₁, hExt₂⟩
  rcases hCorner with ⟨c_v, k_v, hc_v, hk_v, hv_int, hNonInc_in, hNonInc_v, hpin_out, hpout_out, hOtherDisj, hBranches_raw⟩
  set m := L₁.length
  set a := projXY A
  set b := projXY B
  set c := projXY C
  set T2D := triHull2D (a, b, c)
  set Pv₁ := polys₁.getD c_v []
  set Pv₂ := polys₂.getD c_v []
  set N₁ := Pv₁.length
  set N₂ := Pv₂.length
  set k_in := (k_v + N₁ - 1) % N₁
  set k_in' := shiftTriEdge i.val m c_v k_in
  set k_v' := shiftTriEdge i.val m c_v k_v
  set P_in := Pv₁.getD k_in 0
  set V := Pv₁.getD k_v 0
  set P_out := Pv₁.getD ((k_v + 1) % N₁) 0
  set Pi₁ := polys₁.getD i.val []
  set Pi₂ := polys₂.getD i.val []
  have hc_v₂ : c_v < polys₂.length := hlen ▸ hc_v
  have hi₂ : i.val < polys₂.length := hlen ▸ i.isLt
  have hPv₁_elem : Pv₁ = polys₁[c_v]'hc_v := List.getD_eq_getElem polys₁ [] hc_v
  have hPv₂_elem : Pv₂ = polys₂[c_v]'hc_v₂ := List.getD_eq_getElem polys₂ [] hc_v₂
  have hPi₁_elem : Pi₁ = polys₁[i.val]'i.isLt := List.getD_eq_getElem polys₁ [] i.isLt
  have hPi₂_elem : Pi₂ = polys₂[i.val]'hi₂ := List.getD_eq_getElem polys₂ [] hi₂
  have hPi₁_list : Pi₁ = L₁ ++ [A, C] ++ L₂ := hPi₁_elem.trans hPi₁_eq
  have hPi₂_list : Pi₂ = L₁ ++ [A, B, C] ++ L₂ := hPi₂_elem.trans hPi₂_eq
  have hN₁ : 3 ≤ N₁ := (hReg₁.1.2.1 Pv₁ (hPv₁_elem ▸ List.getElem_mem hc_v)).1
  have hk_in_lt : k_in < N₁ := Nat.mod_lt _ (by omega)
  have h_consec₁ : (k_in + 1) % N₁ = k_v := by
    have hk_in_val : k_in = if k_v = 0 then N₁ - 1 else k_v - 1 := by
      change (k_v + N₁ - 1) % N₁ = _
      split_ifs with h0
      · subst h0; simp only [zero_add]; exact Nat.mod_eq_of_lt (by omega)
      · have h1 : k_v + N₁ - 1 = (k_v - 1) + N₁ := by omega
        rw [h1, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
    rw [hk_in_val]
    split_ifs with h0
    · subst h0; rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    · rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hk_v]
  have hPi₁_len : Pi₁.length = m + 2 + L₂.length := by
    rw [hPi₁_list]; simp [m]; omega
  have hPi₂_len : Pi₂.length = m + 3 + L₂.length := by
    rw [hPi₂_list]; simp [m]; omega
  have hN₂_eq : N₂ = (if c_v = i.val then N₁ + 1 else N₁) := by
    by_cases hcv : c_v = i.val
    · rw [if_pos hcv]
      have h1 : Pv₁ = Pi₁ := by dsimp only [Pv₁, Pi₁]; rw [hcv]
      have h2 : Pv₂ = Pi₂ := by dsimp only [Pv₂, Pi₂]; rw [hcv]
      dsimp only [N₁, N₂]; rw [h1, h2, hPi₁_len, hPi₂_len]; omega
    · rw [if_neg hcv]
      have hneq : (⟨c_v, hc_v⟩ : Fin polys₁.length) ≠ i := fun heq => hcv (congrArg Fin.val heq)
      have heq_comp := hOtherComp ⟨c_v, hc_v⟩ hneq
      dsimp only [N₁, N₂]; rw [hPv₁_elem, hPv₂_elem, ← heq_comp]
  have hm_N₁ : c_v = i.val → m + 2 ≤ N₁ := by
    intro hcv
    have h1 : Pv₁ = Pi₁ := by dsimp only [Pv₁, Pi₁]; rw [hcv]
    dsimp only [N₁]; rw [h1, hPi₁_len]; omega
  have h_getD_mid : ∀ (pre suf : List R3) (x : R3),
      (pre ++ x :: suf).getD pre.length 0 = x := by
    intro pre suf x
    induction pre with
    | nil => simp
    | cons hd tl ih => simpa using ih
  have hPi₁_m : Pi₁.getD m 0 = A := by
    have hl : Pi₁ = L₁ ++ A :: C :: L₂ := by rw [hPi₁_list]; simp
    rw [hl]; exact h_getD_mid L₁ (C :: L₂) A
  have hPi₁_m1 : Pi₁.getD (m + 1) 0 = C := by
    have hl : Pi₁ = (L₁ ++ [A]) ++ C :: L₂ := by rw [hPi₁_list]; simp
    have hlenA : (L₁ ++ [A]).length = m + 1 := by simp [m]
    rw [hl, ← hlenA]; exact h_getD_mid (L₁ ++ [A]) L₂ C
  have hPi₁_m1_mod : Pi₁.getD ((m + 1) % Pi₁.length) 0 = C := by
    rw [Nat.mod_eq_of_lt (by omega)]; exact hPi₁_m1
  have hPi₂_m : Pi₂.getD m 0 = A := by
    have hl : Pi₂ = L₁ ++ A :: B :: C :: L₂ := by rw [hPi₂_list]; simp
    rw [hl]; exact h_getD_mid L₁ (B :: C :: L₂) A
  have hPi₂_m1 : Pi₂.getD (m + 1) 0 = B := by
    have hl : Pi₂ = (L₁ ++ [A]) ++ B :: C :: L₂ := by rw [hPi₂_list]; simp
    have hlenA : (L₁ ++ [A]).length = m + 1 := by simp [m]
    rw [hl, ← hlenA]; exact h_getD_mid (L₁ ++ [A]) (C :: L₂) B
  have hPi₂_m2 : Pi₂.getD (m + 2) 0 = C := by
    have hl : Pi₂ = (L₁ ++ [A, B]) ++ C :: L₂ := by rw [hPi₂_list]; simp
    have hlenAB : (L₁ ++ [A, B]).length = m + 2 := by simp [m]
    rw [hl, ← hlenAB]; exact h_getD_mid (L₁ ++ [A, B]) L₂ C
  have hPi₂_m1_mod : Pi₂.getD ((m + 1) % Pi₂.length) 0 = B := by
    rw [Nat.mod_eq_of_lt (by omega)]; exact hPi₂_m1
  have hPi₂_m2_mod : Pi₂.getD ((m + 1 + 1) % Pi₂.length) 0 = C := by
    rw [Nat.mod_eq_of_lt (by omega)]; exact hPi₂_m2
  obtain ⟨hk_in'_lt, hPv₂_in, hPv₂_in_next, _⟩ := hShiftEdge c_v hc_v k_in hk_in_lt hNonInc_in.2.2.2.1
  obtain ⟨hk_v'_lt, hPv₂_v, hPv₂_out, _⟩ := hShiftEdge c_v hc_v k_v hk_v hNonInc_v.2.2.2.1
  have h_consec₂ : (k_in' + 1) % N₂ = k_v' := by
    by_cases hcv : c_v = i.val
    · have hN2 : N₂ = N₁ + 1 := by rw [hN₂_eq, if_pos hcv]
      have hm2 : m + 2 ≤ N₁ := hm_N₁ hcv
      by_cases hk0 : k_v = 0
      · have hkv' : k_v' = 0 := by
          dsimp only [k_v', shiftTriEdge]; rw [hk0]; simp
        have hkin_val : k_in = N₁ - 1 := by
          change (k_v + N₁ - 1) % N₁ = _; rw [hk0, zero_add]; exact Nat.mod_eq_of_lt (by omega)
        have hne_mp1 : k_in ≠ m + 1 := by
          intro he; exact hNonInc_in.2.2.2.2 (Prod.ext hcv he)
        have hm_lt_kin : m < k_in := by omega
        have hkin' : k_in' = N₁ := by
          dsimp only [k_in', shiftTriEdge]
          rw [if_pos ⟨hcv, hm_lt_kin⟩, hkin_val]; omega
        rw [hkin', hN2, Nat.mod_self, hkv']
      · have hkin_val : k_in = k_v - 1 := by
          change (k_v + N₁ - 1) % N₁ = _
          have h1 : k_v + N₁ - 1 = (k_v - 1) + N₁ := by omega
          rw [h1, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
        have hne_m : k_in ≠ m := by
          intro he; exact hNonInc_in.2.2.2.1 (Prod.ext hcv he)
        by_cases hlt_m : k_in < m
        · have hkin' : k_in' = k_in := by
            dsimp only [k_in', shiftTriEdge]; rw [if_neg (by omega)]
          have hkv' : k_v' = k_v := by
            dsimp only [k_v', shiftTriEdge]; rw [if_neg (by omega)]
          rw [hkin', hkv', hkin_val, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt (by omega)]
        · have hgt_m : m < k_in := by omega
          have hkin' : k_in' = k_in + 1 := by
            dsimp only [k_in', shiftTriEdge]; rw [if_pos ⟨hcv, hgt_m⟩]
          have hkv' : k_v' = k_v + 1 := by
            dsimp only [k_v', shiftTriEdge]; rw [if_pos ⟨hcv, by omega⟩]
          rw [hkin', hkv', hkin_val, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt (by omega)]
    · have hN2 : N₂ = N₁ := by rw [hN₂_eq, if_neg hcv]
      have hkin' : k_in' = k_in := by
        dsimp only [k_in', shiftTriEdge]; rw [if_neg (fun h => hcv h.1)]
      have hkv' : k_v' = k_v := by
        dsimp only [k_v', shiftTriEdge]; rw [if_neg (fun h => hcv h.1)]
      rw [hkin', hkv', hN2]; exact h_consec₁
  have hDisj3D_in : Disjoint (segment ℝ P_in V) (convexHull ℝ ({A, B, C} : Set R3)) := by
    have h := hDisj3D c_v k_in hNonInc_in
    dsimp only [] at h
    rwa [show (polys₁.getD c_v []).getD ((k_in + 1) % (polys₁.getD c_v []).length) 0 = V by
      change Pv₁.getD ((k_in + 1) % N₁) 0 = V; rw [h_consec₁]] at h
  have hDisj3D_out : Disjoint (segment ℝ V P_out) (convexHull ℝ ({A, B, C} : Set R3)) :=
    hDisj3D c_v k_v hNonInc_v
  
  have h_nonvert₁ : ∀ c < polys₁.length, ∀ k < (polys₁.getD c []).length,
      let P := polys₁.getD c []
      projXY (P.getD ((k + 1) % P.length) 0) ≠ projXY (P.getD k 0) := by
    intro c hc k hk P
    have hPelem : P = polys₁[c]'hc := List.getD_eq_getElem polys₁ [] hc
    have hPmem : P ∈ polys₁ := hPelem ▸ List.getElem_mem hc
    have hpos : 0 < P.length := Nat.zero_lt_of_lt hk
    have hk_get : P.getD k 0 = P[k]'hk := List.getD_eq_getElem P 0 hk
    have hk1_get : P.getD ((k + 1) % P.length) 0 = P[(k + 1) % P.length]'(Nat.mod_lt _ hpos) :=
      List.getD_eq_getElem P 0 (Nat.mod_lt _ hpos)
    rw [hk_get, hk1_get]
    exact hReg₁.2.1 P hPmem ⟨k, hk⟩
  have hClass₁ : ∀ c < polys₁.length, ∀ k < (polys₁.getD c []).length, ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      let P := polys₁.getD c []
      (1 - s) • projXY (P.getD k 0) + s • projXY (P.getD ((k + 1) % P.length) 0) ∈ T2D →
      (c, k) = (i.val, m) ∨ (c, k) = (c_v, k_in) ∨ (c, k) = (c_v, k_v) := by
    intro c hc k hk s ⟨hs0, hs1⟩ P hpt_T2D
    set a1 := projXY (P.getD k 0)
    set a2 := projXY (P.getD ((k + 1) % P.length) 0)
    have hpt_seg : (1 - s) • a1 + s • a2 ∈ polyEdgeSeg2D polys₁ c k := by
      unfold polyEdgeSeg2D; rw [segment_eq_image ℝ]
      exact ⟨s, ⟨hs0.le, hs1.le⟩, rfl⟩
    by_cases hprev_ck : (c, k) = (i.val, m - 1)
    · exfalso
      rcases Prod.mk.inj hprev_ck with ⟨rfl, rfl⟩
      have hmem_inter : (1 - s) • a1 + s • a2 ∈ polyEdgeSeg2D polys₁ i.val (m - 1) ∩ T2D :=
        ⟨hpt_seg, hpt_T2D⟩
      rw [hPrev, Set.mem_singleton_iff] at hmem_inter
      have hm_mod : ((m - 1) + 1) % Pi₁.length = m := by
        rw [Nat.sub_add_cancel hm]; exact Nat.mod_eq_of_lt (by omega)
      have ha2_eq : a2 = a := by
        dsimp only [a2, P]; change projXY (Pi₁.getD ((m - 1 + 1) % Pi₁.length) 0) = projXY A
        rw [hm_mod, hPi₁_m]
      rw [← ha2_eq] at hmem_inter
      have h1 : (1 - s) * (a1.1 - a2.1) = 0 := by
        have hf : (1 - s) * a1.1 + s * a2.1 = a2.1 := congrArg Prod.fst hmem_inter
        linarith
      have h2 : (1 - s) * (a1.2 - a2.2) = 0 := by
        have hsnd : (1 - s) * a1.2 + s * a2.2 = a2.2 := congrArg Prod.snd hmem_inter
        linarith
      have h1s_ne : 1 - s ≠ 0 := by linarith
      have ha_eq : a2 = a1 := Prod.ext
        (by linarith [(mul_eq_zero.mp h1).resolve_left h1s_ne])
        (by linarith [(mul_eq_zero.mp h2).resolve_left h1s_ne])
      exact h_nonvert₁ i.val hc (m - 1) hk ha_eq
    · by_cases hnext_ck : (c, k) = (i.val, m + 1)
      · exfalso
        rcases Prod.mk.inj hnext_ck with ⟨rfl, rfl⟩
        have hmem_inter : (1 - s) • a1 + s • a2 ∈ polyEdgeSeg2D polys₁ i.val (m + 1) ∩ T2D :=
          ⟨hpt_seg, hpt_T2D⟩
        rw [hNext, Set.mem_singleton_iff] at hmem_inter
        have ha1_eq : a1 = c := by
          dsimp only [a1, P]; change projXY (Pi₁.getD (m + 1) 0) = projXY C
          exact congrArg projXY hPi₁_m1
        rw [← ha1_eq] at hmem_inter
        have h1 : s * (a2.1 - a1.1) = 0 := by
          have hf : (1 - s) * a1.1 + s * a2.1 = a1.1 := congrArg Prod.fst hmem_inter
          linarith
        have h2 : s * (a2.2 - a1.2) = 0 := by
          have hsnd : (1 - s) * a1.2 + s * a2.2 = a1.2 := congrArg Prod.snd hmem_inter
          linarith
        have hs_ne : s ≠ 0 := hs0.ne'
        have ha_eq : a2 = a1 := Prod.ext
          (by linarith [(mul_eq_zero.mp h1).resolve_left hs_ne])
          (by linarith [(mul_eq_zero.mp h2).resolve_left hs_ne])
        exact h_nonvert₁ i.val hc (m + 1) hk ha_eq
      · by_cases hm_ck : (c, k) = (i.val, m)
        · exact Or.inl hm_ck
        · by_cases hkin_ck : (c, k) = (c_v, k_in)
          · exact Or.inr (Or.inl hkin_ck)
          · by_cases hkv_ck : (c, k) = (c_v, k_v)
            · exact Or.inr (Or.inr hkv_ck)
            · exfalso
              have hni : IsNonIncBgEdgeIdx polys₁ i m c k :=
                ⟨hc, hk, hprev_ck, hm_ck, hnext_ck⟩
              exact Set.disjoint_left.mp (hOtherDisj c k hni hkin_ck hkv_ck) hpt_seg hpt_T2D
  have hClass₂ : ∀ c < polys₂.length, ∀ k₂ < (polys₂.getD c []).length, ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      let P := polys₂.getD c []
      (1 - s) • projXY (P.getD k₂ 0) + s • projXY (P.getD ((k₂ + 1) % P.length) 0) ∈ T2D →
      (c, k₂) = (i.val, m) ∨ (c, k₂) = (i.val, m + 1) ∨ (c, k₂) = (c_v, k_in') ∨ (c, k₂) = (c_v, k_v') := by
    intro c hc₂ k₂ hk₂ s hs P₂ hpt_T2D
    rcases hSurjEdge c hc₂ k₂ hk₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨k₁, hk₁, hne_im, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · have hc₁ : c < polys₁.length := hlen.symm ▸ hc₂
      obtain ⟨_, heq1, heq2, _⟩ := hShiftEdge c hc₁ k₁ hk₁ hne_im
      dsimp only [P₂] at hpt_T2D
      rw [heq1, heq2] at hpt_T2D
      rcases hClass₁ c hc₁ k₁ hk₁ s hs hpt_T2D with him | hkin | hkv
      · exact False.elim (hne_im him)
      · rcases Prod.mk.inj hkin with ⟨rfl, rfl⟩
        exact Or.inr (Or.inr (Or.inl rfl))
      · rcases Prod.mk.inj hkv with ⟨rfl, rfl⟩
        exact Or.inr (Or.inr (Or.inr rfl))

  
  
  
  
  have hSeg_in_eq : polyEdgeSeg2D polys₁ c_v k_in = segment ℝ (projXY P_in) (projXY V) := by
    unfold polyEdgeSeg2D
    change segment ℝ (projXY (Pv₁.getD k_in 0)) (projXY (Pv₁.getD ((k_in + 1) % N₁) 0)) = _
    rw [h_consec₁]
  have hSeg_out_eq : polyEdgeSeg2D polys₁ c_v k_v = segment ℝ (projXY V) (projXY P_out) := rfl
  rw [hSeg_in_eq, hSeg_out_eq] at hBranches_raw
  obtain ⟨branch1, sideAB, cornerUnder, s_in, s_out, u₁, u₂,
    hs_in_pos, hs_in_lt, hs_out_pos, hs_out_lt, hu₁_pos, hu₁_lt, hu₂_pos, hu₂_lt,
    hcut_in, hcut_out, hpt_eq₁, hpt_eq₂,
    hdisj_cor₁_ab, hdisj_cor₁_bc, hdisj_cor₂_ac, hdisj_cor₂_oth,
    hdet₁_ne, hdet₂_ne, hdet_iff_under, hdet_iff_over, hz_order⟩ :=
    h_six_pt P_in V P_out hDet hv_int hpin_out hpout_out hDisj3D_in hDisj3D_out hBranches_raw
  set crs₁ := rawPolyCrossings polys₁
  set crs₂ := rawPolyCrossings polys₂
  set k_cor₁ := if branch1 then k_in else k_v
  set s_cor₁ := if branch1 then s_in else s_out
  set k_cor₂ := if branch1 then k_v' else k_in'
  set s_cor₂ := if branch1 then s_out else s_in
  set k_tri₂ := if sideAB then m else m + 1
  set P_cor₁ := if branch1 then P_in else V
  set Q_cor₁ := if branch1 then V else P_out
  set P_cor₂ := if branch1 then V else P_in
  set Q_cor₂ := if branch1 then P_out else V
  set P_tri₂ := if sideAB then A else B
  set Q_tri₂ := if sideAB then B else C
  set P_other₂ := if sideAB then B else A
  set Q_other₂ := if sideAB then C else B
  have hk_tri₂_or : k_tri₂ = m ∨ k_tri₂ = m + 1 := by
    cases sideAB <;> simp [k_tri₂]
  have hk_cor₁_lt : k_cor₁ < N₁ := by
    cases branch1 <;> dsimp only [k_cor₁] <;> [exact hk_v; exact hk_in_lt]
  have hk_cor₂_lt : k_cor₂ < N₂ := by
    cases branch1 <;> dsimp only [k_cor₂] <;> [exact hk_in'_lt; exact hk_v'_lt]
  have hk_tri₂_lt : k_tri₂ < Pi₂.length := by
    cases sideAB <;> dsimp only [k_tri₂] <;> omega
  have hs_cor₁_pos : 0 < s_cor₁ := by cases branch1 <;> dsimp only [s_cor₁] <;> assumption
  have hs_cor₁_lt : s_cor₁ < 1 := by cases branch1 <;> dsimp only [s_cor₁] <;> assumption
  have hs_cor₂_pos : 0 < s_cor₂ := by cases branch1 <;> dsimp only [s_cor₂] <;> assumption
  have hs_cor₂_lt : s_cor₂ < 1 := by cases branch1 <;> dsimp only [s_cor₂] <;> assumption
  
  have hPv₁_cor₁_0 : Pv₁.getD k_cor₁ 0 = P_cor₁ := by
    cases branch1 <;> rfl
  have hPv₁_cor₁_1 : Pv₁.getD ((k_cor₁ + 1) % N₁) 0 = Q_cor₁ := by
    cases branch1
    · rfl
    · simp only [k_cor₁, Q_cor₁, ↓reduceIte]; rw [h_consec₁]
  have hPv₂_cor₂_0 : Pv₂.getD k_cor₂ 0 = P_cor₂ := by
    cases branch1
    · exact hPv₂_in
    · exact hPv₂_v
  have hPv₂_cor₂_1 : Pv₂.getD ((k_cor₂ + 1) % N₂) 0 = Q_cor₂ := by
    cases branch1
    · simp only [k_cor₂, Q_cor₂, Bool.false_eq_true, ↓reduceIte]
      rw [h_consec₂]; exact hPv₂_v
    · exact hPv₂_out
  have hPi₂_tri₂_0 : Pi₂.getD k_tri₂ 0 = P_tri₂ := by
    cases sideAB
    · exact hPi₂_m1
    · exact hPi₂_m
  have hPi₂_tri₂_1 : Pi₂.getD ((k_tri₂ + 1) % Pi₂.length) 0 = Q_tri₂ := by
    cases sideAB
    · exact hPi₂_m2_mod
    · exact hPi₂_m1_mod
  
  have hGermExt : ∀ α ∈ Set.Ioo (0 : ℝ) s_in,
      let x := (1 - α) • projXY P_in + α • projXY V
      let d_in := projXY V - projXY P_in
      rayGermColor polys₂ x (d_in.2, -d_in.1) = rayGermColor polys₁ x (d_in.2, -d_in.1) := by
    intro α ⟨hα0, hα_lt⟩
    have hx_out : (1 - α) • projXY P_in + α • projXY V ∉ T2D := by
      intro hx_in
      have hle := (hcut_in α ⟨hα0.le, by linarith⟩).mp hx_in
      linarith
    exact hGermOut _ hx_out _
  
  have h_loc_pair : ∃ (r_loc₁ : Fin crs₁.length) (r_loc₂ : Fin crs₂.length),
      let cr_loc₁ := crs₁[r_loc₁.val]'r_loc₁.isLt
      let cr_loc₂ := crs₂[r_loc₂.val]'r_loc₂.isLt
      cr_loc₁.pt ∈ T2D ∧ cr_loc₂.pt ∈ T2D ∧
      cr_loc₂.isPos = cr_loc₁.isPos ∧
      ((edgePairCrossingOpt polys₁ c_v k_cor₁ i.val m = some cr_loc₁ ∧
        edgePairCrossingOpt polys₂ c_v k_cor₂ i.val k_tri₂ = some cr_loc₂ ∧
        (cr_loc₁.cU, cr_loc₁.kU, cr_loc₁.sU) = (c_v, k_cor₁, s_cor₁) ∧
        (cr_loc₁.cO, cr_loc₁.kO, cr_loc₁.sO) = (i.val, m, u₁) ∧
        (cr_loc₂.cU, cr_loc₂.kU, cr_loc₂.sU) = (c_v, k_cor₂, s_cor₂) ∧
        (cr_loc₂.cO, cr_loc₂.kO, cr_loc₂.sO) = (i.val, k_tri₂, u₂)) ∨
       (edgePairCrossingOpt polys₁ i.val m c_v k_cor₁ = some cr_loc₁ ∧
        edgePairCrossingOpt polys₂ i.val k_tri₂ c_v k_cor₂ = some cr_loc₂ ∧
        (cr_loc₁.cU, cr_loc₁.kU, cr_loc₁.sU) = (i.val, m, u₁) ∧
        (cr_loc₁.cO, cr_loc₁.kO, cr_loc₁.sO) = (c_v, k_cor₁, s_cor₁) ∧
        (cr_loc₂.cU, cr_loc₂.kU, cr_loc₂.sU) = (i.val, k_tri₂, u₂) ∧
        (cr_loc₂.cO, cr_loc₂.kO, cr_loc₂.sO) = (c_v, k_cor₂, s_cor₂))) := by
    have hpt1_T2D : (1 - u₁) • a + u₁ • c ∈ T2D := by
      have ha_mem : a ∈ T2D := subset_convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) (by simp)
      have hc_mem : c ∈ T2D := subset_convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) (by simp)
      apply (convex_convexHull ℝ ({a, b, c} : Set (ℝ × ℝ))).segment_subset ha_mem hc_mem
      rw [segment_eq_image ℝ]; exact ⟨u₁, ⟨hu₁_pos.le, hu₁_lt.le⟩, rfl⟩
    have hpt2_T2D : (1 - u₂) • projXY P_tri₂ + u₂ • projXY Q_tri₂ ∈ T2D := by
      have hp_mem : projXY P_tri₂ ∈ T2D := by
        cases sideAB <;> exact subset_convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) (by simp [P_tri₂, a, b, c])
      have hq_mem : projXY Q_tri₂ ∈ T2D := by
        cases sideAB <;> exact subset_convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) (by simp [Q_tri₂, a, b, c])
      apply (convex_convexHull ℝ ({a, b, c} : Set (ℝ × ℝ))).segment_subset hp_mem hq_mem
      rw [segment_eq_image ℝ]; exact ⟨u₂, ⟨hu₂_pos.le, hu₂_lt.le⟩, rfl⟩
    have hdet_anti : ∀ x y : ℝ × ℝ, det2D x y = -det2D y x := fun x y => by dsimp only [det2D]; ring
    have hm_lt_Pi₁ : m < Pi₁.length := by omega
    cases cornerUnder
    · 
      simp only [Bool.false_eq_true, ↓reduceIte] at hz_order
      rcases hz_order with ⟨hz₁, hz₂⟩
      obtain ⟨cr₁, hopt₁, htup1_U, htup1_O, hcr1_pt, hisPos₁⟩ :=
        h_opt_fwd polys₁ i.val m c_v k_cor₁ u₁ s_cor₁ hu₁_pos hu₁_lt hs_cor₁_pos hs_cor₁_lt
          (by rw [hPi₁_m, hPi₁_m1_mod, hPv₁_cor₁_0, hPv₁_cor₁_1]; exact hpt_eq₁.symm)
          (by rw [hPi₁_m, hPi₁_m1_mod, hPv₁_cor₁_0, hPv₁_cor₁_1, hdet_anti]; exact neg_ne_zero.mpr hdet₁_ne)
          (by rw [hPi₁_m, hPi₁_m1_mod, hPv₁_cor₁_0, hPv₁_cor₁_1]; exact hz₁)
      obtain ⟨cr₂, hopt₂, htup2_U, htup2_O, hcr2_pt, hisPos₂⟩ :=
        h_opt_fwd polys₂ i.val k_tri₂ c_v k_cor₂ u₂ s_cor₂ hu₂_pos hu₂_lt hs_cor₂_pos hs_cor₂_lt
          (by rw [hPi₂_tri₂_0, hPi₂_tri₂_1, hPv₂_cor₂_0, hPv₂_cor₂_1]; exact hpt_eq₂.symm)
          (by rw [hPi₂_tri₂_0, hPi₂_tri₂_1, hPv₂_cor₂_0, hPv₂_cor₂_1, hdet_anti]; exact neg_ne_zero.mpr hdet₂_ne)
          (by rw [hPi₂_tri₂_0, hPi₂_tri₂_1, hPv₂_cor₂_0, hPv₂_cor₂_1]; exact hz₂)
      have hmem₁ : cr₁ ∈ crs₁ := hCat₁.2.2.1 i.val i.isLt m hm_lt_Pi₁ c_v hc_v k_cor₁ hk_cor₁_lt cr₁ hopt₁
      have hmem₂ : cr₂ ∈ crs₂ := hCat₂.2.2.1 i.val hi₂ k_tri₂ hk_tri₂_lt c_v hc_v₂ k_cor₂ hk_cor₂_lt cr₂ hopt₂
      obtain ⟨idx₁, hlt₁, hget₁⟩ := List.mem_iff_getElem.mp hmem₁
      obtain ⟨idx₂, hlt₂, hget₂⟩ := List.mem_iff_getElem.mp hmem₂
      refine ⟨⟨idx₁, hlt₁⟩, ⟨idx₂, hlt₂⟩, ?_, ?_, ?_, Or.inr ?_⟩
      · dsimp only []; rw [hget₁, hcr1_pt, hPi₁_m, hPi₁_m1_mod]; exact hpt1_T2D
      · dsimp only []; rw [hget₂, hcr2_pt, hPi₂_tri₂_0, hPi₂_tri₂_1]; exact hpt2_T2D
      · dsimp only []; rw [hget₁, hget₂]
        rw [hPi₁_m, hPi₁_m1_mod, hPv₁_cor₁_0, hPv₁_cor₁_1] at hisPos₁
        rw [hPi₂_tri₂_0, hPi₂_tri₂_1, hPv₂_cor₂_0, hPv₂_cor₂_1] at hisPos₂
        exact Bool.eq_iff_iff.mpr (hisPos₂.trans (hdet_iff_over.symm.trans hisPos₁.symm))
      · dsimp only []; rw [hget₁, hget₂]
        exact ⟨hopt₁, hopt₂, htup1_U, htup1_O, htup2_U, htup2_O⟩
    · 
      simp only [↓reduceIte] at hz_order
      rcases hz_order with ⟨hz₁, hz₂⟩
      obtain ⟨cr₁, hopt₁, htup1_U, htup1_O, hcr1_pt, hisPos₁⟩ :=
        h_opt_fwd polys₁ c_v k_cor₁ i.val m s_cor₁ u₁ hs_cor₁_pos hs_cor₁_lt hu₁_pos hu₁_lt
          (by rw [hPv₁_cor₁_0, hPv₁_cor₁_1, hPi₁_m, hPi₁_m1_mod]; exact hpt_eq₁)
          (by rw [hPv₁_cor₁_0, hPv₁_cor₁_1, hPi₁_m, hPi₁_m1_mod]; exact hdet₁_ne)
          (by rw [hPv₁_cor₁_0, hPv₁_cor₁_1, hPi₁_m, hPi₁_m1_mod]; exact hz₁)
      obtain ⟨cr₂, hopt₂, htup2_U, htup2_O, hcr2_pt, hisPos₂⟩ :=
        h_opt_fwd polys₂ c_v k_cor₂ i.val k_tri₂ s_cor₂ u₂ hs_cor₂_pos hs_cor₂_lt hu₂_pos hu₂_lt
          (by rw [hPv₂_cor₂_0, hPv₂_cor₂_1, hPi₂_tri₂_0, hPi₂_tri₂_1]; exact hpt_eq₂)
          (by rw [hPv₂_cor₂_0, hPv₂_cor₂_1, hPi₂_tri₂_0, hPi₂_tri₂_1]; exact hdet₂_ne)
          (by rw [hPv₂_cor₂_0, hPv₂_cor₂_1, hPi₂_tri₂_0, hPi₂_tri₂_1]; exact hz₂)
      have hmem₁ : cr₁ ∈ crs₁ := hCat₁.2.2.1 c_v hc_v k_cor₁ hk_cor₁_lt i.val i.isLt m hm_lt_Pi₁ cr₁ hopt₁
      have hmem₂ : cr₂ ∈ crs₂ := hCat₂.2.2.1 c_v hc_v₂ k_cor₂ hk_cor₂_lt i.val hi₂ k_tri₂ hk_tri₂_lt cr₂ hopt₂
      obtain ⟨idx₁, hlt₁, hget₁⟩ := List.mem_iff_getElem.mp hmem₁
      obtain ⟨idx₂, hlt₂, hget₂⟩ := List.mem_iff_getElem.mp hmem₂
      refine ⟨⟨idx₁, hlt₁⟩, ⟨idx₂, hlt₂⟩, ?_, ?_, ?_, Or.inl ?_⟩
      · dsimp only []; rw [hget₁, hcr1_pt, hPv₁_cor₁_0, hPv₁_cor₁_1, hpt_eq₁]; exact hpt1_T2D
      · dsimp only []; rw [hget₂, hcr2_pt, hPv₂_cor₂_0, hPv₂_cor₂_1, hpt_eq₂]; exact hpt2_T2D
      · dsimp only []; rw [hget₁, hget₂]
        rw [hPv₁_cor₁_0, hPv₁_cor₁_1, hPi₁_m, hPi₁_m1_mod] at hisPos₁
        rw [hPv₂_cor₂_0, hPv₂_cor₂_1, hPi₂_tri₂_0, hPi₂_tri₂_1] at hisPos₂
        exact Bool.eq_iff_iff.mpr (hisPos₂.trans (hdet_iff_under.symm.trans hisPos₁.symm))
      · dsimp only []; rw [hget₁, hget₂]
        exact ⟨hopt₁, hopt₂, htup1_U, htup1_O, htup2_U, htup2_O⟩
  rcases h_loc_pair with ⟨r_loc₁, r_loc₂, hloc₁_in, hloc₂_in, hisPos_loc, hStrands_full⟩
  set cr_loc₁ := crs₁[r_loc₁.val]'r_loc₁.isLt
  set cr_loc₂ := crs₂[r_loc₂.val]'r_loc₂.isLt
  have hStrands :
      ((cr_loc₁.cU, cr_loc₁.kU, cr_loc₁.sU) = (c_v, k_cor₁, s_cor₁) ∧
       (cr_loc₁.cO, cr_loc₁.kO, cr_loc₁.sO) = (i.val, m, u₁) ∧
       (cr_loc₂.cU, cr_loc₂.kU, cr_loc₂.sU) = (c_v, k_cor₂, s_cor₂) ∧
       (cr_loc₂.cO, cr_loc₂.kO, cr_loc₂.sO) = (i.val, k_tri₂, u₂)) ∨
      ((cr_loc₁.cU, cr_loc₁.kU, cr_loc₁.sU) = (i.val, m, u₁) ∧
       (cr_loc₁.cO, cr_loc₁.kO, cr_loc₁.sO) = (c_v, k_cor₁, s_cor₁) ∧
       (cr_loc₂.cU, cr_loc₂.kU, cr_loc₂.sU) = (i.val, k_tri₂, u₂) ∧
       (cr_loc₂.cO, cr_loc₂.kO, cr_loc₂.sO) = (c_v, k_cor₂, s_cor₂)) := by
    rcases hStrands_full with ⟨_, _, h1, h2, h3, h4⟩ | ⟨_, _, h1, h2, h3, h4⟩
    · exact Or.inl ⟨h1, h2, h3, h4⟩
    · exact Or.inr ⟨h1, h2, h3, h4⟩
  
  have hloc₁_uniq : ∀ r : Fin crs₁.length, (crs₁[r.val]'r.isLt).pt ∈ T2D → r = r_loc₁ := by
    intro r hr_T2D
    set cr := crs₁[r.val]'r.isLt
    obtain ⟨hcU, hkU, hcO, hkO, hsU0, hsU1, hsO0, hsO1, _, hopt_cr⟩ :=
      hCat₁.2.1 cr (List.getElem_mem r.isLt)
    obtain ⟨_, _, _, _, _, _, _, _, hptU, hptO, _⟩ := h_opt_bwd polys₁ cr.cU cr.kU cr.cO cr.kO cr hopt_cr
    have hmemU : cr.pt ∈ polyEdgeSeg2D polys₁ cr.cU cr.kU := by
      unfold polyEdgeSeg2D; rw [segment_eq_image ℝ]
      exact ⟨cr.sU, ⟨hsU0.le, hsU1.le⟩, hptU.symm⟩
    have hmemO : cr.pt ∈ polyEdgeSeg2D polys₁ cr.cO cr.kO := by
      unfold polyEdgeSeg2D; rw [segment_eq_image ℝ]
      exact ⟨cr.sO, ⟨hsO0.le, hsO1.le⟩, hptO.symm⟩
    have hU_cand := hClass₁ cr.cU hcU cr.kU hkU cr.sU ⟨hsU0, hsU1⟩ (hptU ▸ hr_T2D)
    have hO_cand := hClass₁ cr.cO hcO cr.kO hkO cr.sO ⟨hsO0, hsO1⟩ (hptO ▸ hr_T2D)
    
    let k_cor₂_raw := if branch1 then k_v else k_in
    have hcand_rw : ∀ e : ℕ × ℕ,
        (e = (i.val, m) ∨ e = (c_v, k_in) ∨ e = (c_v, k_v)) ↔
        (e = (i.val, m) ∨ e = (c_v, k_cor₁) ∨ e = (c_v, k_cor₂_raw)) := by
      intro e; cases branch1 <;> simp only [k_cor₁, k_cor₂_raw, Bool.false_eq_true, ↓reduceIte]
      constructor <;>
        { rintro (h | h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
          · exact Or.inr (Or.inl h) }
    rw [hcand_rw] at hU_cand hO_cand
    have hSeg_im : polyEdgeSeg2D polys₁ i.val m = segment ℝ a c := by
      unfold polyEdgeSeg2D
      change segment ℝ (projXY (Pi₁.getD m 0)) (projXY (Pi₁.getD ((m + 1) % Pi₁.length) 0)) = _
      rw [hPi₁_m, hPi₁_m1_mod]
    have hSeg_cor₂_raw : polyEdgeSeg2D polys₁ c_v k_cor₂_raw =
        segment ℝ (projXY P_cor₂) (projXY Q_cor₂) := by
      cases branch1
      · exact hSeg_in_eq
      · exact hSeg_out_eq
    have h_same_none : ∀ c₀ k₀, edgePairCrossingOpt polys₁ c₀ k₀ c₀ k₀ = none :=
      fun c₀ k₀ => h_opt_shared polys₁ c₀ k₀ c₀ k₀ (Or.inl rfl)
    have h_cor_pair_none :
        edgePairCrossingOpt polys₁ c_v k_cor₁ c_v k_cor₂_raw = none ∧
        edgePairCrossingOpt polys₁ c_v k_cor₂_raw c_v k_cor₁ = none := by
      cases branch1 <;> simp only [k_cor₁, k_cor₂_raw, Bool.false_eq_true, ↓reduceIte]
      · refine ⟨h_opt_shared polys₁ c_v k_v c_v k_in (Or.inr (Or.inl ?_)),
                h_opt_shared polys₁ c_v k_in c_v k_v (Or.inr (Or.inr (Or.inl ?_)))⟩
        · change projXY (Pv₁.getD k_v 0) = projXY (Pv₁.getD ((k_in + 1) % N₁) 0); rw [h_consec₁]
        · change projXY (Pv₁.getD ((k_in + 1) % N₁) 0) = projXY (Pv₁.getD k_v 0); rw [h_consec₁]
      · refine ⟨h_opt_shared polys₁ c_v k_in c_v k_v (Or.inr (Or.inr (Or.inl ?_))),
                h_opt_shared polys₁ c_v k_v c_v k_in (Or.inr (Or.inl ?_))⟩
        · change projXY (Pv₁.getD ((k_in + 1) % N₁) 0) = projXY (Pv₁.getD k_v 0); rw [h_consec₁]
        · change projXY (Pv₁.getD k_v 0) = projXY (Pv₁.getD ((k_in + 1) % N₁) 0); rw [h_consec₁]
    have h_match_pair :
        (cr.cU = c_v ∧ cr.kU = k_cor₁ ∧ cr.cO = i.val ∧ cr.kO = m) ∨
        (cr.cU = i.val ∧ cr.kU = m ∧ cr.cO = c_v ∧ cr.kO = k_cor₁) := by
      rcases hU_cand with hU | hU | hU <;> rcases hO_cand with hO | hO | hO
      · rcases Prod.mk.inj hU with ⟨h1, h2⟩; rcases Prod.mk.inj hO with ⟨h3, h4⟩
        rw [h1, h2, h3, h4, h_same_none] at hopt_cr; simp at hopt_cr
      · rcases Prod.mk.inj hU with ⟨h1, h2⟩; rcases Prod.mk.inj hO with ⟨h3, h4⟩
        exact Or.inr ⟨h1, h2, h3, h4⟩
      · rcases Prod.mk.inj hU with ⟨h1, h2⟩; rcases Prod.mk.inj hO with ⟨h3, h4⟩
        rw [h1, h2, hSeg_im] at hmemU; rw [h3, h4, hSeg_cor₂_raw] at hmemO
        exact False.elim (Set.disjoint_left.mp hdisj_cor₂_ac hmemO hmemU)
      · rcases Prod.mk.inj hU with ⟨h1, h2⟩; rcases Prod.mk.inj hO with ⟨h3, h4⟩
        exact Or.inl ⟨h1, h2, h3, h4⟩
      · rcases Prod.mk.inj hU with ⟨h1, h2⟩; rcases Prod.mk.inj hO with ⟨h3, h4⟩
        rw [h1, h2, h3, h4, h_same_none] at hopt_cr; simp at hopt_cr
      · rcases Prod.mk.inj hU with ⟨h1, h2⟩; rcases Prod.mk.inj hO with ⟨h3, h4⟩
        rw [h1, h2, h3, h4, h_cor_pair_none.1] at hopt_cr; simp at hopt_cr
      · rcases Prod.mk.inj hU with ⟨h1, h2⟩; rcases Prod.mk.inj hO with ⟨h3, h4⟩
        rw [h1, h2, hSeg_cor₂_raw] at hmemU; rw [h3, h4, hSeg_im] at hmemO
        exact False.elim (Set.disjoint_left.mp hdisj_cor₂_ac hmemU hmemO)
      · rcases Prod.mk.inj hU with ⟨h1, h2⟩; rcases Prod.mk.inj hO with ⟨h3, h4⟩
        rw [h1, h2, h3, h4, h_cor_pair_none.2] at hopt_cr; simp at hopt_cr
      · rcases Prod.mk.inj hU with ⟨h1, h2⟩; rcases Prod.mk.inj hO with ⟨h3, h4⟩
        rw [h1, h2, h3, h4, h_same_none] at hopt_cr; simp at hopt_cr
    apply hCat₁.2.2.2.1
    rcases hStrands_full with ⟨hopt_loc₁, _, _, _, _, _⟩ | ⟨hopt_loc₁, _, _, _, _, _⟩
    · rcases h_match_pair with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
      · rw [h1, h2, h3, h4, hopt_loc₁] at hopt_cr
        exact congrArg RawPolyCrossing.pt (Option.some.inj hopt_cr).symm
      · have hsw := (h_opt_bwd polys₁ c_v k_cor₁ i.val m cr_loc₁ hopt_loc₁).2.2.2.2.2.2.2.2.2.2
        rw [h1, h2, h3, h4, hsw] at hopt_cr; simp at hopt_cr
    · rcases h_match_pair with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
      · have hsw := (h_opt_bwd polys₁ i.val m c_v k_cor₁ cr_loc₁ hopt_loc₁).2.2.2.2.2.2.2.2.2.2
        rw [h1, h2, h3, h4, hsw] at hopt_cr; simp at hopt_cr
      · rw [h1, h2, h3, h4, hopt_loc₁] at hopt_cr
        exact congrArg RawPolyCrossing.pt (Option.some.inj hopt_cr).symm
  
  have hloc₂_uniq : ∀ r : Fin crs₂.length, (crs₂[r.val]'r.isLt).pt ∈ T2D → r = r_loc₂ := by
    intro r hr_T2D
    set cr := crs₂[r.val]'r.isLt
    obtain ⟨hcU, hkU, hcO, hkO, hsU0, hsU1, hsO0, hsO1, _, hopt_cr⟩ :=
      hCat₂.2.1 cr (List.getElem_mem r.isLt)
    obtain ⟨_, _, _, _, _, _, _, _, hptU, hptO, _⟩ := h_opt_bwd polys₂ cr.cU cr.kU cr.cO cr.kO cr hopt_cr
    have hmemU : cr.pt ∈ polyEdgeSeg2D polys₂ cr.cU cr.kU := by
      unfold polyEdgeSeg2D; rw [segment_eq_image ℝ]
      exact ⟨cr.sU, ⟨hsU0.le, hsU1.le⟩, hptU.symm⟩
    have hmemO : cr.pt ∈ polyEdgeSeg2D polys₂ cr.cO cr.kO := by
      unfold polyEdgeSeg2D; rw [segment_eq_image ℝ]
      exact ⟨cr.sO, ⟨hsO0.le, hsO1.le⟩, hptO.symm⟩
    have hU_cand := hClass₂ cr.cU hcU cr.kU hkU cr.sU ⟨hsU0, hsU1⟩ (hptU ▸ hr_T2D)
    have hO_cand := hClass₂ cr.cO hcO cr.kO hkO cr.sO ⟨hsO0, hsO1⟩ (hptO ▸ hr_T2D)
    let k_other₂ := if sideAB then m + 1 else m
    let k_cor₁_sh := if branch1 then k_in' else k_v'
    have hcand_rw₂ : ∀ e : ℕ × ℕ,
        (e = (i.val, m) ∨ e = (i.val, m + 1) ∨ e = (c_v, k_in') ∨ e = (c_v, k_v')) ↔
        (e = (i.val, k_tri₂) ∨ e = (i.val, k_other₂) ∨ e = (c_v, k_cor₂) ∨ e = (c_v, k_cor₁_sh)) := by
      intro e
      cases sideAB <;> cases branch1 <;>
        simp only [k_tri₂, k_other₂, k_cor₂, k_cor₁_sh, Bool.false_eq_true, ↓reduceIte]
      · constructor <;>
        { rintro (h | h | h | h)
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h)) }
      · constructor <;>
        { rintro (h | h | h | h)
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inr h))
          · exact Or.inr (Or.inr (Or.inl h)) }
      · constructor <;>
        { rintro (h | h | h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inr h))
          · exact Or.inr (Or.inr (Or.inl h)) }
    rw [hcand_rw₂] at hU_cand hO_cand
    have hSeg2_m : polyEdgeSeg2D polys₂ i.val m = segment ℝ a b := by
      unfold polyEdgeSeg2D
      change segment ℝ (projXY (Pi₂.getD m 0)) (projXY (Pi₂.getD ((m + 1) % Pi₂.length) 0)) = _
      rw [hPi₂_m, hPi₂_m1_mod]
    have hSeg2_m1 : polyEdgeSeg2D polys₂ i.val (m + 1) = segment ℝ b c := by
      unfold polyEdgeSeg2D
      change segment ℝ (projXY (Pi₂.getD (m + 1) 0)) (projXY (Pi₂.getD ((m + 1 + 1) % Pi₂.length) 0)) = _
      rw [hPi₂_m1, hPi₂_m2_mod]
    have hSeg2_oth : polyEdgeSeg2D polys₂ i.val k_other₂ =
        segment ℝ (projXY P_other₂) (projXY Q_other₂) := by
      cases sideAB
      · exact hSeg2_m
      · exact hSeg2_m1
    have hSeg2_cor₂ : polyEdgeSeg2D polys₂ c_v k_cor₂ =
        segment ℝ (projXY P_cor₂) (projXY Q_cor₂) := by
      unfold polyEdgeSeg2D
      change segment ℝ (projXY (Pv₂.getD k_cor₂ 0)) (projXY (Pv₂.getD ((k_cor₂ + 1) % N₂) 0)) = _
      rw [hPv₂_cor₂_0, hPv₂_cor₂_1]
    have hSeg2_cor₁_sh : polyEdgeSeg2D polys₂ c_v k_cor₁_sh =
        segment ℝ (projXY P_cor₁) (projXY Q_cor₁) := by
      cases branch1 <;> simp only [k_cor₁_sh, P_cor₁, Q_cor₁, Bool.false_eq_true, ↓reduceIte]
      · unfold polyEdgeSeg2D
        change segment ℝ (projXY (Pv₂.getD k_v' 0)) (projXY (Pv₂.getD ((k_v' + 1) % N₂) 0)) = _
        rw [hPv₂_v, hPv₂_out]
      · unfold polyEdgeSeg2D
        change segment ℝ (projXY (Pv₂.getD k_in' 0)) (projXY (Pv₂.getD ((k_in' + 1) % N₂) 0)) = _
        rw [hPv₂_in, h_consec₂, hPv₂_v]
    have hdisj_cor₁_tri₂ : Disjoint (segment ℝ (projXY P_cor₁) (projXY Q_cor₁))
        (polyEdgeSeg2D polys₂ i.val k_tri₂) := by
      cases sideAB <;> simp only [k_tri₂, Bool.false_eq_true, ↓reduceIte]
      · rw [hSeg2_m1]; exact hdisj_cor₁_bc
      · rw [hSeg2_m]; exact hdisj_cor₁_ab
    have hdisj_cor₁_oth : Disjoint (segment ℝ (projXY P_cor₁) (projXY Q_cor₁))
        (polyEdgeSeg2D polys₂ i.val k_other₂) := by
      cases sideAB <;> simp only [k_other₂, Bool.false_eq_true, ↓reduceIte]
      · rw [hSeg2_m]; exact hdisj_cor₁_ab
      · rw [hSeg2_m1]; exact hdisj_cor₁_bc
    have h_same_none₂ : ∀ c₀ k₀, edgePairCrossingOpt polys₂ c₀ k₀ c₀ k₀ = none :=
      fun c₀ k₀ => h_opt_shared polys₂ c₀ k₀ c₀ k₀ (Or.inl rfl)
    have h_tri_pair_none₂ :
        edgePairCrossingOpt polys₂ i.val k_tri₂ i.val k_other₂ = none ∧
        edgePairCrossingOpt polys₂ i.val k_other₂ i.val k_tri₂ = none := by
      cases sideAB <;> simp only [k_tri₂, k_other₂, Bool.false_eq_true, ↓reduceIte]
      · refine ⟨h_opt_shared polys₂ i.val (m + 1) i.val m (Or.inr (Or.inl ?_)),
                h_opt_shared polys₂ i.val m i.val (m + 1) (Or.inr (Or.inr (Or.inl ?_)))⟩
        · change projXY (Pi₂.getD (m + 1) 0) = projXY (Pi₂.getD ((m + 1) % Pi₂.length) 0)
          rw [hPi₂_m1, hPi₂_m1_mod]
        · change projXY (Pi₂.getD ((m + 1) % Pi₂.length) 0) = projXY (Pi₂.getD (m + 1) 0)
          rw [hPi₂_m1, hPi₂_m1_mod]
      · refine ⟨h_opt_shared polys₂ i.val m i.val (m + 1) (Or.inr (Or.inr (Or.inl ?_))),
                h_opt_shared polys₂ i.val (m + 1) i.val m (Or.inr (Or.inl ?_))⟩
        · change projXY (Pi₂.getD ((m + 1) % Pi₂.length) 0) = projXY (Pi₂.getD (m + 1) 0)
          rw [hPi₂_m1, hPi₂_m1_mod]
        · change projXY (Pi₂.getD (m + 1) 0) = projXY (Pi₂.getD ((m + 1) % Pi₂.length) 0)
          rw [hPi₂_m1, hPi₂_m1_mod]
    have h_cor_pair_none₂ :
        edgePairCrossingOpt polys₂ c_v k_cor₂ c_v k_cor₁_sh = none ∧
        edgePairCrossingOpt polys₂ c_v k_cor₁_sh c_v k_cor₂ = none := by
      cases branch1 <;> simp only [k_cor₂, k_cor₁_sh, Bool.false_eq_true, ↓reduceIte]
      · refine ⟨h_opt_shared polys₂ c_v k_in' c_v k_v' (Or.inr (Or.inr (Or.inl ?_))),
                h_opt_shared polys₂ c_v k_v' c_v k_in' (Or.inr (Or.inl ?_))⟩
        · change projXY (Pv₂.getD ((k_in' + 1) % N₂) 0) = projXY (Pv₂.getD k_v' 0); rw [h_consec₂]
        · change projXY (Pv₂.getD k_v' 0) = projXY (Pv₂.getD ((k_in' + 1) % N₂) 0); rw [h_consec₂]
      · refine ⟨h_opt_shared polys₂ c_v k_v' c_v k_in' (Or.inr (Or.inl ?_)),
                h_opt_shared polys₂ c_v k_in' c_v k_v' (Or.inr (Or.inr (Or.inl ?_)))⟩
        · change projXY (Pv₂.getD k_v' 0) = projXY (Pv₂.getD ((k_in' + 1) % N₂) 0); rw [h_consec₂]
        · change projXY (Pv₂.getD ((k_in' + 1) % N₂) 0) = projXY (Pv₂.getD k_v' 0); rw [h_consec₂]
    have h_match_pair₂ :
        (cr.cU = c_v ∧ cr.kU = k_cor₂ ∧ cr.cO = i.val ∧ cr.kO = k_tri₂) ∨
        (cr.cU = i.val ∧ cr.kU = k_tri₂ ∧ cr.cO = c_v ∧ cr.kO = k_cor₂) := by
      rcases hU_cand with hU | hU | hU | hU <;> rcases hO_cand with hO | hO | hO | hO
      · rcases Prod.mk.inj hU with ⟨h1, h2⟩; rcases Prod.mk.inj hO with ⟨h3, h4⟩
        rw [h1, h2, h3, h4, h_same_none₂] at hopt_cr; simp at hopt_cr
      · rcases Prod.mk.inj hU with ⟨h1, h2⟩; rcases Prod.mk.inj hO with ⟨h3, h4⟩
        rw [h1, h2, h3, h4, h_tri_pair_none₂.1] at hopt_cr; simp at hopt_cr
      · rcases Prod.mk.inj hU with ⟨h1, h2⟩; rcases Prod.mk.inj hO with ⟨h3, h4⟩
        exact Or.inr ⟨h1, h2, h3, h4⟩
      · rcases Prod.mk.inj hU with ⟨h1, h2⟩; rcases Prod.mk.inj hO with ⟨h3, h4⟩
        rw [h1, h2] at hmemU; rw [h3, h4, hSeg2_cor₁_sh] at hmemO
        exact False.elim (Set.disjoint_left.mp hdisj_cor₁_tri₂ hmemO hmemU)
      · rcases Prod.mk.inj hU with ⟨h1, h2⟩; rcases Prod.mk.inj hO with ⟨h3, h4⟩
        rw [h1, h2, h3, h4, h_tri_pair_none₂.2] at hopt_cr; simp at hopt_cr
      · rcases Prod.mk.inj hU with ⟨h1, h2⟩; rcases Prod.mk.inj hO with ⟨h3, h4⟩
        rw [h1, h2, h3, h4, h_same_none₂] at hopt_cr; simp at hopt_cr
      · rcases Prod.mk.inj hU with ⟨h1, h2⟩; rcases Prod.mk.inj hO with ⟨h3, h4⟩
        rw [h1, h2, hSeg2_oth] at hmemU; rw [h3, h4, hSeg2_cor₂] at hmemO
        exact False.elim (Set.disjoint_left.mp hdisj_cor₂_oth hmemO hmemU)
      · rcases Prod.mk.inj hU with ⟨h1, h2⟩; rcases Prod.mk.inj hO with ⟨h3, h4⟩
        rw [h1, h2] at hmemU; rw [h3, h4, hSeg2_cor₁_sh] at hmemO
        exact False.elim (Set.disjoint_left.mp hdisj_cor₁_oth hmemO hmemU)
      · rcases Prod.mk.inj hU with ⟨h1, h2⟩; rcases Prod.mk.inj hO with ⟨h3, h4⟩
        exact Or.inl ⟨h1, h2, h3, h4⟩
      · rcases Prod.mk.inj hU with ⟨h1, h2⟩; rcases Prod.mk.inj hO with ⟨h3, h4⟩
        rw [h1, h2, hSeg2_cor₂] at hmemU; rw [h3, h4, hSeg2_oth] at hmemO
        exact False.elim (Set.disjoint_left.mp hdisj_cor₂_oth hmemU hmemO)
      · rcases Prod.mk.inj hU with ⟨h1, h2⟩; rcases Prod.mk.inj hO with ⟨h3, h4⟩
        rw [h1, h2, h3, h4, h_same_none₂] at hopt_cr; simp at hopt_cr
      · rcases Prod.mk.inj hU with ⟨h1, h2⟩; rcases Prod.mk.inj hO with ⟨h3, h4⟩
        rw [h1, h2, h3, h4, h_cor_pair_none₂.1] at hopt_cr; simp at hopt_cr
      · rcases Prod.mk.inj hU with ⟨h1, h2⟩; rcases Prod.mk.inj hO with ⟨h3, h4⟩
        rw [h1, h2, hSeg2_cor₁_sh] at hmemU; rw [h3, h4] at hmemO
        exact False.elim (Set.disjoint_left.mp hdisj_cor₁_tri₂ hmemU hmemO)
      · rcases Prod.mk.inj hU with ⟨h1, h2⟩; rcases Prod.mk.inj hO with ⟨h3, h4⟩
        rw [h1, h2, hSeg2_cor₁_sh] at hmemU; rw [h3, h4] at hmemO
        exact False.elim (Set.disjoint_left.mp hdisj_cor₁_oth hmemU hmemO)
      · rcases Prod.mk.inj hU with ⟨h1, h2⟩; rcases Prod.mk.inj hO with ⟨h3, h4⟩
        rw [h1, h2, h3, h4, h_cor_pair_none₂.2] at hopt_cr; simp at hopt_cr
      · rcases Prod.mk.inj hU with ⟨h1, h2⟩; rcases Prod.mk.inj hO with ⟨h3, h4⟩
        rw [h1, h2, h3, h4, h_same_none₂] at hopt_cr; simp at hopt_cr
    apply hCat₂.2.2.2.1
    rcases hStrands_full with ⟨_, hopt_loc₂, _, _, _, _⟩ | ⟨_, hopt_loc₂, _, _, _, _⟩
    · rcases h_match_pair₂ with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
      · rw [h1, h2, h3, h4, hopt_loc₂] at hopt_cr
        exact congrArg RawPolyCrossing.pt (Option.some.inj hopt_cr).symm
      · have hsw := (h_opt_bwd polys₂ c_v k_cor₂ i.val k_tri₂ cr_loc₂ hopt_loc₂).2.2.2.2.2.2.2.2.2.2
        rw [h1, h2, h3, h4, hsw] at hopt_cr; simp at hopt_cr
    · rcases h_match_pair₂ with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
      · have hsw := (h_opt_bwd polys₂ i.val k_tri₂ c_v k_cor₂ cr_loc₂ hopt_loc₂).2.2.2.2.2.2.2.2.2.2
        rw [h1, h2, h3, h4, hsw] at hopt_cr; simp at hopt_cr
      · rw [h1, h2, h3, h4, hopt_loc₂] at hopt_cr
        exact congrArg RawPolyCrossing.pt (Option.some.inj hopt_cr).symm
  
  let shiftCr : RawPolyCrossing → RawPolyCrossing := fun cr =>
    { cr with kU := shiftTriEdge i.val m cr.cU cr.kU, kO := shiftTriEdge i.val m cr.cO cr.kO }
  have hf_ex : ∀ r₂ : Fin crs₂.length, r₂ ≠ r_loc₂ →
      ∃ r₁ : Fin crs₁.length, r₁ ≠ r_loc₁ ∧
        (crs₁[r₁.val]'r₁.isLt).pt ∉ T2D ∧
        crs₂[r₂.val]'r₂.isLt = shiftCr (crs₁[r₁.val]'r₁.isLt) := by
    intro r₂ hr₂
    have hout₂ : (crs₂[r₂.val]'r₂.isLt).pt ∉ T2D := fun hin => hr₂ (hloc₂_uniq r₂ hin)
    obtain ⟨cr₁, hmem₁, hout₁, heq_sh⟩ := hExt₂ _ (List.getElem_mem r₂.isLt) hout₂
    obtain ⟨idx₁, hlt₁, hget₁⟩ := List.mem_iff_getElem.mp hmem₁
    refine ⟨⟨idx₁, hlt₁⟩, ?_, ?_, ?_⟩
    · intro heq
      have hval : idx₁ = r_loc₁.val := congrArg Fin.val heq
      subst hval
      rw [← hget₁] at hout₁
      exact hout₁ hloc₁_in
    · dsimp only []; rwa [hget₁]
    · dsimp only []; rwa [hget₁]
  have hg_ex : ∀ r₁ : Fin crs₁.length, r₁ ≠ r_loc₁ →
      ∃ r₂ : Fin crs₂.length, r₂ ≠ r_loc₂ ∧
        crs₂[r₂.val]'r₂.isLt = shiftCr (crs₁[r₁.val]'r₁.isLt) := by
    intro r₁ hr₁
    have hout₁ : (crs₁[r₁.val]'r₁.isLt).pt ∉ T2D := fun hin => hr₁ (hloc₁_uniq r₁ hin)
    have hmem₂ : shiftCr (crs₁[r₁.val]'r₁.isLt) ∈ crs₂ :=
      (hExt₁ _ (List.getElem_mem r₁.isLt) hout₁).2.2.1
    obtain ⟨idx₂, hlt₂, hget₂⟩ := List.mem_iff_getElem.mp hmem₂
    refine ⟨⟨idx₂, hlt₂⟩, ?_, hget₂⟩
    intro heq
    have hval : idx₂ = r_loc₂.val := congrArg Fin.val heq
    subst hval
    have hpt_eq : (crs₂[r_loc₂.val]'r_loc₂.isLt).pt = (crs₁[r₁.val]'r₁.isLt).pt := by
      rw [hget₂]
    exact hout₁ (hpt_eq ▸ hloc₂_in)
  let f_cr : Fin crs₂.length → Fin crs₁.length := fun r₂ =>
    if h : r₂ = r_loc₂ then r_loc₁ else Classical.choose (hf_ex r₂ h)
  let g_cr : Fin crs₁.length → Fin crs₂.length := fun r₁ =>
    if h : r₁ = r_loc₁ then r_loc₂ else Classical.choose (hg_ex r₁ h)
  have h_left_inv : Function.LeftInverse g_cr f_cr := by
    intro r₂
    by_cases h : r₂ = r_loc₂
    · subst h; simp [f_cr, g_cr]
    · have hf_spec := Classical.choose_spec (hf_ex r₂ h)
      have hf_eq : f_cr r₂ = Classical.choose (hf_ex r₂ h) := dif_neg h
      have hf_ne : f_cr r₂ ≠ r_loc₁ := hf_eq ▸ hf_spec.1
      have hg_spec := Classical.choose_spec (hg_ex (f_cr r₂) hf_ne)
      have hg_eq : g_cr (f_cr r₂) = Classical.choose (hg_ex (f_cr r₂) hf_ne) := dif_neg hf_ne
      let r₁_mid := Classical.choose (hf_ex r₂ h)
      let r₂_cand := Classical.choose (hg_ex (f_cr r₂) hf_ne)
      apply hCat₂.2.2.2.1
      have e1 : (crs₂[(g_cr (f_cr r₂)).val]'(g_cr (f_cr r₂)).isLt).pt =
          (crs₂[r₂_cand.val]'r₂_cand.isLt).pt :=
        congrArg (fun idx : Fin crs₂.length => (crs₂[idx.val]'idx.isLt).pt) hg_eq
      have e2 : (crs₂[r₂_cand.val]'r₂_cand.isLt).pt =
          (crs₁[(f_cr r₂).val]'(f_cr r₂).isLt).pt := by
        have htmp := congrArg RawPolyCrossing.pt hg_spec.2
        exact htmp
      have e3 : (crs₁[(f_cr r₂).val]'(f_cr r₂).isLt).pt =
          (crs₁[r₁_mid.val]'r₁_mid.isLt).pt :=
        congrArg (fun idx : Fin crs₁.length => (crs₁[idx.val]'idx.isLt).pt) hf_eq
      have e4 : (crs₂[r₂.val]'r₂.isLt).pt =
          (crs₁[r₁_mid.val]'r₁_mid.isLt).pt := by
        have htmp := congrArg RawPolyCrossing.pt hf_spec.2.2
        exact htmp
      exact e1.trans (e2.trans (e3.trans e4.symm))
  have h_right_inv : Function.RightInverse g_cr f_cr := by
    intro r₁
    by_cases h : r₁ = r_loc₁
    · subst h; simp [f_cr, g_cr]
    · have hg_spec := Classical.choose_spec (hg_ex r₁ h)
      have hg_eq : g_cr r₁ = Classical.choose (hg_ex r₁ h) := dif_neg h
      have hg_ne : g_cr r₁ ≠ r_loc₂ := hg_eq ▸ hg_spec.1
      have hf_spec := Classical.choose_spec (hf_ex (g_cr r₁) hg_ne)
      have hf_eq : f_cr (g_cr r₁) = Classical.choose (hf_ex (g_cr r₁) hg_ne) := dif_neg hg_ne
      let r₂_mid := Classical.choose (hg_ex r₁ h)
      let r₁_cand := Classical.choose (hf_ex (g_cr r₁) hg_ne)
      apply hCat₁.2.2.2.1
      have e1 : (crs₁[(f_cr (g_cr r₁)).val]'(f_cr (g_cr r₁)).isLt).pt =
          (crs₁[r₁_cand.val]'r₁_cand.isLt).pt :=
        congrArg (fun idx : Fin crs₁.length => (crs₁[idx.val]'idx.isLt).pt) hf_eq
      have e2 : (crs₂[(g_cr r₁).val]'(g_cr r₁).isLt).pt =
          (crs₁[r₁_cand.val]'r₁_cand.isLt).pt := by
        have htmp := congrArg RawPolyCrossing.pt hf_spec.2.2
        exact htmp
      have e3 : (crs₂[(g_cr r₁).val]'(g_cr r₁).isLt).pt =
          (crs₂[r₂_mid.val]'r₂_mid.isLt).pt :=
        congrArg (fun idx : Fin crs₂.length => (crs₂[idx.val]'idx.isLt).pt) hg_eq
      have e4 : (crs₂[r₂_mid.val]'r₂_mid.isLt).pt =
          (crs₁[r₁.val]'r₁.isLt).pt := by
        have htmp := congrArg RawPolyCrossing.pt hg_spec.2
        exact htmp
      exact e1.trans (e2.symm.trans (e3.trans e4))
  let e_cr : Fin crs₂.length ≃ Fin crs₁.length := ⟨f_cr, g_cr, h_left_inv, h_right_inv⟩
  have h_cr : crs₂.length = crs₁.length := by
    simpa [Fintype.card_fin] using Fintype.card_congr e_cr
  let σ_cr : Equiv.Perm (Fin crs₁.length) := (finCongr h_cr.symm).trans e_cr
  have hσ_loc : σ_cr ⟨r_loc₂.val, Nat.lt_of_lt_of_eq r_loc₂.isLt h_cr⟩ = r_loc₁ := by
    change f_cr ⟨r_loc₂.val, _⟩ = r_loc₁
    have heq : (⟨r_loc₂.val, r_loc₂.isLt⟩ : Fin crs₂.length) = r_loc₂ := Fin.ext rfl
    rw [heq]; simp [f_cr]
  
  unfold PreservingCornerCatalogSync
  refine ⟨c_v, k_v, branch1, s_in, s_out, u₁, u₂, k_tri₂, h_cr, σ_cr, r_loc₁, r_loc₂,
    hc_v, hN₁, hk_v, hNonInc_in, hNonInc_v, hN₂_eq, hm_N₁,
    hk_in'_lt, hk_v'_lt, h_consec₂, hPv₂_in, hPv₂_v, hPv₂_out,
    hs_in_pos, hs_in_lt, hs_out_pos, hs_out_lt, hu₁_pos, hu₁_lt, hu₂_pos, hu₂_lt,
    hk_tri₂_or, hGermExt, hσ_loc, hisPos_loc, hStrands, ?_⟩
  intro r₂ hr₂_ne
  let r₂' : Fin crs₂.length := ⟨r₂.val, Nat.lt_of_lt_of_eq r₂.isLt h_cr.symm⟩
  have hr₂'_ne : r₂' ≠ r_loc₂ := fun heq => hr₂_ne (congrArg Fin.val heq)
  have hσ_eq : σ_cr r₂ = Classical.choose (hf_ex r₂' hr₂'_ne) := dif_neg hr₂'_ne
  obtain ⟨_, hcr₁_out, hcr₂_sh⟩ := Classical.choose_spec (hf_ex r₂' hr₂'_ne)
  set cr₁ := crs₁[(σ_cr r₂).val]'(σ_cr r₂).isLt
  have hcr₁_out' : cr₁.pt ∉ T2D := by dsimp only [cr₁]; rwa [hσ_eq]
  have hcr₂_sh' : crs₂[r₂.val]'(Nat.lt_of_lt_of_eq r₂.isLt h_cr.symm) = shiftCr cr₁ := by
    dsimp only [cr₁]; simpa only [hσ_eq] using hcr₂_sh
  obtain ⟨hneU_im, hneO_im, _, hblk_eq⟩ := hExt₁ cr₁ (List.getElem_mem (σ_cr r₂).isLt) hcr₁_out'
  obtain ⟨_, _, _, _, hsU0, hsU1, hsO0, hsO1, _, hopt₁⟩ :=
    hCat₁.2.1 cr₁ (List.getElem_mem (σ_cr r₂).isLt)
  obtain ⟨_, _, _, _, _, _, _, _, hptU, hptO, _⟩ :=
    h_opt_bwd polys₁ cr₁.cU cr₁.kU cr₁.cO cr₁.kO cr₁ hopt₁
  refine ⟨hneU_im, hneO_im, hcr₂_sh', by rwa [hcr₂_sh'], ?_, ?_, ?_, ?_⟩
  · rintro ⟨hcU_eq, hkU_eq⟩
    by_contra hnot_lt
    apply hcr₁_out'
    rw [hptU, hcU_eq, hkU_eq]
    change (1 - cr₁.sU) • projXY (Pv₁.getD k_in 0) + cr₁.sU • projXY (Pv₁.getD ((k_in + 1) % N₁) 0) ∈ T2D
    rw [h_consec₁]
    exact (hcut_in cr₁.sU ⟨hsU0.le, hsU1.le⟩).mpr (not_lt.mp hnot_lt)
  · rintro ⟨hcO_eq, hkO_eq⟩
    by_contra hnot_lt
    apply hcr₁_out'
    rw [hptO, hcO_eq, hkO_eq]
    change (1 - cr₁.sO) • projXY (Pv₁.getD k_in 0) + cr₁.sO • projXY (Pv₁.getD ((k_in + 1) % N₁) 0) ∈ T2D
    rw [h_consec₁]
    exact (hcut_in cr₁.sO ⟨hsO0.le, hsO1.le⟩).mpr (not_lt.mp hnot_lt)
  · rintro ⟨hcU_eq, hkU_eq⟩
    by_contra hnot_lt
    apply hcr₁_out'
    rw [hptU, hcU_eq, hkU_eq]
    exact (hcut_out cr₁.sU ⟨hsU0.le, hsU1.le⟩).mpr (not_lt.mp hnot_lt)
  · rintro ⟨hcO_eq, hkO_eq⟩
    by_contra hnot_lt
    apply hcr₁_out'
    rw [hptO, hcO_eq, hkO_eq]
    exact (hcut_out cr₁.sO ⟨hsO0.le, hsO1.le⟩).mpr (not_lt.mp hnot_lt)


theorem two_edge_corner_pullback_crossing_block_eq (polysA polysB : List (List R3))
    (cA : Fin polysA.length) (cB : Fin polysB.length) :
    let PA := polysA[cA.val]'cA.isLt
    let PB := polysB[cB.val]'cB.isLt
    ∀ (k_inA : Fin PA.length) (k_inB k_vB : Fin PB.length)
      (P_in V P_out : R3)
      (rA : Fin (rawPolyCrossings polysA).length)
      (rB : Fin (rawPolyCrossings polysB).length)
      (s_in s_out : ℝ),
      IsRegularPolygonalLink polysA →
      IsRegularPolygonalLink polysB →
      RegularCrossingCatalog polysA →
      RegularCrossingCatalog polysB →
      (k_inB.val + 1) % PB.length = k_vB.val →
      PA[k_inA.val]'k_inA.isLt = P_in →
      PA[(k_inA.val + 1) % PA.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k_inA.isLt)) = V →
      PB[k_inB.val]'k_inB.isLt = P_in →
      PB[k_vB.val]'k_vB.isLt = V →
      PB[(k_vB.val + 1) % PB.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k_vB.isLt)) = P_out →
      0 < s_in → s_in < 1 → 0 < s_out → s_out < 1 →
      let crA := (rawPolyCrossings polysA)[rA.val]'rA.isLt
      let crB := (rawPolyCrossings polysB)[rB.val]'rB.isLt
      crB.isPos = crA.isPos →
      ((crA.cU = cA.val ∧ crA.kU = k_inA.val ∧ crA.sU = s_in ∧
        crB.cU = cB.val ∧ crB.kU = k_vB.val ∧ crB.sU = s_out) ∨
       (crA.cO = cA.val ∧ crA.kO = k_inA.val ∧ crA.sO = s_in ∧
        crB.cO = cB.val ∧ crB.kO = k_vB.val ∧ crB.sO = s_out)) →
      (∀ cr ∈ rawPolyCrossings polysB,
        ¬ (cr.cU = cB.val ∧ cr.kU = k_inB.val ∧ s_in ≤ cr.sU) ∧
        ¬ (cr.cO = cB.val ∧ cr.kO = k_inB.val ∧ s_in ≤ cr.sO) ∧
        ¬ (cr.cU = cB.val ∧ cr.kU = k_vB.val ∧ cr.sU < s_out) ∧
        ¬ (cr.cO = cB.val ∧ cr.kO = k_vB.val ∧ cr.sO < s_out)) →
      (∀ α ∈ Set.Ioo (0 : ℝ) s_in,
        let x := (1 - α) • projXY P_in + α • projXY V
        let d_in := projXY V - projXY P_in
        rayGermColor polysB x (d_in.2, -d_in.1) = rayGermColor polysA x (d_in.2, -d_in.1)) →
      CrossingCornerBlock polysB crB = CrossingCornerBlock polysA crA :=
by
  intro PA PB k_inA k_inB k_vB P_in V P_out rA rB s_in s_out
    hRegA hRegB hCatA hCatB
    h_consecB hPA_in hPA_v hPB_in hPB_v hPB_out
    hs_in_pos hs_in_lt hs_out_pos hs_out_lt
    crA crB _hisPos_eq hStrands hNoCrB hGermExt

  
  
  
  have hFloorAdd : ∀ (m : ℤ) (α : ℝ), 0 ≤ α → α < 1 → Int.floor ((m : ℝ) + α) = m := by
    intro m α hα0 hα1
    exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩

  have hNotIntAdd : ∀ (m : ℤ) (α : ℝ), 0 < α → α < 1 → ∀ z : ℤ, (m : ℝ) + α ≠ (z : ℝ) := by
    intro m α hα0 hα1 z heq
    have hfl : Int.floor ((m : ℝ) + α) = m := hFloorAdd m α (le_of_lt hα0) hα1
    rw [heq, Int.floor_intCast] at hfl
    subst hfl
    linarith

  have hPlEval2D : ∀ (P : List R3) (m : ℤ) (k : Fin P.length) (α : ℝ),
      0 ≤ α → α < 1 → k.val = (m % (P.length : ℤ)).toNat →
      projXY (plCurve P ((m : ℝ) + α)) =
        (1 - α) • projXY (P[k.val]'k.isLt) +
          α • projXY (P[(k.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) := by
    intro P m k α hα0 hα1 hk_val
    have hN_pos : 0 < P.length := Nat.zero_lt_of_lt k.isLt
    have hN_ne : P.length ≠ 0 := Nat.ne_of_gt hN_pos
    let N : ℕ := P.length
    have hN_int : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN_pos
    have hN_real : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
    let q : ℤ := m / (N : ℤ)
    let r : ℤ := m % (N : ℤ)
    have hdiv_int : (N : ℤ) * q + r = m := Int.mul_ediv_add_emod m (N : ℤ)
    have hr_nonneg : 0 ≤ r := Int.emod_nonneg m (by omega)
    have hr_lt : r < (N : ℤ) := Int.emod_lt_of_pos m hN_int
    have hr_le1 : r + 1 ≤ (N : ℤ) := by omega
    have hm_real : (m : ℝ) = (N : ℝ) * (q : ℝ) + (r : ℝ) := by
      have h := congrArg (Int.cast : ℤ → ℝ) hdiv_int
      push_cast at h
      linarith
    have hr_real0 : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_nonneg
    have hr_real1 : (r : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hr_le1
    have hfl_q : Int.floor (((m : ℝ) + α) / (N : ℝ)) = q := by
      rw [Int.floor_eq_iff]
      constructor
      · rw [le_div_iff₀ hN_real]
        nlinarith
      · rw [div_lt_iff₀ hN_real]
        nlinarith
    have hpl3D : plCurve P ((m : ℝ) + α) =
        (1 - α) • P[k.val]'k.isLt +
          α • P[(k.val + 1) % P.length]'(Nat.mod_lt _ hN_pos) := by
      unfold plCurve
      simp only [hN_ne, ↓reduceDIte]
      let s_raw : ℝ := ((m : ℝ) + α) - (P.length : ℝ) *
        (Int.floor (((m : ℝ) + α) / (P.length : ℝ)) : ℝ)
      let k_raw : ℕ := (Int.floor s_raw).toNat
      have hs_eq : s_raw = (r : ℝ) + α := by
        change ((m : ℝ) + α) - (N : ℝ) * (Int.floor (((m : ℝ) + α) / (N : ℝ)) : ℝ) = (r : ℝ) + α
        rw [hfl_q]
        linarith [hm_real]
      have hk_raw : k_raw = k.val := by
        dsimp only [k_raw]
        rw [hs_eq, hFloorAdd r α hα0 hα1]
        exact hk_val.symm
      have hk_real : (k.val : ℝ) = (r : ℝ) := by
        have hk_int : (k.val : ℤ) = r := by
          rw [hk_val]
          exact Int.toNat_of_nonneg hr_nonneg
        exact_mod_cast hk_int
      have hα_raw : s_raw - (k_raw : ℝ) = α := by
        rw [hs_eq, hk_raw]
        linarith [hk_real]
      have hget0 : P[k_raw % P.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hN_ne)) =
          P[k.val]'k.isLt := by
        congr 1
        rw [hk_raw]
        exact Nat.mod_eq_of_lt k.isLt
      have hget1 : P[(k_raw + 1) % P.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hN_ne)) =
          P[(k.val + 1) % P.length]'(Nat.mod_lt _ hN_pos) := by
        congr 1
        rw [hk_raw]
      change (1 - (s_raw - (k_raw : ℝ))) •
          P[k_raw % P.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hN_ne)) +
        (s_raw - (k_raw : ℝ)) •
          P[(k_raw + 1) % P.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hN_ne)) = _
      rw [hα_raw, hget0, hget1]
    rw [hpl3D]
    ext <;> simp [projXY]

  have hRaySub : ∀ (qa qb : ℝ × ℝ) (s τ : ℝ),
      (1 - (s - τ)) • qa + (s - τ) • qb = ((1 - s) • qa + s • qb) - τ • (qb - qa) := by
    intro qa qb s τ
    ext <;> simp <;> ring

  have hCB1Block : ∀ (colA colB : ℕ → Bool) (isPosA isPosB : Bool),
      (∀ j < 4, colA ((j + 1) % 4) = !colA j) →
      (∀ j < 4, colB ((j + 1) % 4) = !colB j) →
      (colB 0 = colA 0 ∨
       colB (if isPosB then 3 else 1) = colA (if isPosA then 3 else 1)) →
      (List.range 4).map colB = (List.range 4).map colA := by
    intro colA colB isPosA isPosB hAltA hAltB hMatch
    have hA1 : colA 1 = !colA 0 := by simpa using hAltA 0 (by omega)
    have hA2 : colA 2 = colA 0 := by
      have h := hAltA 1 (by omega)
      simpa [hA1] using h
    have hA3 : colA 3 = !colA 0 := by
      have h := hAltA 2 (by omega)
      simpa [hA2] using h
    have hB1 : colB 1 = !colB 0 := by simpa using hAltB 0 (by omega)
    have hB2 : colB 2 = colB 0 := by
      have h := hAltB 1 (by omega)
      simpa [hB1] using h
    have hB3 : colB 3 = !colB 0 := by
      have h := hAltB 2 (by omega)
      simpa [hB2] using h
    have h0 : colB 0 = colA 0 := by
      rcases hMatch with h0 | hOdd
      · exact h0
      · have hOddA : colA (if isPosA then 3 else 1) = !colA 0 := by
          cases isPosA <;> simp [hA1, hA3]
        have hOddB : colB (if isPosB then 3 else 1) = !colB 0 := by
          cases isPosB <;> simp [hB1, hB3]
        rw [hOddB, hOddA] at hOdd
        exact Bool.not_injective hOdd
    change [colB 0, colB 1, colB 2, colB 3] = [colA 0, colA 1, colA 2, colA 3]
    rw [hB1, hB2, hB3, hA1, hA2, hA3, h0]

  
  
  
  have hPredGap : ∀ (polys : List (List R3)) (c : Fin polys.length)
      (r : Fin (rawPolyCrossings polys).length)
      (k_t : Fin (polys[c.val]'c.isLt).length) (s_t : ℝ),
      RegularCrossingCatalog polys →
      0 < s_t → s_t < 1 →
      let P := polys[c.val]'c.isLt
      let crs := rawPolyCrossings polys
      let cr := crs[r.val]'r.isLt
      let evs := compCrossingEvents crs c.val
      ((cr.cU = c.val ∧ cr.kU = k_t.val ∧ cr.sU = s_t) ∨
       (cr.cO = c.val ∧ cr.kO = k_t.val ∧ cr.sO = s_t)) →
      ∃ idx_prev : Fin evs.length,
        let B := if h : idx_prev.val + 1 < evs.length then (evs[idx_prev.val + 1]'h).1
                 else (evs[0]'(Nat.zero_lt_of_lt idx_prev.isLt)).1 + (P.length : ℝ)
        B = (Int.floor B : ℝ) + s_t ∧
        (Int.floor B % (P.length : ℤ)).toNat = k_t.val ∧
        (∀ (k_in : Fin P.length) (s_in' : ℝ),
          3 ≤ P.length →
          (k_in.val + 1) % P.length = k_t.val →
          0 < s_in' → s_in' < 1 →
          (∀ cr' ∈ crs,
            ¬ (cr'.cU = c.val ∧ cr'.kU = k_in.val ∧ s_in' ≤ cr'.sU) ∧
            ¬ (cr'.cO = c.val ∧ cr'.kO = k_in.val ∧ s_in' ≤ cr'.sO) ∧
            ¬ (cr'.cU = c.val ∧ cr'.kU = k_t.val ∧ cr'.sU < s_t) ∧
            ¬ (cr'.cO = c.val ∧ cr'.kO = k_t.val ∧ cr'.sO < s_t)) →
          let M := Int.floor B - 1
          (M % (P.length : ℤ)).toNat = k_in.val ∧
          (evs[idx_prev.val]'idx_prev.isLt).1 - (M : ℝ) < s_in') := by
    intro polys c r k_t s_t hCat hs_t_pos hs_t_lt P crs cr evs hSlot
    let N : ℕ := P.length
    have hN_pos : 0 < N := Nat.zero_lt_of_lt k_t.isLt
    have hN_int : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN_pos
    have hgetP : polys.getD c.val [] = P := List.getD_eq_getElem polys [] c.isLt
    have hSort : List.Pairwise (fun e₁ e₂ => e₁.1 < e₂.1) evs := hCat.2.2.2.2 c.val c.isLt
    have hSortGet : ∀ (i j : ℕ) (hi : i < evs.length) (hj : j < evs.length),
        i < j → (evs[i]'hi).1 < (evs[j]'hj).1 :=
      List.pairwise_iff_getElem.mp hSort

    have hEvDecomp : ∀ e ∈ evs,
        ∃ (cr' : RawPolyCrossing) (k_e : ℕ) (s_e : ℝ),
          cr' ∈ crs ∧ k_e < N ∧ 0 < s_e ∧ s_e < 1 ∧ e.1 = (k_e : ℝ) + s_e ∧
          ((cr'.cU = c.val ∧ cr'.kU = k_e ∧ cr'.sU = s_e) ∨
           (cr'.cO = c.val ∧ cr'.kO = k_e ∧ cr'.sO = s_e)) := by
      intro e he
      have he_raw : e ∈ (List.range crs.length).flatMap (fun r' =>
          match crs[r']? with
          | none => []
          | some cr' =>
              (if cr'.cU == c.val then [((cr'.kU : ℝ) + cr'.sU, r', 0, 2)] else []) ++
              (if cr'.cO == c.val then
                [((cr'.kO : ℝ) + cr'.sO, r',
                  if cr'.isPos then 3 else 1,
                  if cr'.isPos then 1 else 3)]
               else [])) := by
        dsimp only [evs, compCrossingEvents] at he
        exact List.mem_mergeSort.mp he
      rw [List.mem_flatMap] at he_raw
      rcases he_raw with ⟨r', hr'_mem, he_f⟩
      have hr'_lt : r' < crs.length := List.mem_range.mp hr'_mem
      rw [List.getElem?_eq_getElem hr'_lt] at he_f
      dsimp only at he_f
      let cr' := crs[r']'hr'_lt
      have hcr'_mem : cr' ∈ crs := List.getElem_mem hr'_lt
      obtain ⟨_, hkU_lt, _, hkO_lt, hsU0, hsU1, hsO0, hsO1, _, _⟩ := hCat.2.1 cr' hcr'_mem
      rw [List.mem_append] at he_f
      rcases he_f with heU | heO
      · change e ∈ if (cr'.cU == c.val) = true then [((cr'.kU : ℝ) + cr'.sU, r', 0, 2)] else [] at heU
        by_cases hU : (cr'.cU == c.val) = true
        · have hcU : cr'.cU = c.val := beq_iff_eq.mp hU
          simp only [hU, ↓reduceIte, List.mem_singleton] at heU
          have hkU_N : cr'.kU < N := by rwa [hcU, hgetP] at hkU_lt
          exact ⟨cr', cr'.kU, cr'.sU, hcr'_mem, hkU_N, hsU0, hsU1,
            by rw [heU], Or.inl ⟨hcU, rfl, rfl⟩⟩
        · simp only [hU, ↓reduceIte] at heU
          nomatch heU
      · change e ∈ if (cr'.cO == c.val) = true then
            [((cr'.kO : ℝ) + cr'.sO, r',
              if cr'.isPos then 3 else 1,
              if cr'.isPos then 1 else 3)] else [] at heO
        by_cases hO : (cr'.cO == c.val) = true
        · have hcO : cr'.cO = c.val := beq_iff_eq.mp hO
          simp only [hO, ↓reduceIte, List.mem_singleton] at heO
          have hkO_N : cr'.kO < N := by rwa [hcO, hgetP] at hkO_lt
          exact ⟨cr', cr'.kO, cr'.sO, hcr'_mem, hkO_N, hsO0, hsO1,
            by rw [heO], Or.inr ⟨hcO, rfl, rfl⟩⟩
        · simp only [hO, ↓reduceIte] at heO
          nomatch heO

    have hTargetMem : ∃ e_t ∈ evs, e_t.1 = (k_t.val : ℝ) + s_t := by
      rcases hSlot with ⟨hcU, hkU, hsU⟩ | ⟨hcO, hkO, hsO⟩
      · refine ⟨((k_t.val : ℝ) + s_t, r.val, 0, 2), ?_, rfl⟩
        dsimp only [evs, compCrossingEvents]
        rw [List.mem_mergeSort, List.mem_flatMap]
        refine ⟨r.val, List.mem_range.mpr r.isLt, ?_⟩
        rw [List.getElem?_eq_getElem r.isLt]
        dsimp only
        apply List.mem_append_left
        change _ ∈ if cr.cU == c.val then [((cr.kU : ℝ) + cr.sU, r.val, 0, 2)] else []
        simp [hcU, hkU, hsU]
      · refine ⟨((k_t.val : ℝ) + s_t, r.val,
            if cr.isPos then 3 else 1, if cr.isPos then 1 else 3), ?_, rfl⟩
        dsimp only [evs, compCrossingEvents]
        rw [List.mem_mergeSort, List.mem_flatMap]
        refine ⟨r.val, List.mem_range.mpr r.isLt, ?_⟩
        rw [List.getElem?_eq_getElem r.isLt]
        dsimp only
        apply List.mem_append_right
        change _ ∈ if cr.cO == c.val then
          [((cr.kO : ℝ) + cr.sO, r.val,
            if cr.isPos then 3 else 1, if cr.isPos then 1 else 3)] else []
        simp [hcO, hkO, hsO]

    rcases hTargetMem with ⟨e_t, he_t_mem, he_t_fst⟩
    rw [List.mem_iff_getElem] at he_t_mem
    rcases he_t_mem with ⟨idx_val, hidx_lt, he_t_get⟩
    have he_idx : (evs[idx_val]'hidx_lt).1 = (k_t.val : ℝ) + s_t := by
      rw [he_t_get, he_t_fst]
    let M' : ℕ := evs.length
    have hM'_pos : 0 < M' := Nat.zero_lt_of_lt hidx_lt
    let idx_prev : Fin evs.length := ⟨(idx_val + M' - 1) % M', Nat.mod_lt _ hM'_pos⟩
    refine ⟨idx_prev, ?_⟩
    dsimp only
    let B : ℝ := if h : idx_prev.val + 1 < evs.length then (evs[idx_prev.val + 1]'h).1
                 else (evs[0]'(Nat.zero_lt_of_lt idx_prev.isLt)).1 + (P.length : ℝ)
    change B = (Int.floor B : ℝ) + s_t ∧
      (Int.floor B % (P.length : ℤ)).toNat = k_t.val ∧ _

    have hk_t_int_lt : (k_t.val : ℤ) < (N : ℤ) := by exact_mod_cast k_t.isLt
    have hk_t_mod : ((k_t.val : ℤ) % (N : ℤ)).toNat = k_t.val := by
      rw [Int.emod_eq_of_lt (Int.natCast_nonneg k_t.val) hk_t_int_lt]
      exact Int.toNat_natCast k_t.val

    by_cases hidx0 : idx_val = 0
    · 
      have hprev_val : idx_prev.val = M' - 1 := by
        dsimp only [idx_prev]
        rw [hidx0, zero_add]
        exact Nat.mod_eq_of_lt (by omega)
      have h_not_lt : ¬ (idx_prev.val + 1 < evs.length) := by
        change ¬ (idx_prev.val + 1 < M')
        omega
      have hB_val : B = (k_t.val : ℝ) + s_t + (N : ℝ) := by
        dsimp only [B]
        simp only [h_not_lt, ↓reduceDIte]
        have h0_eq : (evs[0]'(Nat.zero_lt_of_lt idx_prev.isLt)).1 =
            (evs[idx_val]'hidx_lt).1 := by
          congr 2
          exact hidx0.symm
        rw [h0_eq, he_idx]
      have hfl_B : Int.floor B = (k_t.val : ℤ) + (N : ℤ) := by
        have hB' : B = (((k_t.val : ℤ) + (N : ℤ) : ℤ) : ℝ) + s_t := by
          rw [hB_val]
          push_cast
          ring
        rw [hB']
        exact hFloorAdd ((k_t.val : ℤ) + (N : ℤ)) s_t (le_of_lt hs_t_pos) hs_t_lt
      have hB_decomp : B = (Int.floor B : ℝ) + s_t := by
        rw [hfl_B, hB_val]
        push_cast
        ring
      have hB_mod : (Int.floor B % (P.length : ℤ)).toNat = k_t.val := by
        change (Int.floor B % (N : ℤ)).toNat = k_t.val
        rw [hfl_B, Int.add_emod_right]
        exact hk_t_mod
      refine ⟨hB_decomp, hB_mod, ?_⟩
      intro k_in s_in' hN3 h_consec hs_in'_pos _hs_in'_lt hNoCr
      let M : ℤ := Int.floor B - 1
      let a_prev : ℝ := (evs[idx_prev.val]'idx_prev.isLt).1
      obtain ⟨cr', k_e, s_e, hcr'_mem, hk_e_lt, hs_e0, hs_e1, ha_prev_eq, hSlot_e⟩ :=
        hEvDecomp (evs[idx_prev.val]'idx_prev.isLt) (List.getElem_mem idx_prev.isLt)
      change a_prev = (k_e : ℝ) + s_e at ha_prev_eq
      have hPropI : k_e = k_in.val → s_e < s_in' := by
        intro hke
        by_contra hge
        have hge' : s_in' ≤ s_e := le_of_not_gt hge
        rcases hSlot_e with ⟨hc', hk', hs'⟩ | ⟨hc', hk', hs'⟩
        · exact (hNoCr cr' hcr'_mem).1 ⟨hc', hk'.trans hke, hs' ▸ hge'⟩
        · exact (hNoCr cr' hcr'_mem).2.1 ⟨hc', hk'.trans hke, hs' ▸ hge'⟩
      have hk_in_int_lt : (k_in.val : ℤ) < (N : ℤ) := by exact_mod_cast k_in.isLt
      by_cases h_wrap_edge : k_in.val + 1 < N
      · 
        have hk_t_eq : k_t.val = k_in.val + 1 := by
          rw [← h_consec]
          exact Nat.mod_eq_of_lt h_wrap_edge
        have hM_eq : M = (k_in.val : ℤ) + (N : ℤ) := by
          dsimp only [M]
          rw [hfl_B, hk_t_eq]
          omega
        have hM_mod : (M % (P.length : ℤ)).toNat = k_in.val := by
          change (M % (N : ℤ)).toNat = k_in.val
          rw [hM_eq, Int.add_emod_right,
            Int.emod_eq_of_lt (Int.natCast_nonneg k_in.val) hk_in_int_lt]
          exact Int.toNat_natCast k_in.val
        have hke_real : (k_e : ℝ) + 1 ≤ (N : ℝ) := by
          exact_mod_cast (show k_e + 1 ≤ N by omega)
        have hM_real : (N : ℝ) ≤ (M : ℝ) := by
          have hM_ge : (N : ℤ) ≤ M := by omega
          exact_mod_cast hM_ge
        refine ⟨hM_mod, ?_⟩
        change a_prev - (M : ℝ) < s_in'
        linarith
      · 
        have hk_in_top : k_in.val + 1 = N := by
          have := k_in.isLt
          omega
        have hk_t_zero : k_t.val = 0 := by
          rw [← h_consec]
          change (k_in.val + 1) % N = 0
          rw [hk_in_top, Nat.mod_self]
        have hM_eq : M = (k_in.val : ℤ) := by
          dsimp only [M]
          rw [hfl_B, hk_t_zero]
          omega
        have hM_mod : (M % (P.length : ℤ)).toNat = k_in.val := by
          change (M % (N : ℤ)).toNat = k_in.val
          rw [hM_eq, Int.emod_eq_of_lt (Int.natCast_nonneg k_in.val) hk_in_int_lt]
          exact Int.toNat_natCast k_in.val
        refine ⟨hM_mod, ?_⟩
        change a_prev - (M : ℝ) < s_in'
        have hM_real : (M : ℝ) = (k_in.val : ℝ) := by exact_mod_cast hM_eq
        by_cases hke_eq : k_e = k_in.val
        · have hse_lt := hPropI hke_eq
          rw [ha_prev_eq, hke_eq, hM_real]
          linarith
        · have hke_lt_in : k_e + 1 ≤ k_in.val := by omega
          have hke_real : (k_e : ℝ) + 1 ≤ (k_in.val : ℝ) := by exact_mod_cast hke_lt_in
          rw [ha_prev_eq, hM_real]
          linarith
    · 
      have hidx_pos : 0 < idx_val := Nat.pos_of_ne_zero hidx0
      have hprev_val : idx_prev.val = idx_val - 1 := by
        dsimp only [idx_prev]
        have h1 : idx_val + M' - 1 = (idx_val - 1) + M' := by omega
        rw [h1, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      have h_next_lt : idx_prev.val + 1 < evs.length := by
        change idx_prev.val + 1 < M'
        omega
      have hB_val : B = (k_t.val : ℝ) + s_t := by
        dsimp only [B]
        simp only [h_next_lt, ↓reduceDIte]
        have hnext_eq : (evs[idx_prev.val + 1]'h_next_lt).1 =
            (evs[idx_val]'hidx_lt).1 := by
          congr 2
          omega
        rw [hnext_eq, he_idx]
      have hfl_B : Int.floor B = (k_t.val : ℤ) := by
        have hB' : B = ((k_t.val : ℤ) : ℝ) + s_t := by simpa using hB_val
        rw [hB']
        exact hFloorAdd (k_t.val : ℤ) s_t (le_of_lt hs_t_pos) hs_t_lt
      have hB_decomp : B = (Int.floor B : ℝ) + s_t := by
        rw [hfl_B, hB_val]
        simp
      have hB_mod : (Int.floor B % (P.length : ℤ)).toNat = k_t.val := by
        change (Int.floor B % (N : ℤ)).toNat = k_t.val
        rw [hfl_B]
        exact hk_t_mod
      refine ⟨hB_decomp, hB_mod, ?_⟩
      intro k_in s_in' _hN3 h_consec hs_in'_pos _hs_in'_lt hNoCr
      let M : ℤ := Int.floor B - 1
      let a_prev : ℝ := (evs[idx_prev.val]'idx_prev.isLt).1
      have hk_in_int_lt : (k_in.val : ℤ) < (N : ℤ) := by exact_mod_cast k_in.isLt
      by_cases h_wrap_edge : k_in.val + 1 < N
      · 
        have hk_t_eq : k_t.val = k_in.val + 1 := by
          rw [← h_consec]
          exact Nat.mod_eq_of_lt h_wrap_edge
        have hM_eq : M = (k_in.val : ℤ) := by
          dsimp only [M]
          rw [hfl_B, hk_t_eq]
          omega
        have hM_mod : (M % (P.length : ℤ)).toNat = k_in.val := by
          change (M % (N : ℤ)).toNat = k_in.val
          rw [hM_eq, Int.emod_eq_of_lt (Int.natCast_nonneg k_in.val) hk_in_int_lt]
          exact Int.toNat_natCast k_in.val
        have ha_lt_target : a_prev < (k_t.val : ℝ) + s_t := by
          have hlt_idx : idx_prev.val < idx_val := by omega
          exact (hSortGet idx_prev.val idx_val idx_prev.isLt hidx_lt hlt_idx).trans_eq he_idx
        obtain ⟨cr', k_e, s_e, hcr'_mem, _hk_e_lt, hs_e0, hs_e1, ha_prev_eq, hSlot_e⟩ :=
          hEvDecomp (evs[idx_prev.val]'idx_prev.isLt) (List.getElem_mem idx_prev.isLt)
        change a_prev = (k_e : ℝ) + s_e at ha_prev_eq
        have hPropI : k_e = k_in.val → s_e < s_in' := by
          intro hke
          by_contra hge
          have hge' : s_in' ≤ s_e := le_of_not_gt hge
          rcases hSlot_e with ⟨hc', hk', hs'⟩ | ⟨hc', hk', hs'⟩
          · exact (hNoCr cr' hcr'_mem).1 ⟨hc', hk'.trans hke, hs' ▸ hge'⟩
          · exact (hNoCr cr' hcr'_mem).2.1 ⟨hc', hk'.trans hke, hs' ▸ hge'⟩
        have hPropII : k_e = k_t.val → s_t ≤ s_e := by
          intro hke
          by_contra hlt
          have hlt' : s_e < s_t := lt_of_not_ge hlt
          rcases hSlot_e with ⟨hc', hk', hs'⟩ | ⟨hc', hk', hs'⟩
          · exact (hNoCr cr' hcr'_mem).2.2.1 ⟨hc', hk'.trans hke, hs' ▸ hlt'⟩
          · exact (hNoCr cr' hcr'_mem).2.2.2 ⟨hc', hk'.trans hke, hs' ▸ hlt'⟩
        have hke_le_kt : k_e ≤ k_t.val := by
          by_contra hgt
          have hge1 : k_t.val + 1 ≤ k_e := by omega
          have hge1_real : (k_t.val : ℝ) + 1 ≤ (k_e : ℝ) := by exact_mod_cast hge1
          linarith
        have hke_ne_kt : k_e ≠ k_t.val := by
          intro hke_eq
          have hse_ge := hPropII hke_eq
          rw [ha_prev_eq, hke_eq] at ha_lt_target
          linarith
        have hke_le_in : k_e ≤ k_in.val := by omega
        refine ⟨hM_mod, ?_⟩
        change a_prev - (M : ℝ) < s_in'
        have hM_real : (M : ℝ) = (k_in.val : ℝ) := by exact_mod_cast hM_eq
        by_cases hke_eq : k_e = k_in.val
        · have hse_lt := hPropI hke_eq
          rw [ha_prev_eq, hke_eq, hM_real]
          linarith
        · have hke_lt_in : k_e + 1 ≤ k_in.val := by omega
          have hke_real : (k_e : ℝ) + 1 ≤ (k_in.val : ℝ) := by exact_mod_cast hke_lt_in
          rw [ha_prev_eq, hM_real]
          linarith
      · 
        have hk_in_top : k_in.val + 1 = N := by
          have := k_in.isLt
          omega
        have hk_t_zero : k_t.val = 0 := by
          rw [← h_consec]
          change (k_in.val + 1) % N = 0
          rw [hk_in_top, Nat.mod_self]
        have h0_lt_target : (evs[0]'hM'_pos).1 < (k_t.val : ℝ) + s_t :=
          (hSortGet 0 idx_val hM'_pos hidx_lt hidx_pos).trans_eq he_idx
        obtain ⟨cr₀, k₀, s₀, hcr₀_mem, _hk₀_lt, hs₀0, _hs₀1, he0_eq, hSlot₀⟩ :=
          hEvDecomp (evs[0]'hM'_pos) (List.getElem_mem hM'_pos)
        have hPropII₀ : k₀ = k_t.val → s_t ≤ s₀ := by
          intro hk0
          by_contra hlt
          have hlt' : s₀ < s_t := lt_of_not_ge hlt
          rcases hSlot₀ with ⟨hc', hk', hs'⟩ | ⟨hc', hk', hs'⟩
          · exact (hNoCr cr₀ hcr₀_mem).2.2.1 ⟨hc', hk'.trans hk0, hs' ▸ hlt'⟩
          · exact (hNoCr cr₀ hcr₀_mem).2.2.2 ⟨hc', hk'.trans hk0, hs' ▸ hlt'⟩
        rw [hk_t_zero, Nat.cast_zero, zero_add] at h0_lt_target
        have hk₀_zero : k₀ = 0 := by
          by_contra hk0_ne
          have hk0_ge1 : 1 ≤ k₀ := by omega
          have hk0_real : (1 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk0_ge1
          linarith
        have hs₀_ge : s_t ≤ s₀ := hPropII₀ (hk₀_zero.trans hk_t_zero.symm)
        rw [he0_eq, hk₀_zero, Nat.cast_zero, zero_add] at h0_lt_target
        exact False.elim (by linarith)

  
  
  
  have hLenA_all : ∀ P ∈ polysA, 3 ≤ P.length := fun P hP => (hRegA.1.2.1 P hP).1
  have hLenB_all : ∀ P ∈ polysB, 3 ≤ P.length := fun P hP => (hRegB.1.2.1 P hP).1
  have hNA3 : 3 ≤ PA.length := hLenA_all PA (List.getElem_mem cA.isLt)
  have hNB3 : 3 ≤ PB.length := hLenB_all PB (List.getElem_mem cB.isLt)

  have hPathA := (ray_color_local_constancy_and_flip.1 polysA hLenA_all).2
  have hFlipA := ray_color_local_constancy_and_flip.2 polysA hRegA
  have hPathB := (ray_color_local_constancy_and_flip.1 polysB hLenB_all).2
  have hFlipB := ray_color_local_constancy_and_flip.2 polysB hRegB

  let colFn : List (List R3) → RawPolyCrossing → ℕ → Bool := fun polys cr j =>
    let r0 := (-cr.du.1, -cr.du.2)
    let r2 := cr.du
    let r1 := if cr.isPos then cr.doVec else (-cr.doVec.1, -cr.doVec.2)
    let r3 := if cr.isPos then (-cr.doVec.1, -cr.doVec.2) else cr.doVec
    let rays := [r0, r1, r2, r3]
    let u := rays.getD j (0, 0)
    let v := rays.getD ((j + 1) % 4) (0, 0)
    rayGermColor polys cr.pt (u.1 + v.1, u.2 + v.2)

  have hSubA := regular_link_crossings_and_subarcs polysA hRegA
  have hSubB := regular_link_crossings_and_subarcs polysB hRegB

  obtain ⟨iU_A, iO_A, kU_A, kO_A, hiU_A, hkU_A, hiO_A, hkO_A, hneA,
    hsU0A, hsU1A, hsO0A, hsO1A, hduA, hdoA, hptUA, hptOA, hdetA, hposA, huniqA⟩ := hSubA.1 rA
  have hQA := crossing_quadrants_cb1_and_port_germs polysA hRegA hPathA hFlipA
    iU_A iO_A kU_A kO_A crA.sU crA.sO crA.isPos
    hneA hsU0A hsU1A hsO0A hsO1A
    (hptUA.symm.trans hptOA)
    (by rw [← hduA, ← hdoA]; exact hdetA)
    (by rw [← hduA, ← hdoA]; exact hposA)
    (fun j s hs hxy => huniqA j s hs (hxy.trans hptUA.symm))
  dsimp only at hQA
  rw [← hduA, ← hdoA, ← hptUA] at hQA
  rcases hQA with ⟨hAltA, _, _, ⟨τ_UA, hτ_UA, hInUA⟩, ⟨τ_OA, hτ_OA, hInOA⟩⟩

  obtain ⟨iU_B, iO_B, kU_B, kO_B, hiU_B, hkU_B, hiO_B, hkO_B, hneB,
    hsU0B, hsU1B, hsO0B, hsO1B, hduB, hdoB, hptUB, hptOB, hdetB, hposB, huniqB⟩ := hSubB.1 rB
  have hQB := crossing_quadrants_cb1_and_port_germs polysB hRegB hPathB hFlipB
    iU_B iO_B kU_B kO_B crB.sU crB.sO crB.isPos
    hneB hsU0B hsU1B hsO0B hsO1B
    (hptUB.symm.trans hptOB)
    (by rw [← hduB, ← hdoB]; exact hdetB)
    (by rw [← hduB, ← hdoB]; exact hposB)
    (fun j s hs hxy => huniqB j s hs (hxy.trans hptUB.symm))
  dsimp only at hQB
  rw [← hduB, ← hdoB, ← hptUB] at hQB
  rcases hQB with ⟨hAltB, _, _, ⟨τ_UB, hτ_UB, hInUB⟩, ⟨τ_OB, hτ_OB, hInOB⟩⟩

  have hSlotA : (crA.cU = cA.val ∧ crA.kU = k_inA.val ∧ crA.sU = s_in) ∨
      (crA.cO = cA.val ∧ crA.kO = k_inA.val ∧ crA.sO = s_in) := by
    rcases hStrands with ⟨h1, h2, h3, _, _, _⟩ | ⟨h1, h2, h3, _, _, _⟩
    · exact Or.inl ⟨h1, h2, h3⟩
    · exact Or.inr ⟨h1, h2, h3⟩
  have hSlotB : (crB.cU = cB.val ∧ crB.kU = k_vB.val ∧ crB.sU = s_out) ∨
      (crB.cO = cB.val ∧ crB.kO = k_vB.val ∧ crB.sO = s_out) := by
    rcases hStrands with ⟨_, _, _, h1, h2, h3⟩ | ⟨_, _, _, h1, h2, h3⟩
    · exact Or.inl ⟨h1, h2, h3⟩
    · exact Or.inr ⟨h1, h2, h3⟩

  obtain ⟨idx_prevA, hBA_eq, hBA_mod, _⟩ :=
    hPredGap polysA cA rA k_inA s_in hCatA hs_in_pos hs_in_lt hSlotA
  obtain ⟨idx_prevB, hBB_eq, hBB_mod, hGapFnB⟩ :=
    hPredGap polysB cB rB k_vB s_out hCatB hs_out_pos hs_out_lt hSlotB
  obtain ⟨hMB_mod, ha_gapB⟩ :=
    hGapFnB k_inB s_in hNB3 h_consecB hs_in_pos hs_in_lt hNoCrB

  let evsA := compCrossingEvents (rawPolyCrossings polysA) cA.val
  let evsB := compCrossingEvents (rawPolyCrossings polysB) cB.val
  let a_prevA : ℝ := (evsA[idx_prevA.val]'idx_prevA.isLt).1
  let B_A : ℝ := if h : idx_prevA.val + 1 < evsA.length then (evsA[idx_prevA.val + 1]'h).1
                 else (evsA[0]'(Nat.zero_lt_of_lt idx_prevA.isLt)).1 + (PA.length : ℝ)
  let a_prevB : ℝ := (evsB[idx_prevB.val]'idx_prevB.isLt).1
  let B_B : ℝ := if h : idx_prevB.val + 1 < evsB.length then (evsB[idx_prevB.val + 1]'h).1
                 else (evsB[0]'(Nat.zero_lt_of_lt idx_prevB.isLt)).1 + (PB.length : ℝ)

  change B_A = (Int.floor B_A : ℝ) + s_in at hBA_eq
  change (Int.floor B_A % (PA.length : ℤ)).toNat = k_inA.val at hBA_mod
  change B_B = (Int.floor B_B : ℝ) + s_out at hBB_eq
  change (Int.floor B_B % (PB.length : ℤ)).toNat = k_vB.val at hBB_mod

  obtain ⟨habA, _, hBA_not_int, _, _, hIsol_prevA⟩ := (hSubA.2 cA idx_prevA).2
  obtain ⟨_habB, _, hBB_not_int, _, _, hIsol_prevB⟩ := (hSubB.2 cB idx_prevB).2
  change a_prevA < B_A at habA

  let M_A : ℤ := Int.floor B_A
  let K_B : ℤ := Int.floor B_B
  let M_B : ℤ := K_B - 1
  change (M_B % (PB.length : ℤ)).toNat = k_inB.val at hMB_mod
  change a_prevB - (M_B : ℝ) < s_in at ha_gapB
  have ha_gapA : a_prevA - (M_A : ℝ) < s_in := by linarith [habA, hBA_eq]
  have hKB_real : (K_B : ℝ) = (M_B : ℝ) + 1 := by
    dsimp only [M_B]
    push_cast
    ring

  let α_low : ℝ := max (0 : ℝ) (max (a_prevA - (M_A : ℝ)) (a_prevB - (M_B : ℝ)))
  have hα_low_nonneg : 0 ≤ α_low := le_max_left _ _
  have hα_low_geA : a_prevA - (M_A : ℝ) ≤ α_low :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hα_low_geB : a_prevB - (M_B : ℝ) ≤ α_low :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hα_low_lt : α_low < s_in := max_lt hs_in_pos (max_lt ha_gapA ha_gapB)

  let α_0 : ℝ := (α_low + s_in) / 2
  have hα_0_gt_low : α_low < α_0 := by dsimp only [α_0]; linarith
  have hα_0_pos : 0 < α_0 := lt_of_le_of_lt hα_low_nonneg hα_0_gt_low
  have hα_0_lt_sin : α_0 < s_in := by dsimp only [α_0]; linarith
  have hα_0_lt_one : α_0 < 1 := lt_trans hα_0_lt_sin hs_in_lt

  let α_1 : ℝ := (α_0 + s_in) / 2
  have hα_1_gt_0 : α_0 < α_1 := by dsimp only [α_1]; linarith
  have hα_1_pos : 0 < α_1 := lt_trans hα_0_pos hα_1_gt_0
  have hα_1_lt_sin : α_1 < s_in := by dsimp only [α_1]; linarith
  have hα_1_lt_one : α_1 < 1 := lt_trans hα_1_lt_sin hs_in_lt

  let a_A : ℝ := (M_A : ℝ) + α_0
  let a_B : ℝ := (M_B : ℝ) + α_0
  have ha_A_gt : a_prevA < a_A := by dsimp only [a_A]; linarith
  have ha_B_gt : a_prevB < a_B := by dsimp only [a_B]; linarith
  have ha_A_lt_BA : a_A < B_A := by dsimp only [a_A]; linarith [hBA_eq]
  have ha_B_lt_BB : a_B < B_B := by dsimp only [a_B]; linarith [hBB_eq, hKB_real]
  have hfl_aA : Int.floor a_A = M_A := hFloorAdd M_A α_0 (le_of_lt hα_0_pos) hα_0_lt_one
  have hfl_aB : Int.floor a_B = M_B := hFloorAdd M_B α_0 (le_of_lt hα_0_pos) hα_0_lt_one
  have haA_not_int : ∀ z : ℤ, a_A ≠ (z : ℝ) := hNotIntAdd M_A α_0 hα_0_pos hα_0_lt_one
  have haB_not_int : ∀ z : ℤ, a_B ≠ (z : ℝ) := hNotIntAdd M_B α_0 hα_0_pos hα_0_lt_one

  let t1_A : ℝ := (M_A : ℝ) + α_1
  let t1_B : ℝ := (M_B : ℝ) + α_1
  have ht1_A_mem : t1_A ∈ Set.Ioo a_A (min B_A ((Int.floor a_A : ℝ) + 1)) := by
    rw [hfl_aA]
    refine ⟨by dsimp only [a_A, t1_A]; linarith, lt_min ?_ ?_⟩
    · dsimp only [t1_A]; linarith [hBA_eq]
    · dsimp only [t1_A]; linarith
  have ht1_B_mem : t1_B ∈ Set.Ioo a_B (min B_B ((Int.floor a_B : ℝ) + 1)) := by
    rw [hfl_aB]
    refine ⟨by dsimp only [a_B, t1_B]; linarith, lt_min ?_ ?_⟩
    · dsimp only [t1_B]; linarith [hBB_eq, hKB_real]
    · dsimp only [t1_B]; linarith

  let d_in : ℝ × ℝ := projXY V - projXY P_in
  let d_out : ℝ × ℝ := projXY P_out - projXY V
  let x_star : ℝ × ℝ := (1 - α_1) • projXY P_in + α_1 • projXY V

  have hPB_in_next :
      PB[(k_inB.val + 1) % PB.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k_inB.isLt)) = V := by
    rw [← hPB_v]
    congr 1

  have ht1_A_xy : projXY (plCurve PA t1_A) = x_star := by
    have h := hPlEval2D PA M_A k_inA α_1 (le_of_lt hα_1_pos) hα_1_lt_one hBA_mod.symm
    simpa only [t1_A, x_star, hPA_in, hPA_v] using h
  have ht1_B_xy : projXY (plCurve PB t1_B) = x_star := by
    have h := hPlEval2D PB M_B k_inB α_1 (le_of_lt hα_1_pos) hα_1_lt_one hMB_mod.symm
    simpa only [t1_B, x_star, hPB_in, hPB_in_next] using h

  have hGermMatch : rayGermColor polysB x_star (d_in.2, -d_in.1) =
      rayGermColor polysA x_star (d_in.2, -d_in.1) :=
    hGermExt α_1 ⟨hα_1_pos, hα_1_lt_sin⟩

  have hConstA := fun (t2 : ℝ)
      (ht2 : t2 ∈ Set.Ioo (max a_A (Int.floor B_A : ℝ)) B_A) =>
    subarc_right_germ_color_constancy polysA hRegA hPathA cA a_A B_A
      ha_A_lt_BA haA_not_int hBA_not_int
      (fun t ht hti => hIsol_prevA t ⟨lt_trans ha_A_gt ht.1, ht.2⟩ hti)
      t1_A t2 k_inA k_inA ht1_A_mem ht2
      (by rw [hfl_aA]; exact hBA_mod.symm) hBA_mod.symm

  have hConstB := fun (t2 : ℝ)
      (ht2 : t2 ∈ Set.Ioo (max a_B (Int.floor B_B : ℝ)) B_B) =>
    subarc_right_germ_color_constancy polysB hRegB hPathB cB a_B B_B
      ha_B_lt_BB haB_not_int hBB_not_int
      (fun t ht hti => hIsol_prevB t ⟨lt_trans ha_B_gt ht.1, ht.2⟩ hti)
      t1_B t2 k_inB k_vB ht1_B_mem ht2
      (by rw [hfl_aB]; exact hMB_mod.symm) hBB_mod.symm

  change (List.range 4).map (colFn polysB crB) = (List.range 4).map (colFn polysA crA)
  apply hCB1Block (colFn polysA crA) (colFn polysB crB) crA.isPos crB.isPos hAltA hAltB

  rcases hStrands with ⟨hcUA, hkUA_eq, hsUA_eq, hcUB, hkUB_eq, hsUB_eq⟩ |
      ⟨hcOA, hkOA_eq, hsOA_eq, hcOB, hkOB_eq, hsOB_eq⟩
  · 
    left
    have hduA_eq : crA.du = d_in := by
      have hiUA_fin : iU_A = cA := Fin.ext (hiU_A.trans hcUA)
      cases hiUA_fin
      have hkUA_fin : kU_A = k_inA := Fin.ext (hkU_A.trans hkUA_eq)
      cases hkUA_fin
      change crA.du =
        projXY (PA[(k_inA.val + 1) % PA.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k_inA.isLt))) -
          projXY (PA[k_inA.val]'k_inA.isLt) at hduA
      rw [hPA_in, hPA_v] at hduA
      exact hduA
    have hptUA_eq : crA.pt = (1 - s_in) • projXY P_in + s_in • projXY V := by
      have hiUA_fin : iU_A = cA := Fin.ext (hiU_A.trans hcUA)
      cases hiUA_fin
      have hkUA_fin : kU_A = k_inA := Fin.ext (hkU_A.trans hkUA_eq)
      cases hkUA_fin
      change crA.pt =
        (1 - crA.sU) • projXY (PA[k_inA.val]'k_inA.isLt) +
          crA.sU • projXY (PA[(k_inA.val + 1) % PA.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k_inA.isLt))) at hptUA
      rw [hsUA_eq, hPA_in, hPA_v] at hptUA
      exact hptUA

    have hduB_eq : crB.du = d_out := by
      have hiUB_fin : iU_B = cB := Fin.ext (hiU_B.trans hcUB)
      cases hiUB_fin
      have hkUB_fin : kU_B = k_vB := Fin.ext (hkU_B.trans hkUB_eq)
      cases hkUB_fin
      change crB.du =
        projXY (PB[(k_vB.val + 1) % PB.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k_vB.isLt))) -
          projXY (PB[k_vB.val]'k_vB.isLt) at hduB
      rw [hPB_v, hPB_out] at hduB
      exact hduB
    have hptUB_eq : crB.pt = (1 - s_out) • projXY V + s_out • projXY P_out := by
      have hiUB_fin : iU_B = cB := Fin.ext (hiU_B.trans hcUB)
      cases hiUB_fin
      have hkUB_fin : kU_B = k_vB := Fin.ext (hkU_B.trans hkUB_eq)
      cases hkUB_fin
      change crB.pt =
        (1 - crB.sU) • projXY (PB[k_vB.val]'k_vB.isLt) +
          crB.sU • projXY (PB[(k_vB.val + 1) % PB.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k_vB.isLt))) at hptUB
      rw [hsUB_eq, hPB_v, hPB_out] at hptUB
      exact hptUB

    let τ1 : ℝ := min τ_UA (s_in - α_0) / 2
    have hτ1_pos : 0 < τ1 := by
      dsimp only [τ1]
      have : 0 < min τ_UA (s_in - α_0) := lt_min hτ_UA (by linarith)
      linarith
    have hτ1_lt_τUA : τ1 < τ_UA := by
      have : min τ_UA (s_in - α_0) ≤ τ_UA := min_le_left _ _
      dsimp only [τ1]; linarith
    have hτ1_lt_gap : τ1 < s_in - α_0 := by
      have : min τ_UA (s_in - α_0) ≤ s_in - α_0 := min_le_right _ _
      dsimp only [τ1]; linarith

    let t2_A : ℝ := (M_A : ℝ) + (s_in - τ1)
    have ht2_A_mem : t2_A ∈ Set.Ioo (max a_A (Int.floor B_A : ℝ)) B_A := by
      refine ⟨max_lt ?_ ?_, ?_⟩
      · dsimp only [a_A, t2_A]; linarith
      · change (M_A : ℝ) < t2_A; dsimp only [t2_A]; linarith
      · dsimp only [t2_A]; linarith [hBA_eq]
    have ht2_A_xy : projXY (plCurve PA t2_A) = crA.pt - τ1 • d_in := by
      have h := hPlEval2D PA M_A k_inA (s_in - τ1) (by linarith) (by linarith) hBA_mod.symm
      rw [hPA_in, hPA_v, hRaySub, ← hptUA_eq] at h
      exact h
    have hEqA : rayGermColor polysA x_star (d_in.2, -d_in.1) = colFn polysA crA 0 := by
      have hc := hConstA t2_A ht2_A_mem
      dsimp only at hc
      rw [ht1_A_xy, ht2_A_xy, hPA_in, hPA_v] at hc
      change rayGermColor polysA x_star (d_in.2, -d_in.1) =
        rayGermColor polysA (crA.pt - τ1 • d_in) (d_in.2, -d_in.1) at hc
      have hmid : rayGermColor polysA (crA.pt - τ1 • d_in) (d_in.2, -d_in.1) =
          rayGermColor polysA (crA.pt - τ1 • crA.du) (crA.du.2, -crA.du.1) := by
        rw [hduA_eq]
      exact hc.trans (hmid.trans (hInUA τ1 ⟨hτ1_pos, hτ1_lt_τUA⟩))

    let τ2 : ℝ := min τ_UB s_out / 2
    have hτ2_pos : 0 < τ2 := by
      dsimp only [τ2]
      have : 0 < min τ_UB s_out := lt_min hτ_UB hs_out_pos
      linarith
    have hτ2_lt_τUB : τ2 < τ_UB := by
      have : min τ_UB s_out ≤ τ_UB := min_le_left _ _
      dsimp only [τ2]; linarith
    have hτ2_lt_sout : τ2 < s_out := by
      have : min τ_UB s_out ≤ s_out := min_le_right _ _
      dsimp only [τ2]; linarith

    let t2_B : ℝ := (K_B : ℝ) + (s_out - τ2)
    have ht2_B_mem : t2_B ∈ Set.Ioo (max a_B (Int.floor B_B : ℝ)) B_B := by
      refine ⟨max_lt ?_ ?_, ?_⟩
      · dsimp only [a_B, t2_B]; linarith [hKB_real]
      · change (K_B : ℝ) < t2_B; dsimp only [t2_B]; linarith
      · dsimp only [t2_B]; linarith [hBB_eq]
    have ht2_B_xy : projXY (plCurve PB t2_B) = crB.pt - τ2 • d_out := by
      have h := hPlEval2D PB K_B k_vB (s_out - τ2) (by linarith) (by linarith) hBB_mod.symm
      rw [hPB_v, hPB_out, hRaySub, ← hptUB_eq] at h
      exact h
    have hEqB : rayGermColor polysB x_star (d_in.2, -d_in.1) = colFn polysB crB 0 := by
      have hc := hConstB t2_B ht2_B_mem
      dsimp only at hc
      rw [ht1_B_xy, ht2_B_xy, hPB_in, hPB_in_next, hPB_v, hPB_out] at hc
      change rayGermColor polysB x_star (d_in.2, -d_in.1) =
        rayGermColor polysB (crB.pt - τ2 • d_out) (d_out.2, -d_out.1) at hc
      have hmid : rayGermColor polysB (crB.pt - τ2 • d_out) (d_out.2, -d_out.1) =
          rayGermColor polysB (crB.pt - τ2 • crB.du) (crB.du.2, -crB.du.1) := by
        rw [hduB_eq]
      exact hc.trans (hmid.trans (hInUB τ2 ⟨hτ2_pos, hτ2_lt_τUB⟩))

    exact hEqB.symm.trans (hGermMatch.trans hEqA)

  · 
    right
    have hdoA_eq : crA.doVec = d_in := by
      have hiOA_fin : iO_A = cA := Fin.ext (hiO_A.trans hcOA)
      cases hiOA_fin
      have hkOA_fin : kO_A = k_inA := Fin.ext (hkO_A.trans hkOA_eq)
      cases hkOA_fin
      change crA.doVec =
        projXY (PA[(k_inA.val + 1) % PA.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k_inA.isLt))) -
          projXY (PA[k_inA.val]'k_inA.isLt) at hdoA
      rw [hPA_in, hPA_v] at hdoA
      exact hdoA
    have hptOA_eq : crA.pt = (1 - s_in) • projXY P_in + s_in • projXY V := by
      have hiOA_fin : iO_A = cA := Fin.ext (hiO_A.trans hcOA)
      cases hiOA_fin
      have hkOA_fin : kO_A = k_inA := Fin.ext (hkO_A.trans hkOA_eq)
      cases hkOA_fin
      change crA.pt =
        (1 - crA.sO) • projXY (PA[k_inA.val]'k_inA.isLt) +
          crA.sO • projXY (PA[(k_inA.val + 1) % PA.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k_inA.isLt))) at hptOA
      rw [hsOA_eq, hPA_in, hPA_v] at hptOA
      exact hptOA

    have hdoB_eq : crB.doVec = d_out := by
      have hiOB_fin : iO_B = cB := Fin.ext (hiO_B.trans hcOB)
      cases hiOB_fin
      have hkOB_fin : kO_B = k_vB := Fin.ext (hkO_B.trans hkOB_eq)
      cases hkOB_fin
      change crB.doVec =
        projXY (PB[(k_vB.val + 1) % PB.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k_vB.isLt))) -
          projXY (PB[k_vB.val]'k_vB.isLt) at hdoB
      rw [hPB_v, hPB_out] at hdoB
      exact hdoB
    have hptOB_eq : crB.pt = (1 - s_out) • projXY V + s_out • projXY P_out := by
      have hiOB_fin : iO_B = cB := Fin.ext (hiO_B.trans hcOB)
      cases hiOB_fin
      have hkOB_fin : kO_B = k_vB := Fin.ext (hkO_B.trans hkOB_eq)
      cases hkOB_fin
      change crB.pt =
        (1 - crB.sO) • projXY (PB[k_vB.val]'k_vB.isLt) +
          crB.sO • projXY (PB[(k_vB.val + 1) % PB.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k_vB.isLt))) at hptOB
      rw [hsOB_eq, hPB_v, hPB_out] at hptOB
      exact hptOB

    let τ1 : ℝ := min τ_OA (s_in - α_0) / 2
    have hτ1_pos : 0 < τ1 := by
      dsimp only [τ1]
      have : 0 < min τ_OA (s_in - α_0) := lt_min hτ_OA (by linarith)
      linarith
    have hτ1_lt_τOA : τ1 < τ_OA := by
      have : min τ_OA (s_in - α_0) ≤ τ_OA := min_le_left _ _
      dsimp only [τ1]; linarith
    have hτ1_lt_gap : τ1 < s_in - α_0 := by
      have : min τ_OA (s_in - α_0) ≤ s_in - α_0 := min_le_right _ _
      dsimp only [τ1]; linarith

    let t2_A : ℝ := (M_A : ℝ) + (s_in - τ1)
    have ht2_A_mem : t2_A ∈ Set.Ioo (max a_A (Int.floor B_A : ℝ)) B_A := by
      refine ⟨max_lt ?_ ?_, ?_⟩
      · dsimp only [a_A, t2_A]; linarith
      · change (M_A : ℝ) < t2_A; dsimp only [t2_A]; linarith
      · dsimp only [t2_A]; linarith [hBA_eq]
    have ht2_A_xy : projXY (plCurve PA t2_A) = crA.pt - τ1 • d_in := by
      have h := hPlEval2D PA M_A k_inA (s_in - τ1) (by linarith) (by linarith) hBA_mod.symm
      rw [hPA_in, hPA_v, hRaySub, ← hptOA_eq] at h
      exact h
    have hEqA : rayGermColor polysA x_star (d_in.2, -d_in.1) =
        colFn polysA crA (if crA.isPos then 3 else 1) := by
      have hc := hConstA t2_A ht2_A_mem
      dsimp only at hc
      rw [ht1_A_xy, ht2_A_xy, hPA_in, hPA_v] at hc
      change rayGermColor polysA x_star (d_in.2, -d_in.1) =
        rayGermColor polysA (crA.pt - τ1 • d_in) (d_in.2, -d_in.1) at hc
      have hmid : rayGermColor polysA (crA.pt - τ1 • d_in) (d_in.2, -d_in.1) =
          rayGermColor polysA (crA.pt - τ1 • crA.doVec) (crA.doVec.2, -crA.doVec.1) := by
        rw [hdoA_eq]
      exact hc.trans (hmid.trans (hInOA τ1 ⟨hτ1_pos, hτ1_lt_τOA⟩))

    let τ2 : ℝ := min τ_OB s_out / 2
    have hτ2_pos : 0 < τ2 := by
      dsimp only [τ2]
      have : 0 < min τ_OB s_out := lt_min hτ_OB hs_out_pos
      linarith
    have hτ2_lt_τOB : τ2 < τ_OB := by
      have : min τ_OB s_out ≤ τ_OB := min_le_left _ _
      dsimp only [τ2]; linarith
    have hτ2_lt_sout : τ2 < s_out := by
      have : min τ_OB s_out ≤ s_out := min_le_right _ _
      dsimp only [τ2]; linarith

    let t2_B : ℝ := (K_B : ℝ) + (s_out - τ2)
    have ht2_B_mem : t2_B ∈ Set.Ioo (max a_B (Int.floor B_B : ℝ)) B_B := by
      refine ⟨max_lt ?_ ?_, ?_⟩
      · dsimp only [a_B, t2_B]; linarith [hKB_real]
      · change (K_B : ℝ) < t2_B; dsimp only [t2_B]; linarith
      · dsimp only [t2_B]; linarith [hBB_eq]
    have ht2_B_xy : projXY (plCurve PB t2_B) = crB.pt - τ2 • d_out := by
      have h := hPlEval2D PB K_B k_vB (s_out - τ2) (by linarith) (by linarith) hBB_mod.symm
      rw [hPB_v, hPB_out, hRaySub, ← hptOB_eq] at h
      exact h
    have hEqB : rayGermColor polysB x_star (d_in.2, -d_in.1) =
        colFn polysB crB (if crB.isPos then 3 else 1) := by
      have hc := hConstB t2_B ht2_B_mem
      dsimp only at hc
      rw [ht1_B_xy, ht2_B_xy, hPB_in, hPB_in_next, hPB_v, hPB_out] at hc
      change rayGermColor polysB x_star (d_in.2, -d_in.1) =
        rayGermColor polysB (crB.pt - τ2 • d_out) (d_out.2, -d_out.1) at hc
      have hmid : rayGermColor polysB (crB.pt - τ2 • d_out) (d_out.2, -d_out.1) =
          rayGermColor polysB (crB.pt - τ2 • crB.doVec) (crB.doVec.2, -crB.doVec.1) := by
        rw [hdoB_eq]
      exact hc.trans (hmid.trans (hInOB τ2 ⟨hτ2_pos, hτ2_lt_τOB⟩))

    exact hEqB.symm.trans (hGermMatch.trans hEqA)


theorem single_corner_slide_cyclic_event_rot (numComps : ℕ) (crs₁ crs₂ : List RawPolyCrossing)
    (i_val m c_v N₁ N₂ k_v : ℕ) (s_in s_out u₁ u₂ : ℝ) (k_tri₂ : ℕ) (branch1 : Bool)
    (h_cr : crs₂.length = crs₁.length) (σ_cr : Equiv.Perm (Fin crs₁.length))
    (r_loc₁ : Fin crs₁.length) (r_loc₂ : Fin crs₂.length) :
    let k_in := (k_v + N₁ - 1) % N₁
    let k_in' := shiftTriEdge i_val m c_v k_in
    let k_v' := shiftTriEdge i_val m c_v k_v
    let k_cor₁ := if branch1 then k_in else k_v
    let s_cor₁ := if branch1 then s_in else s_out
    let k_cor₂ := if branch1 then k_v' else k_in'
    let s_cor₂ := if branch1 then s_out else s_in
    let cr_loc₁ := crs₁[r_loc₁.val]'r_loc₁.isLt
    let cr_loc₂ := crs₂[r_loc₂.val]'r_loc₂.isLt
    i_val < numComps → c_v < numComps → 1 ≤ m → 3 ≤ N₁ → k_v < N₁ →
    (c_v, k_in) ≠ (i_val, m - 1) → (c_v, k_in) ≠ (i_val, m) → (c_v, k_in) ≠ (i_val, m + 1) →
    (c_v, k_v) ≠ (i_val, m - 1) → (c_v, k_v) ≠ (i_val, m) → (c_v, k_v) ≠ (i_val, m + 1) →
    N₂ = (if c_v = i_val then N₁ + 1 else N₁) →
    (c_v = i_val → m + 2 ≤ N₁) →
    0 < s_in → s_in < 1 → 0 < s_out → s_out < 1 →
    0 < u₁ → u₁ < 1 → 0 < u₂ → u₂ < 1 →
    (k_tri₂ = m ∨ k_tri₂ = m + 1) →
    (∀ cr ∈ crs₁, 0 < cr.sU ∧ cr.sU < 1 ∧ 0 < cr.sO ∧ cr.sO < 1 ∧
      (cr.cU = c_v → cr.kU < N₁) ∧ (cr.cO = c_v → cr.kO < N₁)) →
    (∀ c < numComps,
      List.Pairwise (fun e₁ e₂ => e₁.1 < e₂.1) (compCrossingEvents crs₁ c) ∧
      List.Pairwise (fun e₁ e₂ => e₁.1 < e₂.1) (compCrossingEvents crs₂ c)) →
    σ_cr ⟨r_loc₂.val, Nat.lt_of_lt_of_eq r_loc₂.isLt h_cr⟩ = r_loc₁ →
    cr_loc₂.isPos = cr_loc₁.isPos →
    (((cr_loc₁.cU, cr_loc₁.kU, cr_loc₁.sU) = (c_v, k_cor₁, s_cor₁) ∧
      (cr_loc₁.cO, cr_loc₁.kO, cr_loc₁.sO) = (i_val, m, u₁) ∧
      (cr_loc₂.cU, cr_loc₂.kU, cr_loc₂.sU) = (c_v, k_cor₂, s_cor₂) ∧
      (cr_loc₂.cO, cr_loc₂.kO, cr_loc₂.sO) = (i_val, k_tri₂, u₂)) ∨
     ((cr_loc₁.cU, cr_loc₁.kU, cr_loc₁.sU) = (i_val, m, u₁) ∧
      (cr_loc₁.cO, cr_loc₁.kO, cr_loc₁.sO) = (c_v, k_cor₁, s_cor₁) ∧
      (cr_loc₂.cU, cr_loc₂.kU, cr_loc₂.sU) = (i_val, k_tri₂, u₂) ∧
      (cr_loc₂.cO, cr_loc₂.kO, cr_loc₂.sO) = (c_v, k_cor₂, s_cor₂))) →
    (∀ r₂ : Fin crs₁.length, r₂.val ≠ r_loc₂.val →
      let cr₂ := crs₂[r₂.val]'(Nat.lt_of_lt_of_eq r₂.isLt h_cr.symm)
      let cr₁ := crs₁[(σ_cr r₂).val]'(σ_cr r₂).isLt
      (cr₁.cU, cr₁.kU) ≠ (i_val, m) ∧ (cr₁.cO, cr₁.kO) ≠ (i_val, m) ∧
      cr₂ = { cr₁ with kU := shiftTriEdge i_val m cr₁.cU cr₁.kU,
                       kO := shiftTriEdge i_val m cr₁.cO cr₁.kO } ∧
      (cr₁.cU = c_v ∧ cr₁.kU = k_in → cr₁.sU < s_in) ∧
      (cr₁.cO = c_v ∧ cr₁.kO = k_in → cr₁.sO < s_in) ∧
      (cr₁.cU = c_v ∧ cr₁.kU = k_v → s_out < cr₁.sU) ∧
      (cr₁.cO = c_v ∧ cr₁.kO = k_v → s_out < cr₁.sO)) →
    ∀ c < numComps,
      let evs₁ := compCrossingEvents crs₁ c
      let evs₂ := compCrossingEvents crs₂ c
      ∃ rot ≤ evs₁.length,
        evs₂.map (fun ev =>
          (if hr : ev.2.1 < crs₁.length then (σ_cr ⟨ev.2.1, hr⟩).val else ev.2.1,
           ev.2.2.1, ev.2.2.2)) =
        let ports₁ := evs₁.map (fun ev => (ev.2.1, ev.2.2.1, ev.2.2.2))
        ports₁.drop rot ++ ports₁.take rot :=
by
  intro k_in k_in' k_v' k_cor₁ s_cor₁ k_cor₂ s_cor₂ cr_loc₁ cr_loc₂
    _hi_val _hc_v hm hN₁ hk_v h_in_m1 h_in_m h_in_p1 _h_v_m1 h_v_m _h_v_p1
    hN₂ hm_N₁ hs_in0 hs_in1 hs_out0 hs_out1 hu₁0 hu₁1 hu₂0 hu₂1 hk_tri₂
    hCrs₁ hSort hσ_loc hisPos_loc hStrands hExt c hc evs₁ evs₂
  dsimp only

  
  
  
  have cdecide_true : ∀ {P : Prop} (h : P), @decide P (Classical.propDecidable P) = true := by
    intro P h
    exact @decide_eq_true P (Classical.propDecidable P) h

  have cdecide_false : ∀ {P : Prop} (h : ¬ P), @decide P (Classical.propDecidable P) = false := by
    intro P h
    exact @decide_eq_false P (Classical.propDecidable P) h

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

  have hEqOfLtPerm : ∀ {xs ys : List (ℝ × ℕ × ℕ × ℕ)},
      xs.Perm ys →
      xs.Pairwise (fun a b => a.1 < b.1) →
      ys.Pairwise (fun a b => a.1 < b.1) →
      xs = ys := by
    intro xs ys hp hxs hys
    exact hp.eq_of_pairwise (fun a b _ _ hab hba => False.elim (lt_asymm hab hba)) hxs hys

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
        exact hmono y List.mem_cons_self b (List.mem_cons_of_mem y hb) (hy_tl b hb)

  have nat_add_frac_eq : ∀ {k₁ k₂ : ℕ} {s₁ s₂ : ℝ},
      0 < s₁ → s₁ < 1 → 0 < s₂ → s₂ < 1 →
      (k₁ : ℝ) + s₁ = (k₂ : ℝ) + s₂ → k₁ = k₂ ∧ s₁ = s₂ := by
    intro k₁ k₂ s₁ s₂ hs₁0 hs₁1 hs₂0 hs₂1 heq
    have hk_eq : k₁ = k₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : k₁ + 1 ≤ k₂ := hlt
        have hle : ((k₁ + 1 : ℕ) : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast h1
        push_cast at hle
        linarith
      · have h1 : k₂ + 1 ≤ k₁ := hgt
        have hle : ((k₂ + 1 : ℕ) : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast h1
        push_cast at hle
        linarith
    subst hk_eq
    exact ⟨rfl, by linarith⟩

  have shiftTriEdge_strictMono : ∀ (c₀ k₁ k₂ : ℕ),
      k₁ < k₂ → shiftTriEdge i_val m c₀ k₁ < shiftTriEdge i_val m c₀ k₂ := by
    intro c₀ k₁ k₂ hlt
    simp only [shiftTriEdge]
    split_ifs <;> omega

  have hs_cor₁ : 0 < s_cor₁ ∧ s_cor₁ < 1 := by
    dsimp only [s_cor₁]
    cases branch1 <;> simp [hs_in0, hs_in1, hs_out0, hs_out1]

  have hs_cor₂ : 0 < s_cor₂ ∧ s_cor₂ < 1 := by
    dsimp only [s_cor₂]
    cases branch1 <;> simp [hs_in0, hs_in1, hs_out0, hs_out1]

  have h_cor₁_ne_m : (c_v, k_cor₁) ≠ (i_val, m) := by
    dsimp only [k_cor₁]
    cases branch1
    · simpa using h_v_m
    · simpa using h_in_m

  
  
  
  let n_cr := crs₁.length
  let emitEv (cr : RawPolyCrossing) (c₀ r_idx : ℕ) : List (ℝ × ℕ × ℕ × ℕ) :=
    (if cr.cU == c₀ then [((cr.kU : ℝ) + cr.sU, r_idx, 0, 2)] else []) ++
    (if cr.cO == c₀ then
      [((cr.kO : ℝ) + cr.sO, r_idx,
        if cr.isPos then 3 else 1,
        if cr.isPos then 1 else 3)]
     else [])

  let mapEvIdx : (ℝ × ℕ × ℕ × ℕ) → (ℝ × ℕ × ℕ × ℕ) := fun ev =>
    (ev.1, if hr : ev.2.1 < n_cr then (σ_cr ⟨ev.2.1, hr⟩).val else ev.2.1, ev.2.2.1, ev.2.2.2)

  let τ_c : ℝ → ℝ := fun t =>
    if @decide (c = c_v ∧ t = (k_cor₁ : ℝ) + s_cor₁) (Classical.propDecidable _) then
      (k_cor₂ : ℝ) + s_cor₂
    else if @decide (c = i_val ∧ (m : ℝ) < t ∧ t < (m : ℝ) + 1) (Classical.propDecidable _) then
      (k_tri₂ : ℝ) + u₂
    else if @decide (c = i_val ∧ (m : ℝ) + 1 < t) (Classical.propDecidable _) then
      t + 1
    else t

  let shiftEv : (ℝ × ℕ × ℕ × ℕ) → (ℝ × ℕ × ℕ × ℕ) := fun e => (τ_c e.1, e.2)

  have hTauCor : c = c_v → τ_c ((k_cor₁ : ℝ) + s_cor₁) = (k_cor₂ : ℝ) + s_cor₂ := by
    intro hcv
    dsimp only [τ_c]
    rw [cdecide_true ⟨hcv, rfl⟩]
    simp

  have hTauTri : c = i_val →
      ¬ (c = c_v ∧ (m : ℝ) + u₁ = (k_cor₁ : ℝ) + s_cor₁) ∧
      τ_c ((m : ℝ) + u₁) = (k_tri₂ : ℝ) + u₂ := by
    intro hci
    have hnot_cor : ¬ (c = c_v ∧ (m : ℝ) + u₁ = (k_cor₁ : ℝ) + s_cor₁) := by
      rintro ⟨hcv, heq⟩
      obtain ⟨hk_eq, _⟩ := nat_add_frac_eq hu₁0 hu₁1 hs_cor₁.1 hs_cor₁.2 heq
      exact h_cor₁_ne_m (Prod.ext (hcv.symm.trans hci) hk_eq.symm)
    have h_mid : c = i_val ∧ (m : ℝ) < (m : ℝ) + u₁ ∧ (m : ℝ) + u₁ < (m : ℝ) + 1 :=
      ⟨hci, by linarith, by linarith⟩
    refine ⟨hnot_cor, ?_⟩
    dsimp only [τ_c]
    rw [cdecide_false hnot_cor, cdecide_true h_mid]
    simp

  have hTauExt : ∀ (k : ℕ) (s : ℝ),
      0 < s → s < 1 →
      (c, k) ≠ (i_val, m) →
      (c = c_v ∧ k = k_in → s < s_in) →
      (c = c_v ∧ k = k_v → s_out < s) →
      ¬ (c = c_v ∧ (k : ℝ) + s = (k_cor₁ : ℝ) + s_cor₁) ∧
      τ_c ((k : ℝ) + s) = ((shiftTriEdge i_val m c k : ℕ) : ℝ) + s := by
    intro k s hs0 hs1 hne_m h_lt_in h_gt_out
    have hnot_cor : ¬ (c = c_v ∧ (k : ℝ) + s = (k_cor₁ : ℝ) + s_cor₁) := by
      rintro ⟨hcv, heq⟩
      obtain ⟨hk_eq, hs_eq⟩ := nat_add_frac_eq hs0 hs1 hs_cor₁.1 hs_cor₁.2 heq
      cases branch1
      · dsimp only [k_cor₁, s_cor₁] at hk_eq hs_eq
        simp only [Bool.false_eq_true, ↓reduceIte] at hk_eq hs_eq
        have := h_gt_out ⟨hcv, hk_eq⟩
        linarith
      · dsimp only [k_cor₁, s_cor₁] at hk_eq hs_eq
        simp only [↓reduceIte] at hk_eq hs_eq
        have := h_lt_in ⟨hcv, hk_eq⟩
        linarith
    refine ⟨hnot_cor, ?_⟩
    dsimp only [τ_c]
    rw [cdecide_false hnot_cor]
    by_cases hci : c = i_val
    · have hk_ne_m : k ≠ m := fun hkm => hne_m (Prod.ext hci hkm)
      rcases lt_or_gt_of_ne hk_ne_m with hlt | hgt
      · have h1 : k + 1 ≤ m := hlt
        have h1R : ((k + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast h1
        push_cast at h1R
        have hnot_mid : ¬ (c = i_val ∧ (m : ℝ) < (k : ℝ) + s ∧ (k : ℝ) + s < (m : ℝ) + 1) := by
          rintro ⟨_, hm_lt, _⟩; linarith
        have hnot_hi : ¬ (c = i_val ∧ (m : ℝ) + 1 < (k : ℝ) + s) := by
          rintro ⟨_, hm1_lt⟩; linarith
        rw [cdecide_false hnot_mid, cdecide_false hnot_hi]
        have hsh : shiftTriEdge i_val m c k = k := by
          simp only [shiftTriEdge]
          split_ifs <;> omega
        simp [hsh]
      · have h1 : m + 1 ≤ k := hgt
        have h1R : ((m + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast h1
        push_cast at h1R
        have hnot_mid : ¬ (c = i_val ∧ (m : ℝ) < (k : ℝ) + s ∧ (k : ℝ) + s < (m : ℝ) + 1) := by
          rintro ⟨_, _, h_lt_m1⟩; linarith
        have h_hi : c = i_val ∧ (m : ℝ) + 1 < (k : ℝ) + s := ⟨hci, by linarith⟩
        rw [cdecide_false hnot_mid, cdecide_true h_hi]
        have hsh : shiftTriEdge i_val m c k = k + 1 := by
          simp only [shiftTriEdge, hci, hgt, and_self, ↓reduceIte]
        simp only [Bool.false_eq_true, ↓reduceIte, hsh]
        push_cast
        ring
    · have hnot_mid : ¬ (c = i_val ∧ (m : ℝ) < (k : ℝ) + s ∧ (k : ℝ) + s < (m : ℝ) + 1) :=
        fun h => hci h.1
      have hnot_hi : ¬ (c = i_val ∧ (m : ℝ) + 1 < (k : ℝ) + s) :=
        fun h => hci h.1
      rw [cdecide_false hnot_mid, cdecide_false hnot_hi]
      have hsh : shiftTriEdge i_val m c k = k := by
        simp [shiftTriEdge, hci]
      simp [hsh]

  have hEmitShift : ∀ r₂ : Fin n_cr,
      (emitEv (crs₂[r₂.val]'(Nat.lt_of_lt_of_eq r₂.isLt h_cr.symm)) c r₂.val).map mapEvIdx =
        (emitEv (crs₁[(σ_cr r₂).val]'(σ_cr r₂).isLt) c (σ_cr r₂).val).map shiftEv := by
    intro r₂
    by_cases hr₂ : r₂.val = r_loc₂.val
    · have hr₂_fin : r₂ = ⟨r_loc₂.val, Nat.lt_of_lt_of_eq r_loc₂.isLt h_cr⟩ := Fin.ext hr₂
      have hσ_r₂ : σ_cr r₂ = r_loc₁ := by rw [hr₂_fin]; exact hσ_loc
      have hcr₂_eq : crs₂[r₂.val]'(Nat.lt_of_lt_of_eq r₂.isLt h_cr.symm) = cr_loc₂ := by
        dsimp only [cr_loc₂]; congr 1
      have hcr₁_eq : crs₁[(σ_cr r₂).val]'(σ_cr r₂).isLt = cr_loc₁ := by
        dsimp only [cr_loc₁]; congr 1; exact congrArg Fin.val hσ_r₂
      rw [hcr₂_eq, hcr₁_eq]
      dsimp only [emitEv]
      rw [List.map_append, List.map_append, hisPos_loc]
      rcases hStrands with ⟨hU1, hO1, hU2, hO2⟩ | ⟨hU1, hO1, hU2, hO2⟩
      · have hcU1 := (Prod.mk.inj hU1).1
        have hkU1 := (Prod.mk.inj (Prod.mk.inj hU1).2).1
        have hsU1 := (Prod.mk.inj (Prod.mk.inj hU1).2).2
        have hcO1 := (Prod.mk.inj hO1).1
        have hkO1 := (Prod.mk.inj (Prod.mk.inj hO1).2).1
        have hsO1 := (Prod.mk.inj (Prod.mk.inj hO1).2).2
        have hcU2 := (Prod.mk.inj hU2).1
        have hkU2 := (Prod.mk.inj (Prod.mk.inj hU2).2).1
        have hsU2 := (Prod.mk.inj (Prod.mk.inj hU2).2).2
        have hcO2 := (Prod.mk.inj hO2).1
        have hkO2 := (Prod.mk.inj (Prod.mk.inj hO2).2).1
        have hsO2 := (Prod.mk.inj (Prod.mk.inj hO2).2).2
        rw [hcU1, hkU1, hsU1, hcO1, hkO1, hsO1, hcU2, hkU2, hsU2, hcO2, hkO2, hsO2]
        congr 1
        · by_cases hcv : c_v = c
          · have hb : (c_v == c) = true := beq_iff_eq.mpr hcv
            simp only [hb, ↓reduceIte, List.map_cons, List.map_nil, mapEvIdx, shiftEv,
              r₂.isLt, ↓reduceDIte, Fin.eta, hσ_r₂, hTauCor hcv.symm]
          · have hb : (c_v == c) = false := beq_eq_false_iff_ne.mpr hcv
            simp only [hb, Bool.false_eq_true, ↓reduceIte, List.map_nil]
        · by_cases hci : i_val = c
          · have hb : (i_val == c) = true := beq_iff_eq.mpr hci
            simp only [hb, ↓reduceIte, List.map_cons, List.map_nil, mapEvIdx, shiftEv,
              r₂.isLt, ↓reduceDIte, Fin.eta, hσ_r₂, (hTauTri hci.symm).2]
          · have hb : (i_val == c) = false := beq_eq_false_iff_ne.mpr hci
            simp only [hb, Bool.false_eq_true, ↓reduceIte, List.map_nil]
      · have hcU1 := (Prod.mk.inj hU1).1
        have hkU1 := (Prod.mk.inj (Prod.mk.inj hU1).2).1
        have hsU1 := (Prod.mk.inj (Prod.mk.inj hU1).2).2
        have hcO1 := (Prod.mk.inj hO1).1
        have hkO1 := (Prod.mk.inj (Prod.mk.inj hO1).2).1
        have hsO1 := (Prod.mk.inj (Prod.mk.inj hO1).2).2
        have hcU2 := (Prod.mk.inj hU2).1
        have hkU2 := (Prod.mk.inj (Prod.mk.inj hU2).2).1
        have hsU2 := (Prod.mk.inj (Prod.mk.inj hU2).2).2
        have hcO2 := (Prod.mk.inj hO2).1
        have hkO2 := (Prod.mk.inj (Prod.mk.inj hO2).2).1
        have hsO2 := (Prod.mk.inj (Prod.mk.inj hO2).2).2
        rw [hcU1, hkU1, hsU1, hcO1, hkO1, hsO1, hcU2, hkU2, hsU2, hcO2, hkO2, hsO2]
        congr 1
        · by_cases hci : i_val = c
          · have hb : (i_val == c) = true := beq_iff_eq.mpr hci
            simp only [hb, ↓reduceIte, List.map_cons, List.map_nil, mapEvIdx, shiftEv,
              r₂.isLt, ↓reduceDIte, Fin.eta, hσ_r₂, (hTauTri hci.symm).2]
          · have hb : (i_val == c) = false := beq_eq_false_iff_ne.mpr hci
            simp only [hb, Bool.false_eq_true, ↓reduceIte, List.map_nil]
        · by_cases hcv : c_v = c
          · have hb : (c_v == c) = true := beq_iff_eq.mpr hcv
            simp only [hb, ↓reduceIte, List.map_cons, List.map_nil, mapEvIdx, shiftEv,
              r₂.isLt, ↓reduceDIte, Fin.eta, hσ_r₂, hTauCor hcv.symm]
          · have hb : (c_v == c) = false := beq_eq_false_iff_ne.mpr hcv
            simp only [hb, Bool.false_eq_true, ↓reduceIte, List.map_nil]
    · obtain ⟨hneU, hneO, hcr₂_eq, hU_in, hO_in, hU_v, hO_v⟩ := hExt r₂ hr₂
      set r₁ := σ_cr r₂
      set cr₁ := crs₁[r₁.val]'r₁.isLt
      obtain ⟨hsU0, hsU1, hsO0, hsO1, _, _⟩ := hCrs₁ cr₁ (List.getElem_mem r₁.isLt)
      rw [hcr₂_eq]
      dsimp only [emitEv]
      rw [List.map_append, List.map_append]
      congr 1
      · by_cases hcU_eq : cr₁.cU = c
        · have htau := (hTauExt cr₁.kU cr₁.sU hsU0 hsU1 (hcU_eq ▸ hneU)
            (fun h => hU_in ⟨hcU_eq.trans h.1, h.2⟩)
            (fun h => hU_v ⟨hcU_eq.trans h.1, h.2⟩)).2
          simp only [hcU_eq, beq_self_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
            mapEvIdx, shiftEv, r₂.isLt, ↓reduceDIte, Fin.eta, htau, r₁]
        · have hcU : (cr₁.cU == c) = false := beq_eq_false_iff_ne.mpr hcU_eq
          simp only [hcU, Bool.false_eq_true, ↓reduceIte, List.map_nil]
      · by_cases hcO_eq : cr₁.cO = c
        · have htau := (hTauExt cr₁.kO cr₁.sO hsO0 hsO1 (hcO_eq ▸ hneO)
            (fun h => hO_in ⟨hcO_eq.trans h.1, h.2⟩)
            (fun h => hO_v ⟨hcO_eq.trans h.1, h.2⟩)).2
          simp only [hcO_eq, beq_self_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
            mapEvIdx, shiftEv, r₂.isLt, ↓reduceDIte, Fin.eta, htau, r₁]
        · have hcO : (cr₁.cO == c) = false := beq_eq_false_iff_ne.mpr hcO_eq
          simp only [hcO, Bool.false_eq_true, ↓reduceIte, List.map_nil]

  have hRangeFin : ∀ k : ℕ, List.range k = (List.finRange k).map Fin.val := by
    intro k
    apply List.ext_getElem (by simp)
    intro idx _ _; simp

  have hPermOfEq : ∀ {α : Type} {a b : List α}, a = b → a.Perm b := by
    intro α a b h
    subst h
    exact List.Perm.refl _

  have hCompEvPerm : ∀ (crs : List RawPolyCrossing) (c₀ : ℕ),
      (compCrossingEvents crs c₀).Perm
        ((List.finRange crs.length).flatMap (fun r : Fin crs.length =>
          emitEv (crs[r.val]'r.isLt) c₀ r.val)) := by
    intro crs c₀
    unfold compCrossingEvents
    dsimp only
    refine (List.mergeSort_perm _ _).trans (hPermOfEq ?_)
    rw [hRangeFin crs.length, List.flatMap_map]
    congr 1
    funext r
    simp [emitEv]

  have hCompEv₂Perm :
      evs₂.Perm
        ((List.finRange n_cr).flatMap (fun r₂ : Fin n_cr =>
          emitEv (crs₂[r₂.val]'(Nat.lt_of_lt_of_eq r₂.isLt h_cr.symm)) c r₂.val)) := by
    dsimp only [evs₂]
    unfold compCrossingEvents
    dsimp only
    refine (List.mergeSort_perm _ _).trans (hPermOfEq ?_)
    have h_rng : List.range crs₂.length = (List.finRange n_cr).map Fin.val := by
      rw [show crs₂.length = n_cr from h_cr]
      exact hRangeFin n_cr
    rw [h_rng, List.flatMap_map]
    congr 1
    funext r₂
    have hr₂_lt : r₂.val < crs₂.length := Nat.lt_of_lt_of_eq r₂.isLt h_cr.symm
    simp [List.getElem?_eq_getElem hr₂_lt, emitEv]

  have hFinPermσ : ((List.finRange n_cr).map σ_cr).Perm (List.finRange n_cr) := by
    apply (List.perm_ext_iff_of_nodup
      ((List.nodup_finRange n_cr).map σ_cr.injective)
      (List.nodup_finRange n_cr)).mpr
    intro x
    simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
    exact ⟨σ_cr.symm x, σ_cr.apply_symm_apply x⟩

  have hPermShift : (evs₂.map mapEvIdx).Perm (evs₁.map shiftEv) := by
    have hp₁ : (evs₂.map mapEvIdx).Perm
        ((List.finRange n_cr).flatMap (fun r₂ : Fin n_cr =>
          (emitEv (crs₂[r₂.val]'(Nat.lt_of_lt_of_eq r₂.isLt h_cr.symm)) c r₂.val).map
            mapEvIdx)) := by
      simpa only [List.map_flatMap] using hCompEv₂Perm.map mapEvIdx
    have h_eq_fn : (List.finRange n_cr).flatMap (fun r₂ : Fin n_cr =>
        (emitEv (crs₂[r₂.val]'(Nat.lt_of_lt_of_eq r₂.isLt h_cr.symm)) c r₂.val).map
          mapEvIdx) =
        ((List.finRange n_cr).map σ_cr).flatMap (fun r₁ : Fin n_cr =>
          (emitEv (crs₁[r₁.val]'r₁.isLt) c r₁.val).map shiftEv) := by
      rw [List.flatMap_map]
      congr 1
      funext r₂
      exact hEmitShift r₂
    have hp₂ : (((List.finRange n_cr).map σ_cr).flatMap (fun r₁ : Fin n_cr =>
        (emitEv (crs₁[r₁.val]'r₁.isLt) c r₁.val).map shiftEv)).Perm
        ((List.finRange n_cr).flatMap (fun r₁ : Fin n_cr =>
          (emitEv (crs₁[r₁.val]'r₁.isLt) c r₁.val).map shiftEv)) :=
      perm_flatMap_of_perm _ hFinPermσ
    have hp₃ : ((List.finRange n_cr).flatMap (fun r₁ : Fin n_cr =>
        (emitEv (crs₁[r₁.val]'r₁.isLt) c r₁.val).map shiftEv)).Perm
        (evs₁.map shiftEv) := by
      rw [← List.map_flatMap]
      exact ((hCompEvPerm crs₁ c).symm).map shiftEv
    rw [h_eq_fn] at hp₁
    exact hp₁.trans (hp₂.trans hp₃)

  have hPw₁ : evs₁.Pairwise (fun a b => a.1 < b.1) := (hSort c hc).1
  have hPwMap₂ : (evs₂.map mapEvIdx).Pairwise (fun a b => a.1 < b.1) := by
    rw [List.pairwise_map]
    exact (hSort c hc).2
  have hMapSnd₂ : (evs₂.map mapEvIdx).map Prod.snd =
      evs₂.map (fun ev =>
        (if hr : ev.2.1 < crs₁.length then (σ_cr ⟨ev.2.1, hr⟩).val else ev.2.1,
         ev.2.2.1, ev.2.2.2)) := by
    rw [List.map_map]
    rfl
  have h_snd_shift : (Prod.snd ∘ shiftEv) = Prod.snd := by
    funext e; rfl

  
  
  
  let IsCor (e : ℝ × ℕ × ℕ × ℕ) : Prop :=
    c = c_v ∧ e.1 = (k_cor₁ : ℝ) + s_cor₁
  let IsTri (e : ℝ × ℕ × ℕ × ℕ) : Prop :=
    c = i_val ∧ e.1 = (m : ℝ) + u₁
  let IsExt (e : ℝ × ℕ × ℕ × ℕ) : Prop :=
    ∃ (k : ℕ) (s : ℝ),
      e.1 = (k : ℝ) + s ∧
      0 < s ∧ s < 1 ∧
      (c, k) ≠ (i_val, m) ∧
      (c = c_v → k < N₁) ∧
      (c = c_v ∧ k = k_in → s < s_in) ∧
      (c = c_v ∧ k = k_v → s_out < s)

  have hClassifyEv : ∀ e ∈ evs₁, IsCor e ∨ IsTri e ∨ IsExt e := by
    intro e he
    have he_raw : e ∈ (List.finRange n_cr).flatMap (fun r₁ : Fin n_cr =>
        emitEv (crs₁[r₁.val]'r₁.isLt) c r₁.val) :=
      (hCompEvPerm crs₁ c).mem_iff.mp he
    rcases List.mem_flatMap.mp he_raw with ⟨r₁, _, he_emit⟩
    by_cases hr₁ : r₁ = r_loc₁
    · rw [hr₁] at he_emit
      have hcr₁_eq : crs₁[r_loc₁.val]'r_loc₁.isLt = cr_loc₁ := rfl
      rw [hcr₁_eq] at he_emit
      dsimp only [emitEv] at he_emit
      rcases hStrands with ⟨hU1, hO1, _, _⟩ | ⟨hU1, hO1, _, _⟩
      · have hcU1 := (Prod.mk.inj hU1).1
        have hkU1 := (Prod.mk.inj (Prod.mk.inj hU1).2).1
        have hsU1 := (Prod.mk.inj (Prod.mk.inj hU1).2).2
        have hcO1 := (Prod.mk.inj hO1).1
        have hkO1 := (Prod.mk.inj (Prod.mk.inj hO1).2).1
        have hsO1 := (Prod.mk.inj (Prod.mk.inj hO1).2).2
        rcases List.mem_append.mp he_emit with heU | heO
        · cases hb : (cr_loc₁.cU == c)
          · simp [hb] at heU
          · simp only [hb, ↓reduceIte, List.mem_singleton] at heU
            have hc_eq : c = c_v := (beq_iff_eq.mp hb).symm.trans hcU1
            exact Or.inl ⟨hc_eq, by rw [heU, hkU1, hsU1]⟩
        · cases hb : (cr_loc₁.cO == c)
          · simp [hb] at heO
          · simp only [hb, ↓reduceIte, List.mem_singleton] at heO
            have hc_eq : c = i_val := (beq_iff_eq.mp hb).symm.trans hcO1
            exact Or.inr (Or.inl ⟨hc_eq, by rw [heO, hkO1, hsO1]⟩)
      · have hcU1 := (Prod.mk.inj hU1).1
        have hkU1 := (Prod.mk.inj (Prod.mk.inj hU1).2).1
        have hsU1 := (Prod.mk.inj (Prod.mk.inj hU1).2).2
        have hcO1 := (Prod.mk.inj hO1).1
        have hkO1 := (Prod.mk.inj (Prod.mk.inj hO1).2).1
        have hsO1 := (Prod.mk.inj (Prod.mk.inj hO1).2).2
        rcases List.mem_append.mp he_emit with heU | heO
        · cases hb : (cr_loc₁.cU == c)
          · simp [hb] at heU
          · simp only [hb, ↓reduceIte, List.mem_singleton] at heU
            have hc_eq : c = i_val := (beq_iff_eq.mp hb).symm.trans hcU1
            exact Or.inr (Or.inl ⟨hc_eq, by rw [heU, hkU1, hsU1]⟩)
        · cases hb : (cr_loc₁.cO == c)
          · simp [hb] at heO
          · simp only [hb, ↓reduceIte, List.mem_singleton] at heO
            have hc_eq : c = c_v := (beq_iff_eq.mp hb).symm.trans hcO1
            exact Or.inl ⟨hc_eq, by rw [heO, hkO1, hsO1]⟩
    · let r₂ : Fin n_cr := σ_cr.symm r₁
      have hσ_r₂ : σ_cr r₂ = r₁ := σ_cr.apply_symm_apply r₁
      have hr₂_ne : r₂.val ≠ r_loc₂.val := by
        intro heq
        have hr₂_fin : r₂ = ⟨r_loc₂.val, Nat.lt_of_lt_of_eq r_loc₂.isLt h_cr⟩ := Fin.ext heq
        apply hr₁
        rw [← hσ_r₂, hr₂_fin, hσ_loc]
      obtain ⟨hneU, hneO, _, hU_in, hO_in, hU_v, hO_v⟩ := hExt r₂ hr₂_ne
      set cr₁ := crs₁[r₁.val]'r₁.isLt
      have hcr₁_r₂ : crs₁[(σ_cr r₂).val]'(σ_cr r₂).isLt = cr₁ := by
        dsimp only [cr₁]; congr 1; exact congrArg Fin.val hσ_r₂
      rw [hcr₁_r₂] at hneU hneO hU_in hO_in hU_v hO_v
      obtain ⟨hsU0, hsU1, hsO0, hsO1, hkU_N₁, hkO_N₁⟩ := hCrs₁ cr₁ (List.getElem_mem r₁.isLt)
      dsimp only [emitEv] at he_emit
      rcases List.mem_append.mp he_emit with heU | heO
      · cases hb : (cr₁.cU == c)
        · simp [hb] at heU
        · simp only [hb, ↓reduceIte, List.mem_singleton] at heU
          have hcU_eq : cr₁.cU = c := beq_iff_eq.mp hb
          right; right
          exact ⟨cr₁.kU, cr₁.sU, by rw [heU], hsU0, hsU1, hcU_eq ▸ hneU,
            fun hcv => hkU_N₁ (hcU_eq.trans hcv),
            fun h => hU_in ⟨hcU_eq.trans h.1, h.2⟩,
            fun h => hU_v ⟨hcU_eq.trans h.1, h.2⟩⟩
      · cases hb : (cr₁.cO == c)
        · simp [hb] at heO
        · simp only [hb, ↓reduceIte, List.mem_singleton] at heO
          have hcO_eq : cr₁.cO = c := beq_iff_eq.mp hb
          right; right
          exact ⟨cr₁.kO, cr₁.sO, by rw [heO], hsO0, hsO1, hcO_eq ▸ hneO,
            fun hcv => hkO_N₁ (hcO_eq.trans hcv),
            fun h => hO_in ⟨hcO_eq.trans h.1, h.2⟩,
            fun h => hO_v ⟨hcO_eq.trans h.1, h.2⟩⟩

  have hNonCorCases : ∀ e ∈ evs₁, ¬ IsCor e → IsTri e ∨ IsExt e := by
    intro e he hnc
    rcases hClassifyEv e he with hc_ev | h_rest
    · exact False.elim (hnc hc_ev)
    · exact h_rest

  have hTriZones : ∀ e : ℝ × ℕ × ℕ × ℕ, c = i_val → IsTri e ∨ IsExt e →
      (e.1 < (m : ℝ) ∧ τ_c e.1 = e.1) ∨
      (e.1 = (m : ℝ) + u₁ ∧ (m : ℝ) < τ_c e.1 ∧ τ_c e.1 < (m : ℝ) + 2) ∨
      ((m : ℝ) + 1 < e.1 ∧ τ_c e.1 = e.1 + 1) := by
    intro e hci hte
    rcases hte with ⟨_, he1⟩ | ⟨k, s, he1, hs0, hs1, hne_m, _, h_lt_in, h_gt_out⟩
    · right; left
      have htau : τ_c e.1 = (k_tri₂ : ℝ) + u₂ := by
        rw [he1]; exact (hTauTri hci).2
      refine ⟨he1, ?_, ?_⟩
      · rw [htau]
        rcases hk_tri₂ with rfl | rfl <;> push_cast <;> linarith
      · rw [htau]
        rcases hk_tri₂ with rfl | rfl <;> push_cast <;> linarith
    · have htau := (hTauExt k s hs0 hs1 hne_m h_lt_in h_gt_out).2
      have hk_ne_m : k ≠ m := fun hkm => hne_m (Prod.ext hci hkm)
      rcases lt_or_gt_of_ne hk_ne_m with hlt | hgt
      · left
        have h1 : k + 1 ≤ m := hlt
        have h1R : ((k + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast h1
        push_cast at h1R
        have hsh : shiftTriEdge i_val m c k = k := by
          simp only [shiftTriEdge]; split_ifs <;> omega
        rw [he1, htau, hsh]
        exact ⟨by linarith, rfl⟩
      · right; right
        have h1 : m + 1 ≤ k := hgt
        have h1R : ((m + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast h1
        push_cast at h1R
        have hsh : shiftTriEdge i_val m c k = k + 1 := by
          simp only [shiftTriEdge, hci, hgt, and_self, ↓reduceIte]
        rw [he1, htau, hsh]
        refine ⟨by linarith, ?_⟩
        push_cast
        ring

  have hNonCorMono : ∀ a ∈ evs₁, ∀ b ∈ evs₁,
      ¬ IsCor a → ¬ IsCor b → a.1 < b.1 → τ_c a.1 < τ_c b.1 := by
    intro a ha b hb hnca hncb hab
    have ha_te := hNonCorCases a ha hnca
    have hb_te := hNonCorCases b hb hncb
    by_cases hci : c = i_val
    · rcases hTriZones a hci ha_te with ⟨ha1, hta⟩ | ⟨ha1, hta1, hta2⟩ | ⟨ha1, hta⟩ <;>
      rcases hTriZones b hci hb_te with ⟨hb1, htb⟩ | ⟨hb1, htb1, htb2⟩ | ⟨hb1, htb⟩ <;>
      linarith
    · have h_id : ∀ e : ℝ × ℕ × ℕ × ℕ, IsTri e ∨ IsExt e → τ_c e.1 = e.1 := by
        intro e hte
        rcases hte with ⟨hc_eq, _⟩ | ⟨k, s, he1, hs0, hs1, hne_m, _, h_lt_in, h_gt_out⟩
        · exact False.elim (hci hc_eq)
        · have htau := (hTauExt k s hs0 hs1 hne_m h_lt_in h_gt_out).2
          have hsh : shiftTriEdge i_val m c k = k := by simp [shiftTriEdge, hci]
          rw [he1, htau, hsh]
      rw [h_id a ha_te, h_id b hb_te]
      exact hab

  
  
  
  by_cases hWrap : c = c_v ∧ k_v = 0
  · 
    obtain ⟨hcv, hkv0⟩ := hWrap
    have hk_in_wrap : k_in = N₁ - 1 := by
      change (k_v + N₁ - 1) % N₁ = N₁ - 1
      rw [hkv0, Nat.zero_add]
      exact Nat.mod_eq_of_lt (by omega)
    have hkv'_wrap : k_v' = 0 := by
      dsimp only [k_v', shiftTriEdge]
      rw [hkv0]
      split_ifs <;> omega
    have hN₂_ge3 : 3 ≤ N₂ := by
      split_ifs at hN₂ <;> omega
    have hk_in'_wrap : k_in' = N₂ - 1 := by
      dsimp only [k_in', shiftTriEdge]
      rw [hk_in_wrap]
      by_cases hcvi : c_v = i_val
      · have hm_le : m + 2 ≤ N₁ := hm_N₁ hcvi
        have hk_ne_p1 : N₁ - 1 ≠ m + 1 := by
          intro heq
          apply h_in_p1
          rw [hk_in_wrap, heq, hcvi]
        have hm_lt : m < N₁ - 1 := by omega
        simp only [hcvi, hm_lt, and_self, ↓reduceIte]
        simp only [hcvi, ↓reduceIte] at hN₂
        omega
      · simp only [hcvi, false_and, ↓reduceIte]
        simp only [hcvi, ↓reduceIte] at hN₂
        omega
    have hN₁_sub_ge2 : ((2 : ℕ) : ℝ) ≤ ((N₁ - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 2 ≤ N₁ - 1 by omega)
    have hN₂_sub_ge2 : ((2 : ℕ) : ℝ) ≤ ((N₂ - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 2 ≤ N₂ - 1 by omega)
    push_cast at hN₁_sub_ge2 hN₂_sub_ge2

    have hConfineWrap : ∀ e ∈ evs₁, ¬ IsCor e →
        s_out < e.1 ∧ e.1 < ((N₁ - 1 : ℕ) : ℝ) + s_in ∧
        s_out < τ_c e.1 ∧ τ_c e.1 < ((N₂ - 1 : ℕ) : ℝ) + s_in := by
      intro e he hnc
      rcases hNonCorCases e he hnc with ⟨hci, he1⟩ | ⟨k, s, he1, hs0, hs1, hne_m, hk_N₁, h_lt_in, h_gt_out⟩
      · have hcvi : c_v = i_val := hcv.symm.trans hci
        have hm_le : m + 2 ≤ N₁ := hm_N₁ hcvi
        have hk_ne_p1 : N₁ - 1 ≠ m + 1 := by
          intro heq
          apply h_in_p1
          rw [hk_in_wrap, heq, hcvi]
        have hm2_le : m + 2 ≤ N₁ - 1 := by omega
        have hN₂_eq' : N₂ = N₁ + 1 := by simp [hN₂, hcvi]
        have hm3_le : m + 3 ≤ N₂ - 1 := by omega
        have hm_ge1 : ((1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have hm2_R : ((m + 2 : ℕ) : ℝ) ≤ ((N₁ - 1 : ℕ) : ℝ) := by exact_mod_cast hm2_le
        have hm3_R : ((m + 3 : ℕ) : ℝ) ≤ ((N₂ - 1 : ℕ) : ℝ) := by exact_mod_cast hm3_le
        push_cast at hm_ge1 hm2_R hm3_R
        have htau : τ_c e.1 = (k_tri₂ : ℝ) + u₂ := by
          rw [he1]; exact (hTauTri hci).2
        have hkt_lo : (m : ℝ) ≤ (k_tri₂ : ℝ) := by
          rcases hk_tri₂ with rfl | rfl <;> push_cast <;> linarith
        have hkt_hi : (k_tri₂ : ℝ) ≤ (m : ℝ) + 1 := by
          rcases hk_tri₂ with rfl | rfl <;> push_cast <;> linarith
        rw [htau, he1]
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · have hk_lt : k < N₁ := hk_N₁ hcv
        have htau := (hTauExt k s hs0 hs1 hne_m h_lt_in h_gt_out).2
        set k' := shiftTriEdge i_val m c k
        have hk'_cv : k' = shiftTriEdge i_val m c_v k := by dsimp only [k']; rw [hcv]
        rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · have hs_gt : s_out < s := h_gt_out ⟨hcv, hkv0.symm⟩
          have hk'0 : k' = 0 := by dsimp only [k', shiftTriEdge]; split_ifs <;> omega
          rw [he1, htau, hk'0]
          push_cast
          exact ⟨by linarith, by linarith, by linarith, by linarith⟩
        · by_cases hk_top : k = N₁ - 1
          · have hs_lt : s < s_in := h_lt_in ⟨hcv, hk_top.trans hk_in_wrap.symm⟩
            have hk'_top : k' = N₂ - 1 := by
              rw [hk'_cv, hk_top, ← hk_in_wrap]; exact hk_in'_wrap
            rw [he1, htau, hk_top, hk'_top]
            exact ⟨by linarith, by linarith, by linarith, by linarith⟩
          · have hk_lt_in : k < k_in := by rw [hk_in_wrap]; omega
            have hk'_pos : 0 < k' := by
              have h0 := shiftTriEdge_strictMono c_v 0 k hk_pos
              rw [← hkv0] at h0
              have hkv'_eq : shiftTriEdge i_val m c_v k_v = k_v' := rfl
              rw [hkv'_eq, hkv'_wrap, ← hk'_cv] at h0
              exact h0
            have hk'_lt_in' : k' < N₂ - 1 := by
              have h1 := shiftTriEdge_strictMono c_v k k_in hk_lt_in
              have hkin'_eq : shiftTriEdge i_val m c_v k_in = k_in' := rfl
              rw [hkin'_eq, hk_in'_wrap, ← hk'_cv] at h1
              exact h1
            have hk_ge1 : ((1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
            have hk_le_sub : ((k + 1 : ℕ) : ℝ) ≤ ((N₁ - 1 : ℕ) : ℝ) := by
              exact_mod_cast (show k + 1 ≤ N₁ - 1 by omega)
            have hk'_ge1 : ((1 : ℕ) : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hk'_pos
            have hk'_le_sub : ((k' + 1 : ℕ) : ℝ) ≤ ((N₂ - 1 : ℕ) : ℝ) := by
              exact_mod_cast hk'_lt_in'
            push_cast at hk_ge1 hk_le_sub hk'_ge1 hk'_le_sub
            rw [he1, htau]
            exact ⟨by linarith, by linarith, by linarith, by linarith⟩

    have hSplitThreshold : ∀ (P : ℝ → Prop),
        (∀ x y : ℝ, x < y → P y → P x) →
        ∀ xs : List (ℝ × ℕ × ℕ × ℕ),
          xs.Pairwise (fun a b => a.1 < b.1) →
          ∃ rot ≤ xs.length,
            (∀ e ∈ xs.take rot, P e.1) ∧
            (∀ e ∈ xs.drop rot, ¬ P e.1) := by
      intro P hDown xs
      induction xs with
      | nil =>
          intro _
          exact ⟨0, le_rfl, by simp, by simp⟩
      | cons x tl ih =>
          intro hpw
          obtain ⟨hx_tl, hpw_tl⟩ := List.pairwise_cons.mp hpw
          by_cases hPx : P x.1
          · obtain ⟨rot', hrot'_le, htake', hdrop'⟩ := ih hpw_tl
            refine ⟨rot' + 1, Nat.succ_le_succ hrot'_le, ?_, ?_⟩
            · intro e he
              simp only [List.take_succ_cons, List.mem_cons] at he
              rcases he with rfl | he'
              · exact hPx
              · exact htake' e he'
            · intro e he
              simp only [List.drop_succ_cons] at he
              exact hdrop' e he
          · refine ⟨0, Nat.zero_le _, by simp, ?_⟩
            intro e he
            simp only [List.drop_zero, List.mem_cons] at he
            rcases he with rfl | he'
            · exact hPx
            · intro hPe
              exact hPx (hDown x.1 e.1 (hx_tl e he') hPe)

    cases branch1
    · 
      have ht_cor₁ : (k_cor₁ : ℝ) + s_cor₁ = s_out := by
        dsimp only [k_cor₁, s_cor₁]
        simp [hkv0]
      have ht_cor₂ : (k_cor₂ : ℝ) + s_cor₂ = ((N₂ - 1 : ℕ) : ℝ) + s_in := by
        dsimp only [k_cor₂, s_cor₂]
        simp [hk_in'_wrap]
      obtain ⟨rot, hrot_le, hTakeLe, hDropGt⟩ :=
        hSplitThreshold (fun x => x ≤ s_out) (fun x y hxy hy => le_of_lt (lt_of_lt_of_le hxy hy)) evs₁ hPw₁
      let shList := (evs₁.drop rot).map shiftEv ++ (evs₁.take rot).map shiftEv
      have hPermSh : (evs₂.map mapEvIdx).Perm shList := by
        have h_decomp : evs₁.map shiftEv =
            (evs₁.take rot).map shiftEv ++ (evs₁.drop rot).map shiftEv := by
          conv_lhs => rw [← List.take_append_drop rot evs₁, List.map_append]
        exact hPermShift.trans (by rw [h_decomp]; exact List.perm_append_comm)
      have hTdPw : (evs₁.take rot ++ evs₁.drop rot).Pairwise (fun a b => a.1 < b.1) := by
        rw [List.take_append_drop]; exact hPw₁
      obtain ⟨hTakePw, hDropPw, _⟩ := List.pairwise_append.mp hTdPw
      have hDropNonCor : ∀ e ∈ evs₁.drop rot,
          ¬ IsCor e ∧ τ_c e.1 < ((N₂ - 1 : ℕ) : ℝ) + s_in := by
        intro e he
        have he_mem : e ∈ evs₁ := List.mem_of_mem_drop he
        have hgt : s_out < e.1 := lt_of_not_ge (hDropGt e he)
        have hnc : ¬ IsCor e := by
          rintro ⟨_, he1⟩
          rw [ht_cor₁] at he1
          linarith
        exact ⟨hnc, (hConfineWrap e he_mem hnc).2.2.2⟩
      have hTakeCor : ∀ e ∈ evs₁.take rot,
          e.1 = s_out ∧ τ_c e.1 = ((N₂ - 1 : ℕ) : ℝ) + s_in := by
        intro e he
        have he_mem : e ∈ evs₁ := List.mem_of_mem_take he
        have hle : e.1 ≤ s_out := hTakeLe e he
        by_cases hcor : IsCor e
        · have he1 : e.1 = s_out := by rw [hcor.2, ht_cor₁]
          have htau : τ_c e.1 = ((N₂ - 1 : ℕ) : ℝ) + s_in := by
            rw [hcor.2, hTauCor hcv, ht_cor₂]
          exact ⟨he1, htau⟩
        · have hgt := (hConfineWrap e he_mem hcor).1
          linarith
      have hPwSh : shList.Pairwise (fun a b => a.1 < b.1) := by
        refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
        · apply hPwMonoMap (evs₁.drop rot) shiftEv hDropPw
          intro a ha b hb hab
          exact hNonCorMono a (List.mem_of_mem_drop ha) b (List.mem_of_mem_drop hb)
            (hDropNonCor a ha).1 (hDropNonCor b hb).1 hab
        · apply hPwMonoMap (evs₁.take rot) shiftEv hTakePw
          intro a ha b hb hab
          rw [(hTakeCor a ha).1, (hTakeCor b hb).1] at hab
          exact False.elim (lt_irrefl _ hab)
        · intro u hu v hv
          rcases List.mem_map.mp hu with ⟨a, ha, rfl⟩
          rcases List.mem_map.mp hv with ⟨b, hb, rfl⟩
          dsimp only [shiftEv]
          rw [(hTakeCor b hb).2]
          exact (hDropNonCor a ha).2
      have hEq4 : evs₂.map mapEvIdx = shList := hEqOfLtPerm hPermSh hPwMap₂ hPwSh
      refine ⟨rot, hrot_le, ?_⟩
      rw [← hMapSnd₂, hEq4]
      dsimp only [shList]
      rw [List.map_append, List.map_map, List.map_map, h_snd_shift, ← List.map_drop, ← List.map_take]
    · 
      have ht_cor₁ : (k_cor₁ : ℝ) + s_cor₁ = ((N₁ - 1 : ℕ) : ℝ) + s_in := by
        dsimp only [k_cor₁, s_cor₁]
        simp [hk_in_wrap]
      have ht_cor₂ : (k_cor₂ : ℝ) + s_cor₂ = s_out := by
        dsimp only [k_cor₂, s_cor₂]
        simp [hkv'_wrap]
      obtain ⟨rot, hrot_le, hTakeLt, hDropGe⟩ :=
        hSplitThreshold (fun x => x < ((N₁ - 1 : ℕ) : ℝ) + s_in) (fun x y hxy hy => lt_trans hxy hy) evs₁ hPw₁
      let shList := (evs₁.drop rot).map shiftEv ++ (evs₁.take rot).map shiftEv
      have hPermSh : (evs₂.map mapEvIdx).Perm shList := by
        have h_decomp : evs₁.map shiftEv =
            (evs₁.take rot).map shiftEv ++ (evs₁.drop rot).map shiftEv := by
          conv_lhs => rw [← List.take_append_drop rot evs₁, List.map_append]
        exact hPermShift.trans (by rw [h_decomp]; exact List.perm_append_comm)
      have hTdPw : (evs₁.take rot ++ evs₁.drop rot).Pairwise (fun a b => a.1 < b.1) := by
        rw [List.take_append_drop]; exact hPw₁
      obtain ⟨hTakePw, hDropPw, _⟩ := List.pairwise_append.mp hTdPw
      have hDropCor : ∀ e ∈ evs₁.drop rot,
          e.1 = ((N₁ - 1 : ℕ) : ℝ) + s_in ∧ τ_c e.1 = s_out := by
        intro e he
        have he_mem : e ∈ evs₁ := List.mem_of_mem_drop he
        have hge : ((N₁ - 1 : ℕ) : ℝ) + s_in ≤ e.1 := le_of_not_gt (hDropGe e he)
        by_cases hcor : IsCor e
        · have he1 : e.1 = ((N₁ - 1 : ℕ) : ℝ) + s_in := by rw [hcor.2, ht_cor₁]
          have htau : τ_c e.1 = s_out := by
            rw [hcor.2, hTauCor hcv, ht_cor₂]
          exact ⟨he1, htau⟩
        · have hlt := (hConfineWrap e he_mem hcor).2.1
          linarith
      have hTakeNonCor : ∀ e ∈ evs₁.take rot,
          ¬ IsCor e ∧ s_out < τ_c e.1 := by
        intro e he
        have he_mem : e ∈ evs₁ := List.mem_of_mem_take he
        have hlt : e.1 < ((N₁ - 1 : ℕ) : ℝ) + s_in := hTakeLt e he
        have hnc : ¬ IsCor e := by
          rintro ⟨_, he1⟩
          rw [ht_cor₁] at he1
          linarith
        exact ⟨hnc, (hConfineWrap e he_mem hnc).2.2.1⟩
      have hPwSh : shList.Pairwise (fun a b => a.1 < b.1) := by
        refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
        · apply hPwMonoMap (evs₁.drop rot) shiftEv hDropPw
          intro a ha b hb hab
          rw [(hDropCor a ha).1, (hDropCor b hb).1] at hab
          exact False.elim (lt_irrefl _ hab)
        · apply hPwMonoMap (evs₁.take rot) shiftEv hTakePw
          intro a ha b hb hab
          exact hNonCorMono a (List.mem_of_mem_take ha) b (List.mem_of_mem_take hb)
            (hTakeNonCor a ha).1 (hTakeNonCor b hb).1 hab
        · intro u hu v hv
          rcases List.mem_map.mp hu with ⟨a, ha, rfl⟩
          rcases List.mem_map.mp hv with ⟨b, hb, rfl⟩
          dsimp only [shiftEv]
          rw [(hDropCor a ha).2]
          exact (hTakeNonCor b hb).2
      have hEq4 : evs₂.map mapEvIdx = shList := hEqOfLtPerm hPermSh hPwMap₂ hPwSh
      refine ⟨rot, hrot_le, ?_⟩
      rw [← hMapSnd₂, hEq4]
      dsimp only [shList]
      rw [List.map_append, List.map_map, List.map_map, h_snd_shift, ← List.map_drop, ← List.map_take]

  · 
    have hGlobalMono : ∀ a ∈ evs₁, ∀ b ∈ evs₁, a.1 < b.1 → τ_c a.1 < τ_c b.1 := by
      by_cases hcv : c = c_v
      · have hkv_pos : 0 < k_v := by
          rcases Nat.eq_zero_or_pos k_v with h0 | hp
          · exact False.elim (hWrap ⟨hcv, h0⟩)
          · exact hp
        have hkv_eq : k_v = k_in + 1 := by
          have hkin_val : k_in = k_v - 1 := by
            change (k_v + N₁ - 1) % N₁ = k_v - 1
            have h1 : k_v + N₁ - 1 = (k_v - 1) + N₁ := by omega
            rw [h1, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt (by omega)
          omega
        have hkv'_eq : k_v' = k_in' + 1 := by
          dsimp only [k_v', k_in', shiftTriEdge]
          rw [hkv_eq]
          by_cases hcvi : c_v = i_val
          · have hk_ne_m : k_in ≠ m := fun hkm => h_in_m (Prod.ext hcvi hkm)
            split_ifs <;> omega
          · simp [hcvi]
        let t_cor₁ := (k_cor₁ : ℝ) + s_cor₁
        let t_cor₂ := (k_cor₂ : ℝ) + s_cor₂
        have ht₁_bounds : (k_in : ℝ) + s_in ≤ t_cor₁ ∧ t_cor₁ ≤ (k_in : ℝ) + 1 + s_out := by
          dsimp only [t_cor₁, k_cor₁, s_cor₁]
          cases branch1 <;> simp only [Bool.false_eq_true, ↓reduceIte, hkv_eq] <;> push_cast <;>
            exact ⟨by linarith, by linarith⟩
        have ht₂_bounds : (k_in' : ℝ) + s_in ≤ t_cor₂ ∧ t_cor₂ ≤ (k_in' : ℝ) + 1 + s_out := by
          dsimp only [t_cor₂, k_cor₂, s_cor₂]
          cases branch1 <;> simp only [Bool.false_eq_true, ↓reduceIte, hkv'_eq] <;> push_cast <;>
            exact ⟨by linarith, by linarith⟩
        have hSepPos : ∀ e ∈ evs₁, ¬ IsCor e →
            (e.1 < t_cor₁ ∧ τ_c e.1 < t_cor₂) ∨ (t_cor₁ < e.1 ∧ t_cor₂ < τ_c e.1) := by
          intro e he hnc
          rcases hNonCorCases e he hnc with ⟨hci, he1⟩ | ⟨k, s, he1, hs0, hs1, hne_m, _, h_lt_in, h_gt_out⟩
          · have hcvi : c_v = i_val := hcv.symm.trans hci
            have h_ne_m1 : k_in ≠ m - 1 := fun h => h_in_m1 (Prod.ext hcvi h)
            have h_ne_m  : k_in ≠ m     := fun h => h_in_m  (Prod.ext hcvi h)
            have h_ne_p1 : k_in ≠ m + 1 := fun h => h_in_p1 (Prod.ext hcvi h)
            have htau : τ_c e.1 = (k_tri₂ : ℝ) + u₂ := by
              rw [he1]; exact (hTauTri hci).2
            have hkt_lo : (m : ℝ) ≤ (k_tri₂ : ℝ) := by
              rcases hk_tri₂ with rfl | rfl <;> push_cast <;> linarith
            have hkt_hi : (k_tri₂ : ℝ) ≤ (m : ℝ) + 1 := by
              rcases hk_tri₂ with rfl | rfl <;> push_cast <;> linarith
            have h_gap : k_in + 2 ≤ m ∨ m + 2 ≤ k_in := by omega
            rcases h_gap with h_lo | h_hi
            · right
              have hkin'_eq : k_in' = k_in := by
                dsimp only [k_in', shiftTriEdge]
                split_ifs <;> omega
              have h1R : ((k_in + 2 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast h_lo
              push_cast at h1R
              have hkin'_R : (k_in' : ℝ) = (k_in : ℝ) := by exact_mod_cast hkin'_eq
              rw [htau, he1]
              exact ⟨by linarith, by linarith⟩
            · left
              have hkin'_eq : k_in' = k_in + 1 := by
                dsimp only [k_in', shiftTriEdge]
                split_ifs <;> omega
              have h1R : ((m + 2 : ℕ) : ℝ) ≤ (k_in : ℝ) := by exact_mod_cast h_hi
              push_cast at h1R
              have hkin'_R : (k_in' : ℝ) = (k_in : ℝ) + 1 := by
                rw [hkin'_eq]; push_cast; rfl
              rw [htau, he1]
              exact ⟨by linarith, by linarith⟩
          · have htau := (hTauExt k s hs0 hs1 hne_m h_lt_in h_gt_out).2
            set k' := shiftTriEdge i_val m c k
            have hk'_cv : k' = shiftTriEdge i_val m c_v k := by dsimp only [k']; rw [hcv]
            by_cases hk_lt : k < k_in
            · left
              have hk'_lt : k' < k_in' := by
                rw [hk'_cv]; exact shiftTriEdge_strictMono c_v k k_in hk_lt
              have hk1R : ((k + 1 : ℕ) : ℝ) ≤ (k_in : ℝ) := by exact_mod_cast hk_lt
              have hk'1R : ((k' + 1 : ℕ) : ℝ) ≤ (k_in' : ℝ) := by exact_mod_cast hk'_lt
              push_cast at hk1R hk'1R
              rw [he1, htau]
              exact ⟨by linarith, by linarith⟩
            · by_cases hk_eq_in : k = k_in
              · left
                have hs_lt : s < s_in := h_lt_in ⟨hcv, hk_eq_in⟩
                have hk'_eq : k' = k_in' := by rw [hk'_cv, hk_eq_in]
                rw [he1, htau, hk_eq_in, hk'_eq]
                exact ⟨by linarith, by linarith⟩
              · by_cases hk_eq_v : k = k_v
                · right
                  have hs_gt : s_out < s := h_gt_out ⟨hcv, hk_eq_v⟩
                  have hk'_eq : k' = k_in' + 1 := by
                    rw [hk'_cv, hk_eq_v]; exact hkv'_eq
                  have hk_R : (k : ℝ) = (k_in : ℝ) + 1 := by
                    rw [hk_eq_v, hkv_eq]; push_cast; rfl
                  have hk'_R : (k' : ℝ) = (k_in' : ℝ) + 1 := by
                    rw [hk'_eq]; push_cast; rfl
                  rw [he1, htau, hk_R, hk'_R]
                  exact ⟨by linarith, by linarith⟩
                · right
                  have hk_gt_v : k_v < k := by omega
                  have hk'_gt_v' : k_v' < k' := by
                    rw [hk'_cv]; exact shiftTriEdge_strictMono c_v k_v k hk_gt_v
                  have hk2R : ((k_in + 2 : ℕ) : ℝ) ≤ (k : ℝ) := by
                    exact_mod_cast (show k_in + 2 ≤ k by omega)
                  have hk'2R : ((k_in' + 2 : ℕ) : ℝ) ≤ (k' : ℝ) := by
                    exact_mod_cast (show k_in' + 2 ≤ k' by omega)
                  push_cast at hk2R hk'2R
                  rw [he1, htau]
                  exact ⟨by linarith, by linarith⟩
        intro a ha b hb hab
        by_cases hca : IsCor a <;> by_cases hcb : IsCor b
        · rw [hca.2, hcb.2] at hab
          exact False.elim (lt_irrefl _ hab)
        · have hta : τ_c a.1 = t_cor₂ := by rw [hca.2, hTauCor hcv]
          rcases hSepPos b hb hcb with ⟨hb_lt, _⟩ | ⟨_, hb_gt⟩
          · rw [hca.2] at hab; linarith
          · rw [hta]; exact hb_gt
        · have htb : τ_c b.1 = t_cor₂ := by rw [hcb.2, hTauCor hcv]
          rcases hSepPos a ha hca with ⟨_, ha_lt⟩ | ⟨ha_gt, _⟩
          · rw [htb]; exact ha_lt
          · rw [hcb.2] at hab; linarith
        · exact hNonCorMono a ha b hb hca hcb hab
      · intro a ha b hb hab
        exact hNonCorMono a ha b hb (fun h => hcv h.1) (fun h => hcv h.1) hab

    have hPwShift : (evs₁.map shiftEv).Pairwise (fun a b => a.1 < b.1) := by
      apply hPwMonoMap evs₁ shiftEv hPw₁
      intro a ha b hb hab
      exact hGlobalMono a ha b hb hab
    have hEq4 : evs₂.map mapEvIdx = evs₁.map shiftEv :=
      hEqOfLtPerm hPermShift hPwMap₂ hPwShift
    refine ⟨0, Nat.zero_le _, ?_⟩
    rw [← hMapSnd₂, hEq4, List.map_map, h_snd_shift]
    simp only [List.drop_zero, List.take_zero, List.append_nil]


theorem preserving_tri_corner_to_cyclic_event_sync (polys₁ polys₂ : List (List R3)) (scs : List ℕ) (q : ℕ)
    (i : Fin polys₁.length) (L₁ : List R3) (A B C : R3) (L₂ : List R3)
    (hCom : CommonTriRegular polys₁ polys₂ i L₁ A B C L₂)
    (hSync : TriCommonSync polys₁ polys₂ scs q i L₁ A B C L₂)
    (hPrev : polyEdgeSeg2D polys₁ i.val (L₁.length - 1) ∩
      triHull2D (projXY A, projXY B, projXY C) = {projXY A})
    (hNext : polyEdgeSeg2D polys₁ i.val (L₁.length + 1) ∩
      triHull2D (projXY A, projXY B, projXY C) = {projXY C})
    (hCorner : IsPreservingTriCorner polys₁ i L₁ A B C) :
    CyclicEventExtractionSync polys₁ polys₂ :=
by
  have hLoc := preserving_corner_local_crossing_sync polys₁ polys₂ scs q i L₁ A B C L₂
    hCom hSync hPrev hNext hCorner
  rcases hCom with ⟨hReg₁, hReg₂, hm, _, _, _, _, _⟩
  rcases hSync with ⟨hlen, _, hCat₁, hCat₂, _, _, _, hFree, _⟩
  unfold PreservingCornerCatalogSync at hLoc
  set crs₁ := rawPolyCrossings polys₁
  set crs₂ := rawPolyCrossings polys₂
  set m := L₁.length
  rcases hLoc with ⟨c_v, k_v, branch1, s_in, s_out, u₁, u₂, k_tri₂, h_cr, σ_cr, r_loc₁, r_loc₂,
    hc_v, hN₁, hk_v, hNonInc_in, hNonInc_v, hN₂_eq, hm_N₁, hk_in'_lt, hk_v'_lt, h_consec₂,
    hPv₂_in, hPv₂_v, hPv₂_out, hs_in_pos, hs_in_lt, hs_out_pos, hs_out_lt,
    hu₁_pos, hu₁_lt, hu₂_pos, hu₂_lt, hk_tri₂_or, hGermExt, hσ_loc, hisPos_loc, hStrands, hExt⟩
  set Pv₁ := polys₁.getD c_v []
  set Pv₂ := polys₂.getD c_v []
  set N₁ := Pv₁.length
  set N₂ := Pv₂.length
  set k_in := (k_v + N₁ - 1) % N₁
  set k_in' := shiftTriEdge i.val m c_v k_in
  set k_v' := shiftTriEdge i.val m c_v k_v
  set P_in := Pv₁.getD k_in 0
  set V := Pv₁.getD k_v 0
  set P_out := Pv₁.getD ((k_v + 1) % N₁) 0
  have hc_v₂ : c_v < polys₂.length := hlen ▸ hc_v
  have hPv₁_eq : Pv₁ = polys₁[c_v]'hc_v := List.getD_eq_getElem polys₁ [] hc_v
  have hPv₂_eq : Pv₂ = polys₂[c_v]'hc_v₂ := List.getD_eq_getElem polys₂ [] hc_v₂
  have hk_in_lt : k_in < N₁ := Nat.mod_lt _ (by omega)
  have h_consec₁ : (k_in + 1) % N₁ = k_v := by
    have hk_in_val : k_in = if k_v = 0 then N₁ - 1 else k_v - 1 := by
      change (k_v + N₁ - 1) % N₁ = _
      split_ifs with h0
      · subst h0; simp only [zero_add]; exact Nat.mod_eq_of_lt (by omega)
      · have h1 : k_v + N₁ - 1 = (k_v - 1) + N₁ := by omega
        rw [h1, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
    rw [hk_in_val]
    split_ifs with h0
    · subst h0; rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    · rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hk_v]
  have hk_in_ne_v : k_in ≠ k_v := by
    intro heq
    rw [heq] at h_consec₁
    by_cases hlt : k_v + 1 < N₁
    · rw [Nat.mod_eq_of_lt hlt] at h_consec₁; omega
    · have htop : k_v + 1 = N₁ := by omega
      rw [htop, Nat.mod_self] at h_consec₁; omega
  have hN₂_ge3 : 3 ≤ N₂ := by
    by_cases hcv : c_v = i.val
    · rw [if_pos hcv] at hN₂_eq; omega
    · rw [if_neg hcv] at hN₂_eq; omega
  have hk_in'_ne_v' : k_in' ≠ k_v' := by
    intro heq
    rw [heq] at h_consec₂
    by_cases hlt : k_v' + 1 < N₂
    · rw [Nat.mod_eq_of_lt hlt] at h_consec₂; omega
    · have htop : k_v' + 1 = N₂ := by omega
      rw [htop, Nat.mod_self] at h_consec₂; omega
  have shift_inj : ∀ {c k₁ k₂ : ℕ},
      (c, k₁) ≠ (i.val, m) → (c, k₂) ≠ (i.val, m) →
      shiftTriEdge i.val m c k₁ = shiftTriEdge i.val m c k₂ → k₁ = k₂ := by
    intro c k₁ k₂ h1 h2 heq
    simp only [shiftTriEdge] at heq
    by_cases hc : c = i.val
    · subst hc
      have hk1 : k₁ ≠ m := fun h => h1 (by rw [h])
      have hk2 : k₂ ≠ m := fun h => h2 (by rw [h])
      split_ifs at heq <;> omega
    · simp [hc] at heq
      exact heq
  have shift_ne_tri : ∀ {c k : ℕ},
      (c, k) ≠ (i.val, m) → (c = i.val → shiftTriEdge i.val m c k ≠ k_tri₂) := by
    intro c k hne hc
    subst hc
    have hk : k ≠ m := fun h => hne (by rw [h])
    simp only [shiftTriEdge, true_and]
    rcases hk_tri₂_or with hkt | hkt <;> split_ifs <;> omega
  refine ⟨hlen, ?_, ?_, h_cr, σ_cr, ?_, ?_⟩
  · intro cr hcr
    exact ⟨(hCat₁.2.1 cr hcr).1, (hCat₁.2.1 cr hcr).2.2.1⟩
  · intro cr hcr
    exact ⟨(hCat₂.2.1 cr hcr).1, (hCat₂.2.1 cr hcr).2.2.1⟩
  · intro r
    by_cases hr_ne : r.val ≠ r_loc₂.val
    · obtain ⟨_, _, hcr_eq, hBlk_eq, _, _, _, _⟩ := hExt r hr_ne
      refine ⟨?_, hBlk_eq⟩
      rw [hcr_eq]
    · push_neg at hr_ne
      have hr_loc₂_eq : (⟨r.val, Nat.lt_of_lt_of_eq r.isLt h_cr.symm⟩ : Fin crs₂.length) = r_loc₂ :=
        Fin.ext hr_ne
      have hr_fin₁ : r = ⟨r_loc₂.val, Nat.lt_of_lt_of_eq r_loc₂.isLt h_cr⟩ := Fin.ext hr_ne
      have hσ_r : σ_cr r = r_loc₁ := by rw [hr_fin₁]; exact hσ_loc
      have hcr₂_eq : crs₂[r.val]'(Nat.lt_of_lt_of_eq r.isLt h_cr.symm) =
          crs₂[r_loc₂.val]'r_loc₂.isLt := by congr 1
      have hcr₁_eq : crs₁[(σ_cr r).val]'(σ_cr r).isLt = crs₁[r_loc₁.val]'r_loc₁.isLt := by
        congr 1; exact congrArg Fin.val hσ_r
      dsimp only
      rw [hcr₂_eq, hcr₁_eq]
      refine ⟨hisPos_loc, ?_⟩
      let cA₁ : Fin polys₁.length := ⟨c_v, hc_v⟩
      let cB₂ : Fin polys₂.length := ⟨c_v, hc_v₂⟩
      have hN₁_PA : (polys₁[cA₁.val]'cA₁.isLt).length = N₁ := by
        dsimp only [cA₁, N₁]; rw [← hPv₁_eq]
      have hN₂_PB : (polys₂[cB₂.val]'cB₂.isLt).length = N₂ := by
        dsimp only [cB₂, N₂]; rw [← hPv₂_eq]
      let fin_in₁ : Fin (polys₁[cA₁.val]'cA₁.isLt).length := ⟨k_in, hN₁_PA ▸ hk_in_lt⟩
      let fin_v₁ : Fin (polys₁[cA₁.val]'cA₁.isLt).length := ⟨k_v, hN₁_PA ▸ hk_v⟩
      let fin_in₂ : Fin (polys₂[cB₂.val]'cB₂.isLt).length := ⟨k_in', hN₂_PB ▸ hk_in'_lt⟩
      let fin_v₂ : Fin (polys₂[cB₂.val]'cB₂.isLt).length := ⟨k_v', hN₂_PB ▸ hk_v'_lt⟩
      have hPA₁_in : (polys₁[cA₁.val]'cA₁.isLt)[fin_in₁.val]'fin_in₁.isLt = P_in := by
        dsimp only [P_in, fin_in₁, cA₁]
        rw [List.getD_eq_getElem Pv₁ 0 hk_in_lt]
        congr 1
        exact hPv₁_eq.symm
      have hPA₁_v : (polys₁[cA₁.val]'cA₁.isLt)[fin_v₁.val]'fin_v₁.isLt = V := by
        dsimp only [V, fin_v₁, cA₁]
        rw [List.getD_eq_getElem Pv₁ 0 hk_v]
        congr 1
        exact hPv₁_eq.symm
      have hPA₁_in_next :
          (polys₁[cA₁.val]'cA₁.isLt)[(fin_in₁.val + 1) % (polys₁[cA₁.val]'cA₁.isLt).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt fin_in₁.isLt)) = V := by
        have hmod : (fin_in₁.val + 1) % (polys₁[cA₁.val]'cA₁.isLt).length = k_v := by
          dsimp only [fin_in₁]; rw [hN₁_PA]; exact h_consec₁
        rw [← hPA₁_v]
        congr 1
      have hPA₁_v_next :
          (polys₁[cA₁.val]'cA₁.isLt)[(fin_v₁.val + 1) % (polys₁[cA₁.val]'cA₁.isLt).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt fin_v₁.isLt)) = P_out := by
        have hlt_out : (k_v + 1) % N₁ < N₁ := Nat.mod_lt _ (by omega)
        dsimp only [P_out, fin_v₁, cA₁]
        rw [List.getD_eq_getElem Pv₁ 0 hlt_out]
        congr 1
        · exact hPv₁_eq.symm
        · rw [hN₁_PA]
      have hPB₂_in : (polys₂[cB₂.val]'cB₂.isLt)[fin_in₂.val]'fin_in₂.isLt = P_in := by
        rw [← hPv₂_in, List.getD_eq_getElem Pv₂ 0 hk_in'_lt]
        dsimp only [fin_in₂, cB₂]
        congr 1
        exact hPv₂_eq.symm
      have hPB₂_v : (polys₂[cB₂.val]'cB₂.isLt)[fin_v₂.val]'fin_v₂.isLt = V := by
        rw [← hPv₂_v, List.getD_eq_getElem Pv₂ 0 hk_v'_lt]
        dsimp only [fin_v₂, cB₂]
        congr 1
        exact hPv₂_eq.symm
      have hPB₂_in_next :
          (polys₂[cB₂.val]'cB₂.isLt)[(fin_in₂.val + 1) % (polys₂[cB₂.val]'cB₂.isLt).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt fin_in₂.isLt)) = V := by
        have hmod : (fin_in₂.val + 1) % (polys₂[cB₂.val]'cB₂.isLt).length = k_v' := by
          dsimp only [fin_in₂]; rw [hN₂_PB]; exact h_consec₂
        rw [← hPB₂_v]
        congr 1
      have hPB₂_v_next :
          (polys₂[cB₂.val]'cB₂.isLt)[(fin_v₂.val + 1) % (polys₂[cB₂.val]'cB₂.isLt).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt fin_v₂.isLt)) = P_out := by
        have hlt_out : (k_v' + 1) % N₂ < N₂ := Nat.mod_lt _ (by omega)
        rw [← hPv₂_out, List.getD_eq_getElem Pv₂ 0 hlt_out]
        dsimp only [fin_v₂, cB₂]
        congr 1
        · exact hPv₂_eq.symm
        · rw [hN₂_PB]
      cases branch1 with
      | true =>
          apply two_edge_corner_pullback_crossing_block_eq polys₁ polys₂ cA₁ cB₂
            fin_in₁ fin_in₂ fin_v₂ P_in V P_out r_loc₁ r_loc₂ s_in s_out
            hReg₁ hReg₂ hCat₁ hCat₂
          · dsimp only [fin_in₂, fin_v₂]; rw [hN₂_PB]; exact h_consec₂
          · exact hPA₁_in
          · exact hPA₁_in_next
          · exact hPB₂_in
          · exact hPB₂_v
          · exact hPB₂_v_next
          · exact hs_in_pos
          · exact hs_in_lt
          · exact hs_out_pos
          · exact hs_out_lt
          · exact hisPos_loc
          · rcases hStrands with ⟨hU1, _, hU2, _⟩ | ⟨_, hO1, _, hO2⟩
            · left
              simp only [ite_true] at hU1 hU2
              exact ⟨(Prod.mk.inj hU1).1, (Prod.mk.inj (Prod.mk.inj hU1).2).1,
                (Prod.mk.inj (Prod.mk.inj hU1).2).2,
                (Prod.mk.inj hU2).1, (Prod.mk.inj (Prod.mk.inj hU2).2).1,
                (Prod.mk.inj (Prod.mk.inj hU2).2).2⟩
            · right
              simp only [ite_true] at hO1 hO2
              exact ⟨(Prod.mk.inj hO1).1, (Prod.mk.inj (Prod.mk.inj hO1).2).1,
                (Prod.mk.inj (Prod.mk.inj hO1).2).2,
                (Prod.mk.inj hO2).1, (Prod.mk.inj (Prod.mk.inj hO2).2).1,
                (Prod.mk.inj (Prod.mk.inj hO2).2).2⟩
          · intro cr hcr
            rw [List.mem_iff_getElem] at hcr
            rcases hcr with ⟨idx, hidx, rfl⟩
            by_cases hidx_eq : idx = r_loc₂.val
            · have hcr_loc₂ : crs₂[idx]'hidx = crs₂[r_loc₂.val]'r_loc₂.isLt := by
                congr 1
              rw [hcr_loc₂]
              rcases hStrands with ⟨_, _, hU2, hO2⟩ | ⟨_, _, hU2, hO2⟩
              · simp only [ite_true] at hU2 hO2
                have hcU := (Prod.mk.inj hU2).1
                have hkU := (Prod.mk.inj (Prod.mk.inj hU2).2).1
                have hsU := (Prod.mk.inj (Prod.mk.inj hU2).2).2
                have hcO := (Prod.mk.inj hO2).1
                have hkO := (Prod.mk.inj (Prod.mk.inj hO2).2).1
                refine ⟨?_, ?_, ?_, ?_⟩
                · rintro ⟨_, hk, _⟩; dsimp only [fin_in₂] at hk; exact hk_in'_ne_v' (hk.symm.trans hkU)
                · rintro ⟨hc, hk, _⟩
                  dsimp only [cB₂] at hc; dsimp only [fin_in₂] at hk
                  exact shift_ne_tri hNonInc_in.2.2.2.1 (hc.symm.trans hcO) (hk.symm.trans hkO)
                · rintro ⟨_, _, hs⟩; rw [hsU] at hs; exact lt_irrefl _ hs
                · rintro ⟨hc, hk, _⟩
                  dsimp only [cB₂] at hc; dsimp only [fin_v₂] at hk
                  exact shift_ne_tri hNonInc_v.2.2.2.1 (hc.symm.trans hcO) (hk.symm.trans hkO)
              · simp only [ite_true] at hU2 hO2
                have hcU := (Prod.mk.inj hU2).1
                have hkU := (Prod.mk.inj (Prod.mk.inj hU2).2).1
                have hcO := (Prod.mk.inj hO2).1
                have hkO := (Prod.mk.inj (Prod.mk.inj hO2).2).1
                have hsO := (Prod.mk.inj (Prod.mk.inj hO2).2).2
                refine ⟨?_, ?_, ?_, ?_⟩
                · rintro ⟨hc, hk, _⟩
                  dsimp only [cB₂] at hc; dsimp only [fin_in₂] at hk
                  exact shift_ne_tri hNonInc_in.2.2.2.1 (hc.symm.trans hcU) (hk.symm.trans hkU)
                · rintro ⟨_, hk, _⟩; dsimp only [fin_in₂] at hk; exact hk_in'_ne_v' (hk.symm.trans hkO)
                · rintro ⟨hc, hk, _⟩
                  dsimp only [cB₂] at hc; dsimp only [fin_v₂] at hk
                  exact shift_ne_tri hNonInc_v.2.2.2.1 (hc.symm.trans hcU) (hk.symm.trans hkU)
                · rintro ⟨_, _, hs⟩; rw [hsO] at hs; exact lt_irrefl _ hs
            · let idx₁ : Fin crs₁.length := ⟨idx, Nat.lt_of_lt_of_eq hidx h_cr⟩
              obtain ⟨hneU, hneO, hcr_eq, _, hU_in, hO_in, hU_v, hO_v⟩ := hExt idx₁ hidx_eq
              have hget_eq : crs₂[idx]'hidx = crs₂[idx₁.val]'(Nat.lt_of_lt_of_eq idx₁.isLt h_cr.symm) := rfl
              rw [hget_eq, hcr_eq]
              refine ⟨?_, ?_, ?_, ?_⟩
              · rintro ⟨hc, hk, hs⟩
                dsimp only [cB₂, fin_in₂] at hc hk hs
                have hc' : (crs₁[(σ_cr idx₁).val]'(σ_cr idx₁).isLt).cU = c_v := hc
                have hneU' : (c_v, (crs₁[(σ_cr idx₁).val]'(σ_cr idx₁).isLt).kU) ≠ (i.val, m) := by
                  rwa [← hc']
                have hk_eq : shiftTriEdge i.val m c_v (crs₁[(σ_cr idx₁).val]'(σ_cr idx₁).isLt).kU =
                    shiftTriEdge i.val m c_v k_in := by
                  conv_lhs => rw [← hc']
                  exact hk
                have hk' : (crs₁[(σ_cr idx₁).val]'(σ_cr idx₁).isLt).kU = k_in :=
                  shift_inj hneU' hNonInc_in.2.2.2.1 hk_eq
                exact lt_irrefl _ (lt_of_le_of_lt hs (hU_in ⟨hc', hk'⟩))
              · rintro ⟨hc, hk, hs⟩
                dsimp only [cB₂, fin_in₂] at hc hk hs
                have hc' : (crs₁[(σ_cr idx₁).val]'(σ_cr idx₁).isLt).cO = c_v := hc
                have hneO' : (c_v, (crs₁[(σ_cr idx₁).val]'(σ_cr idx₁).isLt).kO) ≠ (i.val, m) := by
                  rwa [← hc']
                have hk_eq : shiftTriEdge i.val m c_v (crs₁[(σ_cr idx₁).val]'(σ_cr idx₁).isLt).kO =
                    shiftTriEdge i.val m c_v k_in := by
                  conv_lhs => rw [← hc']
                  exact hk
                have hk' : (crs₁[(σ_cr idx₁).val]'(σ_cr idx₁).isLt).kO = k_in :=
                  shift_inj hneO' hNonInc_in.2.2.2.1 hk_eq
                exact lt_irrefl _ (lt_of_le_of_lt hs (hO_in ⟨hc', hk'⟩))
              · rintro ⟨hc, hk, hs⟩
                dsimp only [cB₂, fin_v₂] at hc hk hs
                have hc' : (crs₁[(σ_cr idx₁).val]'(σ_cr idx₁).isLt).cU = c_v := hc
                have hneU' : (c_v, (crs₁[(σ_cr idx₁).val]'(σ_cr idx₁).isLt).kU) ≠ (i.val, m) := by
                  rwa [← hc']
                have hk_eq : shiftTriEdge i.val m c_v (crs₁[(σ_cr idx₁).val]'(σ_cr idx₁).isLt).kU =
                    shiftTriEdge i.val m c_v k_v := by
                  conv_lhs => rw [← hc']
                  exact hk
                have hk' : (crs₁[(σ_cr idx₁).val]'(σ_cr idx₁).isLt).kU = k_v :=
                  shift_inj hneU' hNonInc_v.2.2.2.1 hk_eq
                exact lt_asymm hs (hU_v ⟨hc', hk'⟩)
              · rintro ⟨hc, hk, hs⟩
                dsimp only [cB₂, fin_v₂] at hc hk hs
                have hc' : (crs₁[(σ_cr idx₁).val]'(σ_cr idx₁).isLt).cO = c_v := hc
                have hneO' : (c_v, (crs₁[(σ_cr idx₁).val]'(σ_cr idx₁).isLt).kO) ≠ (i.val, m) := by
                  rwa [← hc']
                have hk_eq : shiftTriEdge i.val m c_v (crs₁[(σ_cr idx₁).val]'(σ_cr idx₁).isLt).kO =
                    shiftTriEdge i.val m c_v k_v := by
                  conv_lhs => rw [← hc']
                  exact hk
                have hk' : (crs₁[(σ_cr idx₁).val]'(σ_cr idx₁).isLt).kO = k_v :=
                  shift_inj hneO' hNonInc_v.2.2.2.1 hk_eq
                exact lt_asymm hs (hO_v ⟨hc', hk'⟩)
          · exact hGermExt
      | false =>
          symm
          apply two_edge_corner_pullback_crossing_block_eq polys₂ polys₁ cB₂ cA₁
            fin_in₂ fin_in₁ fin_v₁ P_in V P_out r_loc₂ r_loc₁ s_in s_out
            hReg₂ hReg₁ hCat₂ hCat₁
          · dsimp only [fin_in₁, fin_v₁]; rw [hN₁_PA]; exact h_consec₁
          · exact hPB₂_in
          · exact hPB₂_in_next
          · exact hPA₁_in
          · exact hPA₁_v
          · exact hPA₁_v_next
          · exact hs_in_pos
          · exact hs_in_lt
          · exact hs_out_pos
          · exact hs_out_lt
          · exact hisPos_loc.symm
          · rcases hStrands with ⟨hU1, _, hU2, _⟩ | ⟨_, hO1, _, hO2⟩
            · left
              simp only [Bool.false_eq_true, ↓reduceIte] at hU1 hU2
              exact ⟨(Prod.mk.inj hU2).1, (Prod.mk.inj (Prod.mk.inj hU2).2).1,
                (Prod.mk.inj (Prod.mk.inj hU2).2).2,
                (Prod.mk.inj hU1).1, (Prod.mk.inj (Prod.mk.inj hU1).2).1,
                (Prod.mk.inj (Prod.mk.inj hU1).2).2⟩
            · right
              simp only [Bool.false_eq_true, ↓reduceIte] at hO1 hO2
              exact ⟨(Prod.mk.inj hO2).1, (Prod.mk.inj (Prod.mk.inj hO2).2).1,
                (Prod.mk.inj (Prod.mk.inj hO2).2).2,
                (Prod.mk.inj hO1).1, (Prod.mk.inj (Prod.mk.inj hO1).2).1,
                (Prod.mk.inj (Prod.mk.inj hO1).2).2⟩
          · intro cr hcr
            rw [List.mem_iff_getElem] at hcr
            rcases hcr with ⟨idx, hidx, rfl⟩
            let idx₁ : Fin crs₁.length := ⟨idx, hidx⟩
            let r₂ : Fin crs₁.length := σ_cr.symm idx₁
            have hσ_r₂ : σ_cr r₂ = idx₁ := σ_cr.apply_symm_apply idx₁
            by_cases hr₂_eq : r₂.val = r_loc₂.val
            · have hr₂_fin : r₂ = ⟨r_loc₂.val, Nat.lt_of_lt_of_eq r_loc₂.isLt h_cr⟩ := Fin.ext hr₂_eq
              have hidx₁_eq : idx₁ = r_loc₁ := by rw [← hσ_r₂, hr₂_fin, hσ_loc]
              have hcr_loc₁ : crs₁[idx]'hidx = crs₁[r_loc₁.val]'r_loc₁.isLt := by
                congr 1; exact congrArg Fin.val hidx₁_eq
              rw [hcr_loc₁]
              rcases hStrands with ⟨hU1, hO1, _, _⟩ | ⟨hU1, hO1, _, _⟩
              · simp only [Bool.false_eq_true, ↓reduceIte] at hU1 hO1
                have hcU := (Prod.mk.inj hU1).1
                have hkU := (Prod.mk.inj (Prod.mk.inj hU1).2).1
                have hsU := (Prod.mk.inj (Prod.mk.inj hU1).2).2
                have hcO := (Prod.mk.inj hO1).1
                have hkO := (Prod.mk.inj (Prod.mk.inj hO1).2).1
                refine ⟨?_, ?_, ?_, ?_⟩
                · rintro ⟨_, hk, _⟩; dsimp only [fin_in₁] at hk; exact hk_in_ne_v (hk.symm.trans hkU)
                · rintro ⟨hc, hk, _⟩
                  dsimp only [cA₁, fin_in₁] at hc hk
                  exact hNonInc_in.2.2.2.1 (Prod.ext (hc.symm.trans hcO) (hk.symm.trans hkO))
                · rintro ⟨_, _, hs⟩; rw [hsU] at hs; exact lt_irrefl _ hs
                · rintro ⟨hc, hk, _⟩
                  dsimp only [cA₁, fin_v₁] at hc hk
                  exact hNonInc_v.2.2.2.1 (Prod.ext (hc.symm.trans hcO) (hk.symm.trans hkO))
              · simp only [Bool.false_eq_true, ↓reduceIte] at hU1 hO1
                have hcU := (Prod.mk.inj hU1).1
                have hkU := (Prod.mk.inj (Prod.mk.inj hU1).2).1
                have hcO := (Prod.mk.inj hO1).1
                have hkO := (Prod.mk.inj (Prod.mk.inj hO1).2).1
                have hsO := (Prod.mk.inj (Prod.mk.inj hO1).2).2
                refine ⟨?_, ?_, ?_, ?_⟩
                · rintro ⟨hc, hk, _⟩
                  dsimp only [cA₁, fin_in₁] at hc hk
                  exact hNonInc_in.2.2.2.1 (Prod.ext (hc.symm.trans hcU) (hk.symm.trans hkU))
                · rintro ⟨_, hk, _⟩; dsimp only [fin_in₁] at hk; exact hk_in_ne_v (hk.symm.trans hkO)
                · rintro ⟨hc, hk, _⟩
                  dsimp only [cA₁, fin_v₁] at hc hk
                  exact hNonInc_v.2.2.2.1 (Prod.ext (hc.symm.trans hcU) (hk.symm.trans hkU))
                · rintro ⟨_, _, hs⟩; rw [hsO] at hs; exact lt_irrefl _ hs
            · obtain ⟨_, _, _, _, hU_in, hO_in, hU_v, hO_v⟩ := hExt r₂ hr₂_eq
              have hget_eq : crs₁[idx]'hidx = crs₁[(σ_cr r₂).val]'(σ_cr r₂).isLt := by
                congr 1; exact (congrArg Fin.val hσ_r₂).symm
              rw [hget_eq]
              refine ⟨?_, ?_, ?_, ?_⟩
              · rintro ⟨hc, hk, hs⟩
                dsimp only [cA₁, fin_in₁] at hc hk
                exact lt_irrefl _ (lt_of_le_of_lt hs (hU_in ⟨hc, hk⟩))
              · rintro ⟨hc, hk, hs⟩
                dsimp only [cA₁, fin_in₁] at hc hk
                exact lt_irrefl _ (lt_of_le_of_lt hs (hO_in ⟨hc, hk⟩))
              · rintro ⟨hc, hk, hs⟩
                dsimp only [cA₁, fin_v₁] at hc hk
                exact lt_asymm hs (hU_v ⟨hc, hk⟩)
              · rintro ⟨hc, hk, hs⟩
                dsimp only [cA₁, fin_v₁] at hc hk
                exact lt_asymm hs (hO_v ⟨hc, hk⟩)
          · intro α hα
            exact (hGermExt α hα).symm
  · intro c hc
    refine ⟨fun _ => hFree c hc, ?_⟩
    exact single_corner_slide_cyclic_event_rot polys₁.length crs₁ crs₂
      i.val m c_v N₁ N₂ k_v s_in s_out u₁ u₂ k_tri₂ branch1
      h_cr σ_cr r_loc₁ r_loc₂
      i.isLt hc_v hm hN₁ hk_v
      hNonInc_in.2.2.1 hNonInc_in.2.2.2.1 hNonInc_in.2.2.2.2
      hNonInc_v.2.2.1 hNonInc_v.2.2.2.1 hNonInc_v.2.2.2.2
      hN₂_eq hm_N₁
      hs_in_pos hs_in_lt hs_out_pos hs_out_lt
      hu₁_pos hu₁_lt hu₂_pos hu₂_lt
      hk_tri₂_or
      (fun cr hcr => by
        obtain ⟨_, hkU_lt, _, hkO_lt, hsU1, hsU2, hsO1, hsO2, _, _⟩ := hCat₁.2.1 cr hcr
        exact ⟨hsU1, hsU2, hsO1, hsO2,
          fun hcU => by dsimp only [N₁, Pv₁]; rwa [← hcU],
          fun hcO => by dsimp only [N₁, Pv₁]; rwa [← hcO]⟩)
      (fun c' hc' => ⟨hCat₁.2.2.2.2 c' hc', hCat₂.2.2.2.2 c' (hlen ▸ hc')⟩)
      hσ_loc hisPos_loc hStrands
      (fun r₂ hr₂ => by
        obtain ⟨h1, h2, h3, _, h5, h6, h7, h8⟩ := hExt r₂ hr₂
        exact ⟨h1, h2, h3, h5, h6, h7, h8⟩)
      c hc


theorem cyclic_and_preserving_to_perm_equiv (polys₁ polys₂ : List (List R3)) (scs : List ℕ) (q : ℕ)
    (hSurf : IsValidSurfLabeling polys₁ scs q)
    (hVal₁ : IsValidCheckerboardLink (extractCheckerboardLink polys₁ scs q))
    (hVal₂ : IsValidCheckerboardLink (extractCheckerboardLink polys₂ scs q))
    (hStep : IsPreservingStepWithSync polys₁ polys₂ scs q) :
    DiagramPermEquiv
      (extractCheckerboardLink polys₁ scs q)
      (extractCheckerboardLink polys₂ scs q) :=
by
  rcases hStep with ⟨hReg₁, hReg₂, hlen, i, hOther, hShift⟩ |
    ⟨i, L₁, A, B, C, L₂, hCom, hSync, hPrev, hNext, hChords | hCorner⟩
  · exact perm_equiv_of_cyclic_event_sync polys₁ polys₂ scs q
      (cyclic_shift_to_cyclic_event_sync polys₁ polys₂ hReg₁ hReg₂ hlen i hOther hShift)
  · exact perm_equiv_of_cyclic_event_sync polys₁ polys₂ scs q
      (preserving_tri_chords_to_cyclic_event_sync polys₁ polys₂ scs q i L₁ A B C L₂
        hCom hSync hPrev hNext hChords)
  · exact perm_equiv_of_cyclic_event_sync polys₁ polys₂ scs q
      (preserving_tri_corner_to_cyclic_event_sync polys₁ polys₂ scs q i L₁ A B C L₂
        hCom hSync hPrev hNext hCorner)


theorem curl_stabilizes_valid_and_sigma_perm : CurlStabilizesValidSpec :=
by
  have fin4_cases : ∀ j : ℕ, j < 4 → j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega

  
  have hArcsLen : ∀ D : PlanarDiagram, (diagramAllArcsFlat D).length = 4 * D.length := by
    intro D
    induction D with
    | nil => rfl
    | cons hd tl ih =>
        change ([hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1] ++ diagramAllArcsFlat tl).length =
          4 * (tl.length + 1)
        simp only [List.length_append, List.length_cons, List.length_nil, ih]
        omega

  have hArcsAppend : ∀ D₁ D₂ : PlanarDiagram,
      diagramAllArcsFlat (D₁ ++ D₂) = diagramAllArcsFlat D₁ ++ diagramAllArcsFlat D₂ := by
    intro D₁ D₂
    unfold diagramAllArcsFlat
    exact List.flatMap_append

  have hArcsGetD : ∀ (D : PlanarDiagram) (r : ℕ) (hr : r < D.length) (j : ℕ), j < 4 →
      (diagramAllArcsFlat D).getD (4 * r + j) 0 =
        let c := D[r]'hr
        match j with
        | 0 => c.1
        | 1 => c.2.1
        | 2 => c.2.2.1
        | _ => c.2.2.2.1 := by
    intro D
    induction D with
    | nil =>
        intro r hr
        exact False.elim (Nat.not_lt_zero r hr)
    | cons hd tl ih =>
        intro r hr j hj
        change ([hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1] ++ diagramAllArcsFlat tl).getD (4 * r + j) 0 = _
        rcases r with _ | r'
        · rw [List.getD_append _ _ 0 (4 * 0 + j) (by simp; omega)]
          rcases fin4_cases j hj with rfl | rfl | rfl | rfl <;> rfl
        · have hge : ([hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1] : List ℕ).length ≤ 4 * (r' + 1) + j := by
            simp; omega
          rw [List.getD_append_right _ _ 0 (4 * (r' + 1) + j) hge]
          have hsub : 4 * (r' + 1) + j - ([hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1] : List ℕ).length =
              4 * r' + j := by simp; omega
          rw [hsub]
          have hr' : r' < tl.length := by simp at hr; omega
          simpa using ih r' hr' j hj

  
  have hInsPerm : ∀ (x : ℕ) (ys : List ℕ), (insertSortedNat x ys).Perm (x :: ys) := by
    intro x ys
    induction ys with
    | nil => exact List.Perm.refl _
    | cons y rest ih =>
        unfold insertSortedNat
        split_ifs with hxy
        · exact List.Perm.refl _
        · exact (ih.cons y).trans (List.Perm.swap x y rest)

  have hSortPerm : ∀ xs : List ℕ, (sortNatList xs).Perm xs := by
    intro xs
    induction xs with
    | nil => exact List.Perm.refl _
    | cons x rest ih =>
        unfold sortNatList
        exact (hInsPerm x (sortNatList rest)).trans (ih.cons x)

  have hInsPairwise : ∀ (x : ℕ) (ys : List ℕ),
      List.Pairwise (· ≤ ·) ys → List.Pairwise (· ≤ ·) (insertSortedNat x ys) := by
    intro x ys
    induction ys with
    | nil =>
        intro _
        exact List.pairwise_singleton _ _
    | cons y rest ih =>
        intro hpw
        rw [List.pairwise_cons] at hpw
        rcases hpw with ⟨hy, hrest⟩
        unfold insertSortedNat
        split_ifs with hxy
        · have hle : x ≤ y := Nat.ble_eq.mp hxy
          rw [List.pairwise_cons]
          refine ⟨?_, List.pairwise_cons.mpr ⟨hy, hrest⟩⟩
          intro z hz
          simp only [List.mem_cons] at hz
          rcases hz with rfl | hz'
          · exact hle
          · exact Nat.le_trans hle (hy z hz')
        · have hgt : ¬ x ≤ y := fun hle => hxy (Nat.ble_eq.mpr hle)
          have hyx : y ≤ x := by omega
          rw [List.pairwise_cons]
          refine ⟨?_, ih hrest⟩
          intro z hz
          have hz_mem : z ∈ x :: rest := (hInsPerm x rest).mem_iff.mp hz
          simp only [List.mem_cons] at hz_mem
          rcases hz_mem with rfl | hz'
          · exact hyx
          · exact hy z hz'

  have hSortPairwise : ∀ xs : List ℕ, List.Pairwise (· ≤ ·) (sortNatList xs) := by
    intro xs
    induction xs with
    | nil => exact List.Pairwise.nil
    | cons x rest ih => exact hInsPairwise x (sortNatList rest) ih

  let stdArcs : ℕ → List ℕ := fun m => (List.range m).flatMap (fun k => [k + 1, k + 1])

  have hStdSucc : ∀ m : ℕ, stdArcs (m + 1) = stdArcs m ++ [m + 1, m + 1] := by
    intro m
    dsimp only [stdArcs]
    rw [List.range_succ, List.flatMap_append]
    rfl

  have hStdMem : ∀ m a : ℕ, a ∈ stdArcs m ↔ 1 ≤ a ∧ a ≤ m := by
    intro m
    induction m with
    | zero =>
        intro a
        dsimp [stdArcs]
        simp only [List.flatMap_nil, List.not_mem_nil, false_iff]
        omega
    | succ m ih =>
        intro a
        rw [hStdSucc m, List.mem_append, ih]
        simp only [List.mem_cons, List.not_mem_nil, or_false, or_self]
        omega

  have hStdCount : ∀ m a : ℕ,
      List.count a (stdArcs m) = if 1 ≤ a ∧ a ≤ m then 2 else 0 := by
    intro m
    induction m with
    | zero =>
        intro a
        dsimp [stdArcs]
        simp only [List.flatMap_nil, List.count_nil]
        split_ifs <;> omega
    | succ m ih =>
        intro a
        rw [hStdSucc m, List.count_append, ih]
        simp only [List.count_cons, List.count_nil, beq_iff_eq]
        split_ifs <;> omega

  have hStdPairwise : ∀ m : ℕ, List.Pairwise (· ≤ ·) (stdArcs m) := by
    intro m
    induction m with
    | zero =>
        dsimp [stdArcs]
        exact List.Pairwise.nil
    | succ m ih =>
        rw [hStdSucc m, List.pairwise_append]
        refine ⟨ih, ?_, ?_⟩
        · rw [List.pairwise_cons]
          exact ⟨fun a' ha' => by simp at ha'; omega, List.pairwise_singleton _ _⟩
        · intro a ha b hb
          have ha' := (hStdMem m a).mp ha
          simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hb
          omega

  have hWFIff : ∀ D : PlanarDiagram,
      IsWellFormedDiagram D ↔
        1 ≤ D.length ∧
        ∀ a : ℕ, List.count a (diagramAllArcsFlat D) =
          if 1 ≤ a ∧ a ≤ 2 * D.length then 2 else 0 := by
    intro D
    unfold IsWellFormedDiagram isWellFormedDiagramBool
    change (Nat.ble 1 D.length && (sortNatList (diagramAllArcsFlat D) == stdArcs (2 * D.length))) = true ↔ _
    rw [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq]
    constructor
    · rintro ⟨hlen, hsort⟩
      refine ⟨hlen, ?_⟩
      intro a
      have hp : (diagramAllArcsFlat D).Perm (stdArcs (2 * D.length)) := by
        rw [← hsort]
        exact (hSortPerm _).symm
      rw [hp.count_eq, hStdCount]
    · rintro ⟨hlen, hcnt⟩
      refine ⟨hlen, ?_⟩
      have hp1 : (diagramAllArcsFlat D).Perm (stdArcs (2 * D.length)) := by
        rw [List.perm_iff_count]
        intro a
        rw [hcnt a, hStdCount]
      have hp2 : (sortNatList (diagramAllArcsFlat D)).Perm (stdArcs (2 * D.length)) :=
        (hSortPerm _).trans hp1
      exact List.Perm.eq_of_pairwise
        (fun _ _ _ _ h1 h2 => Nat.le_antisymm h1 h2)
        (hSortPairwise _)
        (hStdPairwise _)
        hp2

  
  have hFilterCount : ∀ (L : List ℕ) (f : ℕ → ℕ) (a : ℕ),
      (L.filter (fun q => f q == a)).length = List.count a (L.map f) := by
    intro L f a
    induction L with
    | nil => simp
    | cons x xs ih =>
        simp only [List.filter_cons, List.map_cons, List.count_cons]
        split_ifs with h
        · simp [ih]
        · simp [ih]

  have hWFPartner : ∀ D : PlanarDiagram, IsWellFormedDiagram D →
      (∀ p < 4 * D.length,
        (diagramAllArcsFlat D).getD p 0 ∈ Set.Icc 1 (2 * D.length) ∧
        sigmaArcFlat D p < 4 * D.length ∧
        sigmaArcFlat D p ≠ p ∧
        sigmaArcFlat D (sigmaArcFlat D p) = p ∧
        (diagramAllArcsFlat D).getD (sigmaArcFlat D p) 0 = (diagramAllArcsFlat D).getD p 0) ∧
      (∀ p q : ℕ, p < 4 * D.length → q < 4 * D.length → q ≠ p →
        ((diagramAllArcsFlat D).getD q 0 = (diagramAllArcsFlat D).getD p 0 ↔
          q = sigmaArcFlat D p)) := by
    intro D hWF
    obtain ⟨_, hcnt⟩ := (hWFIff D).mp hWF
    let arcs := diagramAllArcsFlat D
    have harcs_len : arcs.length = 4 * D.length := hArcsLen D
    have hmap_arcs : (List.range (4 * D.length)).map (fun q => arcs.getD q 0) = arcs := by
      apply List.ext_getElem (by simp [harcs_len])
      intro m hm₁ hm₂
      simp only [List.getElem_map, List.getElem_range]
      exact List.getD_eq_getElem arcs 0 hm₂
    have hCore : ∀ p < 4 * D.length,
        arcs.getD p 0 ∈ Set.Icc 1 (2 * D.length) ∧
        sigmaArcFlat D p < 4 * D.length ∧
        sigmaArcFlat D p ≠ p ∧
        arcs.getD (sigmaArcFlat D p) 0 = arcs.getD p 0 ∧
        (∀ q < 4 * D.length, q ≠ p → (arcs.getD q 0 = arcs.getD p 0 ↔ q = sigmaArcFlat D p)) := by
      intro p hp
      let a := arcs.getD p 0
      have hp_len : p < arcs.length := by omega
      have ha_mem : a ∈ arcs := by
        have h_eq : a = arcs[p]'hp_len := List.getD_eq_getElem arcs 0 hp_len
        rw [h_eq]
        exact List.getElem_mem hp_len
      have ha_pos : 0 < List.count a arcs := List.count_pos_iff.mpr ha_mem
      have ha_icc : 1 ≤ a ∧ a ≤ 2 * D.length := by
        have hc := hcnt a
        change List.count a arcs = _ at hc
        split_ifs at hc with h
        · exact h
        · omega
      have ha_cnt2 : List.count a arcs = 2 := by
        have hc := hcnt a
        change List.count a arcs = _ at hc
        rw [hc]
        simp [ha_icc]
      let all_a := (List.range (4 * D.length)).filter (fun q => arcs.getD q 0 == a)
      have hall_len : all_a.length = 2 := by
        dsimp only [all_a]
        rw [hFilterCount, hmap_arcs, ha_cnt2]
      have hall_nd : all_a.Nodup := List.Nodup.filter _ List.nodup_range
      have hall_mem : ∀ q : ℕ, q ∈ all_a ↔ q < 4 * D.length ∧ arcs.getD q 0 = a := by
        intro q
        simp [all_a, beq_iff_eq]
      have hp_in : p ∈ all_a := (hall_mem p).mpr ⟨hp, rfl⟩
      rcases h_eq_all : all_a with _ | ⟨x, _ | ⟨y, _ | _⟩⟩
      · rw [h_eq_all] at hall_len; simp at hall_len
      · rw [h_eq_all] at hall_len; simp at hall_len
      · rw [h_eq_all] at hall_nd hp_in
        have hxy_ne : x ≠ y := by simpa using (List.nodup_cons.mp hall_nd).1
        have hx_spec : x < 4 * D.length ∧ arcs.getD x 0 = a :=
          (hall_mem x).mp (by rw [h_eq_all]; simp)
        have hy_spec : y < 4 * D.length ∧ arcs.getD y 0 = a :=
          (hall_mem y).mp (by rw [h_eq_all]; simp)
        let q₀ := if p = x then y else x
        have hp_xy : p = x ∨ p = y := by simpa using hp_in
        have hq₀_lt : q₀ < 4 * D.length := by
          dsimp only [q₀]; split_ifs <;> [exact hy_spec.1; exact hx_spec.1]
        have hq₀_lbl : arcs.getD q₀ 0 = a := by
          dsimp only [q₀]; split_ifs <;> [exact hy_spec.2; exact hx_spec.2]
        have hq₀_ne : q₀ ≠ p := by
          dsimp only [q₀]
          rcases hp_xy with rfl | rfl
          · simp [Ne.symm hxy_ne]
          · simp [Ne.symm hxy_ne, hxy_ne]
        have hq₀_uniq : ∀ q < 4 * D.length, q ≠ p → (arcs.getD q 0 = a ↔ q = q₀) := by
          intro q hq hqp
          constructor
          · intro hql
            have hqm : q ∈ ([x, y] : List ℕ) := by
              rw [← h_eq_all]
              exact (hall_mem q).mpr ⟨hq, hql⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
            dsimp only [q₀]
            rcases hp_xy with rfl | rfl
            · rcases hqm with rfl | rfl
              · exact False.elim (hqp rfl)
              · simp
            · rcases hqm with rfl | rfl
              · simp [Ne.symm hxy_ne]
              · exact False.elim (hqp rfl)
          · rintro rfl
            exact hq₀_lbl
        have hsig_eq : sigmaArcFlat D p = q₀ := by
          unfold sigmaArcFlat
          change (match (List.range (4 * D.length)).find? (fun q => (q != p) && (arcs.getD q 0 == a)) with
            | some q => q
            | none => p) = q₀
          have hpred_q₀ : ((q₀ != p) && (arcs.getD q₀ 0 == a)) = true := by
            rw [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
            exact ⟨hq₀_ne, hq₀_lbl⟩
          rcases hfind : (List.range (4 * D.length)).find? (fun q => (q != p) && (arcs.getD q 0 == a)) with _ | q₁
          · exfalso
            exact List.find?_eq_none.mp hfind q₀ (List.mem_range.mpr hq₀_lt) hpred_q₀
          · have hq₁_mem : q₁ < 4 * D.length := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
            have hq₁_pred := List.find?_some hfind
            rw [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hq₁_pred
            exact (hq₀_uniq q₁ hq₁_mem hq₁_pred.1).mp hq₁_pred.2
        rw [hsig_eq]
        exact ⟨ha_icc, hq₀_lt, hq₀_ne, hq₀_lbl, hq₀_uniq⟩
      · rw [h_eq_all] at hall_len; simp at hall_len
    refine ⟨?_, ?_⟩
    · intro p hp
      obtain ⟨hicc, hlt, hne, hlbl, _⟩ := hCore p hp
      have hinv : sigmaArcFlat D (sigmaArcFlat D p) = p := by
        have h_rev := (hCore (sigmaArcFlat D p) hlt).2.2.2.2 p hp hne.symm
        exact (h_rev.mp hlbl.symm).symm
      exact ⟨hicc, hlt, hne, hinv, hlbl⟩
    · intro p q hp hq hqp
      exact (hCore p hp).2.2.2.2 q hq hqp

  
  have hConj7 : ∀ L : CheckerboardLink, IsValidCheckerboardLink L → 1 ≤ L.crossings.length →
      let D := L.crossings
      let n := D.length
      (diagramAllArcsFlat D).length = 4 * n ∧
      (∀ p < 4 * n,
        (diagramAllArcsFlat D).getD p 0 ∈ Set.Icc 1 (2 * n) ∧
        sigmaArcFlat D p < 4 * n ∧
        sigmaArcFlat D p ≠ p ∧
        sigmaArcFlat D (sigmaArcFlat D p) = p ∧
        refPortIn D (sigmaArcFlat D p) = !refPortIn D p ∧
        (diagramAllArcsFlat D).getD (sigmaArcFlat D p) 0 = (diagramAllArcsFlat D).getD p 0 ∧
        L.cornerColor.getD (sigmaArcFlat D p) false = !L.cornerColor.getD p false) ∧
      (∀ p q : ℕ, p < 4 * n → q < 4 * n → q ≠ p →
        ((diagramAllArcsFlat D).getD q 0 = (diagramAllArcsFlat D).getD p 0 ↔
          q = sigmaArcFlat D p)) ∧
      (∀ a ∈ Set.Icc 1 (2 * n),
        entryPortOfArc D a < 4 * n ∧
        (diagramAllArcsFlat D).getD (entryPortOfArc D a) 0 = a ∧
        refPortIn D (entryPortOfArc D a) = true) := by
    intro L hVal hn
    dsimp only
    rcases hVal with ⟨hDisj, hCC_len, _, _, _, hCB1, hCB2, _, _, _, _, _⟩
    have ⟨hWF, hRefFlip⟩ : IsWellFormedDiagram L.crossings ∧
        ∀ p < 4 * L.crossings.length,
          refPortIn L.crossings (sigmaArcFlat L.crossings p) = !refPortIn L.crossings p := by
      rcases hDisj with ⟨hn0, _⟩ | h2
      · exact False.elim (by omega)
      · exact h2
    obtain ⟨hP1, hP2⟩ := hWFPartner L.crossings hWF
    obtain ⟨_, hcnt⟩ := (hWFIff L.crossings).mp hWF
    refine ⟨hArcsLen L.crossings, ?_, hP2, ?_⟩
    · intro p hp
      obtain ⟨hicc, hlt, hne, hinv, hlbl⟩ := hP1 p hp
      have hcol : L.cornerColor.getD (sigmaArcFlat L.crossings p) false =
          !L.cornerColor.getD p false := by
        let r := p / 4
        let j := p % 4
        have hr : r < L.crossings.length := by omega
        have hj : j < 4 := Nat.mod_lt p (by decide)
        have hp_eq : 4 * r + j = p := by omega
        have hj3_lt : (j + 3) % 4 < 4 := Nat.mod_lt _ (by decide)
        have hj3_next : ((j + 3) % 4 + 1) % 4 = j := by omega
        have h2 := hCB2 r hr j hj
        rw [hp_eq] at h2
        have h1 := hCB1 r hr ((j + 3) % 4) hj3_lt
        rw [hj3_next, hp_eq] at h1
        rw [h2]
        cases h_cc : L.cornerColor.getD (4 * r + (j + 3) % 4) false <;>
          cases h_cp : L.cornerColor.getD p false <;> simp_all
      exact ⟨hicc, hlt, hne, hinv, hRefFlip p hp, hlbl, hcol⟩
    · intro a ha
      have ha_bounds : 1 ≤ a ∧ a ≤ 2 * L.crossings.length := ha
      have ha_cnt : 0 < List.count a (diagramAllArcsFlat L.crossings) := by
        rw [hcnt a]
        simp [ha_bounds]
      have ha_mem : a ∈ diagramAllArcsFlat L.crossings := List.count_pos_iff.mp ha_cnt
      obtain ⟨p₀, hp₀_lt, hp₀_eq⟩ := List.mem_iff_getElem.mp ha_mem
      have hp₀_4n : p₀ < 4 * L.crossings.length := by
        rw [← hArcsLen L.crossings]; exact hp₀_lt
      have hp₀_lbl : (diagramAllArcsFlat L.crossings).getD p₀ 0 = a := by
        rw [List.getD_eq_getElem _ 0 hp₀_lt, hp₀_eq]
      let q₀ := sigmaArcFlat L.crossings p₀
      obtain ⟨_, hq₀_4n, _, _, hq₀_lbl⟩ := hP1 p₀ hp₀_4n
      have hq₀_ref : refPortIn L.crossings q₀ = !refPortIn L.crossings p₀ := hRefFlip p₀ hp₀_4n
      let p_in := if refPortIn L.crossings p₀ then p₀ else q₀
      have hpin_spec : p_in < 4 * L.crossings.length ∧
          (diagramAllArcsFlat L.crossings).getD p_in 0 = a ∧
          refPortIn L.crossings p_in = true := by
        dsimp only [p_in]
        cases h_rp : refPortIn L.crossings p₀
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨hq₀_4n, hq₀_lbl.trans hp₀_lbl, ?_⟩
          rw [hq₀_ref, h_rp]
          rfl
        · simp only [↓reduceIte]
          exact ⟨hp₀_4n, hp₀_lbl, h_rp⟩
      unfold entryPortOfArc
      have hpred_in : (((diagramAllArcsFlat L.crossings).getD p_in 0 == a) &&
          refPortIn L.crossings p_in) = true := by
        rw [Bool.and_eq_true, beq_iff_eq]
        exact ⟨hpin_spec.2.1, hpin_spec.2.2⟩
      rcases hfind : (List.range (4 * L.crossings.length)).find? (fun p =>
          ((diagramAllArcsFlat L.crossings).getD p 0 == a) && refPortIn L.crossings p) with _ | p_star
      · exfalso
        exact List.find?_eq_none.mp hfind p_in (List.mem_range.mpr hpin_spec.1) hpred_in
      · simp only [Option.getD_some]
        have hp_lt : p_star < 4 * L.crossings.length :=
          List.mem_range.mp (List.mem_of_find?_eq_some hfind)
        have hp_pr := List.find?_some hfind
        rw [Bool.and_eq_true, beq_iff_eq] at hp_pr
        exact ⟨hp_lt, hp_pr.1, hp_pr.2⟩

  
  have hConj1 : ∀ A : CheckerboardLink, IsValidCheckerboardLink A → DiagramPermEquiv A A := by
    intro A hVal
    rcases hVal with ⟨_, hCC, hFRC, hPSC, hFSC, _⟩
    refine ⟨rfl, rfl, rfl, hCC, hCC, hPSC, hPSC, hFRC, hFRC, hFSC, hFSC,
      Equiv.refl (Fin A.crossings.length), id, Equiv.refl (Fin A.numFree),
      Set.bijOn_id _, ?_, ?_, ?_, ?_, ?_⟩
    · apply List.ext_getElem (by simp)
      intro m hm₁ _
      simp
    · intro r j _; rfl
    · intro r j _; rfl
    · apply List.ext_getElem (by simp [hFRC])
      intro m hm₁ _
      simp only [List.getElem_ofFn, Equiv.refl_apply]
      exact (List.getD_eq_getElem _ false hm₁).symm
    · apply List.ext_getElem (by simp [hFSC])
      intro m hm₁ _
      simp only [List.getElem_ofFn, Equiv.refl_apply]
      exact (List.getD_eq_getElem _ 0 hm₁).symm

  
  have hConj2 : ∀ A B : CheckerboardLink,
      IsValidCheckerboardLink A → DiagramPermEquiv A B → DiagramPermEquiv B A := by
    intro A B hValA hAB
    unfold DiagramPermEquiv at hAB ⊢
    dsimp only at hAB ⊢
    rcases hAB with ⟨hlen, hnf, hq, hCCA, hCCB, hPSCA, hPSCB, hFRCA, hFRCB, hFSCA, hFSCB,
      σ_cr, π_arc, σ_free, hBij, hCr, hCC, hPSC, hFRC, hFSC⟩
    let e_cr : Fin B.crossings.length ≃ Fin A.crossings.length := finCongr hlen
    let σ_cr' : Equiv.Perm (Fin B.crossings.length) := e_cr.trans (σ_cr.symm.trans e_cr.symm)
    let e_free : Fin B.numFree ≃ Fin A.numFree := finCongr hnf
    let σ_free' : Equiv.Perm (Fin B.numFree) := e_free.trans (σ_free.symm.trans e_free.symm)
    let S := Set.Icc 1 (2 * A.crossings.length)
    let π_inv : ℕ → ℕ := fun y =>
      if hy : y ∈ S then Classical.choose (hBij.surjOn hy) else y
    have hπ_right : ∀ y ∈ S, π_inv y ∈ S ∧ π_arc (π_inv y) = y := by
      intro y hy
      dsimp only [π_inv]
      rw [dif_pos hy]
      exact Classical.choose_spec (hBij.surjOn hy)
    have hπ_left : ∀ x ∈ S, π_inv (π_arc x) = x := by
      intro x hx
      have hpx : π_arc x ∈ S := hBij.mapsTo hx
      obtain ⟨hinv_mem, hinv_eq⟩ := hπ_right (π_arc x) hpx
      exact hBij.injOn hinv_mem hx hinv_eq
    have hBij_inv : Set.BijOn π_inv (Set.Icc 1 (2 * B.crossings.length))
        (Set.Icc 1 (2 * B.crossings.length)) := by
      rw [hlen]
      refine ⟨fun y hy => (hπ_right y hy).1, ?_, ?_⟩
      · intro y₁ hy₁ y₂ hy₂ heq
        rw [← (hπ_right y₁ hy₁).2, ← (hπ_right y₂ hy₂).2, heq]
      · intro x hx
        exact ⟨π_arc x, hBij.mapsTo hx, hπ_left x hx⟩
    refine ⟨hlen.symm, hnf.symm, hq.symm,
      by rw [hlen]; exact hCCB, by rw [hlen]; exact hCCA,
      by rw [hlen]; exact hPSCB, by rw [hlen]; exact hPSCA,
      by rw [hnf]; exact hFRCB, by rw [hnf]; exact hFRCA,
      by rw [hnf]; exact hFSCB, by rw [hnf]; exact hFSCA,
      σ_cr', π_inv, σ_free', hBij_inv, ?_, ?_, ?_, ?_, ?_⟩
    · apply List.ext_getElem (by simp [hlen])
      intro m hm₁ hm₂
      simp only [List.getElem_ofFn]
      have hn_pos : 1 ≤ A.crossings.length := by omega
      have hP7 := (hConj7 A hValA hn_pos).2.1
      have hc0 : (A.crossings[m]'hm₁).1 ∈ S := by
        have h := (hP7 (4 * m + 0) (by omega)).1
        rwa [hArcsGetD A.crossings m hm₁ 0 (by decide)] at h
      have hc1 : (A.crossings[m]'hm₁).2.1 ∈ S := by
        have h := (hP7 (4 * m + 1) (by omega)).1
        rwa [hArcsGetD A.crossings m hm₁ 1 (by decide)] at h
      have hc2 : (A.crossings[m]'hm₁).2.2.1 ∈ S := by
        have h := (hP7 (4 * m + 2) (by omega)).1
        rwa [hArcsGetD A.crossings m hm₁ 2 (by decide)] at h
      have hc3 : (A.crossings[m]'hm₁).2.2.2.1 ∈ S := by
        have h := (hP7 (4 * m + 3) (by omega)).1
        rwa [hArcsGetD A.crossings m hm₁ 3 (by decide)] at h
      let k : Fin A.crossings.length := σ_cr.symm ⟨m, hm₁⟩
      have hk_lt : k.val < B.crossings.length := by rw [hlen]; exact k.isLt
      have hB_opt := congrArg (fun xs => xs[k.val]?) hCr
      rw [List.getElem?_eq_getElem hk_lt, List.getElem?_ofFn, dif_pos k.isLt] at hB_opt
      have hB_k : B.crossings[k.val]'hk_lt =
          (π_arc (A.crossings[m]'hm₁).1,
           π_arc (A.crossings[m]'hm₁).2.1,
           π_arc (A.crossings[m]'hm₁).2.2.1,
           π_arc (A.crossings[m]'hm₁).2.2.2.1,
           (A.crossings[m]'hm₁).2.2.2.2) := by
        have hinj := Option.some.inj hB_opt
        have h_ap : σ_cr ⟨k.val, k.isLt⟩ = ⟨m, hm₁⟩ := σ_cr.apply_symm_apply ⟨m, hm₁⟩
        have h_elem : A.crossings[(σ_cr ⟨k.val, k.isLt⟩).val]'(σ_cr ⟨k.val, k.isLt⟩).isLt =
            A.crossings[m]'hm₁ := by
          have hv := congrArg Fin.val h_ap
          congr 1
        simpa [h_elem] using hinj
      have hk_val : (σ_cr' ⟨m, by simpa using hm₂⟩).val = k.val := by
        simp [σ_cr', e_cr, k]
      have hB_eq : B.crossings[(σ_cr' ⟨m, by simpa using hm₂⟩).val]'(σ_cr' ⟨m, by simpa using hm₂⟩).isLt =
          B.crossings[k.val]'hk_lt := by congr 1
      rw [hB_eq, hB_k, hπ_left _ hc0, hπ_left _ hc1, hπ_left _ hc2, hπ_left _ hc3]
    · intro r j hj
      let k : Fin A.crossings.length := σ_cr.symm (e_cr r)
      have hk_val : (σ_cr' r).val = k.val := by simp [σ_cr', e_cr, k]
      have h_ap : (σ_cr k).val = r.val := by
        have h1 : σ_cr k = e_cr r := σ_cr.apply_symm_apply (e_cr r)
        simpa [e_cr] using congrArg Fin.val h1
      have hcc_k := hCC k j hj
      rw [h_ap] at hcc_k
      rw [hk_val, hcc_k]
    · intro r j hj
      let k : Fin A.crossings.length := σ_cr.symm (e_cr r)
      have hk_val : (σ_cr' r).val = k.val := by simp [σ_cr', e_cr, k]
      have h_ap : (σ_cr k).val = r.val := by
        have h1 : σ_cr k = e_cr r := σ_cr.apply_symm_apply (e_cr r)
        simpa [e_cr] using congrArg Fin.val h1
      have hpsc_k := hPSC k j hj
      rw [h_ap] at hpsc_k
      rw [hk_val, hpsc_k]
    · apply List.ext_getElem (by simp [hFRCA, hnf])
      intro u hu₁ hu₂
      simp only [List.getElem_ofFn]
      have hu_A : u < A.numFree := by rw [← hFRCA]; exact hu₁
      let k : Fin A.numFree := σ_free.symm ⟨u, hu_A⟩
      have hk_val : (σ_free' ⟨u, by simpa using hu₂⟩).val = k.val := by
        simp [σ_free', e_free, k]
      have hk_B : k.val < B.freeRightColor.length := by rw [hFRCB]; exact k.isLt
      rw [hk_val, List.getD_eq_getElem _ false hk_B]
      have h_opt := congrArg (fun xs => xs[k.val]?) hFRC
      rw [List.getElem?_eq_getElem hk_B, List.getElem?_ofFn, dif_pos k.isLt] at h_opt
      have hinj := Option.some.inj h_opt
      have h_ap : (σ_free ⟨k.val, k.isLt⟩).val = u :=
        congrArg Fin.val (σ_free.apply_symm_apply ⟨u, hu_A⟩)
      rw [h_ap, List.getD_eq_getElem _ false hu₁] at hinj
      exact hinj.symm
    · apply List.ext_getElem (by simp [hFSCA, hnf])
      intro u hu₁ hu₂
      simp only [List.getElem_ofFn]
      have hu_A : u < A.numFree := by rw [← hFSCA]; exact hu₁
      let k : Fin A.numFree := σ_free.symm ⟨u, hu_A⟩
      have hk_val : (σ_free' ⟨u, by simpa using hu₂⟩).val = k.val := by
        simp [σ_free', e_free, k]
      have hk_B : k.val < B.freeSurfComp.length := by rw [hFSCB]; exact k.isLt
      rw [hk_val, List.getD_eq_getElem _ 0 hk_B]
      have h_opt := congrArg (fun xs => xs[k.val]?) hFSC
      rw [List.getElem?_eq_getElem hk_B, List.getElem?_ofFn, dif_pos k.isLt] at h_opt
      have hinj := Option.some.inj h_opt
      have h_ap : (σ_free ⟨k.val, k.isLt⟩).val = u :=
        congrArg Fin.val (σ_free.apply_symm_apply ⟨u, hu_A⟩)
      rw [h_ap, List.getD_eq_getElem _ 0 hu₁] at hinj
      exact hinj.symm

  
  have hConj3 : ∀ A B C : CheckerboardLink,
      DiagramPermEquiv A B → DiagramPermEquiv B C → DiagramPermEquiv A C := by
    intro A B C hAB hBC
    unfold DiagramPermEquiv at hAB hBC ⊢
    dsimp only at hAB hBC ⊢
    rcases hAB with ⟨hlen₁, hnf₁, hq₁, hCCA, hCCB, hPSCA, hPSCB, hFRCA, hFRCB, hFSCA, hFSCB,
      σ_cr₁, π_arc₁, σ_free₁, hBij₁, hCr₁, hCC₁, hPSC₁, hFRC₁, hFSC₁⟩
    rcases hBC with ⟨hlen₂, hnf₂, hq₂, _, hCCC, _, hPSCC, _, hFRCC, _, hFSCC,
      σ_cr₂, π_arc₂, σ_free₂, hBij₂, hCr₂, hCC₂, hPSC₂, hFRC₂, hFSC₂⟩
    let e_B : Fin A.crossings.length ≃ Fin B.crossings.length := finCongr hlen₁.symm
    let f_B : Fin A.numFree ≃ Fin B.numFree := finCongr hnf₁.symm
    let σ_cr₁₃ : Equiv.Perm (Fin A.crossings.length) :=
      (e_B.trans (σ_cr₂.trans e_B.symm)).trans σ_cr₁
    let π_arc₁₃ : ℕ → ℕ := π_arc₂ ∘ π_arc₁
    let σ_free₁₃ : Equiv.Perm (Fin A.numFree) :=
      (f_B.trans (σ_free₂.trans f_B.symm)).trans σ_free₁
    have hBij₂' : Set.BijOn π_arc₂
        (Set.Icc 1 (2 * A.crossings.length)) (Set.Icc 1 (2 * A.crossings.length)) := by
      rwa [hlen₁] at hBij₂
    refine ⟨hlen₂.trans hlen₁, hnf₂.trans hnf₁, hq₂.trans hq₁,
      hCCA, by rw [hlen₁] at hCCC; exact hCCC,
      hPSCA, by rw [hlen₁] at hPSCC; exact hPSCC,
      hFRCA, by rw [hnf₁] at hFRCC; exact hFRCC,
      hFSCA, by rw [hnf₁] at hFSCC; exact hFSCC,
      σ_cr₁₃, π_arc₁₃, σ_free₁₃, hBij₂'.comp hBij₁, ?_, ?_, ?_, ?_, ?_⟩
    · apply List.ext_getElem (by simp [hlen₂, hlen₁])
      intro m hm₁ hm₂
      have hm_B : m < B.crossings.length := by omega
      have hC_opt := congrArg (fun xs => xs[m]?) hCr₂
      rw [List.getElem?_eq_getElem hm₁, List.getElem?_ofFn, dif_pos hm_B] at hC_opt
      have hCm := Option.some.inj hC_opt
      rw [hCm]
      simp only [List.getElem_ofFn, π_arc₁₃, Function.comp_apply]
      let kB := σ_cr₂ ⟨m, hm_B⟩
      have hkB_A : kB.val < A.crossings.length := by omega
      have hB_opt := congrArg (fun xs => xs[kB.val]?) hCr₁
      rw [List.getElem?_eq_getElem kB.isLt, List.getElem?_ofFn, dif_pos hkB_A] at hB_opt
      have hBk := Option.some.inj hB_opt
      change (let c := B.crossings[kB.val]'kB.isLt;
        (π_arc₂ c.1, π_arc₂ c.2.1, π_arc₂ c.2.2.1, π_arc₂ c.2.2.2.1, c.2.2.2.2)) = _
      rw [hBk]
      have h_idx : (σ_cr₁ ⟨kB.val, hkB_A⟩).val = (σ_cr₁₃ ⟨m, by simpa using hm₂⟩).val := by
        have hfin : (⟨kB.val, hkB_A⟩ : Fin A.crossings.length) = e_B.symm (σ_cr₂ (e_B ⟨m, by simpa using hm₂⟩)) := by
          ext; rfl
        rw [hfin]
        rfl
      have h_elem : A.crossings[(σ_cr₁ ⟨kB.val, hkB_A⟩).val]'(σ_cr₁ ⟨kB.val, hkB_A⟩).isLt =
          A.crossings[(σ_cr₁₃ ⟨m, by simpa using hm₂⟩).val]'(σ_cr₁₃ ⟨m, by simpa using hm₂⟩).isLt := by
        congr 1
      rw [h_elem]
    · intro r j hj
      have h2 := hCC₂ (e_B r) j hj
      have h1 := hCC₁ (e_B.symm (σ_cr₂ (e_B r))) j hj
      have h_eq : (σ_cr₁₃ r).val = (σ_cr₁ (e_B.symm (σ_cr₂ (e_B r)))).val := by
        simp [σ_cr₁₃]
      have heB : (e_B r).val = r.val := rfl
      have heB_symm : (e_B.symm (σ_cr₂ (e_B r))).val = (σ_cr₂ (e_B r)).val := rfl
      rw [heB] at h2
      rw [heB_symm, ← h_eq] at h1
      exact h2.trans h1
    · intro r j hj
      have h2 := hPSC₂ (e_B r) j hj
      have h1 := hPSC₁ (e_B.symm (σ_cr₂ (e_B r))) j hj
      have h_eq : (σ_cr₁₃ r).val = (σ_cr₁ (e_B.symm (σ_cr₂ (e_B r)))).val := by
        simp [σ_cr₁₃]
      have heB : (e_B r).val = r.val := rfl
      have heB_symm : (e_B.symm (σ_cr₂ (e_B r))).val = (σ_cr₂ (e_B r)).val := rfl
      rw [heB] at h2
      rw [heB_symm, ← h_eq] at h1
      exact h2.trans h1
    · apply List.ext_getElem (by simp [hFRCC, hnf₁])
      intro u hu₁ hu₂
      have hu_B : u < B.numFree := by rw [← hFRCC]; exact hu₁
      have hC_opt := congrArg (fun xs => xs[u]?) hFRC₂
      rw [List.getElem?_eq_getElem hu₁, List.getElem?_ofFn, dif_pos hu_B] at hC_opt
      rw [Option.some.inj hC_opt]
      simp only [List.getElem_ofFn]
      let kB := σ_free₂ ⟨u, hu_B⟩
      have hkB_lt : kB.val < B.freeRightColor.length := by rw [hFRCB, ← hnf₁]; exact kB.isLt
      have hkB_A : kB.val < A.numFree := by omega
      rw [List.getD_eq_getElem _ false hkB_lt]
      have hB_opt := congrArg (fun xs => xs[kB.val]?) hFRC₁
      rw [List.getElem?_eq_getElem hkB_lt, List.getElem?_ofFn, dif_pos hkB_A] at hB_opt
      rw [Option.some.inj hB_opt]
      have h_idx : (σ_free₁ ⟨kB.val, hkB_A⟩).val = (σ_free₁₃ ⟨u, by simpa using hu₂⟩).val := by
        have hfin : (⟨kB.val, hkB_A⟩ : Fin A.numFree) = f_B.symm (σ_free₂ (f_B ⟨u, by simpa using hu₂⟩)) := by
          ext; rfl
        rw [hfin]
        rfl
      rw [h_idx]
    · apply List.ext_getElem (by simp [hFSCC, hnf₁])
      intro u hu₁ hu₂
      have hu_B : u < B.numFree := by rw [← hFSCC]; exact hu₁
      have hC_opt := congrArg (fun xs => xs[u]?) hFSC₂
      rw [List.getElem?_eq_getElem hu₁, List.getElem?_ofFn, dif_pos hu_B] at hC_opt
      rw [Option.some.inj hC_opt]
      simp only [List.getElem_ofFn]
      let kB := σ_free₂ ⟨u, hu_B⟩
      have hkB_lt : kB.val < B.freeSurfComp.length := by rw [hFSCB, ← hnf₁]; exact kB.isLt
      have hkB_A : kB.val < A.numFree := by omega
      rw [List.getD_eq_getElem _ 0 hkB_lt]
      have hB_opt := congrArg (fun xs => xs[kB.val]?) hFSC₁
      rw [List.getElem?_eq_getElem hkB_lt, List.getElem?_ofFn, dif_pos hkB_A] at hB_opt
      rw [Option.some.inj hB_opt]
      have h_idx : (σ_free₁ ⟨kB.val, hkB_A⟩).val = (σ_free₁₃ ⟨u, by simpa using hu₂⟩).val := by
        have hfin : (⟨kB.val, hkB_A⟩ : Fin A.numFree) = f_B.symm (σ_free₂ (f_B ⟨u, by simpa using hu₂⟩)) := by
          ext; rfl
        rw [hfin]
        rfl
      rw [h_idx]

  
  have hRelabelArcs : ∀ (π : ℕ → ℕ) (D : PlanarDiagram),
      diagramAllArcsFlat (relabelCrossingArcs π D) = (diagramAllArcsFlat D).map π := by
    intro π D
    induction D with
    | nil => rfl
    | cons hd tl ih =>
        unfold relabelCrossingArcs at ih ⊢
        simp only [List.map_cons, diagramAllArcsFlat, List.flatMap_cons, List.map_append] at ih ⊢
        rw [ih]
        rfl

  have hPermArcsCount : ∀ {D₁ D₂ : PlanarDiagram}, D₁.Perm D₂ →
      ∀ a : ℕ, List.count a (diagramAllArcsFlat D₁) = List.count a (diagramAllArcsFlat D₂) := by
    intro D₁ D₂ hp
    induction hp with
    | nil => intro _; rfl
    | cons c _ ih =>
        intro a
        change List.count a ([c.1, c.2.1, c.2.2.1, c.2.2.2.1] ++ diagramAllArcsFlat _) =
          List.count a ([c.1, c.2.1, c.2.2.1, c.2.2.2.1] ++ diagramAllArcsFlat _)
        rw [List.count_append, List.count_append, ih a]
    | swap c₁ c₂ l =>
        intro a
        simp only [diagramAllArcsFlat, List.flatMap_cons, List.count_append]
        omega
    | trans _ _ ih₁ ih₂ =>
        intro a
        exact (ih₁ a).trans (ih₂ a)

  have hConj4 : ∀ A B : CheckerboardLink,
      IsValidCheckerboardLink A → DiagramPermEquiv A B → IsValidCheckerboardLink B := by
    intro A B hValA hAB
    have hValA_keep := hValA
    unfold IsValidCheckerboardLink at hValA
    dsimp only at hValA
    rcases hValA with ⟨hDisjA, hCCA, hFRCA, hPSCA, hFSCA,
      hCB1A, hCB2A, hPSC_sigA, hPSC_oppA, hPSC_leA, hFSC_leA, hSurjA⟩
    unfold DiagramPermEquiv at hAB
    dsimp only at hAB
    rcases hAB with ⟨hlen, hnf, hq, _, hCCB, _, hPSCB, _, hFRCB, _, hFSCB,
      σ_cr, π_arc, σ_free, hBij, hCr, hCC, hPSC, hFRC, hFSC⟩
    have hMemPSC : ∀ β : ℕ, β ∈ B.portSurfComp ↔ β ∈ A.portSurfComp := by
      intro β
      constructor
      · intro hβ
        obtain ⟨p', hp'_lt, rfl⟩ := List.mem_iff_getElem.mp hβ
        have hp'_4n : p' < 4 * A.crossings.length := by rw [← hPSCB]; exact hp'_lt
        let r : Fin A.crossings.length := ⟨p' / 4, by omega⟩
        let j := p' % 4
        have hj : j < 4 := Nat.mod_lt p' (by decide)
        have hp'_eq : 4 * r.val + j = p' := by dsimp only [r, j]; omega
        have heq := hPSC r j hj
        rw [hp'_eq, List.getD_eq_getElem _ 0 hp'_lt] at heq
        have h_in_lt : 4 * (σ_cr r).val + j < A.portSurfComp.length := by
          rw [hPSCA]; have := (σ_cr r).isLt; omega
        rw [List.getD_eq_getElem _ 0 h_in_lt] at heq
        rw [heq]
        exact List.getElem_mem h_in_lt
      · intro hβ
        obtain ⟨p, hp_lt, rfl⟩ := List.mem_iff_getElem.mp hβ
        have hp_4n : p < 4 * A.crossings.length := by rw [← hPSCA]; exact hp_lt
        let r : Fin A.crossings.length := σ_cr.symm ⟨p / 4, by omega⟩
        let j := p % 4
        have hj : j < 4 := Nat.mod_lt p (by decide)
        have h_ap : (σ_cr r).val = p / 4 :=
          congrArg Fin.val (σ_cr.apply_symm_apply ⟨p / 4, by omega⟩)
        have hp_eq : 4 * (σ_cr r).val + j = p := by rw [h_ap]; omega
        have heq := (hPSC r j hj).symm
        rw [hp_eq, List.getD_eq_getElem _ 0 hp_lt] at heq
        have h_out_lt : 4 * r.val + j < B.portSurfComp.length := by
          rw [hPSCB]; have := r.isLt; omega
        rw [List.getD_eq_getElem _ 0 h_out_lt] at heq
        rw [heq]
        exact List.getElem_mem h_out_lt
    have hMemFSC : ∀ β : ℕ, β ∈ B.freeSurfComp ↔ β ∈ A.freeSurfComp := by
      intro β
      constructor
      · intro hβ
        obtain ⟨u, hu_lt, rfl⟩ := List.mem_iff_getElem.mp hβ
        have hu_nf : u < A.numFree := by rw [← hFSCB]; exact hu_lt
        have h_opt := congrArg (fun xs => xs[u]?) hFSC
        rw [List.getElem?_eq_getElem hu_lt, List.getElem?_ofFn, dif_pos hu_nf] at h_opt
        have hinj := Option.some.inj h_opt
        have hv_lt : (σ_free ⟨u, hu_nf⟩).val < A.freeSurfComp.length := by
          rw [hFSCA]; exact (σ_free ⟨u, hu_nf⟩).isLt
        rw [List.getD_eq_getElem _ 0 hv_lt] at hinj
        rw [hinj]
        exact List.getElem_mem hv_lt
      · intro hβ
        obtain ⟨v, hv_lt, rfl⟩ := List.mem_iff_getElem.mp hβ
        have hv_nf : v < A.numFree := by rw [← hFSCA]; exact hv_lt
        let u := σ_free.symm ⟨v, hv_nf⟩
        have hu_lt : u.val < B.freeSurfComp.length := by rw [hFSCB]; exact u.isLt
        have h_opt := congrArg (fun xs => xs[u.val]?) hFSC
        rw [List.getElem?_eq_getElem hu_lt, List.getElem?_ofFn, dif_pos u.isLt] at h_opt
        have hinj := Option.some.inj h_opt
        have h_ap : (σ_free ⟨u.val, u.isLt⟩).val = v :=
          congrArg Fin.val (σ_free.apply_symm_apply ⟨v, hv_nf⟩)
        rw [h_ap, List.getD_eq_getElem _ 0 hv_lt] at hinj
        rw [← hinj]
        exact List.getElem_mem hu_lt
    unfold IsValidCheckerboardLink
    dsimp only
    rcases Nat.eq_zero_or_pos A.crossings.length with hn0 | hn_pos
    · have hB_n0 : B.crossings.length = 0 := hlen.trans hn0
      have hB_nf : 1 ≤ B.numFree := by
        rw [hnf]
        rcases hDisjA with ⟨_, hnfA⟩ | ⟨hWFA, _⟩
        · exact hnfA
        · have := ((hWFIff A.crossings).mp hWFA).1; omega
      refine ⟨Or.inl ⟨hB_n0, hB_nf⟩,
        by rw [hB_n0, hCCB, hn0],
        by rw [hnf]; exact hFRCB,
        by rw [hB_n0, hPSCB, hn0],
        by rw [hnf]; exact hFSCB,
        fun r hr => False.elim (by omega),
        fun r hr => False.elim (by omega),
        fun p hp => False.elim (by omega),
        fun r hr => False.elim (by omega),
        fun β hβ => by rw [hq]; exact hPSC_leA β ((hMemPSC β).mp hβ),
        fun β hβ => by rw [hq]; exact hFSC_leA β ((hMemFSC β).mp hβ),
        fun β hβ => ?_⟩
      rw [hq] at hβ
      have hm := hSurjA β hβ
      rw [List.mem_append] at hm ⊢
      exact hm.imp (hMemPSC β).mpr (hMemFSC β).mpr
    · have hn : 1 ≤ A.crossings.length := hn_pos
      have ⟨hWFA, hRefFlipA⟩ : IsWellFormedDiagram A.crossings ∧
          ∀ p < 4 * A.crossings.length,
            refPortIn A.crossings (sigmaArcFlat A.crossings p) = !refPortIn A.crossings p := by
        rcases hDisjA with ⟨hn0, _⟩ | h2
        · exact False.elim (by omega)
        · exact h2
      obtain ⟨_, hcntA⟩ := (hWFIff A.crossings).mp hWFA
      obtain ⟨_, hPA_port, _, _⟩ := hConj7 A hValA_keep hn
      let D_perm : PlanarDiagram :=
        List.ofFn (fun r : Fin A.crossings.length => A.crossings[(σ_cr r).val]'(σ_cr r).isLt)
      have hD_id : List.ofFn (fun r : Fin A.crossings.length => A.crossings[r.val]'r.isLt) =
          A.crossings := by
        apply List.ext_getElem (by simp)
        intro m _ _; simp
      have hPermD : D_perm.Perm A.crossings := by
        rw [← hD_id]
        exact Equiv.Perm.ofFn_comp_perm σ_cr
          (fun r : Fin A.crossings.length => A.crossings[r.val]'r.isLt)
      have hB_rel : B.crossings = relabelCrossingArcs π_arc D_perm := by
        rw [hCr]
        apply List.ext_getElem (by simp [D_perm, relabelCrossingArcs])
        intro m hm₁ _
        simp [D_perm, relabelCrossingArcs]
      have hArcsB_eq : diagramAllArcsFlat B.crossings =
          (diagramAllArcsFlat D_perm).map π_arc := by
        rw [hB_rel, hRelabelArcs]
      have hAllInS : ∀ x ∈ diagramAllArcsFlat A.crossings,
          x ∈ Set.Icc 1 (2 * A.crossings.length) := by
        intro x hx
        obtain ⟨p, hp_lt, rfl⟩ := List.mem_iff_getElem.mp hx
        have hp_4n : p < 4 * A.crossings.length := by rw [← hArcsLen A.crossings]; exact hp_lt
        have hh := (hPA_port p hp_4n).1
        rwa [List.getD_eq_getElem _ 0 hp_lt] at hh
      have hCountMapInj : ∀ (xs : List ℕ),
          (∀ x ∈ xs, x ∈ Set.Icc 1 (2 * A.crossings.length)) →
          ∀ x₀ ∈ Set.Icc 1 (2 * A.crossings.length),
            List.count (π_arc x₀) (xs.map π_arc) = List.count x₀ xs := by
        intro xs
        induction xs with
        | nil => intros; rfl
        | cons x rest ih =>
            intro hxs x₀ hx₀
            have hx : x ∈ Set.Icc 1 (2 * A.crossings.length) :=
              hxs x (by simp)
            have hrest : ∀ y ∈ rest, y ∈ Set.Icc 1 (2 * A.crossings.length) :=
              fun y hy => hxs y (List.mem_cons_of_mem _ hy)
            simp only [List.map_cons, List.count_cons, ih hrest x₀ hx₀]
            have hiff : ((π_arc x == π_arc x₀) = true) ↔ ((x == x₀) = true) := by
              rw [beq_iff_eq, beq_iff_eq]
              exact ⟨fun heq => hBij.injOn hx hx₀ heq, fun heq => congrArg π_arc heq⟩
            by_cases h1 : (x == x₀) = true
            · rw [hiff.mpr h1, h1]
            · have h2 : ¬ ((π_arc x == π_arc x₀) = true) := fun h => h1 (hiff.mp h)
              simp [h1, h2]
      have hWFB : IsWellFormedDiagram B.crossings := by
        rw [hWFIff B.crossings, hlen]
        refine ⟨hn, ?_⟩
        intro b
        have hperm_map : (diagramAllArcsFlat B.crossings).Perm
            ((diagramAllArcsFlat A.crossings).map π_arc) := by
          rw [hArcsB_eq]
          apply List.Perm.map π_arc
          rw [List.perm_iff_count]
          exact hPermArcsCount hPermD
        rw [hperm_map.count_eq]
        by_cases hb : 1 ≤ b ∧ b ≤ 2 * A.crossings.length
        · obtain ⟨x₀, hx₀_mem, rfl⟩ := hBij.surjOn hb
          rw [hCountMapInj _ hAllInS x₀ hx₀_mem, hcntA x₀]
          have hx₀_b : 1 ≤ x₀ ∧ x₀ ≤ 2 * A.crossings.length := hx₀_mem
          simp [hb, hx₀_b]
        · rw [if_neg hb]
          apply Nat.eq_zero_of_not_pos
          intro hpos
          have hmem := List.count_pos_iff.mp hpos
          rw [List.mem_map] at hmem
          rcases hmem with ⟨x, hx, rfl⟩
          exact hb (hBij.mapsTo (hAllInS x hx))
      obtain ⟨_, hP2_B⟩ := hWFPartner B.crossings hWFB
      have hBlockArcB : ∀ (s : Fin A.crossings.length) (k : ℕ), k < 4 →
          (diagramAllArcsFlat B.crossings).getD (4 * s.val + k) 0 =
            π_arc ((diagramAllArcsFlat A.crossings).getD (4 * (σ_cr s).val + k) 0) := by
        intro s k hk
        have hsB : s.val < B.crossings.length := by rw [hlen]; exact s.isLt
        rw [hArcsGetD B.crossings s.val hsB k hk,
            hArcsGetD A.crossings (σ_cr s).val (σ_cr s).isLt k hk]
        have h_opt := congrArg (fun xs => xs[s.val]?) hCr
        rw [List.getElem?_eq_getElem hsB, List.getElem?_ofFn, dif_pos s.isLt] at h_opt
        rw [Option.some.inj h_opt]
        rcases fin4_cases k hk with rfl | rfl | rfl | rfl <;> rfl
      have hSigConjB : ∀ (r : Fin A.crossings.length) (j : ℕ), j < 4 →
          let q := sigmaArcFlat A.crossings (4 * (σ_cr r).val + j)
          ∃ hq : q / 4 < A.crossings.length,
            sigmaArcFlat B.crossings (4 * r.val + j) =
              4 * (σ_cr.symm ⟨q / 4, hq⟩).val + q % 4 := by
        intro r j hj
        dsimp only
        let p := 4 * (σ_cr r).val + j
        have hp_lt : p < 4 * A.crossings.length := by have := (σ_cr r).isLt; omega
        let q := sigmaArcFlat A.crossings p
        obtain ⟨_, hq_lt, hq_ne, _, _, hq_lbl, _⟩ := hPA_port p hp_lt
        have hq : q / 4 < A.crossings.length := by omega
        refine ⟨hq, ?_⟩
        let r_q : Fin A.crossings.length := σ_cr.symm ⟨q / 4, hq⟩
        let p' := 4 * r.val + j
        let q' := 4 * r_q.val + q % 4
        have hp'_lt : p' < 4 * B.crossings.length := by rw [hlen]; have := r.isLt; omega
        have hq'_lt : q' < 4 * B.crossings.length := by
          rw [hlen]; have := r_q.isLt; have := Nat.mod_lt q (by decide : 0 < 4); omega
        have hqp_ne : q' ≠ p' := by
          intro heq
          have h_mod : q % 4 < 4 := Nat.mod_lt q (by decide)
          have hr_val : r_q.val = r.val := by dsimp only [p', q'] at heq; omega
          have hj_val : q % 4 = j := by dsimp only [p', q'] at heq; omega
          have hr_eq : r_q = r := Fin.ext hr_val
          have h_ap : (⟨q / 4, hq⟩ : Fin A.crossings.length) = σ_cr r := by
            rw [← hr_eq]
            exact (σ_cr.apply_symm_apply ⟨q / 4, hq⟩).symm
          have hq_div : q / 4 = (σ_cr r).val := congrArg Fin.val h_ap
          exact hq_ne (by dsimp only [p]; omega)
        symm
        apply (hP2_B p' q' hp'_lt hq'_lt hqp_ne).mp
        have hl_p := hBlockArcB r j hj
        have hl_q := hBlockArcB r_q (q % 4) (Nat.mod_lt q (by decide))
        have h_ap : (σ_cr r_q).val = q / 4 :=
          congrArg Fin.val (σ_cr.apply_symm_apply ⟨q / 4, hq⟩)
        have hq_dec : 4 * (σ_cr r_q).val + q % 4 = q := by rw [h_ap]; omega
        rw [hq_dec] at hl_q
        change (diagramAllArcsFlat B.crossings).getD q' 0 =
          (diagramAllArcsFlat B.crossings).getD p' 0
        rw [hl_q, hl_p, hq_lbl]
      have hRefBlockB : ∀ (s : Fin A.crossings.length) (k : ℕ), k < 4 →
          refPortIn B.crossings (4 * s.val + k) =
            refPortIn A.crossings (4 * (σ_cr s).val + k) := by
        intro s k hk
        unfold refPortIn
        dsimp only
        have hsB : s.val < B.crossings.length := by rw [hlen]; exact s.isLt
        have hdiv1 : (4 * s.val + k) / 4 = s.val := by omega
        have hmod1 : (4 * s.val + k) % 4 = k := by omega
        have hdiv2 : (4 * (σ_cr s).val + k) / 4 = (σ_cr s).val := by omega
        have hmod2 : (4 * (σ_cr s).val + k) % 4 = k := by omega
        simp only [hdiv1, hmod1, hdiv2, hmod2, dif_pos hsB, dif_pos (σ_cr s).isLt]
        have h_opt := congrArg (fun xs => xs[s.val]?) hCr
        rw [List.getElem?_eq_getElem hsB, List.getElem?_ofFn, dif_pos s.isLt] at h_opt
        have hpos_eq : crossingIsPos (B.crossings[s.val]'hsB) =
            crossingIsPos (A.crossings[(σ_cr s).val]'(σ_cr s).isLt) := by
          rw [Option.some.inj h_opt]
          rfl
        rw [hpos_eq]
      refine ⟨Or.inr ⟨hWFB, ?_⟩,
        by rw [hlen]; exact hCCB,
        by rw [hnf]; exact hFRCB,
        by rw [hlen]; exact hPSCB,
        by rw [hnf]; exact hFSCB,
        ?_, ?_, ?_, ?_,
        fun β hβ => by rw [hq]; exact hPSC_leA β ((hMemPSC β).mp hβ),
        fun β hβ => by rw [hq]; exact hFSC_leA β ((hMemFSC β).mp hβ),
        fun β hβ => ?_⟩
      · intro p' hp'
        rw [hlen] at hp'
        let r : Fin A.crossings.length := ⟨p' / 4, by omega⟩
        let j := p' % 4
        have hj : j < 4 := Nat.mod_lt p' (by decide)
        have hp'_eq : 4 * r.val + j = p' := by dsimp only [r, j]; omega
        obtain ⟨hq, hsig_eq⟩ := hSigConjB r j hj
        rw [← hp'_eq, hsig_eq,
            hRefBlockB (σ_cr.symm ⟨_, hq⟩) (_ % 4) (Nat.mod_lt _ (by decide)),
            hRefBlockB r j hj]
        have h_ap : (σ_cr (σ_cr.symm ⟨_, hq⟩)).val =
            (sigmaArcFlat A.crossings (4 * (σ_cr r).val + j)) / 4 :=
          congrArg Fin.val (σ_cr.apply_symm_apply ⟨_, hq⟩)
        have hq_dec : 4 * (σ_cr (σ_cr.symm ⟨_, hq⟩)).val +
            (sigmaArcFlat A.crossings (4 * (σ_cr r).val + j)) % 4 =
            sigmaArcFlat A.crossings (4 * (σ_cr r).val + j) := by rw [h_ap]; omega
        rw [hq_dec]
        exact hRefFlipA (4 * (σ_cr r).val + j) (by have := (σ_cr r).isLt; omega)
      · intro r hr j hj
        rw [hlen] at hr
        rw [hCC ⟨r, hr⟩ ((j + 1) % 4) (Nat.mod_lt _ (by decide)),
            hCC ⟨r, hr⟩ j hj]
        exact hCB1A (σ_cr ⟨r, hr⟩).val (σ_cr ⟨r, hr⟩).isLt j hj
      · intro r hr j hj
        rw [hlen] at hr
        obtain ⟨hq, hsig_eq⟩ := hSigConjB ⟨r, hr⟩ j hj
        change B.cornerColor.getD (sigmaArcFlat B.crossings (4 * (⟨r, hr⟩ : Fin _).val + j)) false = _
        rw [hsig_eq,
            hCC (σ_cr.symm ⟨_, hq⟩) (_ % 4) (Nat.mod_lt _ (by decide)),
            hCC ⟨r, hr⟩ ((j + 3) % 4) (Nat.mod_lt _ (by decide))]
        have h_ap : (σ_cr (σ_cr.symm ⟨_, hq⟩)).val =
            (sigmaArcFlat A.crossings (4 * (σ_cr ⟨r, hr⟩).val + j)) / 4 :=
          congrArg Fin.val (σ_cr.apply_symm_apply ⟨_, hq⟩)
        have hq_dec : 4 * (σ_cr (σ_cr.symm ⟨_, hq⟩)).val +
            (sigmaArcFlat A.crossings (4 * (σ_cr ⟨r, hr⟩).val + j)) % 4 =
            sigmaArcFlat A.crossings (4 * (σ_cr ⟨r, hr⟩).val + j) := by rw [h_ap]; omega
        rw [hq_dec]
        exact hCB2A (σ_cr ⟨r, hr⟩).val (σ_cr ⟨r, hr⟩).isLt j hj
      · intro p' hp'
        rw [hlen] at hp'
        let r : Fin A.crossings.length := ⟨p' / 4, by omega⟩
        let j := p' % 4
        have hj : j < 4 := Nat.mod_lt p' (by decide)
        have hp'_eq : 4 * r.val + j = p' := by dsimp only [r, j]; omega
        obtain ⟨hq, hsig_eq⟩ := hSigConjB r j hj
        rw [← hp'_eq, hsig_eq,
            hPSC (σ_cr.symm ⟨_, hq⟩) (_ % 4) (Nat.mod_lt _ (by decide)),
            hPSC r j hj]
        have h_ap : (σ_cr (σ_cr.symm ⟨_, hq⟩)).val =
            (sigmaArcFlat A.crossings (4 * (σ_cr r).val + j)) / 4 :=
          congrArg Fin.val (σ_cr.apply_symm_apply ⟨_, hq⟩)
        have hq_dec : 4 * (σ_cr (σ_cr.symm ⟨_, hq⟩)).val +
            (sigmaArcFlat A.crossings (4 * (σ_cr r).val + j)) % 4 =
            sigmaArcFlat A.crossings (4 * (σ_cr r).val + j) := by rw [h_ap]; omega
        rw [hq_dec]
        exact hPSC_sigA (4 * (σ_cr r).val + j) (by have := (σ_cr r).isLt; omega)
      · intro r hr j hj
        rw [hlen] at hr
        rw [hPSC ⟨r, hr⟩ ((j + 2) % 4) (Nat.mod_lt _ (by decide)),
            hPSC ⟨r, hr⟩ j hj]
        exact hPSC_oppA (σ_cr ⟨r, hr⟩).val (σ_cr ⟨r, hr⟩).isLt j hj
      · rw [hq] at hβ
        have hm := hSurjA β hβ
        rw [List.mem_append] at hm ⊢
        exact hm.imp (hMemPSC β).mpr (hMemFSC β).mpr

  
  have hConj5 : ∀ (A : CheckerboardLink) (cOut : Bool),
      IsValidCheckerboardLink A → 1 ≤ A.numFree →
      IsValidCheckerboardLink (applyFreeCurl A cOut) := by
    intro A cOut hVal hf
    unfold IsValidCheckerboardLink at hVal
    dsimp only at hVal
    rcases hVal with ⟨hDisj, hCC_len, hFRC_len, hPSC_len, hFSC_len,
      hCB1, hCB2, hPSC_sig, hPSC_opp, hPSC_le, hFSC_le, hSurj⟩
    let n := A.crossings.length
    let f' := A.numFree - 1
    let α := A.freeSurfComp.getD f' 0
    let newCr : Crossing := (2 * n + 1, 2 * n + 1, 2 * n + 2, 2 * n + 2, true)
    let D' : PlanarDiagram := A.crossings ++ [newCr]
    have hD'_len : D'.length = n + 1 := by simp [D', n]
    have hcnt_D : ∀ a : ℕ, List.count a (diagramAllArcsFlat A.crossings) =
        if 1 ≤ a ∧ a ≤ 2 * n then 2 else 0 := by
      intro a
      rcases hDisj with ⟨hn0, _⟩ | ⟨hWF_D, _⟩
      · have hnil : A.crossings = [] := List.eq_nil_of_length_eq_zero hn0
        have hnot : ¬ (1 ≤ a ∧ a ≤ 2 * n) := by omega
        rw [hnil]
        simp [diagramAllArcsFlat, hnot]
      · exact ((hWFIff A.crossings).mp hWF_D).2 a
    have harcs'_eq : diagramAllArcsFlat D' =
        diagramAllArcsFlat A.crossings ++ [2 * n + 1, 2 * n + 1, 2 * n + 2, 2 * n + 2] := by
      dsimp only [D']
      rw [hArcsAppend]
      rfl
    have hWF' : IsWellFormedDiagram D' := by
      rw [hWFIff D', hD'_len]
      refine ⟨by omega, ?_⟩
      intro a
      rw [harcs'_eq, List.count_append, hcnt_D a]
      simp only [List.count_cons, List.count_nil, beq_iff_eq]
      split_ifs <;> omega
    obtain ⟨hP1', hP2'⟩ := hWFPartner D' hWF'
    have harcsD_len : (diagramAllArcsFlat A.crossings).length = 4 * n := hArcsLen A.crossings
    have hsub_arcs : ∀ k : ℕ, 4 * n + k - (diagramAllArcsFlat A.crossings).length = k :=
      fun k => by omega
    have hsub_cc : ∀ k : ℕ, 4 * n + k - A.cornerColor.length = k :=
      fun k => by omega
    have hsub_psc : ∀ k : ℕ, 4 * n + k - A.portSurfComp.length = k :=
      fun k => by omega
    have hsig_old : ∀ p < 4 * n,
        sigmaArcFlat A.crossings p < 4 * n ∧ sigmaArcFlat D' p = sigmaArcFlat A.crossings p := by
      intro p hp
      have hWF_D : IsWellFormedDiagram A.crossings := by
        rcases hDisj with ⟨hn0, _⟩ | ⟨hw, _⟩
        · exact False.elim (by omega)
        · exact hw
      obtain ⟨hPD1, _⟩ := hWFPartner A.crossings hWF_D
      obtain ⟨_, hq_lt, hq_ne, _, hq_lbl⟩ := hPD1 p hp
      refine ⟨hq_lt, ?_⟩
      have hp' : p < 4 * D'.length := by rw [hD'_len]; omega
      have hq' : sigmaArcFlat A.crossings p < 4 * D'.length := by rw [hD'_len]; omega
      symm
      apply (hP2' p (sigmaArcFlat A.crossings p) hp' hq' hq_ne).mp
      rw [harcs'_eq,
        List.getD_append _ _ 0 (sigmaArcFlat A.crossings p) (by rw [harcsD_len]; exact hq_lt),
        List.getD_append _ _ 0 p (by rw [harcsD_len]; exact hp)]
      exact hq_lbl
    have hsig_4n0 : sigmaArcFlat D' (4 * n) = 4 * n + 1 := by
      symm
      apply (hP2' (4 * n) (4 * n + 1) (by rw [hD'_len]; omega) (by rw [hD'_len]; omega) (by omega)).mp
      rw [harcs'_eq,
        List.getD_append_right _ _ 0 (4 * n + 1) (by omega),
        List.getD_append_right _ _ 0 (4 * n) (by omega),
        hsub_arcs 1, show 4 * n - (diagramAllArcsFlat A.crossings).length = 0 by omega]
      rfl
    have hsig_4n1 : sigmaArcFlat D' (4 * n + 1) = 4 * n := by
      have hinv := (hP1' (4 * n) (by rw [hD'_len]; omega)).2.2.2.1
      rwa [hsig_4n0] at hinv
    have hsig_4n2 : sigmaArcFlat D' (4 * n + 2) = 4 * n + 3 := by
      symm
      apply (hP2' (4 * n + 2) (4 * n + 3) (by rw [hD'_len]; omega) (by rw [hD'_len]; omega) (by omega)).mp
      rw [harcs'_eq,
        List.getD_append_right _ _ 0 (4 * n + 3) (by omega),
        List.getD_append_right _ _ 0 (4 * n + 2) (by omega),
        hsub_arcs 3, hsub_arcs 2]
      rfl
    have hsig_4n3 : sigmaArcFlat D' (4 * n + 3) = 4 * n + 2 := by
      have hinv := (hP1' (4 * n + 2) (by rw [hD'_len]; omega)).2.2.2.1
      rwa [hsig_4n2] at hinv
    have href_old : ∀ p < 4 * n, refPortIn D' p = refPortIn A.crossings p := by
      intro p hp
      unfold refPortIn
      dsimp only
      have hr : p / 4 < A.crossings.length := by omega
      have hr' : p / 4 < D'.length := by rw [hD'_len]; omega
      rw [dif_pos hr', dif_pos hr]
      have h_elem : D'[p / 4]'hr' = A.crossings[p / 4]'hr := List.getElem_append_left hr
      rw [h_elem]
    have href_new : ∀ j < 4, refPortIn D' (4 * n + j) =
        match j with | 0 => true | 1 => false | 2 => false | _ => true := by
      intro j hj
      unfold refPortIn
      dsimp only
      have hdiv : (4 * n + j) / 4 = n := by omega
      have hmod : (4 * n + j) % 4 = j := by omega
      have hn_lt : n < D'.length := by rw [hD'_len]; omega
      simp only [hdiv, hmod, dif_pos hn_lt]
      have h_elem : D'[n]'hn_lt = newCr := by
        dsimp only [D']
        rw [List.getElem_append_right (show A.crossings.length ≤ n from le_rfl)]
        simp [n]
      rw [h_elem]
      rcases fin4_cases j hj with rfl | rfl | rfl | rfl <;> rfl
    have hα_le : α ≤ A.numSecondComps := by
      have hf'_lt : f' < A.freeSurfComp.length := by omega
      have hα_mem : α ∈ A.freeSurfComp := by
        dsimp only [α]
        rw [List.getD_eq_getElem _ 0 hf'_lt]
        exact List.getElem_mem hf'_lt
      exact hFSC_le α hα_mem
    unfold IsValidCheckerboardLink applyFreeCurl
    dsimp only
    change (((D'.length = 0 ∧ 1 ≤ f') ∨
        (IsWellFormedDiagram D' ∧
          ∀ p < 4 * D'.length, refPortIn D' (sigmaArcFlat D' p) = !refPortIn D' p)) ∧
      (A.cornerColor ++ [!cOut, cOut, !cOut, cOut]).length = 4 * D'.length ∧
      (A.freeRightColor.take f').length = f' ∧
      (A.portSurfComp ++ [α, α, α, α]).length = 4 * D'.length ∧
      (A.freeSurfComp.take f').length = f' ∧
      (∀ r < D'.length, ∀ j < 4,
        (A.cornerColor ++ [!cOut, cOut, !cOut, cOut]).getD (4 * r + (j + 1) % 4) false =
          !(A.cornerColor ++ [!cOut, cOut, !cOut, cOut]).getD (4 * r + j) false) ∧
      (∀ r < D'.length, ∀ j < 4,
        (A.cornerColor ++ [!cOut, cOut, !cOut, cOut]).getD (sigmaArcFlat D' (4 * r + j)) false =
          (A.cornerColor ++ [!cOut, cOut, !cOut, cOut]).getD (4 * r + (j + 3) % 4) false) ∧
      (∀ p < 4 * D'.length,
        (A.portSurfComp ++ [α, α, α, α]).getD (sigmaArcFlat D' p) 0 =
          (A.portSurfComp ++ [α, α, α, α]).getD p 0) ∧
      (∀ r < D'.length, ∀ j < 4,
        (A.portSurfComp ++ [α, α, α, α]).getD (4 * r + (j + 2) % 4) 0 =
          (A.portSurfComp ++ [α, α, α, α]).getD (4 * r + j) 0) ∧
      (∀ β ∈ A.portSurfComp ++ [α, α, α, α], β ≤ A.numSecondComps) ∧
      (∀ β ∈ A.freeSurfComp.take f', β ≤ A.numSecondComps) ∧
      (∀ β ≤ A.numSecondComps, β ∈ (A.portSurfComp ++ [α, α, α, α]) ++ A.freeSurfComp.take f'))
    refine ⟨Or.inr ⟨hWF', ?_⟩,
      by simp [hCC_len, hD'_len]; omega,
      by simp [List.length_take, hFRC_len]; omega,
      by simp [hPSC_len, hD'_len]; omega,
      by simp [List.length_take, hFSC_len]; omega,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      rw [hD'_len] at hp
      by_cases hp4 : p < 4 * n
      · obtain ⟨hq_lt, hsig_eq⟩ := hsig_old p hp4
        have hRefFlipD : refPortIn A.crossings (sigmaArcFlat A.crossings p) =
            !refPortIn A.crossings p := by
          rcases hDisj with ⟨hn0, _⟩ | ⟨_, hrf⟩
          · exact False.elim (by omega)
          · exact hrf p hp4
        rw [hsig_eq, href_old _ hq_lt, href_old _ hp4, hRefFlipD]
      · obtain ⟨j, rfl⟩ : ∃ j, p = 4 * n + j := ⟨p - 4 * n, by omega⟩
        have hj : j < 4 := by omega
        rcases fin4_cases j hj with rfl | rfl | rfl | rfl
        · rw [Nat.add_zero, hsig_4n0, href_new 1 (by decide)]
          have h0 := href_new 0 (by decide)
          rw [Nat.add_zero] at h0
          rw [h0]; rfl
        · rw [hsig_4n1, href_new 1 (by decide)]
          have h0 := href_new 0 (by decide)
          rw [Nat.add_zero] at h0
          rw [h0]; rfl
        · rw [hsig_4n2, href_new 3 (by decide), href_new 2 (by decide)]; rfl
        · rw [hsig_4n3, href_new 2 (by decide), href_new 3 (by decide)]; rfl
    · intro r hr j hj
      rw [hD'_len] at hr
      by_cases hrn : r < n
      · rw [List.getD_append _ _ false (4 * r + (j + 1) % 4) (by rw [hCC_len]; omega),
            List.getD_append _ _ false (4 * r + j) (by rw [hCC_len]; omega)]
        exact hCB1 r hrn j hj
      · have hr_eq : r = n := by omega
        subst hr_eq
        rw [List.getD_append_right _ _ false (4 * n + (j + 1) % 4) (by omega),
            List.getD_append_right _ _ false (4 * n + j) (by omega),
            hsub_cc ((j + 1) % 4), hsub_cc j]
        rcases fin4_cases j hj with rfl | rfl | rfl | rfl <;> cases cOut <;> rfl
    · intro r hr j hj
      rw [hD'_len] at hr
      by_cases hrn : r < n
      · obtain ⟨hq_lt, hsig_eq⟩ := hsig_old (4 * r + j) (by omega)
        rw [hsig_eq,
            List.getD_append _ _ false (sigmaArcFlat A.crossings (4 * r + j))
              (by rw [hCC_len]; exact hq_lt),
            List.getD_append _ _ false (4 * r + (j + 3) % 4) (by rw [hCC_len]; omega)]
        exact hCB2 r hrn j hj
      · have hr_eq : r = n := by omega
        subst hr_eq
        rcases fin4_cases j hj with rfl | rfl | rfl | rfl
        · simp only [Nat.add_zero, hsig_4n0]
          rw [List.getD_append_right _ _ false (4 * n + 1) (by omega),
              List.getD_append_right _ _ false (4 * n + (0 + 3) % 4) (by omega),
              hsub_cc 1, hsub_cc ((0 + 3) % 4)]
          rfl
        · simp only [hsig_4n1]
          have heq_idx : 4 * n + (1 + 3) % 4 = 4 * n := by omega
          rw [heq_idx]
        · simp only [hsig_4n2]
          rw [List.getD_append_right _ _ false (4 * n + 3) (by omega),
              List.getD_append_right _ _ false (4 * n + (2 + 3) % 4) (by omega),
              hsub_cc 3, hsub_cc ((2 + 3) % 4)]
          rfl
        · simp only [hsig_4n3]
    · intro p hp
      rw [hD'_len] at hp
      by_cases hp4 : p < 4 * n
      · obtain ⟨hq_lt, hsig_eq⟩ := hsig_old p hp4
        rw [hsig_eq,
            List.getD_append _ _ 0 (sigmaArcFlat A.crossings p) (by rw [hPSC_len]; exact hq_lt),
            List.getD_append _ _ 0 p (by rw [hPSC_len]; exact hp4)]
        exact hPSC_sig p hp4
      · have h_const : ∀ m : ℕ, 4 * n ≤ m → m < 4 * (n + 1) →
            (A.portSurfComp ++ [α, α, α, α]).getD m 0 = α := by
          intro m hm1 hm2
          rw [List.getD_append_right _ _ 0 m (by omega), hPSC_len]
          rcases fin4_cases (m - 4 * A.crossings.length) (by omega) with h0 | h1 | h2 | h3 <;>
            [rw [h0]; rw [h1]; rw [h2]; rw [h3]] <;> rfl
        obtain ⟨j, rfl⟩ : ∃ j, p = 4 * n + j := ⟨p - 4 * n, by omega⟩
        have hj : j < 4 := by omega
        have hsig_range : 4 * n ≤ sigmaArcFlat D' (4 * n + j) ∧
            sigmaArcFlat D' (4 * n + j) < 4 * (n + 1) := by
          rcases fin4_cases j hj with rfl | rfl | rfl | rfl
          · rw [Nat.add_zero, hsig_4n0]; omega
          · rw [hsig_4n1]; omega
          · rw [hsig_4n2]; omega
          · rw [hsig_4n3]; omega
        rw [h_const _ hsig_range.1 hsig_range.2, h_const (4 * n + j) (by omega) hp]
    · intro r hr j hj
      rw [hD'_len] at hr
      by_cases hrn : r < n
      · rw [List.getD_append _ _ 0 (4 * r + (j + 2) % 4) (by rw [hPSC_len]; omega),
            List.getD_append _ _ 0 (4 * r + j) (by rw [hPSC_len]; omega)]
        exact hPSC_opp r hrn j hj
      · have hr_eq : r = n := by omega
        subst hr_eq
        rw [List.getD_append_right _ _ 0 (4 * n + (j + 2) % 4) (by omega),
            List.getD_append_right _ _ 0 (4 * n + j) (by omega),
            hsub_psc ((j + 2) % 4), hsub_psc j]
        rcases fin4_cases j hj with rfl | rfl | rfl | rfl <;> rfl
    · intro β hβ
      rw [List.mem_append] at hβ
      rcases hβ with hβ1 | hβ2
      · exact hPSC_le β hβ1
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hβ2
        rcases hβ2 with rfl | rfl | rfl | rfl <;> exact hα_le
    · intro β hβ
      exact hFSC_le β (List.mem_of_mem_take hβ)
    · intro β hβ
      have hmem := hSurj β hβ
      rw [List.mem_append] at hmem ⊢
      rcases hmem with h1 | h2
      · exact Or.inl (List.mem_append_left _ h1)
      · obtain ⟨idx, hidx_lt, rfl⟩ := List.mem_iff_getElem.mp h2
        by_cases hlt_f : idx < f'
        · right
          have htake_lt : idx < (A.freeSurfComp.take f').length := by
            rw [List.length_take, hFSC_len]; omega
          have heq : A.freeSurfComp[idx]'hidx_lt = (A.freeSurfComp.take f')[idx]'htake_lt := by
            simp
          rw [heq]
          exact List.getElem_mem htake_lt
        · left
          have hidx_eq : idx = f' := by omega
          subst hidx_eq
          have hα_eq : A.freeSurfComp[f']'hidx_lt = α :=
            (List.getD_eq_getElem _ 0 hidx_lt).symm
          rw [hα_eq]
          exact List.mem_append_right _ (by simp)

  
  have hCountSet : ∀ (xs : List ℕ) (k : ℕ) (hk : k < xs.length) (v a : ℕ),
      List.count a (xs.set k v) + (if xs[k]'hk = a then 1 else 0) =
        List.count a xs + (if v = a then 1 else 0) := by
    intro xs
    induction xs with
    | nil =>
        intro k hk
        exact False.elim (Nat.not_lt_zero k hk)
    | cons x rest ih =>
        intro k hk v a
        rcases k with _ | k'
        · simp only [List.set_cons_zero, List.getElem_cons_zero, List.count_cons, beq_iff_eq]
          split_ifs <;> omega
        · have hk' : k' < rest.length := by simp at hk; omega
          have h_step := ih k' hk' v a
          simp only [List.set_cons_succ, List.getElem_cons_succ, List.count_cons]
          omega

  have hConj6 : ∀ A : CheckerboardLink,
      IsValidCheckerboardLink A → 1 ≤ A.crossings.length →
      IsValidCheckerboardLink (applyR1Add A R1Variant.posRight) := by
    intro A hVal hn
    have hVal_keep := hVal
    obtain ⟨harcsD_len, hP7_A, hP7_uniqA, hP7_entA⟩ := hConj7 A hVal_keep hn
    unfold IsValidCheckerboardLink at hVal
    dsimp only at hVal
    rcases hVal with ⟨hDisj, hCC_len, hFRC_len, hPSC_len, hFSC_len,
      hCB1, _, hPSC_sig, hPSC_opp, hPSC_le, hFSC_le, hSurj⟩
    have hWFA : IsWellFormedDiagram A.crossings := by
      rcases hDisj with ⟨hn0, _⟩ | ⟨hw, _⟩
      · exact False.elim (by omega)
      · exact hw
    obtain ⟨_, hcntA⟩ := (hWFIff A.crossings).mp hWFA
    let n := A.crossings.length
    let pEnt := entryPortOfArc A.crossings (2 * n)
    let pExit := sigmaArcFlat A.crossings pEnt
    let cR := A.cornerColor.getD pEnt false
    let α := A.portSurfComp.getD pEnt 0
    let baseCr := replaceArcAtEntry A.crossings (2 * n) (2 * n + 2)
    have hReplaceGet : ∀ (D : PlanarDiagram) (aOld aNew r : ℕ) (hr : r < D.length)
        (hr' : r < (replaceArcAtEntry D aOld aNew).length),
        (replaceArcAtEntry D aOld aNew)[r]'hr' =
          (let c := D[r]'hr
           let upd := fun j cur => if cur == aOld && refPortIn D (4 * r + j) then aNew else cur
           (upd 0 c.1, upd 1 c.2.1, upd 2 c.2.2.1, upd 3 c.2.2.2.1, c.2.2.2.2)) := by
      intro D aOld aNew r hr hr'
      unfold replaceArcAtEntry at hr' ⊢
      simp only [List.getElem_map, List.getElem_range]
      rw [List.getD_eq_getElem _ _ hr]
    let newCr : Crossing := (2 * n + 1, 2 * n + 1, 2 * n + 2, 2 * n, true)
    let cbSuf : List Bool := [!cR, cR, !cR, cR]
    let D' : PlanarDiagram := baseCr ++ [newCr]
    have hbase_len : baseCr.length = n := by simp [baseCr, replaceArcAtEntry, n]
    have hD'_len : D'.length = n + 1 := by simp [D', hbase_len]
    have h2n_icc : 2 * n ∈ Set.Icc 1 (2 * A.crossings.length) := ⟨by omega, le_rfl⟩
    obtain ⟨hpEnt_lt, hpEnt_lbl, hpEnt_ref⟩ := hP7_entA (2 * n) h2n_icc
    obtain ⟨_, hpExit_lt, hpExit_ne, hpExit_inv, hpExit_ref_flip, hpExit_lbl_eq, hpExit_col_flip⟩ :=
      hP7_A pEnt hpEnt_lt
    have hpExit_lbl : (diagramAllArcsFlat A.crossings).getD pExit 0 = 2 * n :=
      hpExit_lbl_eq.trans hpEnt_lbl
    have hpExit_ref : refPortIn A.crossings pExit = false := by
      change refPortIn A.crossings (sigmaArcFlat A.crossings pEnt) = false
      rw [hpExit_ref_flip, hpEnt_ref]
      rfl
    have hpExit_col : A.cornerColor.getD pExit false = !cR := hpExit_col_flip
    have hEntPred : ∀ p < 4 * n,
        (((diagramAllArcsFlat A.crossings).getD p 0 == 2 * n) && refPortIn A.crossings p) =
          decide (p = pEnt) := by
      intro p hp
      apply Bool.eq_iff_iff.mpr
      rw [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      constructor
      · rintro ⟨hlbl, href⟩
        by_contra hne
        have hp_eq_exit : p = pExit :=
          (hP7_uniqA pEnt p hpEnt_lt hp hne).mp (hlbl.trans hpEnt_lbl.symm)
        rw [hp_eq_exit, hpExit_ref] at href
        exact Bool.false_ne_true href
      · rintro rfl
        exact ⟨hpEnt_lbl, hpEnt_ref⟩
    have hBaseGetD : ∀ p < 4 * n,
        (diagramAllArcsFlat baseCr).getD p 0 =
          if p = pEnt then 2 * n + 2 else (diagramAllArcsFlat A.crossings).getD p 0 := by
      intro p hp
      let r := p / 4
      let j := p % 4
      have hr : r < A.crossings.length := by omega
      have hr_b : r < baseCr.length := by rw [hbase_len]; exact hr
      have hj : j < 4 := Nat.mod_lt p (by decide)
      have hp_eq : 4 * r + j = p := by omega
      have h1 := hArcsGetD baseCr r hr_b j hj
      have h2 := hArcsGetD A.crossings r hr j hj
      rw [hp_eq] at h1 h2
      rw [h1]
      have hcr_b : baseCr[r]'hr_b =
          (let c := A.crossings[r]'hr
           let upd := fun k cur =>
             if cur == 2 * n && refPortIn A.crossings (4 * r + k) then 2 * n + 2 else cur
           (upd 0 c.1, upd 1 c.2.1, upd 2 c.2.2.1, upd 3 c.2.2.2.1, c.2.2.2.2)) :=
        hReplaceGet A.crossings (2 * n) (2 * n + 2) r hr hr_b
      rw [hcr_b]
      have h_upd : (if (((diagramAllArcsFlat A.crossings).getD p 0 == 2 * n) &&
          refPortIn A.crossings p) then 2 * n + 2
          else (diagramAllArcsFlat A.crossings).getD p 0) =
          (if p = pEnt then 2 * n + 2 else (diagramAllArcsFlat A.crossings).getD p 0) := by
        rw [hEntPred p hp]
        by_cases hpe : p = pEnt <;> simp [hpe]
      rw [← h_upd, h2, ← hp_eq]
      rcases fin4_cases j hj with hj0 | hj1 | hj2 | hj3 <;>
        [rw [hj0]; rw [hj1]; rw [hj2]; rw [hj3]] <;> rfl
    have hBaseSet : diagramAllArcsFlat baseCr =
        (diagramAllArcsFlat A.crossings).set pEnt (2 * n + 2) := by
      have hlen_b : (diagramAllArcsFlat baseCr).length = 4 * n := by
        rw [hArcsLen baseCr, hbase_len]
      apply List.ext_getElem (by rw [hlen_b, List.length_set, harcsD_len])
      intro p hp₁ hp₂
      have hp_4n : p < 4 * n := by omega
      have hp_arcs : p < (diagramAllArcsFlat A.crossings).length := by omega
      rw [← List.getD_eq_getElem _ 0 hp₁, hBaseGetD p hp_4n, List.getElem_set]
      by_cases hpe : pEnt = p
      · subst hpe; simp
      · have hne' : p ≠ pEnt := Ne.symm hpe
        simp only [hpe, hne', ↓reduceIte]
        exact List.getD_eq_getElem _ 0 hp_arcs
    have harcs'_eq : diagramAllArcsFlat D' =
        diagramAllArcsFlat baseCr ++ [2 * n + 1, 2 * n + 1, 2 * n + 2, 2 * n] := by
      dsimp only [D']
      rw [hArcsAppend]
      rfl
    have hWF' : IsWellFormedDiagram D' := by
      rw [hWFIff D', hD'_len]
      refine ⟨by omega, ?_⟩
      intro a
      rw [harcs'_eq, hBaseSet, List.count_append]
      have hpEnt_arcs : pEnt < (diagramAllArcsFlat A.crossings).length := by omega
      have h_at_ent : (diagramAllArcsFlat A.crossings)[pEnt]'hpEnt_arcs = 2 * n := by
        rw [← List.getD_eq_getElem _ 0 hpEnt_arcs]
        exact hpEnt_lbl
      have hc_set := hCountSet (diagramAllArcsFlat A.crossings) pEnt hpEnt_arcs (2 * n + 2) a
      rw [h_at_ent, hcntA a] at hc_set
      simp only [List.count_cons, List.count_nil, beq_iff_eq] at hc_set ⊢
      split_ifs at hc_set ⊢ <;> omega
    obtain ⟨hP1', hP2'⟩ := hWFPartner D' hWF'
    have harcsBase_len : (diagramAllArcsFlat baseCr).length = 4 * n := by
      rw [hArcsLen baseCr, hbase_len]
    have hsub_base : ∀ k : ℕ, 4 * n + k - (diagramAllArcsFlat baseCr).length = k :=
      fun k => by omega
    have hsub_cc : ∀ k : ℕ, 4 * n + k - A.cornerColor.length = k :=
      fun k => by omega
    have hsub_psc : ∀ k : ℕ, 4 * n + k - A.portSurfComp.length = k :=
      fun k => by omega
    have hArcD'_lt : ∀ p < 4 * n,
        (diagramAllArcsFlat D').getD p 0 =
          if p = pEnt then 2 * n + 2 else (diagramAllArcsFlat A.crossings).getD p 0 := by
      intro p hp
      rw [harcs'_eq, List.getD_append _ _ 0 p (by omega)]
      exact hBaseGetD p hp
    have hArcD'_4n : ∀ k < 4,
        (diagramAllArcsFlat D').getD (4 * n + k) 0 =
          match k with | 0 => 2 * n + 1 | 1 => 2 * n + 1 | 2 => 2 * n + 2 | _ => 2 * n := by
      intro k hk
      rw [harcs'_eq, List.getD_append_right _ _ 0 (4 * n + k) (by omega), hsub_base k]
      rcases fin4_cases k hk with rfl | rfl | rfl | rfl <;> rfl
    have hsig_keep : ∀ p < 4 * n, p ≠ pEnt → p ≠ pExit →
        sigmaArcFlat A.crossings p < 4 * n ∧
        sigmaArcFlat D' p = sigmaArcFlat A.crossings p := by
      intro p hp hne1 hne2
      obtain ⟨_, hq_lt, hq_ne, hq_inv, _, hq_lbl, _⟩ := hP7_A p hp
      refine ⟨hq_lt, ?_⟩
      have hq_ne_ent : sigmaArcFlat A.crossings p ≠ pEnt := by
        intro heq
        apply hne2
        have h1 := congrArg (sigmaArcFlat A.crossings) heq
        rw [hq_inv] at h1
        exact h1
      have hp' : p < 4 * D'.length := by rw [hD'_len]; omega
      have hq' : sigmaArcFlat A.crossings p < 4 * D'.length := by rw [hD'_len]; omega
      symm
      apply (hP2' p (sigmaArcFlat A.crossings p) hp' hq' hq_ne).mp
      rw [hArcD'_lt _ hq_lt, hArcD'_lt p hp, if_neg hq_ne_ent, if_neg hne1]
      exact hq_lbl
    have hsig_ent : sigmaArcFlat D' pEnt = 4 * n + 2 := by
      symm
      apply (hP2' pEnt (4 * n + 2) (by rw [hD'_len]; omega) (by rw [hD'_len]; omega) (by omega)).mp
      rw [hArcD'_4n 2 (by decide), hArcD'_lt pEnt hpEnt_lt, if_pos rfl]
      rfl
    have hsig_4n2 : sigmaArcFlat D' (4 * n + 2) = pEnt := by
      have hinv := (hP1' pEnt (by rw [hD'_len]; omega)).2.2.2.1
      rwa [hsig_ent] at hinv
    have hsig_exit : sigmaArcFlat D' pExit = 4 * n + 3 := by
      symm
      apply (hP2' pExit (4 * n + 3) (by rw [hD'_len]; omega) (by rw [hD'_len]; omega) (by omega)).mp
      rw [hArcD'_4n 3 (by decide), hArcD'_lt pExit hpExit_lt, if_neg hpExit_ne, hpExit_lbl]
      rfl
    have hsig_4n3 : sigmaArcFlat D' (4 * n + 3) = pExit := by
      have hinv := (hP1' pExit (by rw [hD'_len]; omega)).2.2.2.1
      rwa [hsig_exit] at hinv
    have hsig_4n0 : sigmaArcFlat D' (4 * n) = 4 * n + 1 := by
      symm
      apply (hP2' (4 * n) (4 * n + 1) (by rw [hD'_len]; omega) (by rw [hD'_len]; omega) (by omega)).mp
      have h0 := hArcD'_4n 0 (by decide)
      rw [Nat.add_zero] at h0
      rw [hArcD'_4n 1 (by decide), h0]
      rfl
    have hsig_4n1 : sigmaArcFlat D' (4 * n + 1) = 4 * n := by
      have hinv := (hP1' (4 * n) (by rw [hD'_len]; omega)).2.2.2.1
      rwa [hsig_4n0] at hinv
    have href_old : ∀ p < 4 * n, refPortIn D' p = refPortIn A.crossings p := by
      intro p hp
      unfold refPortIn
      dsimp only
      have hr : p / 4 < A.crossings.length := by omega
      have hr_b : p / 4 < baseCr.length := by rw [hbase_len]; exact hr
      have hr' : p / 4 < D'.length := by rw [hD'_len]; omega
      rw [dif_pos hr', dif_pos hr]
      have h_app : D'[p / 4]'hr' = baseCr[p / 4]'hr_b := List.getElem_append_left hr_b
      have hpos_eq : crossingIsPos (D'[p / 4]'hr') = crossingIsPos (A.crossings[p / 4]'hr) := by
        rw [h_app, hReplaceGet A.crossings (2 * n) (2 * n + 2) (p / 4) hr hr_b]
        rfl
      rw [hpos_eq]
    have href_new : ∀ j < 4, refPortIn D' (4 * n + j) =
        match j with | 0 => true | 1 => false | 2 => false | _ => true := by
      intro j hj
      unfold refPortIn
      dsimp only
      have hdiv : (4 * n + j) / 4 = n := by omega
      have hmod : (4 * n + j) % 4 = j := by omega
      have hn_lt : n < D'.length := by rw [hD'_len]; omega
      simp only [hdiv, hmod, dif_pos hn_lt]
      have h_elem : D'[n]'hn_lt = newCr := by
        dsimp only [D']
        rw [List.getElem_append_right (show baseCr.length ≤ n by omega)]
        simp [hbase_len]
      rw [h_elem]
      rcases fin4_cases j hj with rfl | rfl | rfl | rfl <;> rfl
    have hCB1' : ∀ r < D'.length, ∀ j < 4,
        (A.cornerColor ++ cbSuf).getD (4 * r + (j + 1) % 4) false =
          !(A.cornerColor ++ cbSuf).getD (4 * r + j) false := by
      intro r hr j hj
      rw [hD'_len] at hr
      by_cases hrn : r < n
      · rw [List.getD_append _ _ false (4 * r + (j + 1) % 4) (by rw [hCC_len]; omega),
            List.getD_append _ _ false (4 * r + j) (by rw [hCC_len]; omega)]
        exact hCB1 r hrn j hj
      · have hr_eq : r = n := by omega
        subst hr_eq
        rw [List.getD_append_right _ _ false (4 * n + (j + 1) % 4) (by omega),
            List.getD_append_right _ _ false (4 * n + j) (by omega),
            hsub_cc ((j + 1) % 4), hsub_cc j]
        dsimp only [cbSuf]
        rcases fin4_cases j hj with rfl | rfl | rfl | rfl <;> cases cR <;> rfl
    have hColOpp' : ∀ p < 4 * D'.length,
        (A.cornerColor ++ cbSuf).getD (sigmaArcFlat D' p) false =
          !(A.cornerColor ++ cbSuf).getD p false := by
      intro p hp
      rw [hD'_len] at hp
      by_cases hp4 : p < 4 * n
      · by_cases hpe : p = pEnt
        · subst hpe
          rw [hsig_ent,
              List.getD_append_right _ _ false (4 * n + 2) (by omega),
              List.getD_append _ _ false pEnt (by rw [hCC_len]; exact hpEnt_lt),
              hsub_cc 2]
          rfl
        · by_cases hpx : p = pExit
          · subst hpx
            rw [hsig_exit,
                List.getD_append_right _ _ false (4 * n + 3) (by omega),
                List.getD_append _ _ false pExit (by rw [hCC_len]; exact hpExit_lt),
                hsub_cc 3, hpExit_col]
            dsimp only [cbSuf, cR]
            cases A.cornerColor.getD pEnt false <;> rfl
          · obtain ⟨hq_lt, hsig_eq⟩ := hsig_keep p hp4 hpe hpx
            rw [hsig_eq,
                List.getD_append _ _ false (sigmaArcFlat A.crossings p) (by rw [hCC_len]; exact hq_lt),
                List.getD_append _ _ false p (by rw [hCC_len]; exact hp4)]
            exact (hP7_A p hp4).2.2.2.2.2.2
      · obtain ⟨j, rfl⟩ : ∃ j, p = 4 * n + j := ⟨p - 4 * n, by omega⟩
        have hj : j < 4 := by omega
        rcases fin4_cases j hj with rfl | rfl | rfl | rfl
        · rw [Nat.add_zero, hsig_4n0,
              List.getD_append_right _ _ false (4 * n + 1) (by omega),
              List.getD_append_right _ _ false (4 * n) (by omega),
              hsub_cc 1, show 4 * n - A.cornerColor.length = 0 by omega]
          dsimp only [cbSuf, cR]
          cases A.cornerColor.getD pEnt false <;> rfl
        · rw [hsig_4n1,
              List.getD_append_right _ _ false (4 * n) (by omega),
              List.getD_append_right _ _ false (4 * n + 1) (by omega),
              show 4 * n - A.cornerColor.length = 0 by omega, hsub_cc 1]
          dsimp only [cbSuf]
          rfl
        · rw [hsig_4n2,
              List.getD_append _ _ false pEnt (by rw [hCC_len]; exact hpEnt_lt),
              List.getD_append_right _ _ false (4 * n + 2) (by omega),
              hsub_cc 2]
          dsimp only [cbSuf, cR]
          cases A.cornerColor.getD pEnt false <;> rfl
        · rw [hsig_4n3,
              List.getD_append _ _ false pExit (by rw [hCC_len]; exact hpExit_lt),
              List.getD_append_right _ _ false (4 * n + 3) (by omega),
              hsub_cc 3, hpExit_col]
          dsimp only [cbSuf, cR]
          cases A.cornerColor.getD pEnt false <;> rfl
    have hα_exit : A.portSurfComp.getD pExit 0 = α := hPSC_sig pEnt hpEnt_lt
    have hα_le : α ≤ A.numSecondComps := by
      have hpEnt_psc : pEnt < A.portSurfComp.length := by omega
      have hmem : α ∈ A.portSurfComp := by
        dsimp only [α]
        rw [List.getD_eq_getElem _ 0 hpEnt_psc]
        exact List.getElem_mem hpEnt_psc
      exact hPSC_le α hmem
    unfold IsValidCheckerboardLink applyR1Add
    dsimp only
    change (((D'.length = 0 ∧ 1 ≤ A.numFree) ∨
        (IsWellFormedDiagram D' ∧
          ∀ p < 4 * D'.length, refPortIn D' (sigmaArcFlat D' p) = !refPortIn D' p)) ∧
      (A.cornerColor ++ cbSuf).length = 4 * D'.length ∧
      A.freeRightColor.length = A.numFree ∧
      (A.portSurfComp ++ [α, α, α, α]).length = 4 * D'.length ∧
      A.freeSurfComp.length = A.numFree ∧
      (∀ r < D'.length, ∀ j < 4,
        (A.cornerColor ++ cbSuf).getD (4 * r + (j + 1) % 4) false =
          !(A.cornerColor ++ cbSuf).getD (4 * r + j) false) ∧
      (∀ r < D'.length, ∀ j < 4,
        (A.cornerColor ++ cbSuf).getD (sigmaArcFlat D' (4 * r + j)) false =
          (A.cornerColor ++ cbSuf).getD (4 * r + (j + 3) % 4) false) ∧
      (∀ p < 4 * D'.length,
        (A.portSurfComp ++ [α, α, α, α]).getD (sigmaArcFlat D' p) 0 =
          (A.portSurfComp ++ [α, α, α, α]).getD p 0) ∧
      (∀ r < D'.length, ∀ j < 4,
        (A.portSurfComp ++ [α, α, α, α]).getD (4 * r + (j + 2) % 4) 0 =
          (A.portSurfComp ++ [α, α, α, α]).getD (4 * r + j) 0) ∧
      (∀ β ∈ A.portSurfComp ++ [α, α, α, α], β ≤ A.numSecondComps) ∧
      (∀ β ∈ A.freeSurfComp, β ≤ A.numSecondComps) ∧
      (∀ β ≤ A.numSecondComps, β ∈ (A.portSurfComp ++ [α, α, α, α]) ++ A.freeSurfComp))
    refine ⟨Or.inr ⟨hWF', ?_⟩,
      by simp [cbSuf, hCC_len, hD'_len]; omega,
      hFRC_len,
      by simp [hPSC_len, hD'_len]; omega,
      hFSC_len,
      hCB1', ?_, ?_, ?_, ?_, hFSC_le, ?_⟩
    · intro p hp
      rw [hD'_len] at hp
      by_cases hp4 : p < 4 * n
      · by_cases hpe : p = pEnt
        · subst hpe
          rw [hsig_ent, href_new 2 (by decide), href_old pEnt hpEnt_lt, hpEnt_ref]; rfl
        · by_cases hpx : p = pExit
          · subst hpx
            rw [hsig_exit, href_new 3 (by decide), href_old pExit hpExit_lt, hpExit_ref]; rfl
          · obtain ⟨hq_lt, hsig_eq⟩ := hsig_keep p hp4 hpe hpx
            rw [hsig_eq, href_old _ hq_lt, href_old p hp4]
            exact (hP7_A p hp4).2.2.2.2.1
      · obtain ⟨j, rfl⟩ : ∃ j, p = 4 * n + j := ⟨p - 4 * n, by omega⟩
        have hj : j < 4 := by omega
        rcases fin4_cases j hj with rfl | rfl | rfl | rfl
        · rw [Nat.add_zero, hsig_4n0, href_new 1 (by decide)]
          have h0 := href_new 0 (by decide)
          rw [Nat.add_zero] at h0
          rw [h0]; rfl
        · rw [hsig_4n1, href_new 1 (by decide)]
          have h0 := href_new 0 (by decide)
          rw [Nat.add_zero] at h0
          rw [h0]; rfl
        · rw [hsig_4n2, href_old pEnt hpEnt_lt, hpEnt_ref, href_new 2 (by decide)]; rfl
        · rw [hsig_4n3, href_old pExit hpExit_lt, hpExit_ref, href_new 3 (by decide)]; rfl
    · intro r hr j hj
      have h_opp := hColOpp' (4 * r + j) (by omega)
      have hj3_lt : (j + 3) % 4 < 4 := Nat.mod_lt _ (by decide)
      have hj3_next : ((j + 3) % 4 + 1) % 4 = j := by omega
      have h_cb1 := hCB1' r hr ((j + 3) % 4) hj3_lt
      rw [hj3_next] at h_cb1
      rw [h_opp, h_cb1]
      cases (A.cornerColor ++ cbSuf).getD (4 * r + (j + 3) % 4) false <;> rfl
    · intro p hp
      rw [hD'_len] at hp
      have h_suf_α : ∀ k < 4, (A.portSurfComp ++ [α, α, α, α]).getD (4 * n + k) 0 = α := by
        intro k hk
        rw [List.getD_append_right _ _ 0 (4 * n + k) (by omega), hsub_psc k]
        rcases fin4_cases k hk with rfl | rfl | rfl | rfl <;> rfl
      by_cases hp4 : p < 4 * n
      · by_cases hpe : p = pEnt
        · subst hpe
          rw [hsig_ent, h_suf_α 2 (by decide),
              List.getD_append _ _ 0 pEnt (by rw [hPSC_len]; exact hpEnt_lt)]
        · by_cases hpx : p = pExit
          · subst hpx
            rw [hsig_exit, h_suf_α 3 (by decide),
                List.getD_append _ _ 0 pExit (by rw [hPSC_len]; exact hpExit_lt), hα_exit]
          · obtain ⟨hq_lt, hsig_eq⟩ := hsig_keep p hp4 hpe hpx
            rw [hsig_eq,
                List.getD_append _ _ 0 (sigmaArcFlat A.crossings p) (by rw [hPSC_len]; exact hq_lt),
                List.getD_append _ _ 0 p (by rw [hPSC_len]; exact hp4)]
            exact hPSC_sig p hp4
      · obtain ⟨j, rfl⟩ : ∃ j, p = 4 * n + j := ⟨p - 4 * n, by omega⟩
        have hj : j < 4 := by omega
        rcases fin4_cases j hj with rfl | rfl | rfl | rfl
        · have h0 := h_suf_α 0 (by decide)
          rw [Nat.add_zero] at h0 ⊢
          rw [hsig_4n0, h_suf_α 1 (by decide), h0]
        · have h0 := h_suf_α 0 (by decide)
          rw [Nat.add_zero] at h0
          rw [hsig_4n1, h0, h_suf_α 1 (by decide)]
        · rw [hsig_4n2,
              List.getD_append _ _ 0 pEnt (by rw [hPSC_len]; exact hpEnt_lt),
              h_suf_α 2 (by decide)]
        · rw [hsig_4n3,
              List.getD_append _ _ 0 pExit (by rw [hPSC_len]; exact hpExit_lt),
              hα_exit, h_suf_α 3 (by decide)]
    · intro r hr j hj
      rw [hD'_len] at hr
      by_cases hrn : r < n
      · rw [List.getD_append _ _ 0 (4 * r + (j + 2) % 4) (by rw [hPSC_len]; omega),
            List.getD_append _ _ 0 (4 * r + j) (by rw [hPSC_len]; omega)]
        exact hPSC_opp r hrn j hj
      · have hr_eq : r = n := by omega
        subst hr_eq
        rw [List.getD_append_right _ _ 0 (4 * n + (j + 2) % 4) (by omega),
            List.getD_append_right _ _ 0 (4 * n + j) (by omega),
            hsub_psc ((j + 2) % 4), hsub_psc j]
        rcases fin4_cases j hj with rfl | rfl | rfl | rfl <;> rfl
    · intro β hβ
      rw [List.mem_append] at hβ
      rcases hβ with hβ1 | hβ2
      · exact hPSC_le β hβ1
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hβ2
        rcases hβ2 with rfl | rfl | rfl | rfl <;> exact hα_le
    · intro β hβ
      have hm := hSurj β hβ
      rw [List.mem_append] at hm ⊢
      exact hm.imp (fun h => List.mem_append_left _ h) id

  

  have hConj8 : ∀ (L : CheckerboardLink) (π : ℕ → ℕ),
      IsValidCheckerboardLink L →
      1 ≤ L.crossings.length →
      Set.BijOn π (Set.Icc 1 (2 * L.crossings.length)) (Set.Icc 1 (2 * L.crossings.length)) →
      DiagramPermEquiv L { L with crossings := relabelCrossingArcs π L.crossings } ∧
      ∀ p < 4 * L.crossings.length,
        sigmaArcFlat (relabelCrossingArcs π L.crossings) p = sigmaArcFlat L.crossings p := by
    intro L π hVal hn hBij
    let L' : CheckerboardLink := { L with crossings := relabelCrossingArcs π L.crossings }
    have hPerm : DiagramPermEquiv L L' := by
      rcases hVal with ⟨_, hCC, hFRC, hPSC, hFSC, _⟩
      refine ⟨by simp [L', relabelCrossingArcs], rfl, rfl, hCC, hCC, hPSC, hPSC,
        hFRC, hFRC, hFSC, hFSC,
        Equiv.refl (Fin L.crossings.length), π, Equiv.refl (Fin L.numFree),
        hBij, ?_, ?_, ?_, ?_, ?_⟩
      · apply List.ext_getElem (by simp [L', relabelCrossingArcs])
        intro m hm₁ _
        simp [L', relabelCrossingArcs]
      · intro r j _; rfl
      · intro r j _; rfl
      · apply List.ext_getElem (by simp [L', hFRC])
        intro m hm₁ _
        simp only [L', List.getElem_ofFn, Equiv.refl_apply]
        exact (List.getD_eq_getElem _ false hm₁).symm
      · apply List.ext_getElem (by simp [L', hFSC])
        intro m hm₁ _
        simp only [L', List.getElem_ofFn, Equiv.refl_apply]
        exact (List.getD_eq_getElem _ 0 hm₁).symm
    have hVal' : IsValidCheckerboardLink L' := hConj4 L L' hVal hPerm
    refine ⟨hPerm, ?_⟩
    intro p hp
    have hn' : 1 ≤ L'.crossings.length := by simpa [L', relabelCrossingArcs] using hn
    obtain ⟨_, hP7_L, _, _⟩ := hConj7 L hVal hn
    obtain ⟨_, _, hP7_uniq', _⟩ := hConj7 L' hVal' hn'
    obtain ⟨_, hq_lt, hq_ne, _, _, hq_lbl, _⟩ := hP7_L p hp
    have hlen_arcs : (diagramAllArcsFlat L.crossings).length = 4 * L.crossings.length :=
      hArcsLen L.crossings
    have hp_arcs : p < (diagramAllArcsFlat L.crossings).length := by omega
    have hq_arcs : sigmaArcFlat L.crossings p < (diagramAllArcsFlat L.crossings).length := by omega
    symm
    apply (hP7_uniq' p (sigmaArcFlat L.crossings p)
      (by simpa [L', relabelCrossingArcs] using hp)
      (by simpa [L', relabelCrossingArcs] using hq_lt)
      hq_ne).mp
    change (diagramAllArcsFlat (relabelCrossingArcs π L.crossings)).getD
        (sigmaArcFlat L.crossings p) 0 =
      (diagramAllArcsFlat (relabelCrossingArcs π L.crossings)).getD p 0
    rw [hRelabelArcs π L.crossings,
        List.getD_eq_getElem _ 0 (by simp [hq_arcs]),
        List.getD_eq_getElem _ 0 (by simp [hp_arcs]),
        List.getElem_map, List.getElem_map]
    rw [List.getD_eq_getElem _ 0 hq_arcs, List.getD_eq_getElem _ 0 hp_arcs] at hq_lbl
    exact congrArg π hq_lbl

  
  have hConj9 : ∀ (L : CheckerboardLink) (π_free : Equiv.Perm (Fin L.numFree)),
      IsValidCheckerboardLink L →
      DiagramPermEquiv L (permuteFreeAndSurfLink L π_free id) := by
    intro L π_free hVal
    rcases hVal with ⟨_, hCC, hFRC, hPSC, hFSC, _⟩
    refine ⟨rfl, rfl, rfl, hCC, hCC, hPSC, by simp [permuteFreeAndSurfLink, hPSC],
      hFRC, by simp [permuteFreeAndSurfLink], hFSC, by simp [permuteFreeAndSurfLink],
      Equiv.refl (Fin L.crossings.length), id, π_free,
      Set.bijOn_id _, ?_, ?_, ?_, rfl, rfl⟩
    · apply List.ext_getElem (by simp [permuteFreeAndSurfLink])
      intro m hm₁ _
      simp [permuteFreeAndSurfLink]
    · intro r j _; rfl
    · intro r j _
      simp [permuteFreeAndSurfLink]

  
  have hConj10 : ∀ (L : CheckerboardLink) (π_cr : Equiv.Perm (Fin L.crossings.length)),
      IsValidCheckerboardLink L →
      DiagramPermEquiv L (permuteCrossingsLink L π_cr) ∧
      ∀ (r : Fin L.crossings.length) (j : ℕ), j < 4 →
        let q := sigmaArcFlat L.crossings (4 * (π_cr r).val + j)
        ∃ hq : q / 4 < L.crossings.length,
          sigmaArcFlat (permuteCrossingsLink L π_cr).crossings (4 * r.val + j) =
            4 * (π_cr.symm ⟨q / 4, hq⟩).val + q % 4 := by
    intro L π_cr hVal
    let L'' := permuteCrossingsLink L π_cr
    have hPerm : DiagramPermEquiv L L'' := by
      rcases hVal with ⟨_, hCC, hFRC, hPSC, hFSC, _⟩
      refine ⟨by simp [L'', permuteCrossingsLink], rfl, rfl,
        hCC, by simp [L'', permuteCrossingsLink],
        hPSC, by simp [L'', permuteCrossingsLink],
        hFRC, hFRC, hFSC, hFSC,
        π_cr, id, Equiv.refl (Fin L.numFree),
        Set.bijOn_id _, ?_, ?_, ?_, ?_, ?_⟩
      · apply List.ext_getElem (by simp [L'', permuteCrossingsLink])
        intro m hm₁ _
        simp [L'', permuteCrossingsLink]
      · intro r j hj
        have hp_lt : 4 * r.val + j < 4 * L.crossings.length := by have := r.isLt; omega
        have hdiv : (4 * r.val + j) / 4 = r.val := by omega
        have hmod : (4 * r.val + j) % 4 = j := by omega
        dsimp only [L'', permuteCrossingsLink]
        rw [List.getD_eq_getElem _ false (by simp [hp_lt])]
        simp only [List.getElem_map, List.getElem_range, hdiv, hmod, dif_pos r.isLt, Fin.eta]
      · intro r j hj
        have hp_lt : 4 * r.val + j < 4 * L.crossings.length := by have := r.isLt; omega
        have hdiv : (4 * r.val + j) / 4 = r.val := by omega
        have hmod : (4 * r.val + j) % 4 = j := by omega
        dsimp only [L'', permuteCrossingsLink]
        rw [List.getD_eq_getElem _ 0 (by simp [hp_lt])]
        simp only [List.getElem_map, List.getElem_range, hdiv, hmod, dif_pos r.isLt, Fin.eta]
      · apply List.ext_getElem (by simp [L'', permuteCrossingsLink, hFRC])
        intro m hm₁ _
        simp only [L'', permuteCrossingsLink, List.getElem_ofFn, Equiv.refl_apply]
        exact (List.getD_eq_getElem _ false hm₁).symm
      · apply List.ext_getElem (by simp [L'', permuteCrossingsLink, hFSC])
        intro m hm₁ _
        simp only [L'', permuteCrossingsLink, List.getElem_ofFn, Equiv.refl_apply]
        exact (List.getD_eq_getElem _ 0 hm₁).symm
    refine ⟨hPerm, ?_⟩
    intro r j hj
    dsimp only
    have hn : 1 ≤ L.crossings.length := by have := r.isLt; omega
    have hVal'' : IsValidCheckerboardLink L'' := hConj4 L L'' hVal hPerm
    have hL''_len : L''.crossings.length = L.crossings.length := by simp [L'', permuteCrossingsLink]
    have hn'' : 1 ≤ L''.crossings.length := by omega
    obtain ⟨_, hP7_L, _, _⟩ := hConj7 L hVal hn
    obtain ⟨_, _, hP7_uniq'', _⟩ := hConj7 L'' hVal'' hn''
    let p := 4 * (π_cr r).val + j
    have hp_lt : p < 4 * L.crossings.length := by have := (π_cr r).isLt; omega
    let q := sigmaArcFlat L.crossings p
    obtain ⟨_, hq_lt, hq_ne, _, _, hq_lbl, _⟩ := hP7_L p hp_lt
    have hq : q / 4 < L.crossings.length := by omega
    refine ⟨hq, ?_⟩
    let r_q : Fin L.crossings.length := π_cr.symm ⟨q / 4, hq⟩
    let p' := 4 * r.val + j
    let q' := 4 * r_q.val + q % 4
    have hp'_lt : p' < 4 * L''.crossings.length := by rw [hL''_len]; have := r.isLt; omega
    have hq'_lt : q' < 4 * L''.crossings.length := by
      rw [hL''_len]; have := r_q.isLt; have := Nat.mod_lt q (by decide : 0 < 4); omega
    have hqp_ne : q' ≠ p' := by
      intro heq
      have h_mod : q % 4 < 4 := Nat.mod_lt q (by decide)
      have hr_val : r_q.val = r.val := by dsimp only [p', q'] at heq; omega
      have hj_val : q % 4 = j := by dsimp only [p', q'] at heq; omega
      have hr_eq : r_q = r := Fin.ext hr_val
      have h_ap : (⟨q / 4, hq⟩ : Fin L.crossings.length) = π_cr r := by
        rw [← hr_eq]
        exact (π_cr.apply_symm_apply ⟨q / 4, hq⟩).symm
      have hq_div : q / 4 = (π_cr r).val := congrArg Fin.val h_ap
      have hq_eq_p : q = p := by dsimp only [p]; omega
      exact hq_ne hq_eq_p
    have hBlock'' : ∀ (s : Fin L.crossings.length) (k : ℕ), k < 4 →
        (diagramAllArcsFlat L''.crossings).getD (4 * s.val + k) 0 =
          (diagramAllArcsFlat L.crossings).getD (4 * (π_cr s).val + k) 0 := by
      intro s k hk
      have hs'' : s.val < L''.crossings.length := by rw [hL''_len]; exact s.isLt
      rw [hArcsGetD L''.crossings s.val hs'' k hk,
          hArcsGetD L.crossings (π_cr s).val (π_cr s).isLt k hk]
      have h_cr_eq : L''.crossings[s.val]'hs'' = L.crossings[(π_cr s).val]'(π_cr s).isLt := by
        simp [L'', permuteCrossingsLink]
      rw [h_cr_eq]
    symm
    apply (hP7_uniq'' p' q' hp'_lt hq'_lt hqp_ne).mp
    have hl_p : (diagramAllArcsFlat L''.crossings).getD p' 0 =
        (diagramAllArcsFlat L.crossings).getD p 0 := hBlock'' r j hj
    have hl_q : (diagramAllArcsFlat L''.crossings).getD q' 0 =
        (diagramAllArcsFlat L.crossings).getD q 0 := by
      have h1 := hBlock'' r_q (q % 4) (Nat.mod_lt q (by decide))
      have h_ap : (π_cr r_q).val = q / 4 :=
        congrArg Fin.val (π_cr.apply_symm_apply ⟨q / 4, hq⟩)
      have hq_decomp : 4 * (π_cr r_q).val + q % 4 = q := by rw [h_ap]; omega
      rwa [hq_decomp] at h1
    rw [hl_q, hl_p]
    exact hq_lbl

  
  have hConj11 : ∀ A B : CheckerboardLink,
      IsValidCheckerboardLink A →
      IsValidCheckerboardLink B →
      1 ≤ A.crossings.length →
      B.crossings.length = A.crossings.length →
      B.numFree = A.numFree →
      B.numSecondComps = A.numSecondComps →
      (∀ r < A.crossings.length,
        crossingIsPos (B.crossings.getD r (0, 0, 0, 0, true)) =
          crossingIsPos (A.crossings.getD r (0, 0, 0, 0, true))) →
      (∀ p < 4 * A.crossings.length, sigmaArcFlat B.crossings p = sigmaArcFlat A.crossings p) →
      B.cornerColor = A.cornerColor →
      B.portSurfComp = A.portSurfComp →
      B.freeRightColor = A.freeRightColor →
      B.freeSurfComp = A.freeSurfComp →
      DiagramPermEquiv A B := by
    intro A B hValA hValB hn hlen hnf hq hSign hSig hCC hPSC hFRC hFSC
    have hnB : 1 ≤ B.crossings.length := by omega
    obtain ⟨_, hPA_port, hPA_uniq, hPA_ent⟩ := hConj7 A hValA hn
    obtain ⟨_, hPB_port, _, hPB_ent⟩ := hConj7 B hValB hnB
    let arcsA := diagramAllArcsFlat A.crossings
    let arcsB := diagramAllArcsFlat B.crossings
    let π_arc : ℕ → ℕ := fun a =>
      if 1 ≤ a ∧ a ≤ 2 * A.crossings.length then arcsB.getD (entryPortOfArc A.crossings a) 0 else a
    have hPortKey : ∀ q < 4 * A.crossings.length, arcsB.getD q 0 = π_arc (arcsA.getD q 0) := by
      intro q hq_lt
      let a := arcsA.getD q 0
      have ha_icc : a ∈ Set.Icc 1 (2 * A.crossings.length) := (hPA_port q hq_lt).1
      have ha_bounds : 1 ≤ a ∧ a ≤ 2 * A.crossings.length := ha_icc
      change arcsB.getD q 0 = π_arc a
      dsimp only [π_arc]
      simp only [ha_bounds, and_self, ↓reduceIte]
      let p_a := entryPortOfArc A.crossings a
      obtain ⟨hpa_lt, hpa_lbl, _⟩ := hPA_ent a ha_icc
      by_cases hqp : q = p_a
      · rw [hqp]
      · have hq_sig : q = sigmaArcFlat A.crossings p_a :=
          (hPA_uniq p_a q hpa_lt hq_lt hqp).mp hpa_lbl.symm
        rw [hq_sig, ← hSig p_a hpa_lt]
        have hpa_B : p_a < 4 * B.crossings.length := by omega
        exact (hPB_port p_a hpa_B).2.2.2.2.2.1
    have hMaps : Set.MapsTo π_arc
        (Set.Icc 1 (2 * A.crossings.length)) (Set.Icc 1 (2 * A.crossings.length)) := by
      intro a ha
      have ha_bounds : 1 ≤ a ∧ a ≤ 2 * A.crossings.length := ha
      dsimp only [π_arc]
      simp only [ha_bounds, and_self, ↓reduceIte]
      have hpa_B : entryPortOfArc A.crossings a < 4 * B.crossings.length := by
        have := (hPA_ent a ha).1; omega
      simpa [arcsB, hlen] using (hPB_port (entryPortOfArc A.crossings a) hpa_B).1
    have hSurj : Set.SurjOn π_arc
        (Set.Icc 1 (2 * A.crossings.length)) (Set.Icc 1 (2 * A.crossings.length)) := by
      intro b hb
      have hb_B : b ∈ Set.Icc 1 (2 * B.crossings.length) := by rwa [hlen]
      obtain ⟨hqb_lt, hqb_lbl, _⟩ := hPB_ent b hb_B
      have hqb_A : entryPortOfArc B.crossings b < 4 * A.crossings.length := by omega
      let a := arcsA.getD (entryPortOfArc B.crossings b) 0
      have ha_icc : a ∈ Set.Icc 1 (2 * A.crossings.length) := (hPA_port _ hqb_A).1
      refine ⟨a, ha_icc, ?_⟩
      rw [← hPortKey _ hqb_A]
      exact hqb_lbl
    have hBij : Set.BijOn π_arc
        (Set.Icc 1 (2 * A.crossings.length)) (Set.Icc 1 (2 * A.crossings.length)) :=
      ((Set.finite_Icc 1 (2 * A.crossings.length)).surjOn_iff_bijOn_of_mapsTo hMaps).mp hSurj
    rcases hValA with ⟨_, hCCA, hFRCA, hPSCA, hFSCA, _⟩
    refine ⟨hlen, hnf, hq,
      hCCA, by rw [hCC]; exact hCCA,
      hPSCA, by rw [hPSC]; exact hPSCA,
      hFRCA, by rw [hFRC]; exact hFRCA,
      hFSCA, by rw [hFSC]; exact hFSCA,
      Equiv.refl (Fin A.crossings.length), π_arc, Equiv.refl (Fin A.numFree),
      hBij, ?_, ?_, ?_, ?_, ?_⟩
    · apply List.ext_getElem (by simp [hlen])
      intro m hm₁ hm₂
      have hm_A : m < A.crossings.length := by simp at hm₂; exact hm₂
      simp only [List.getElem_ofFn, Equiv.refl_apply]
      have h0 : (B.crossings[m]'hm₁).1 = π_arc (A.crossings[m]'hm_A).1 := by
        have hk := hPortKey (4 * m + 0) (by omega)
        dsimp only [arcsA, arcsB] at hk
        rwa [hArcsGetD B.crossings m hm₁ 0 (by decide),
             hArcsGetD A.crossings m hm_A 0 (by decide)] at hk
      have h1 : (B.crossings[m]'hm₁).2.1 = π_arc (A.crossings[m]'hm_A).2.1 := by
        have hk := hPortKey (4 * m + 1) (by omega)
        dsimp only [arcsA, arcsB] at hk
        rwa [hArcsGetD B.crossings m hm₁ 1 (by decide),
             hArcsGetD A.crossings m hm_A 1 (by decide)] at hk
      have h2 : (B.crossings[m]'hm₁).2.2.1 = π_arc (A.crossings[m]'hm_A).2.2.1 := by
        have hk := hPortKey (4 * m + 2) (by omega)
        dsimp only [arcsA, arcsB] at hk
        rwa [hArcsGetD B.crossings m hm₁ 2 (by decide),
             hArcsGetD A.crossings m hm_A 2 (by decide)] at hk
      have h3 : (B.crossings[m]'hm₁).2.2.2.1 = π_arc (A.crossings[m]'hm_A).2.2.2.1 := by
        have hk := hPortKey (4 * m + 3) (by omega)
        dsimp only [arcsA, arcsB] at hk
        rwa [hArcsGetD B.crossings m hm₁ 3 (by decide),
             hArcsGetD A.crossings m hm_A 3 (by decide)] at hk
      have h4 : (B.crossings[m]'hm₁).2.2.2.2 = (A.crossings[m]'hm_A).2.2.2.2 := by
        have hs := hSign m hm_A
        rw [List.getD_eq_getElem _ _ hm₁, List.getD_eq_getElem _ _ hm_A] at hs
        exact hs
      rcases hB_mk : B.crossings[m]'hm₁ with ⟨b0, b1, b2, b3, b4⟩
      rw [hB_mk] at h0 h1 h2 h3 h4
      dsimp only at h0 h1 h2 h3 h4
      rw [h0, h1, h2, h3, h4]
    · intro r j _; rw [hCC]; rfl
    · intro r j _; rw [hPSC]; rfl
    · rw [hFRC]
      apply List.ext_getElem (by simp [hFRCA])
      intro m hm₁ _
      simp only [List.getElem_ofFn, Equiv.refl_apply]
      exact (List.getD_eq_getElem _ false hm₁).symm
    · rw [hFSC]
      apply List.ext_getElem (by simp [hFSCA])
      intro m hm₁ _
      simp only [List.getElem_ofFn, Equiv.refl_apply]
      exact (List.getD_eq_getElem _ 0 hm₁).symm

  exact ⟨hConj1, hConj2, hConj3, hConj4, hConj5, hConj6, hConj7,
    hConj8, hConj9, hConj10, hConj11⟩

