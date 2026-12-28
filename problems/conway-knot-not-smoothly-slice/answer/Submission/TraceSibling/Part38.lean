import ChallengeDeps
import Mathlib
import Submission.TraceSibling.Part21
import Submission.TraceSibling.Part37

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem paste_general_polygon_pairings_lift_3d_cube (numFaces : ℕ) (hNumFaces : 0 < numFaces)
    (R₁ R₂ : ℝ) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (skelEdges2D : List (((ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ))))
    (Q₁ Q₂ : Fin numFaces → List (ℝ × ℝ))
    (tris₁ uTris₁ tris₂ uTris₂ : Fin numFaces → List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
    (Φ₁ Φ₂ : Fin numFaces → (ℝ × ℝ → ℝ × ℝ))
    (hSkelNe : ∀ e ∈ skelEdges2D, e.1.1 ≠ e.1.2 ∧ e.2.1 ≠ e.2.2)
    (hSkelInPoly : ∀ e ∈ skelEdges2D,
      ∃ f : Fin numFaces, ∃ i : Fin (Q₁ f).length, ∃ hlen : (Q₁ f).length = (Q₂ f).length,
        let i1 := (i.val + 1) % (Q₁ f).length
        let a₁ := (Q₁ f)[i.val]'i.isLt
        let b₁ := (Q₁ f)[i1]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
        let a₂ := (Q₂ f)[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen)
        let b₂ := (Q₂ f)[i1]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen)
        e = ((a₁, b₁), (a₂, b₂)) ∨ e = ((b₁, a₁), (b₂, a₂)))
    (hSkelEnd : ∀ e₁ ∈ skelEdges2D, ∀ e₂ ∈ skelEdges2D,
      (e₁.1.1 = e₂.1.1 ↔ e₁.2.1 = e₂.2.1) ∧
      (e₁.1.1 = e₂.1.2 ↔ e₁.2.1 = e₂.2.2) ∧
      (e₁.1.2 = e₂.1.1 ↔ e₁.2.2 = e₂.2.1) ∧
      (e₁.1.2 = e₂.1.2 ↔ e₁.2.2 = e₂.2.2))
    (hSkelOpen₁ : ∀ e₁ ∈ skelEdges2D, ∀ e₂ ∈ skelEdges2D, ∀ p ∈ openSegment ℝ e₁.1.1 e₁.1.2,
      p ∉ ({e₂.1.1, e₂.1.2} : Set (ℝ × ℝ)) ∧
      (p ∈ openSegment ℝ e₂.1.1 e₂.1.2 →
        (e₁ = e₂ ∨ (e₁.1 = (e₂.1.2, e₂.1.1) ∧ e₁.2 = (e₂.2.2, e₂.2.1)))))
    (hSkelOpen₂ : ∀ e₁ ∈ skelEdges2D, ∀ e₂ ∈ skelEdges2D, ∀ p ∈ openSegment ℝ e₁.2.1 e₁.2.2,
      p ∉ ({e₂.2.1, e₂.2.2} : Set (ℝ × ℝ)) ∧
      (p ∈ openSegment ℝ e₂.2.1 e₂.2.2 →
        (e₁ = e₂ ∨ (e₁.1 = (e₂.1.2, e₂.1.1) ∧ e₁.2 = (e₂.2.2, e₂.2.1)))))
    (hPolys : ∀ f : Fin numFaces,
      ∃ hlen : (Q₁ f).length = (Q₂ f).length,
        (∀ p ∈ Q₁ f, p ∈ closedSquare2 R₁) ∧
        (∀ p ∈ Q₂ f, p ∈ closedSquare2 R₂) ∧
        IsSimplePoly2D (Q₁ f) ∧
        IsSimplePoly2D (Q₂ f) ∧
        ParabolaHomeoData (Q₁ f) (tris₁ f) (uTris₁ f) (Φ₁ f) ∧
        ParabolaHomeoData (Q₂ f) (tris₂ f) (uTris₂ f) (Φ₂ f) ∧
        ∀ i : Fin (Q₁ f).length,
          let i1 := (i.val + 1) % (Q₁ f).length
          let a₁ := (Q₁ f)[i.val]'i.isLt
          let b₁ := (Q₁ f)[i1]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
          let a₂ := (Q₂ f)[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen)
          let b₂ := (Q₂ f)[i1]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen)
          (((a₁, b₁), (a₂, b₂)) ∈ skelEdges2D ∨ ((b₁, a₁), (b₂, a₂)) ∈ skelEdges2D))
    (hCov₁ : (⋃ f : Fin numFaces, ⋃ t ∈ tris₁ f, triHull2D t) = closedSquare2 R₁)
    (hDisj₁ : ∀ f g : Fin numFaces, f ≠ g →
      (⋃ t ∈ tris₁ f, triHull2D t) ∩ (⋃ t ∈ tris₁ g, triHull2D t) ⊆
        polyEdgeSet2D (Q₁ f) ∩ polyEdgeSet2D (Q₁ g))
    (hDisj₂ : ∀ f g : Fin numFaces, f ≠ g →
      (⋃ t ∈ tris₂ f, triHull2D t) ∩ (⋃ t ∈ tris₂ g, triHull2D t) ⊆
        polyEdgeSet2D (Q₂ f) ∩ polyEdgeSet2D (Q₂ g)) :
    ∃ F : R3 → R3,
      IsOrientPreservingCubePLEmbed R₁ F ∧
      ∀ e ∈ skelEdges2D, ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ z₀ z₁ : ℝ,
        F (BraidClosure.mkR3
            ((1 - α) * e.1.1.1 + α * e.1.2.1)
            ((1 - α) * e.1.1.2 + α * e.1.2.2)
            ((1 - α) * z₀ + α * z₁)) =
        BraidClosure.mkR3
          ((1 - α) * e.2.1.1 + α * e.2.2.1)
          ((1 - α) * e.2.1.2 + α * e.2.2.2)
          ((1 - α) * z₀ + α * z₁) :=
by
  have _ := hNumFaces
  have _ := hR₂
  have hGetEq : ∀ (L : List (ℝ × ℝ)) {k₁ k₂ : ℕ} (hk : k₁ = k₂)
      (h₁ : k₁ < L.length) (h₂ : k₂ < L.length), L[k₁]'h₁ = L[k₂]'h₂ := by
    intro L k₁ k₂ hk h₁ h₂
    subst hk
    rfl
  have hHalfPlaneClosed : ∀ H : List ((ℝ × ℝ) × ℝ), IsClosed (bdryChartHalfPlaneSet H) := by
    intro H
    have hEq : bdryChartHalfPlaneSet H =
        ⋂ h ∈ H, {p : ℝ × ℝ | h.1.1 * p.1 + h.1.2 * p.2 ≤ h.2} := by
      ext p; simp [bdryChartHalfPlaneSet]
    rw [hEq]
    exact isClosed_biInter (fun h _ =>
      isClosed_le
        ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))
        continuous_const)
  have hHalfPlaneAppend : ∀ H₁ H₂ : List ((ℝ × ℝ) × ℝ),
      bdryChartHalfPlaneSet (H₁ ++ H₂) =
        bdryChartHalfPlaneSet H₁ ∩ bdryChartHalfPlaneSet H₂ := by
    intro H₁ H₂
    ext p
    simp only [bdryChartHalfPlaneSet, List.mem_append, Set.mem_inter_iff]
    exact ⟨fun h => ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩,
      fun ⟨h₁, h₂⟩ x hx => hx.elim (h₁ x) (h₂ x)⟩
  have hHalfPlaneConv : ∀ H : List ((ℝ × ℝ) × ℝ), Convex ℝ (bdryChartHalfPlaneSet H) := by
    intro H x hx y hy a b ha hb hab h hh
    have hx' : h.1.1 * x.1 + h.1.2 * x.2 ≤ h.2 := hx h hh
    have hy' : h.1.1 * y.1 + h.1.2 * y.2 ≤ h.2 := hy h hh
    have hax := mul_le_mul_of_nonneg_left hx' ha
    have hby := mul_le_mul_of_nonneg_left hy' hb
    have hlin : h.1.1 * (a • x + b • y).1 + h.1.2 * (a • x + b • y).2 =
        a * (h.1.1 * x.1 + h.1.2 * x.2) + b * (h.1.1 * y.1 + h.1.2 * y.2) := by
      dsimp; ring
    have hrhs : a * h.2 + b * h.2 = h.2 := by
      calc a * h.2 + b * h.2 = (a + b) * h.2 := by ring
        _ = 1 * h.2 := by rw [hab]
        _ = h.2 := one_mul _
    linarith
  have hEdgeIff : ∀ p q x : ℝ × ℝ,
      (pcr_edgeHalfPlane2D p q).1.1 * x.1 + (pcr_edgeHalfPlane2D p q).1.2 * x.2 ≤
        (pcr_edgeHalfPlane2D p q).2 ↔
      0 ≤ det2D (q - p) (x - p) := by
    intro p q x
    have hId : (pcr_edgeHalfPlane2D p q).2 -
        ((pcr_edgeHalfPlane2D p q).1.1 * x.1 + (pcr_edgeHalfPlane2D p q).1.2 * x.2) =
        det2D (q - p) (x - p) := by
      dsimp [pcr_edgeHalfPlane2D, det2D]; ring
    constructor <;> intro h <;> linarith
  have hTriEq : ∀ t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) →
      triHull2D t = bdryChartHalfPlaneSet (pcr_triHalfPlanes2D t) := by
    intro ⟨a, b, c⟩ hD
    dsimp at hD
    have hMemIff : ∀ x : ℝ × ℝ,
        x ∈ bdryChartHalfPlaneSet (pcr_triHalfPlanes2D (a, b, c)) ↔
        0 ≤ det2D (b - a) (x - a) ∧ 0 ≤ det2D (c - b) (x - b) ∧ 0 ≤ det2D (a - c) (x - c) := by
      intro x
      change (∀ h ∈ pcr_triHalfPlanes2D (a, b, c), h.1.1 * x.1 + h.1.2 * x.2 ≤ h.2) ↔ _
      simp only [pcr_triHalfPlanes2D, List.mem_cons, List.not_mem_nil,
        or_false, forall_eq_or_imp, forall_eq, hEdgeIff]
    apply Set.Subset.antisymm
    · apply convexHull_min _ (hHalfPlaneConv _)
      intro x hx
      rw [hMemIff]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with hx_eq | hx_eq | hx_eq
      · rw [hx_eq]
        refine ⟨?_, ?_, ?_⟩
        · have : det2D (b - a) (a - a) = 0 := by dsimp [det2D]; ring
          linarith
        · have : det2D (c - b) (a - b) = det2D (b - a) (c - a) := by dsimp [det2D]; ring
          linarith
        · have : det2D (a - c) (a - c) = 0 := by dsimp [det2D]; ring
          linarith
      · rw [hx_eq]
        refine ⟨?_, ?_, ?_⟩
        · have : det2D (b - a) (b - a) = 0 := by dsimp [det2D]; ring
          linarith
        · have : det2D (c - b) (b - b) = 0 := by dsimp [det2D]; ring
          linarith
        · have : det2D (a - c) (b - c) = det2D (b - a) (c - a) := by dsimp [det2D]; ring
          linarith
      · rw [hx_eq]
        refine ⟨?_, ?_, ?_⟩
        · linarith
        · have : det2D (c - b) (c - b) = 0 := by dsimp [det2D]; ring
          linarith
        · have : det2D (a - c) (c - c) = 0 := by dsimp [det2D]; ring
          linarith
    · intro x hx
      rw [hMemIff] at hx
      rcases hx with ⟨hd2, hd0, hd1⟩
      let D : ℝ := det2D (b - a) (c - a)
      let d₀ : ℝ := det2D (c - b) (x - b)
      let d₁ : ℝ := det2D (a - c) (x - c)
      let d₂ : ℝ := det2D (b - a) (x - a)
      have hD_ne : D ≠ 0 := ne_of_gt hD
      have hd_sum : d₀ + d₁ + d₂ = D := by dsimp [d₀, d₁, d₂, D, det2D]; ring
      have hd_x1 : d₀ * a.1 + d₁ * b.1 + d₂ * c.1 = D * x.1 := by
        dsimp [d₀, d₁, d₂, D, det2D]; ring
      have hd_x2 : d₀ * a.2 + d₁ * b.2 + d₂ * c.2 = D * x.2 := by
        dsimp [d₀, d₁, d₂, D, det2D]; ring
      let w₀ : ℝ := d₀ / D
      let w₁ : ℝ := d₁ / D
      let w₂ : ℝ := d₂ / D
      have hw0 : 0 ≤ w₀ := div_nonneg hd0 (le_of_lt hD)
      have hw1 : 0 ≤ w₁ := div_nonneg hd1 (le_of_lt hD)
      have hw2 : 0 ≤ w₂ := div_nonneg hd2 (le_of_lt hD)
      have hw_sum : w₀ + w₁ + w₂ = 1 := by
        dsimp [w₀, w₁, w₂]
        rw [← add_div, ← add_div, hd_sum, div_self hD_ne]
      have hx_comb : w₀ • a + w₁ • b + w₂ • c = x := by
        ext <;> dsimp [w₀, w₁, w₂] <;> field_simp [hD_ne]
        · exact hd_x1
        · exact hd_x2
      by_cases hw12 : w₁ + w₂ = 0
      · have hw1_0 : w₁ = 0 := by linarith
        have hw2_0 : w₂ = 0 := by linarith
        have hw0_1 : w₀ = 1 := by linarith
        rw [← hx_comb, hw0_1, hw1_0, hw2_0, one_smul, zero_smul, zero_smul, add_zero, add_zero]
        exact subset_convexHull ℝ _ (by simp)
      · have hw12_pos : 0 < w₁ + w₂ := lt_of_le_of_ne (add_nonneg hw1 hw2) (Ne.symm hw12)
        let q : ℝ × ℝ := (w₁ / (w₁ + w₂)) • b + (w₂ / (w₁ + w₂)) • c
        have hq_mem : q ∈ triHull2D (a, b, c) :=
          (convex_convexHull ℝ _)
            (subset_convexHull ℝ _ (by simp))
            (subset_convexHull ℝ _ (by simp))
            (div_nonneg hw1 (le_of_lt hw12_pos))
            (div_nonneg hw2 (le_of_lt hw12_pos))
            (by rw [← add_div, div_self hw12])
        have hx_eq_q : w₀ • a + (w₁ + w₂) • q = x := by
          rw [← hx_comb]
          ext <;> dsimp [q] <;> field_simp [hw12] <;> ring
        rw [← hx_eq_q]
        exact (convex_convexHull ℝ _)
          (subset_convexHull ℝ _ (by simp))
          hq_mem hw0 (le_of_lt hw12_pos) (by linarith)
  have hPolyEdgeSubConv : ∀ L : List (ℝ × ℝ),
      polyEdgeSet2D L ⊆ convexHull ℝ {p | p ∈ L} := by
    intro L p hp
    simp only [polyEdgeSet2D, Set.mem_iUnion] at hp
    rcases hp with ⟨i, hi_seg⟩
    exact (convex_convexHull ℝ {q | q ∈ L}).segment_subset
      (subset_convexHull ℝ _ (List.getElem_mem _))
      (subset_convexHull ℝ _ (List.getElem_mem _))
      hi_seg
  
  let D₁ : Fin numFaces → Set (ℝ × ℝ) := fun f => ⋃ t ∈ tris₁ f, triHull2D t
  let D₂ : Fin numFaces → Set (ℝ × ℝ) := fun f => ⋃ t ∈ tris₂ f, triHull2D t
  have hFaceEx : ∀ f : Fin numFaces,
      ∃ (Ψf : ℝ × ℝ → ℝ × ℝ) (cellsf : List BdryChartCell2D) (hlen : (Q₁ f).length = (Q₂ f).length),
        Set.BijOn Ψf (D₁ f) (D₂ f) ∧
        polyEdgeSet2D (Q₁ f) ⊆ D₁ f ∧
        (∀ p ∈ D₁ f, Ψf p ∈ polyEdgeSet2D (Q₂ f) → p ∈ polyEdgeSet2D (Q₁ f)) ∧
        (∀ i : Fin (Q₁ f).length, ∀ α ∈ Set.Icc (0 : ℝ) 1,
          let i1 := (i.val + 1) % (Q₁ f).length
          let a₁ := (Q₁ f)[i.val]'i.isLt
          let b₁ := (Q₁ f)[i1]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
          let a₂ := (Q₂ f)[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen)
          let b₂ := (Q₂ f)[i1]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen)
          Ψf ((1 - α) • a₁ + α • b₁) = (1 - α) • a₂ + α • b₂) ∧
        (∀ i : Fin (Q₁ f).length,
          let i1 := (i.val + 1) % (Q₁ f).length
          let a₁ := (Q₁ f)[i.val]'i.isLt
          let b₁ := (Q₁ f)[i1]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
          let a₂ := (Q₂ f)[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen)
          let b₂ := (Q₂ f)[i1]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen)
          (((a₁, b₁), (a₂, b₂)) ∈ skelEdges2D ∨ ((b₁, a₁), (b₂, a₂)) ∈ skelEdges2D)) ∧
        (⋃ c ∈ cellsf, bdryChartHalfPlaneSet c.halfPlanes) = D₁ f ∧
        (∀ c ∈ cellsf, 0 < bdryChartCellDet c ∧
          ∀ p ∈ bdryChartHalfPlaneSet c.halfPlanes, Ψf p = bdryChartCellEval c p) := by
    intro f
    obtain ⟨hlen, _, _, _, _, hParab₁, hParab₂, hEdges⟩ := hPolys f
    rcases hParab₁ with ⟨hLenU₁, hCovU₁, hDetTris₁, _, hBij₁, hEdgeImg₁, hTriAff₁, hBdryAff₁⟩
    rcases hParab₂ with ⟨hLenU₂, hCovU₂_raw, _, hDetUTris₂, hBij₂_raw, hEdgeImg₂_raw, hTriAff₂, hBdryAff₂⟩
    let M := (Q₁ f).length
    let C := parabolaPoly M
    let convC : Set (ℝ × ℝ) := convexHull ℝ {p | p ∈ C}
    have hC_eq : parabolaPoly (Q₂ f).length = C := by dsimp [C, M]; rw [← hlen]
    have hCovU₂ : (⋃ u ∈ uTris₂ f, triHull2D u) = convC := by
      simpa only [hC_eq] using hCovU₂_raw
    have hBij₂ : Set.BijOn (Φ₂ f) convC (D₂ f) := by
      simpa only [hC_eq] using hBij₂_raw
    have hEdgeImg₂ : Φ₂ f '' polyEdgeSet2D C = polyEdgeSet2D (Q₂ f) := by
      simpa only [hC_eq] using hEdgeImg₂_raw
    let inv₁ : ℝ × ℝ → ℝ × ℝ := Function.invFunOn (Φ₁ f) convC
    have hInv₁ : Set.InvOn inv₁ (Φ₁ f) convC (D₁ f) := hBij₁.invOn_invFunOn
    have hMapsInv₁ : Set.MapsTo inv₁ (D₁ f) convC := by
      intro p hp
      obtain ⟨c, hc, rfl⟩ := hBij₁.surjOn hp
      rw [hInv₁.1 hc]
      exact hc
    have hBijInv₁ : Set.BijOn inv₁ (D₁ f) convC :=
      hInv₁.symm.bijOn hMapsInv₁ hBij₁.mapsTo
    let Ψf : ℝ × ℝ → ℝ × ℝ := fun p => Φ₂ f (inv₁ p)
    have hBijΨ : Set.BijOn Ψf (D₁ f) (D₂ f) := hBij₂.comp hBijInv₁
    have hEdgeSubC : polyEdgeSet2D C ⊆ convC := hPolyEdgeSubConv C
    have hEdgeSubD₁ : polyEdgeSet2D (Q₁ f) ⊆ D₁ f := by
      dsimp only [D₁]
      rw [← hEdgeImg₁, ← hBij₁.image_eq]
      exact Set.image_mono hEdgeSubC
    have hBdryPullback : ∀ p ∈ D₁ f, Ψf p ∈ polyEdgeSet2D (Q₂ f) → p ∈ polyEdgeSet2D (Q₁ f) := by
      intro p hp hΨp
      rw [← hEdgeImg₂] at hΨp
      rcases hΨp with ⟨c', hc'_edge, hc'_eq⟩
      have hc_conv : inv₁ p ∈ convC := hMapsInv₁ hp
      have hc'_conv : c' ∈ convC := hEdgeSubC hc'_edge
      have hc_eq : c' = inv₁ p := hBij₂.injOn hc'_conv hc_conv hc'_eq
      rw [← hEdgeImg₁, ← hInv₁.2 hp]
      exact ⟨inv₁ p, hc_eq ▸ hc'_edge, rfl⟩
    have hΨ_edge : ∀ i : Fin M, ∀ α ∈ Set.Icc (0 : ℝ) 1,
        let i1 := (i.val + 1) % M
        let a₁ := (Q₁ f)[i.val]'i.isLt
        let b₁ := (Q₁ f)[i1]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
        let a₂ := (Q₂ f)[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen)
        let b₂ := (Q₂ f)[i1]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen)
        Ψf ((1 - α) • a₁ + α • b₁) = (1 - α) • a₂ + α • b₂ := by
      intro i α hα
      let i1 := (i.val + 1) % M
      have hi1_lt : i1 < M := Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)
      let ci : ℝ × ℝ := ((i.val : ℝ), (i.val : ℝ) ^ 2)
      let ci1 : ℝ × ℝ := ((i1 : ℝ), (i1 : ℝ) ^ 2)
      have hci_mem : ci ∈ C := List.mem_ofFn.mpr ⟨i, rfl⟩
      have hci1_mem : ci1 ∈ C := List.mem_ofFn.mpr ⟨⟨i1, hi1_lt⟩, rfl⟩
      let c_α : ℝ × ℝ := (1 - α) • ci + α • ci1
      have hc_α_conv : c_α ∈ convC :=
        (convex_convexHull ℝ {p | p ∈ C}).segment_subset
          (subset_convexHull ℝ _ hci_mem)
          (subset_convexHull ℝ _ hci1_mem)
          (by rw [segment_eq_image]; exact ⟨α, hα, rfl⟩)
      have hΦ₁_eq : Φ₁ f c_α =
          (1 - α) • (Q₁ f)[i.val]'i.isLt + α • (Q₁ f)[i1]'hi1_lt :=
        hBdryAff₁ i α hα
      have hinv_eq : inv₁ ((1 - α) • (Q₁ f)[i.val]'i.isLt + α • (Q₁ f)[i1]'hi1_lt) = c_α := by
        rw [← hΦ₁_eq]
        exact hInv₁.1 hc_α_conv
      let i₂ : Fin (Q₂ f).length := ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hlen⟩
      have hj₂_eq : (i₂.val + 1) % (Q₂ f).length = i1 := by
        dsimp [i₂, i1, M]; rw [← hlen]
      have hΦ₂_raw := hBdryAff₂ i₂ α hα
      dsimp only at hΦ₂_raw
      have hci1_eq : ((((i₂.val + 1) % (Q₂ f).length : ℕ) : ℝ),
          (((i₂.val + 1) % (Q₂ f).length : ℕ) : ℝ) ^ 2) = ci1 := by
        rw [hj₂_eq]
      have hq₂_eq : (Q₂ f)[(i₂.val + 1) % (Q₂ f).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₂.isLt)) =
          (Q₂ f)[i1]'(Nat.lt_of_lt_of_eq hi1_lt hlen) :=
        hGetEq (Q₂ f) hj₂_eq _ _
      change Φ₂ f (inv₁ ((1 - α) • (Q₁ f)[i.val]'i.isLt + α • (Q₁ f)[i1]'hi1_lt)) = _
      rw [hinv_eq]
      simpa only [c_α, ci, i₂, hci1_eq, hq₂_eq] using hΦ₂_raw
    
    have hAffEx₁ : ∀ k₁ : Fin (tris₁ f).length,
        ∃ m00 m01 m10 m11 b0 b1 : ℝ,
          0 < m00 * m11 - m01 * m10 ∧
          let hk₁ : k₁.val < (uTris₁ f).length := Nat.lt_of_lt_of_eq k₁.isLt hLenU₁.symm
          Φ₁ f '' triHull2D ((uTris₁ f)[k₁.val]'hk₁) = triHull2D ((tris₁ f)[k₁.val]'k₁.isLt) ∧
          ∀ r ∈ triHull2D ((uTris₁ f)[k₁.val]'hk₁),
            Φ₁ f r = (m00 * r.1 + m01 * r.2 + b0, m10 * r.1 + m11 * r.2 + b1) := by
      intro k₁
      have hk₁ : k₁.val < (uTris₁ f).length := Nat.lt_of_lt_of_eq k₁.isLt hLenU₁.symm
      obtain ⟨hImg, m00, m01, m10, m11, b0, b1, hDet, hEq⟩ := hTriAff₁ k₁ hk₁
      exact ⟨m00, m01, m10, m11, b0, b1, hDet, hImg, hEq⟩
    have hAffEx₂ : ∀ k₂ : Fin (tris₂ f).length,
        ∃ r00 r01 r10 r11 d0 d1 : ℝ,
          0 < r00 * r11 - r01 * r10 ∧
          let hk₂ : k₂.val < (uTris₂ f).length := Nat.lt_of_lt_of_eq k₂.isLt hLenU₂.symm
          ∀ r ∈ triHull2D ((uTris₂ f)[k₂.val]'hk₂),
            Φ₂ f r = (r00 * r.1 + r01 * r.2 + d0, r10 * r.1 + r11 * r.2 + d1) := by
      intro k₂
      have hk₂ : k₂.val < (uTris₂ f).length := Nat.lt_of_lt_of_eq k₂.isLt hLenU₂.symm
      obtain ⟨_, r00, r01, r10, r11, d0, d1, hDet, hEq⟩ := hTriAff₂ k₂ hk₂
      exact ⟨r00, r01, r10, r11, d0, d1, hDet, hEq⟩
    choose m00₁ m01₁ m10₁ m11₁ b0₁ b1₁ hDet₁ hImgTri₁ hEqΦ₁ using hAffEx₁
    choose r00₂ r01₂ r10₂ r11₂ d0₂ d1₂ hDet₂ hEqΦ₂ using hAffEx₂
    let mkCell : Fin (tris₁ f).length → Fin (tris₂ f).length → BdryChartCell2D := fun k₁ k₂ =>
      let hk₂ : k₂.val < (uTris₂ f).length := Nat.lt_of_lt_of_eq k₂.isLt hLenU₂.symm
      let t₁ := (tris₁ f)[k₁.val]'k₁.isLt
      let u₂ := (uTris₂ f)[k₂.val]'hk₂
      let Δ₁ := m00₁ k₁ * m11₁ k₁ - m01₁ k₁ * m10₁ k₁
      let n00 := m11₁ k₁ / Δ₁
      let n01 := -m01₁ k₁ / Δ₁
      let n10 := -m10₁ k₁ / Δ₁
      let n11 := m00₁ k₁ / Δ₁
      let c0 := -(n00 * b0₁ k₁ + n01 * b1₁ k₁)
      let c1 := -(n10 * b0₁ k₁ + n11 * b1₁ k₁)
      let pb := (pcr_triHalfPlanes2D u₂).map (fun h =>
        ((h.1.1 * n00 + h.1.2 * n10, h.1.1 * n01 + h.1.2 * n11),
         h.2 - h.1.1 * c0 - h.1.2 * c1))
      { halfPlanes := pcr_triHalfPlanes2D t₁ ++ pb
        m00 := r00₂ k₂ * n00 + r01₂ k₂ * n10
        m01 := r00₂ k₂ * n01 + r01₂ k₂ * n11
        m10 := r10₂ k₂ * n00 + r11₂ k₂ * n10
        m11 := r10₂ k₂ * n01 + r11₂ k₂ * n11
        b0 := r00₂ k₂ * c0 + r01₂ k₂ * c1 + d0₂ k₂
        b1 := r10₂ k₂ * c0 + r11₂ k₂ * c1 + d1₂ k₂ }
    let cellsf : List BdryChartCell2D :=
      (List.finRange (tris₁ f).length).flatMap (fun k₁ =>
        (List.finRange (tris₂ f).length).map (fun k₂ => mkCell k₁ k₂))
    have hInvTri₁ : ∀ k₁ : Fin (tris₁ f).length,
        ∀ q ∈ triHull2D ((tris₁ f)[k₁.val]'k₁.isLt),
          let Δ₁ := m00₁ k₁ * m11₁ k₁ - m01₁ k₁ * m10₁ k₁
          let n00 := m11₁ k₁ / Δ₁
          let n01 := -m01₁ k₁ / Δ₁
          let n10 := -m10₁ k₁ / Δ₁
          let n11 := m00₁ k₁ / Δ₁
          let c0 := -(n00 * b0₁ k₁ + n01 * b1₁ k₁)
          let c1 := -(n10 * b0₁ k₁ + n11 * b1₁ k₁)
          inv₁ q = (n00 * q.1 + n01 * q.2 + c0, n10 * q.1 + n11 * q.2 + c1) := by
      intro k₁ q hq
      let hk₁ : k₁.val < (uTris₁ f).length := Nat.lt_of_lt_of_eq k₁.isLt hLenU₁.symm
      rw [← hImgTri₁ k₁] at hq
      rcases hq with ⟨r, hr_u₁, rfl⟩
      have hr_conv : r ∈ convC := by
        change r ∈ convexHull ℝ {p | p ∈ parabolaPoly (Q₁ f).length}
        rw [← hCovU₁]
        exact Set.mem_biUnion (List.getElem_mem _) hr_u₁
      rw [hInv₁.1 hr_conv, hEqΦ₁ k₁ r hr_u₁]
      set Δ₁ : ℝ := m00₁ k₁ * m11₁ k₁ - m01₁ k₁ * m10₁ k₁ with hΔ₁_def
      have hΔ_ne : Δ₁ ≠ 0 := ne_of_gt (hDet₁ k₁)
      ext <;> dsimp <;> field_simp [hΔ_ne] <;> rw [hΔ₁_def] <;> ring
    have hCellChar : ∀ (k₁ : Fin (tris₁ f).length) (k₂ : Fin (tris₂ f).length) (p : ℝ × ℝ),
        let hk₂ : k₂.val < (uTris₂ f).length := Nat.lt_of_lt_of_eq k₂.isLt hLenU₂.symm
        p ∈ bdryChartHalfPlaneSet (mkCell k₁ k₂).halfPlanes ↔
          p ∈ triHull2D ((tris₁ f)[k₁.val]'k₁.isLt) ∧
          inv₁ p ∈ triHull2D ((uTris₂ f)[k₂.val]'hk₂) := by
      intro k₁ k₂ p
      let hk₂ : k₂.val < (uTris₂ f).length := Nat.lt_of_lt_of_eq k₂.isLt hLenU₂.symm
      let t₁ := (tris₁ f)[k₁.val]'k₁.isLt
      let u₂ := (uTris₂ f)[k₂.val]'hk₂
      have ht₁_det : 0 < det2D (t₁.2.1 - t₁.1) (t₁.2.2 - t₁.1) :=
        (hDetTris₁ t₁ (List.getElem_mem _)).2.2.2
      have hu₂_det : 0 < det2D (u₂.2.1 - u₂.1) (u₂.2.2 - u₂.1) :=
        hDetUTris₂ u₂ (List.getElem_mem _)
      let Δ₁ := m00₁ k₁ * m11₁ k₁ - m01₁ k₁ * m10₁ k₁
      let n00 := m11₁ k₁ / Δ₁
      let n01 := -m01₁ k₁ / Δ₁
      let n10 := -m10₁ k₁ / Δ₁
      let n11 := m00₁ k₁ / Δ₁
      let c0 := -(n00 * b0₁ k₁ + n01 * b1₁ k₁)
      let c1 := -(n10 * b0₁ k₁ + n11 * b1₁ k₁)
      let q_inv : ℝ × ℝ := (n00 * p.1 + n01 * p.2 + c0, n10 * p.1 + n11 * p.2 + c1)
      have hPbIff : p ∈ bdryChartHalfPlaneSet
          ((pcr_triHalfPlanes2D u₂).map (fun h =>
            ((h.1.1 * n00 + h.1.2 * n10, h.1.1 * n01 + h.1.2 * n11),
             h.2 - h.1.1 * c0 - h.1.2 * c1))) ↔
          q_inv ∈ bdryChartHalfPlaneSet (pcr_triHalfPlanes2D u₂) := by
        change (∀ h' ∈ (pcr_triHalfPlanes2D u₂).map _, _) ↔
          (∀ h ∈ pcr_triHalfPlanes2D u₂, _)
        simp only [List.mem_map]
        constructor
        · intro hp h hh
          have hp' := hp _ ⟨h, hh, rfl⟩
          dsimp [q_inv] at hp' ⊢
          linarith
        · rintro hq _ ⟨h, hh, rfl⟩
          have hq' := hq h hh
          dsimp [q_inv] at hq' ⊢
          linarith
      change p ∈ bdryChartHalfPlaneSet (pcr_triHalfPlanes2D t₁ ++ _) ↔ _
      rw [hHalfPlaneAppend, Set.mem_inter_iff, ← hTriEq t₁ ht₁_det, hPbIff, ← hTriEq u₂ hu₂_det]
      exact and_congr_right (fun hp_t₁ => by rw [hInvTri₁ k₁ p hp_t₁])
    have hCellProps : ∀ c ∈ cellsf,
        0 < bdryChartCellDet c ∧
        ∀ p ∈ bdryChartHalfPlaneSet c.halfPlanes, Ψf p = bdryChartCellEval c p := by
      intro c hc
      simp only [cellsf, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hc
      rcases hc with ⟨k₁, k₂, rfl⟩
      refine ⟨?_, ?_⟩
      · set Δ₁ : ℝ := m00₁ k₁ * m11₁ k₁ - m01₁ k₁ * m10₁ k₁ with hΔ₁_def
        have hΔ₁ : 0 < Δ₁ := hDet₁ k₁
        have hΔ₂ : 0 < r00₂ k₂ * r11₂ k₂ - r01₂ k₂ * r10₂ k₂ := hDet₂ k₂
        have hDetId : bdryChartCellDet (mkCell k₁ k₂) =
            (r00₂ k₂ * r11₂ k₂ - r01₂ k₂ * r10₂ k₂) * (Δ₁ / Δ₁ ^ 2) := by
          dsimp [bdryChartCellDet, mkCell]
          rw [← hΔ₁_def]
          have hne : Δ₁ ≠ 0 := ne_of_gt hΔ₁
          field_simp [hne]
          rw [hΔ₁_def]
          ring
        rw [hDetId]
        exact mul_pos hΔ₂ (div_pos hΔ₁ (sq_pos_of_pos hΔ₁))
      · intro p hp
        obtain ⟨hp_t₁, hp_u₂⟩ := (hCellChar k₁ k₂ p).mp hp
        change Φ₂ f (inv₁ p) = bdryChartCellEval (mkCell k₁ k₂) p
        rw [hEqΦ₂ k₂ (inv₁ p) hp_u₂, hInvTri₁ k₁ p hp_t₁]
        ext <;> dsimp [bdryChartCellEval, mkCell] <;> ring
    have hCellsCov : (⋃ c ∈ cellsf, bdryChartHalfPlaneSet c.halfPlanes) = D₁ f := by
      apply Set.Subset.antisymm
      · intro p hp
        simp only [Set.mem_iUnion, exists_prop] at hp
        rcases hp with ⟨c, hc, hp_c⟩
        simp only [cellsf, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hc
        rcases hc with ⟨k₁, k₂, rfl⟩
        obtain ⟨hp_t₁, _⟩ := (hCellChar k₁ k₂ p).mp hp_c
        exact Set.mem_biUnion (List.getElem_mem _) hp_t₁
      · intro p hp
        have hp_inv : inv₁ p ∈ convC := hMapsInv₁ hp
        simp only [D₁, Set.mem_iUnion, exists_prop] at hp
        rcases hp with ⟨t₁, ht₁_mem, hp_t₁⟩
        obtain ⟨idx₁, hidx₁, rfl⟩ := List.mem_iff_getElem.mp ht₁_mem
        let k₁ : Fin (tris₁ f).length := ⟨idx₁, hidx₁⟩
        rw [← hCovU₂] at hp_inv
        simp only [Set.mem_iUnion, exists_prop] at hp_inv
        rcases hp_inv with ⟨u₂, hu₂_mem, hinv_u₂⟩
        obtain ⟨idx₂, hidx₂, rfl⟩ := List.mem_iff_getElem.mp hu₂_mem
        let k₂ : Fin (tris₂ f).length := ⟨idx₂, Nat.lt_of_lt_of_eq hidx₂ hLenU₂⟩
        simp only [Set.mem_iUnion, exists_prop]
        refine ⟨mkCell k₁ k₂, ?_, ?_⟩
        · simp only [cellsf, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
          exact ⟨k₁, k₂, rfl⟩
        · exact (hCellChar k₁ k₂ p).mpr ⟨hp_t₁, hinv_u₂⟩
    exact ⟨Ψf, cellsf, hlen, hBijΨ, hEdgeSubD₁, hBdryPullback, hΨ_edge, hEdges,
      hCellsCov, hCellProps⟩
  choose Ψ cells hlen_f hFaceProps using hFaceEx
  
  have hSkelTransfer : ∀ (L : List (((ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ)))),
      (∀ e ∈ L, e.1.1 ≠ e.1.2) →
      (∀ e₁ ∈ L, ∀ e₂ ∈ L,
        (e₁.1.1 = e₂.1.1 → e₁.2.1 = e₂.2.1) ∧
        (e₁.1.1 = e₂.1.2 → e₁.2.1 = e₂.2.2) ∧
        (e₁.1.2 = e₂.1.1 → e₁.2.2 = e₂.2.1) ∧
        (e₁.1.2 = e₂.1.2 → e₁.2.2 = e₂.2.2)) →
      (∀ e₁ ∈ L, ∀ e₂ ∈ L, ∀ p ∈ openSegment ℝ e₁.1.1 e₁.1.2,
        p ∉ ({e₂.1.1, e₂.1.2} : Set (ℝ × ℝ)) ∧
        (p ∈ openSegment ℝ e₂.1.1 e₂.1.2 →
          (e₁ = e₂ ∨ (e₁.1 = (e₂.1.2, e₂.1.1) ∧ e₁.2 = (e₂.2.2, e₂.2.1))))) →
      ∀ e₁ ∈ L, ∀ e₂ ∈ L, ∀ α₁ ∈ Set.Icc (0 : ℝ) 1, ∀ α₂ ∈ Set.Icc (0 : ℝ) 1,
        (1 - α₁) • e₁.1.1 + α₁ • e₁.1.2 = (1 - α₂) • e₂.1.1 + α₂ • e₂.1.2 →
        (1 - α₁) • e₁.2.1 + α₁ • e₁.2.2 = (1 - α₂) • e₂.2.1 + α₂ • e₂.2.2 := by
    intro L hNe hEnd hOpen e₁ he₁ e₂ he₂ α₁ hα₁ α₂ hα₂ heq
    have hTriSplit : ∀ α : ℝ, α ∈ Set.Icc (0 : ℝ) 1 → α = 0 ∨ α = 1 ∨ (0 < α ∧ α < 1) := by
      intro α ⟨h0, h1⟩
      rcases eq_or_lt_of_le h0 with rfl | h0'
      · exact Or.inl rfl
      · rcases eq_or_lt_of_le h1 with rfl | h1'
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨h0', h1'⟩)
    have hMemOpen : ∀ (x y : ℝ × ℝ) (θ : ℝ), 0 < θ ∧ θ < 1 →
        (1 - θ) • x + θ • y ∈ openSegment ℝ x y := by
      intro x y θ hθ
      rw [openSegment_eq_image]
      exact ⟨θ, hθ, rfl⟩
    rcases hTriSplit α₁ hα₁ with rfl | rfl | hα₁_int <;>
      rcases hTriSplit α₂ hα₂ with rfl | rfl | hα₂_int
    · simp only [sub_zero, one_smul, zero_smul, add_zero] at heq ⊢
      exact (hEnd e₁ he₁ e₂ he₂).1 heq
    · simp only [sub_zero, sub_self, one_smul, zero_smul, add_zero, zero_add] at heq ⊢
      exact (hEnd e₁ he₁ e₂ he₂).2.1 heq
    · simp only [sub_zero, one_smul, zero_smul, add_zero] at heq
      exfalso
      apply (hOpen e₂ he₂ e₁ he₁ _ (hMemOpen _ _ _ hα₂_int)).1
      rw [← heq]; simp
    · simp only [sub_self, sub_zero, zero_smul, one_smul, zero_add, add_zero] at heq ⊢
      exact (hEnd e₁ he₁ e₂ he₂).2.2.1 heq
    · simp only [sub_self, zero_smul, one_smul, zero_add] at heq ⊢
      exact (hEnd e₁ he₁ e₂ he₂).2.2.2 heq
    · simp only [sub_self, zero_smul, one_smul, zero_add] at heq
      exfalso
      apply (hOpen e₂ he₂ e₁ he₁ _ (hMemOpen _ _ _ hα₂_int)).1
      rw [← heq]; simp
    · simp only [sub_zero, one_smul, zero_smul, add_zero] at heq
      exfalso
      apply (hOpen e₁ he₁ e₂ he₂ _ (hMemOpen _ _ _ hα₁_int)).1
      rw [heq]; simp
    · simp only [sub_self, zero_smul, one_smul, zero_add] at heq
      exfalso
      apply (hOpen e₁ he₁ e₂ he₂ _ (hMemOpen _ _ _ hα₁_int)).1
      rw [heq]; simp
    · have hp₁ := hMemOpen e₁.1.1 e₁.1.2 α₁ hα₁_int
      have hp₂ := hMemOpen e₂.1.1 e₂.1.2 α₂ hα₂_int
      rw [← heq] at hp₂
      rcases (hOpen e₁ he₁ e₂ he₂ _ hp₁).2 hp₂ with rfl | ⟨he1_eq, he2_eq⟩
      · have hdiff : (α₁ - α₂) • (e₁.1.2 - e₁.1.1) = 0 := by
          ext
          · have h1 := congrArg Prod.fst heq
            dsimp at h1 ⊢
            calc (α₁ - α₂) * (e₁.1.2.1 - e₁.1.1.1) =
                ((1 - α₁) * e₁.1.1.1 + α₁ * e₁.1.2.1) -
                ((1 - α₂) * e₁.1.1.1 + α₂ * e₁.1.2.1) := by ring
              _ = 0 := sub_eq_zero.mpr h1
          · have h2 := congrArg Prod.snd heq
            dsimp at h2 ⊢
            calc (α₁ - α₂) * (e₁.1.2.2 - e₁.1.1.2) =
                ((1 - α₁) * e₁.1.1.2 + α₁ * e₁.1.2.2) -
                ((1 - α₂) * e₁.1.1.2 + α₂ * e₁.1.2.2) := by ring
              _ = 0 := sub_eq_zero.mpr h2
        rcases smul_eq_zero.mp hdiff with hα_zero | hv_zero
        · rw [sub_eq_zero.mp hα_zero]
        · exact False.elim (hNe e₁ he₁ (sub_eq_zero.mp hv_zero).symm)
      · have he11 : e₁.1.1 = e₂.1.2 := congrArg Prod.fst he1_eq
        have he12 : e₁.1.2 = e₂.1.1 := congrArg Prod.snd he1_eq
        have he21 : e₁.2.1 = e₂.2.2 := congrArg Prod.fst he2_eq
        have he22 : e₁.2.2 = e₂.2.1 := congrArg Prod.snd he2_eq
        rw [he11, he12] at heq
        have hdiff : (α₁ - (1 - α₂)) • (e₂.1.1 - e₂.1.2) = 0 := by
          ext
          · have h1 := congrArg Prod.fst heq
            dsimp at h1 ⊢
            calc (α₁ - (1 - α₂)) * (e₂.1.1.1 - e₂.1.2.1) =
                ((1 - α₁) * e₂.1.2.1 + α₁ * e₂.1.1.1) -
                ((1 - α₂) * e₂.1.1.1 + α₂ * e₂.1.2.1) := by ring
              _ = 0 := sub_eq_zero.mpr h1
          · have h2 := congrArg Prod.snd heq
            dsimp at h2 ⊢
            calc (α₁ - (1 - α₂)) * (e₂.1.1.2 - e₂.1.2.2) =
                ((1 - α₁) * e₂.1.2.2 + α₁ * e₂.1.1.2) -
                ((1 - α₂) * e₂.1.1.2 + α₂ * e₂.1.2.2) := by ring
              _ = 0 := sub_eq_zero.mpr h2
        rcases smul_eq_zero.mp hdiff with hα_zero | hv_zero
        · have hα_rel : α₁ = 1 - α₂ := sub_eq_zero.mp hα_zero
          rw [he21, he22, hα_rel]
          ext <;> dsimp <;> ring
        · exact False.elim (hNe e₂ he₂ (sub_eq_zero.mp hv_zero))
  have hTransferFwd : ∀ e₁ ∈ skelEdges2D, ∀ e₂ ∈ skelEdges2D,
      ∀ α₁ ∈ Set.Icc (0 : ℝ) 1, ∀ α₂ ∈ Set.Icc (0 : ℝ) 1,
        (1 - α₁) • e₁.1.1 + α₁ • e₁.1.2 = (1 - α₂) • e₂.1.1 + α₂ • e₂.1.2 →
        (1 - α₁) • e₁.2.1 + α₁ • e₁.2.2 = (1 - α₂) • e₂.2.1 + α₂ • e₂.2.2 :=
    hSkelTransfer skelEdges2D
      (fun e he => (hSkelNe e he).1)
      (fun e₁ he₁ e₂ he₂ =>
        ⟨(hSkelEnd e₁ he₁ e₂ he₂).1.mp, (hSkelEnd e₁ he₁ e₂ he₂).2.1.mp,
         (hSkelEnd e₁ he₁ e₂ he₂).2.2.1.mp, (hSkelEnd e₁ he₁ e₂ he₂).2.2.2.mp⟩)
      hSkelOpen₁
  have hTransferBwd : ∀ e₁ ∈ skelEdges2D, ∀ e₂ ∈ skelEdges2D,
      ∀ α₁ ∈ Set.Icc (0 : ℝ) 1, ∀ α₂ ∈ Set.Icc (0 : ℝ) 1,
        (1 - α₁) • e₁.2.1 + α₁ • e₁.2.2 = (1 - α₂) • e₂.2.1 + α₂ • e₂.2.2 →
        (1 - α₁) • e₁.1.1 + α₁ • e₁.1.2 = (1 - α₂) • e₂.1.1 + α₂ • e₂.1.2 := by
    intro e₁ he₁ e₂ he₂ α₁ hα₁ α₂ hα₂ heq
    refine hSkelTransfer (skelEdges2D.map Prod.swap) ?_ ?_ ?_
      (Prod.swap e₁) (List.mem_map_of_mem he₁)
      (Prod.swap e₂) (List.mem_map_of_mem he₂) α₁ hα₁ α₂ hα₂ heq
    · intro e' he'
      rcases List.mem_map.mp he' with ⟨e, he, rfl⟩
      exact (hSkelNe e he).2
    · intro e₁' he₁' e₂' he₂'
      rcases List.mem_map.mp he₁' with ⟨a, ha, rfl⟩
      rcases List.mem_map.mp he₂' with ⟨b, hb, rfl⟩
      exact ⟨(hSkelEnd a ha b hb).1.mpr, (hSkelEnd a ha b hb).2.1.mpr,
        (hSkelEnd a ha b hb).2.2.1.mpr, (hSkelEnd a ha b hb).2.2.2.mpr⟩
    · intro e₁' he₁' e₂' he₂' p hp
      rcases List.mem_map.mp he₁' with ⟨a, ha, rfl⟩
      rcases List.mem_map.mp he₂' with ⟨b, hb, rfl⟩
      obtain ⟨hNotEnd, hInt⟩ := hSkelOpen₂ a ha b hb p hp
      refine ⟨hNotEnd, fun hp₂ => ?_⟩
      rcases hInt hp₂ with rfl | ⟨ha1, ha2⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨ha2, ha1⟩
  have hMemPolyToSkel : ∀ (f : Fin numFaces) (p : ℝ × ℝ),
      p ∈ polyEdgeSet2D (Q₁ f) →
      ∃ e ∈ skelEdges2D, ∃ α ∈ Set.Icc (0 : ℝ) 1,
        p = (1 - α) • e.1.1 + α • e.1.2 ∧
        Ψ f p = (1 - α) • e.2.1 + α • e.2.2 := by
    intro f p hp
    simp only [polyEdgeSet2D, Set.mem_iUnion] at hp
    rcases hp with ⟨i, hi_seg⟩
    rw [segment_eq_image] at hi_seg
    rcases hi_seg with ⟨α, hα, rfl⟩
    have hΨ_eq := (hFaceProps f).2.2.2.1 i α hα
    have hSkelOr := (hFaceProps f).2.2.2.2.1 i
    dsimp only at hΨ_eq hSkelOr
    rcases hSkelOr with hFwd | hRev
    · exact ⟨_, hFwd, α, hα, rfl, hΨ_eq⟩
    · refine ⟨_, hRev, 1 - α, ⟨by linarith [hα.2], by linarith [hα.1]⟩, ?_, ?_⟩
      · ext <;> dsimp <;> ring
      · rw [hΨ_eq]; ext <;> dsimp <;> ring
  have hAgree : ∀ (f g : Fin numFaces) (p : ℝ × ℝ),
      p ∈ D₁ f → p ∈ D₁ g → Ψ f p = Ψ g p := by
    intro f g p hpf hpg
    by_cases hfg : f = g
    · subst hfg; rfl
    · have hBoth := hDisj₁ f g hfg ⟨hpf, hpg⟩
      obtain ⟨e₁, he₁, α₁, hα₁, hp₁, hΨf⟩ := hMemPolyToSkel f p hBoth.1
      obtain ⟨e₂, he₂, α₂, hα₂, hp₂, hΨg⟩ := hMemPolyToSkel g p hBoth.2
      rw [hΨf, hΨg]
      exact hTransferFwd e₁ he₁ e₂ he₂ α₁ hα₁ α₂ hα₂ (hp₁.symm.trans hp₂)
  let f₂D : ℝ × ℝ → ℝ × ℝ := fun p =>
    @dite _ (p ∈ ⋃ f : Fin numFaces, D₁ f) (Classical.propDecidable _)
      (fun hp => Ψ (Classical.choose (Set.mem_iUnion.mp hp)) p)
      (fun _ => (0, 0))
  have hf₂D_on_face : ∀ (f : Fin numFaces) (p : ℝ × ℝ), p ∈ D₁ f → f₂D p = Ψ f p := by
    intro f p hpf
    have hp : p ∈ ⋃ g : Fin numFaces, D₁ g := Set.mem_iUnion.mpr ⟨f, hpf⟩
    have hdite : f₂D p = Ψ (Classical.choose (Set.mem_iUnion.mp hp)) p :=
      @dite_eq_left_of_eq_true _ _ (Classical.propDecidable _) _ _ (eq_true hp)
    rw [hdite]
    exact hAgree _ f p (Classical.choose_spec (Set.mem_iUnion.mp hp)) hpf
  let allCells : List BdryChartCell2D := (List.finRange numFaces).flatMap cells
  have hCovCells : (⋃ c ∈ allCells, bdryChartHalfPlaneSet c.halfPlanes) = closedSquare2 R₁ := by
    rw [← hCov₁]
    apply Set.Subset.antisymm
    · intro p hp
      simp only [allCells, Set.mem_iUnion, exists_prop, List.mem_flatMap, List.mem_finRange,
        true_and] at hp
      rcases hp with ⟨c, ⟨f, hc⟩, hp_c⟩
      have hp_u : p ∈ ⋃ c' ∈ cells f, bdryChartHalfPlaneSet c'.halfPlanes :=
        Set.mem_biUnion hc hp_c
      rw [(hFaceProps f).2.2.2.2.2.1] at hp_u
      exact Set.mem_iUnion.mpr ⟨f, hp_u⟩
    · intro p hp
      rcases Set.mem_iUnion.mp hp with ⟨f, hp_f⟩
      change p ∈ D₁ f at hp_f
      rw [← (hFaceProps f).2.2.2.2.2.1] at hp_f
      simp only [Set.mem_iUnion, exists_prop] at hp_f
      rcases hp_f with ⟨c, hc, hp_c⟩
      exact Set.mem_biUnion (List.mem_flatMap.mpr ⟨f, List.mem_finRange f, hc⟩) hp_c
  have hAllCellProps : ∀ c ∈ allCells,
      0 < bdryChartCellDet c ∧
      ∀ p ∈ bdryChartHalfPlaneSet c.halfPlanes, f₂D p = bdryChartCellEval c p := by
    intro c hc
    simp only [allCells, List.mem_flatMap, List.mem_finRange, true_and] at hc
    rcases hc with ⟨f, hc_f⟩
    obtain ⟨hDet_c, hEval_c⟩ := (hFaceProps f).2.2.2.2.2.2 c hc_f
    refine ⟨hDet_c, fun p hp_c => ?_⟩
    have hp_f : p ∈ D₁ f := by
      rw [← (hFaceProps f).2.2.2.2.2.1]
      exact Set.mem_biUnion hc_f hp_c
    rw [hf₂D_on_face f p hp_f]
    exact hEval_c p hp_c
  have hCont₂ : ContinuousOn f₂D (closedSquare2 R₁) := by
    rw [continuousOn_iff_isClosed]
    intro S hS
    have hCellCont : ∀ c : BdryChartCell2D, Continuous (bdryChartCellEval c) := by
      intro c
      unfold bdryChartCellEval
      exact (((continuous_const.mul continuous_fst).add
        (continuous_const.mul continuous_snd)).add continuous_const).prodMk
        ((((continuous_const.mul continuous_fst).add
          (continuous_const.mul continuous_snd)).add continuous_const))
    let U : Set (ℝ × ℝ) :=
      ⋃ c ∈ allCells, (bdryChartCellEval c ⁻¹' S ∩ bdryChartHalfPlaneSet c.halfPlanes)
    have hClosedU : IsClosed U := by
      exact (List.finite_toSet allCells).isClosed_biUnion (fun c _ =>
        (hS.preimage (hCellCont c)).inter (hHalfPlaneClosed c.halfPlanes))
    refine ⟨U, hClosedU, ?_⟩
    ext p
    simp only [U, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨hp_S, hp_sq⟩
      rw [← hCovCells] at hp_sq
      simp only [Set.mem_iUnion, exists_prop] at hp_sq
      rcases hp_sq with ⟨c, hc, hp_c⟩
      have heval : bdryChartCellEval c p = f₂D p := ((hAllCellProps c hc).2 p hp_c).symm
      refine ⟨⟨c, hc, ?_, hp_c⟩, ?_⟩
      · rwa [heval]
      · rw [← hCovCells]; exact Set.mem_biUnion hc hp_c
    · rintro ⟨⟨c, hc, hp_eval, hp_c⟩, hp_sq⟩
      rw [(hAllCellProps c hc).2 p hp_c]
      exact ⟨hp_eval, hp_sq⟩
  have hInj₂ : Set.InjOn f₂D (closedSquare2 R₁) := by
    intro u hu v hv huv
    rw [← hCov₁] at hu hv
    rcases Set.mem_iUnion.mp hu with ⟨f, hu_f⟩
    rcases Set.mem_iUnion.mp hv with ⟨g, hv_g⟩
    change u ∈ D₁ f at hu_f
    change v ∈ D₁ g at hv_g
    rw [hf₂D_on_face f u hu_f, hf₂D_on_face g v hv_g] at huv
    by_cases hfg : f = g
    · subst hfg
      exact (hFaceProps f).1.injOn hu_f hv_g huv
    · have hq_mem : Ψ f u ∈ D₂ f ∩ D₂ g :=
        ⟨(hFaceProps f).1.mapsTo hu_f, huv ▸ (hFaceProps g).1.mapsTo hv_g⟩
      have hq_edge := hDisj₂ f g hfg hq_mem
      have hu_edge : u ∈ polyEdgeSet2D (Q₁ f) :=
        (hFaceProps f).2.2.1 u hu_f hq_edge.1
      have hv_edge : v ∈ polyEdgeSet2D (Q₁ g) :=
        (hFaceProps g).2.2.1 v hv_g (huv ▸ hq_edge.2)
      obtain ⟨e₁, he₁, α₁, hα₁, hu_eq, hΨu⟩ := hMemPolyToSkel f u hu_edge
      obtain ⟨e₂, he₂, α₂, hα₂, hv_eq, hΨv⟩ := hMemPolyToSkel g v hv_edge
      rw [hu_eq, hv_eq]
      apply hTransferBwd e₁ he₁ e₂ he₂ α₁ hα₁ α₂ hα₂
      rw [← hΨu, ← hΨv, huv]
  have hSkel2D : ∀ e ∈ skelEdges2D, ∀ α ∈ Set.Icc (0 : ℝ) 1,
      f₂D ((1 - α) • e.1.1 + α • e.1.2) = (1 - α) • e.2.1 + α • e.2.2 := by
    intro e he α hα
    obtain ⟨f, i, hlen_e, hEdgeEq⟩ := hSkelInPoly e he
    let i1 := (i.val + 1) % (Q₁ f).length
    let a₁ := (Q₁ f)[i.val]'i.isLt
    let b₁ := (Q₁ f)[i1]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
    let a₂ := (Q₂ f)[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen_e)
    let b₂ := (Q₂ f)[i1]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen_e)
    rcases hEdgeEq with rfl | rfl
    · have hp_seg : (1 - α) • a₁ + α • b₁ ∈ segment ℝ a₁ b₁ := by
        rw [segment_eq_image]; exact ⟨α, hα, rfl⟩
      have hp_edge : (1 - α) • a₁ + α • b₁ ∈ polyEdgeSet2D (Q₁ f) :=
        Set.mem_iUnion.mpr ⟨i, hp_seg⟩
      have hp_D₁ : (1 - α) • a₁ + α • b₁ ∈ D₁ f := (hFaceProps f).2.1 hp_edge
      rw [hf₂D_on_face f _ hp_D₁]
      exact (hFaceProps f).2.2.2.1 i α hα
    · let β : ℝ := 1 - α
      have hβ : β ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
      have hSwap₁ : (1 - α) • b₁ + α • a₁ = (1 - β) • a₁ + β • b₁ := by
        ext <;> dsimp [β] <;> ring
      have hSwap₂ : (1 - α) • b₂ + α • a₂ = (1 - β) • a₂ + β • b₂ := by
        ext <;> dsimp [β] <;> ring
      rw [hSwap₁, hSwap₂]
      have hp_seg : (1 - β) • a₁ + β • b₁ ∈ segment ℝ a₁ b₁ := by
        rw [segment_eq_image]; exact ⟨β, hβ, rfl⟩
      have hp_edge : (1 - β) • a₁ + β • b₁ ∈ polyEdgeSet2D (Q₁ f) :=
        Set.mem_iUnion.mpr ⟨i, hp_seg⟩
      have hp_D₁ : (1 - β) • a₁ + β • b₁ ∈ D₁ f := (hFaceProps f).2.1 hp_edge
      rw [hf₂D_on_face f _ hp_D₁]
      exact (hFaceProps f).2.2.2.1 i β hβ
  
  let F : R3 → R3 := fun x =>
    BraidClosure.mkR3 (f₂D (projXY x)).1 (f₂D (projXY x)).2 (projZ x)
  refine ⟨F, ?_, ?_⟩
  · refine ⟨hR₁, ?_, ?_, ?_⟩
    · 
      have hContCoord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
        fun i => PiLp.continuous_apply 2 _ i
      have hContProjXY : Continuous projXY := (hContCoord 0).prodMk (hContCoord 1)
      have hContProjZ : Continuous projZ := hContCoord 2
      have hMapsXY : Set.MapsTo projXY (closedCube3 R₁) (closedSquare2 R₁) :=
        fun x hx => ⟨hx 0, hx 1⟩
      have hCont_fXY : ContinuousOn (fun x : R3 => f₂D (projXY x)) (closedCube3 R₁) :=
        hCont₂.comp hContProjXY.continuousOn hMapsXY
      have hContMk : Continuous (fun q : (ℝ × ℝ) × ℝ => BraidClosure.mkR3 q.1.1 q.1.2 q.2) := by
        unfold BraidClosure.mkR3
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi (fun i => ?_))
        fin_cases i
        · dsimp; exact continuous_fst.comp continuous_fst
        · dsimp; exact continuous_snd.comp continuous_fst
        · dsimp; exact continuous_snd
      exact hContMk.comp_continuousOn (hCont_fXY.prodMk hContProjZ.continuousOn)
    · 
      intro x hx y hy hFxy
      have hx0 : (F x) 0 = (f₂D (projXY x)).1 := rfl
      have hy0 : (F y) 0 = (f₂D (projXY y)).1 := rfl
      have hx1 : (F x) 1 = (f₂D (projXY x)).2 := rfl
      have hy1 : (F y) 1 = (f₂D (projXY y)).2 := rfl
      have hx2 : (F x) 2 = x 2 := rfl
      have hy2 : (F y) 2 = y 2 := rfl
      have hf_eq : f₂D (projXY x) = f₂D (projXY y) := by
        ext
        · rw [← hx0, ← hy0, hFxy]
        · rw [← hx1, ← hy1, hFxy]
      have hxy_eq : projXY x = projXY y :=
        hInj₂ ⟨hx 0, hx 1⟩ ⟨hy 0, hy 1⟩ hf_eq
      have hz_eq : x 2 = y 2 := by rw [← hx2, ← hy2, hFxy]
      ext i
      fin_cases i
      · exact congrArg Prod.fst hxy_eq
      · exact congrArg Prod.snd hxy_eq
      · exact hz_eq
    · 
      let liftPlane2D : (ℝ × ℝ) × ℝ → R3 × ℝ :=
        fun h => (BraidClosure.mkR3 h.1.1 h.1.2 0, h.2)
      let planes : List (R3 × ℝ) :=
        (allCells.flatMap BdryChartCell2D.halfPlanes).map liftPlane2D
      have hInnerLift : ∀ (h : (ℝ × ℝ) × ℝ) (x : R3),
          inner ℝ (liftPlane2D h).1 x = h.1.1 * (projXY x).1 + h.1.2 * (projXY x).2 := by
        intro h x
        simp [liftPlane2D, BraidClosure.mkR3, projXY, PiLp.inner_apply, Fin.sum_univ_three]
        ring
      refine ⟨planes, ?_⟩
      intro C hC_sub hC_conv hC_split
      rcases C.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
      · refine ⟨AffineMap.id ℝ R3, ?_, Set.eqOn_empty F _⟩
        change 0 < LinearMap.det (LinearMap.id : R3 →ₗ[ℝ] R3)
        rw [LinearMap.det_id]
        exact zero_lt_one
      · have hx₀_sq : projXY x₀ ∈ closedSquare2 R₁ := ⟨hC_sub hx₀ 0, hC_sub hx₀ 1⟩
        rw [← hCovCells] at hx₀_sq
        simp only [Set.mem_iUnion, exists_prop] at hx₀_sq
        rcases hx₀_sq with ⟨c_init, hc_init, _⟩
        let m : ℕ := allCells.length
        have hm_pos : 0 < m := List.length_pos_of_mem hc_init
        have hCellExists : ∃ c₀ ∈ allCells,
            ∀ x ∈ C, projXY x ∈ bdryChartHalfPlaneSet c₀.halfPlanes := by
          by_contra hNotAll
          have hViol : ∀ j : Fin m,
              ∃ x ∈ C, ∃ h ∈ (allCells[j.val]'j.isLt).halfPlanes,
                h.2 < inner ℝ (liftPlane2D h).1 x := by
            intro j
            have hj_not : ¬ ∀ x ∈ C,
                ∀ h ∈ (allCells[j.val]'j.isLt).halfPlanes,
                  h.1.1 * (projXY x).1 + h.1.2 * (projXY x).2 ≤ h.2 :=
              fun hj_all => hNotAll ⟨allCells[j.val]'j.isLt, List.getElem_mem _, hj_all⟩
            push Not at hj_not
            rcases hj_not with ⟨x, hx, h, hh, hlt⟩
            exact ⟨x, hx, h, hh, by rwa [hInnerLift]⟩
          choose x_v hx_v h_v hh_v hStrict_v using hViol
          have hGe_v : ∀ (j : Fin m) (y : R3), y ∈ C →
              (h_v j).2 ≤ inner ℝ (liftPlane2D (h_v j)).1 y := by
            intro j y hy
            have hp_mem : liftPlane2D (h_v j) ∈ planes := by
              simp only [planes, List.mem_map, List.mem_flatMap]
              exact ⟨h_v j, ⟨allCells[j.val]'j.isLt, List.getElem_mem _, hh_v j⟩, rfl⟩
            rcases hC_split (liftPlane2D (h_v j)) hp_mem with hLe | hGe
            · exfalso
              linarith [hLe (x_v j) (hx_v j), hStrict_v j]
            · exact hGe y hy
          let w : ℝ := 1 / (m : ℝ)
          let x_star : R3 := ∑ j : Fin m, w • x_v j
          have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
          have hw_pos : 0 < w := div_pos one_pos hmR
          have hw_sum : ∑ _j ∈ (Finset.univ : Finset (Fin m)), w = 1 := by
            simp [w, hmR.ne']
          have hx_star_C : x_star ∈ C :=
            hC_conv.sum_mem (fun _ _ => le_of_lt hw_pos) hw_sum (fun j _ => hx_v j)
          have hx_star_sq : projXY x_star ∈ closedSquare2 R₁ :=
            ⟨hC_sub hx_star_C 0, hC_sub hx_star_C 1⟩
          rw [← hCovCells] at hx_star_sq
          simp only [Set.mem_iUnion, exists_prop] at hx_star_sq
          rcases hx_star_sq with ⟨c_star, hc_star, hx_star_cell⟩
          obtain ⟨idx₀, hidx₀, rfl⟩ := List.mem_iff_getElem.mp hc_star
          let j₀ : Fin m := ⟨idx₀, hidx₀⟩
          have hLe_star : inner ℝ (liftPlane2D (h_v j₀)).1 x_star ≤ (h_v j₀).2 := by
            rw [hInnerLift]
            exact hx_star_cell (h_v j₀) (hh_v j₀)
          have hInnerSum : inner ℝ (liftPlane2D (h_v j₀)).1 x_star =
              ∑ j ∈ (Finset.univ : Finset (Fin m)),
                w * inner ℝ (liftPlane2D (h_v j₀)).1 (x_v j) := by
            simp [x_star, inner_sum, real_inner_smul_right]
          have hSumLt : ∑ _j ∈ (Finset.univ : Finset (Fin m)), w * (h_v j₀).2 <
              ∑ j ∈ (Finset.univ : Finset (Fin m)),
                w * inner ℝ (liftPlane2D (h_v j₀)).1 (x_v j) :=
            Finset.sum_lt_sum
              (fun j _ => mul_le_mul_of_nonneg_left (hGe_v j₀ (x_v j) (hx_v j)) (le_of_lt hw_pos))
              ⟨j₀, Finset.mem_univ j₀, mul_lt_mul_of_pos_left (hStrict_v j₀) hw_pos⟩
          have hConstSum : ∑ _j ∈ (Finset.univ : Finset (Fin m)), w * (h_v j₀).2 = (h_v j₀).2 := by
            rw [← Finset.sum_mul, hw_sum, one_mul]
          linarith
        rcases hCellExists with ⟨c₀, hc₀, hC_in_c₀⟩
        let L : R3 →ₗ[ℝ] R3 := {
          toFun := fun x =>
            BraidClosure.mkR3 (c₀.m00 * x 0 + c₀.m01 * x 1) (c₀.m10 * x 0 + c₀.m11 * x 1) (x 2)
          map_add' := fun x y => by ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
          map_smul' := fun r x => by ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
        }
        let A : R3 →ᵃ[ℝ] R3 :=
          L.toAffineMap + AffineMap.const ℝ R3 (BraidClosure.mkR3 c₀.b0 c₀.b1 0)
        refine ⟨A, ?_, ?_⟩
        · have hLin : A.linear = L := by simp [A]
          rw [hLin]
          let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
          have hDetEq : LinearMap.det L = bdryChartCellDet c₀ := by
            rw [← LinearMap.det_toMatrix b L, Matrix.det_fin_three]
            simp [b, L, bdryChartCellDet, BraidClosure.mkR3, LinearMap.toMatrix_apply]
          rw [hDetEq]
          exact (hAllCellProps c₀ hc₀).1
        · intro x hx
          have hf_eq : f₂D (projXY x) = bdryChartCellEval c₀ (projXY x) :=
            (hAllCellProps c₀ hc₀).2 (projXY x) (hC_in_c₀ x hx)
          dsimp only [F]
          rw [hf_eq]
          ext i
          fin_cases i <;> simp [A, L, bdryChartCellEval, BraidClosure.mkR3, projXY, projZ]
  · 
    intro e he α hα z₀ z₁
    let x : R3 := BraidClosure.mkR3
      ((1 - α) * e.1.1.1 + α * e.1.2.1)
      ((1 - α) * e.1.1.2 + α * e.1.2.2)
      ((1 - α) * z₀ + α * z₁)
    have hXY : projXY x = (1 - α) • e.1.1 + α • e.1.2 := by
      ext <;> simp [x, projXY, BraidClosure.mkR3]
    have hZ : projZ x = (1 - α) * z₀ + α * z₁ := rfl
    change BraidClosure.mkR3 (f₂D (projXY x)).1 (f₂D (projXY x)).2 (projZ x) = _
    rw [hXY, hSkel2D e he α hα, hZ]
    rfl


theorem g12_clean_delta_equiv_ortho_piccirillo (P_g12 P_pic : PLKnot)
    (hSimp_g12 : P_g12.IsSimple)
    (hSimp_pic : P_pic.IsSimple)
    (hVerts_g12 : P_g12.vertices = g12CleanVerts)
    (hVerts_pic : P_pic.vertices = piccirilloOrthoVerts) :
    PLDeltaEquiv P_g12 P_pic :=
by
  have hEngine : Z3DeltaAndCurtainEngineSpec := z3_delta_chain_and_curtain_engine
  have hRev : ∀ V : List R3, IsSimplePoly V →
      IsSimplePoly V.reverse ∧ Relation.EqvGen PLDeltaStep V V.reverse :=
    fun V hV => ⟨(pl_cyclic_and_reverse_delta_equiv V hV).1.1,
      (pl_cyclic_and_reverse_delta_equiv V hV).1.2.2⟩
  obtain ⟨P_raw₁, hDelta_g12_raw₁, hRaw₁⟩ :=
    g12_to_raw_face21_piccirillo hEngine hRev P_g12 hSimp_g12 hVerts_g12
  obtain ⟨hPicToRaw, hRawToNorm⟩ :=
    ortho_piccirillo_face21_and_bridge_normalizer hEngine
  obtain ⟨P_raw₂, hDelta_pic_raw₂, hRaw₂⟩ :=
    hPicToRaw P_pic hSimp_pic hVerts_pic
  obtain ⟨P_clean, hNorm_clean, hDelta_raw₁_clean⟩ :=
    hRawToNorm P_raw₁ hRaw₁
  obtain ⟨P_pic_norm, hNorm_pic, hDelta_raw₂_norm⟩ :=
    hRawToNorm P_raw₂ hRaw₂
  let S₁ : ℝ := (P_clean.vertices.map (fun v : R3 => ‖v‖)).sum
  let R₁ : ℝ := 2 * (S₁ + 1)
  have hListNonneg : ∀ x ∈ P_clean.vertices.map (fun v : R3 => ‖v‖), (0 : ℝ) ≤ x := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨v, _, rfl⟩
    exact norm_nonneg v
  have hS₁_nonneg : 0 ≤ S₁ := List.sum_nonneg hListNonneg
  have hR₁ : 0 < R₁ := by dsimp only [R₁]; linarith
  have hPolyEq : plPolyImage P_clean.vertices = plEdgeUnion P_clean.vertices :=
    (pl_curve_iff_segment_simple P_clean.vertices P_clean.three_le).1
  have hInHalf₁ : P_clean.image ⊆ openCube3 (R₁ / 2) := by
    intro y hy
    change y ∈ plPolyImage P_clean.vertices at hy
    rw [hPolyEq] at hy
    simp only [plEdgeUnion, Set.mem_iUnion] at hy
    rcases hy with ⟨idx, a, b, ha, hb, hab, rfl⟩
    let v₀ : R3 := P_clean.vertices[idx.val]'idx.isLt
    let v₁ : R3 :=
      P_clean.vertices[(idx.val + 1) % P_clean.vertices.length]'(Nat.mod_lt _
        (Nat.zero_lt_of_lt idx.isLt))
    have hv₀_le : ‖v₀‖ ≤ S₁ :=
      List.single_le_sum hListNonneg ‖v₀‖ (List.mem_map.mpr ⟨v₀, List.getElem_mem _, rfl⟩)
    have hv₁_le : ‖v₁‖ ≤ S₁ :=
      List.single_le_sum hListNonneg ‖v₁‖ (List.mem_map.mpr ⟨v₁, List.getElem_mem _, rfl⟩)
    have hnorm_lt : ‖a • v₀ + b • v₁‖ < R₁ / 2 := by
      have htri : ‖a • v₀ + b • v₁‖ ≤ a * ‖v₀‖ + b * ‖v₁‖ := by
        calc ‖a • v₀ + b • v₁‖
            ≤ ‖a • v₀‖ + ‖b • v₁‖ := norm_add_le _ _
          _ = ‖a‖ * ‖v₀‖ + ‖b‖ * ‖v₁‖ := by rw [norm_smul, norm_smul]
          _ = a * ‖v₀‖ + b * ‖v₁‖ := by
              rw [Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      have hcomb : a * ‖v₀‖ + b * ‖v₁‖ ≤ S₁ := by
        calc a * ‖v₀‖ + b * ‖v₁‖
            ≤ a * S₁ + b * S₁ :=
              add_le_add (mul_le_mul_of_nonneg_left hv₀_le ha)
                (mul_le_mul_of_nonneg_left hv₁_le hb)
          _ = (a + b) * S₁ := by ring
          _ = S₁ := by rw [hab, one_mul]
      dsimp only [R₁]
      linarith
    intro j
    have hcoord : |(a • v₀ + b • v₁) j| ≤ ‖a • v₀ + b • v₁‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (a • v₀ + b • v₁) j
    exact lt_of_le_of_lt hcoord hnorm_lt
  have hInFull₁ : P_clean.image ⊆ openCube3 R₁ := by
    intro y hy j
    exact lt_trans (hInHalf₁ hy j) (by linarith)
  have hWind : WindingEngineSpec := w_ray_engine_and_triangle
  have hMeisters := meisters_polygon_triangulation_and_parabola_homeo hWind
  have hTriOnly : ∀ Q : List (ℝ × ℝ), IsSimplePoly2D Q →
      ∃ (ε : ℤ) (tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
        PolyTriangulationData Q ε tris := by
    intro Q hQ
    obtain ⟨ε, tris, hPT, _⟩ := hMeisters Q hQ
    exact ⟨ε, tris, hPT⟩
  obtain ⟨R₂, knotEdges3D, skelEdges2D, Q₁, Q₂,
      hR₂, hImg₁, hImg₂, hKnotSkel, hSkelNe, hSkelInPoly, hSkelEnd,
      hSkelOpen₁, hSkelOpen₂, hPolys, hPart₁, hPart₂⟩ :=
    normalized_piccirillo_pair_matched_58_cell_complex
      hWind hTriOnly P_clean P_pic_norm hNorm_clean hNorm_pic R₁ hR₁ hInHalf₁
  have hEx₁ : ∀ f : Fin 58,
      ∃ (tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
        (uTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
        (Φ : ℝ × ℝ → ℝ × ℝ),
        PolyTriangulationData (Q₁ f) 1 tris ∧
        ParabolaHomeoData (Q₁ f) tris uTris Φ := by
    intro f
    obtain ⟨_, _, _, hSimp₁, _, ⟨x₁, hx₁_not, hx₁_w⟩, _, _⟩ := hPolys f
    obtain ⟨ε₁, tris, hPT₁, hPH₁⟩ := hMeisters (Q₁ f) hSimp₁
    have hε₁ : ε₁ = 1 := by
      have hOr := (hPT₁.2.2.2.2.1 x₁ hx₁_not).2
      rw [hx₁_w] at hOr
      omega
    subst hε₁
    obtain ⟨uTris, Φ, hParab⟩ := hPH₁ rfl
    exact ⟨tris, uTris, Φ, hPT₁, hParab⟩
  have hEx₂ : ∀ f : Fin 58,
      ∃ (tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
        (uTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
        (Φ : ℝ × ℝ → ℝ × ℝ),
        PolyTriangulationData (Q₂ f) 1 tris ∧
        ParabolaHomeoData (Q₂ f) tris uTris Φ := by
    intro f
    obtain ⟨_, _, _, _, hSimp₂, _, ⟨x₂, hx₂_not, hx₂_w⟩, _⟩ := hPolys f
    obtain ⟨ε₂, tris, hPT₂, hPH₂⟩ := hMeisters (Q₂ f) hSimp₂
    have hε₂ : ε₂ = 1 := by
      have hOr := (hPT₂.2.2.2.2.1 x₂ hx₂_not).2
      rw [hx₂_w] at hOr
      omega
    subst hε₂
    obtain ⟨uTris, Φ, hParab⟩ := hPH₂ rfl
    exact ⟨tris, uTris, Φ, hPT₂, hParab⟩
  choose tris₁ uTris₁ Φ₁ hPT₁ hParab₁ using hEx₁
  choose tris₂ uTris₂ Φ₂ hPT₂ hParab₂ using hEx₂
  obtain ⟨hCov₁, hDisj₁⟩ := hPart₁ tris₁ hPT₁
  obtain ⟨_, hDisj₂⟩ := hPart₂ tris₂ hPT₂
  have hPolysHomeo : ∀ f : Fin 58,
      ∃ hlen : (Q₁ f).length = (Q₂ f).length,
        (∀ p ∈ Q₁ f, p ∈ closedSquare2 R₁) ∧
        (∀ p ∈ Q₂ f, p ∈ closedSquare2 R₂) ∧
        IsSimplePoly2D (Q₁ f) ∧
        IsSimplePoly2D (Q₂ f) ∧
        ParabolaHomeoData (Q₁ f) (tris₁ f) (uTris₁ f) (Φ₁ f) ∧
        ParabolaHomeoData (Q₂ f) (tris₂ f) (uTris₂ f) (Φ₂ f) ∧
        ∀ i : Fin (Q₁ f).length,
          let i1 := (i.val + 1) % (Q₁ f).length
          let a₁ := (Q₁ f)[i.val]'i.isLt
          let b₁ := (Q₁ f)[i1]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
          let a₂ := (Q₂ f)[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen)
          let b₂ := (Q₂ f)[i1]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen)
          (((a₁, b₁), (a₂, b₂)) ∈ skelEdges2D ∨ ((b₁, a₁), (b₂, a₂)) ∈ skelEdges2D) := by
    intro f
    obtain ⟨hlen, hSq₁, hSq₂, hSimp₁, hSimp₂, _, _, hEdges⟩ := hPolys f
    exact ⟨hlen, hSq₁, hSq₂, hSimp₁, hSimp₂, hParab₁ f, hParab₂ f, hEdges⟩
  obtain ⟨F, hPL_F, hF_skel⟩ :=
    paste_general_polygon_pairings_lift_3d_cube
      58 (by decide) R₁ R₂ hR₁ hR₂ skelEdges2D Q₁ Q₂ tris₁ uTris₁ tris₂ uTris₂ Φ₁ Φ₂
      hSkelNe hSkelInPoly hSkelEnd hSkelOpen₁ hSkelOpen₂
      hPolysHomeo hCov₁ hDisj₁ hDisj₂
  have hMkR3Comb : ∀ (A B : R3) (α : ℝ),
      BraidClosure.mkR3
        ((1 - α) * (projXY A).1 + α * (projXY B).1)
        ((1 - α) * (projXY A).2 + α * (projXY B).2)
        ((1 - α) * projZ A + α * projZ B) =
      (1 - α) • A + α • B := by
    intro A B α
    ext i
    fin_cases i <;> simp [BraidClosure.mkR3, projXY, projZ]
  have hF_img : F '' P_clean.image = P_pic_norm.image := by
    rw [hImg₁, hImg₂, Set.image_iUnion]
    apply Set.iUnion_congr
    intro e
    rw [Set.image_iUnion]
    apply Set.iUnion_congr
    intro he
    obtain ⟨hz₁, hz₂, hmem⟩ := hKnotSkel e he
    rw [segment_eq_image ℝ e.1.1 e.1.2, segment_eq_image ℝ e.2.1 e.2.2, ← Set.image_comp]
    apply Set.image_congr
    intro α hα
    dsimp only [Function.comp_apply]
    rw [← hMkR3Comb e.1.1 e.1.2 α]
    rw [hF_skel ((projXY e.1.1, projXY e.1.2), (projXY e.2.1, projXY e.2.2)) hmem α hα
      (projZ e.1.1) (projZ e.1.2)]
    rw [hz₁, hz₂, hMkR3Comb e.2.1 e.2.2 α]
  obtain ⟨P_small, Q_F, A₀, hSimple_small, hSimple_QF, hDet_A₀, hQF_img,
      hDelta_clean_small, hDelta_QF_map⟩ :=
    cube_pl_embed_reduces_to_single_affine P_clean hNorm_clean.1 R₁ hR₁ hInFull₁ F hPL_F
  obtain ⟨Q_small, hQ_verts, _, hDelta_small_A⟩ :=
    pl_gl3_pos_affine_delta_equiv P_small hSimple_small A₀ hDet_A₀
  have hDelta_QF_Qsmall : PLDeltaEquiv Q_F Q_small :=
    hDelta_QF_map Q_small hQ_verts
  have hDelta_QF_PpicNorm : PLDeltaEquiv Q_F P_pic_norm :=
    pl_same_image_delta_equiv Q_F P_pic_norm hSimple_QF hNorm_pic.1 (hQF_img.trans hF_img)
  have h01 : Relation.EqvGen PLDeltaStep P_g12.vertices P_raw₁.vertices :=
    hDelta_g12_raw₁.2.2
  have h12 : Relation.EqvGen PLDeltaStep P_raw₁.vertices P_clean.vertices :=
    hDelta_raw₁_clean.2.2
  have h23 : Relation.EqvGen PLDeltaStep P_clean.vertices P_small.vertices :=
    hDelta_clean_small.2.2
  have h34 : Relation.EqvGen PLDeltaStep P_small.vertices Q_small.vertices :=
    hDelta_small_A.2.2
  have h45 : Relation.EqvGen PLDeltaStep Q_small.vertices Q_F.vertices :=
    Relation.EqvGen.symm _ _ hDelta_QF_Qsmall.2.2
  have h56 : Relation.EqvGen PLDeltaStep Q_F.vertices P_pic_norm.vertices :=
    hDelta_QF_PpicNorm.2.2
  have h67 : Relation.EqvGen PLDeltaStep P_pic_norm.vertices P_raw₂.vertices :=
    Relation.EqvGen.symm _ _ hDelta_raw₂_norm.2.2
  have h78 : Relation.EqvGen PLDeltaStep P_raw₂.vertices P_pic.vertices :=
    Relation.EqvGen.symm _ _ hDelta_pic_raw₂.2.2
  exact ⟨hSimp_g12, hSimp_pic,
    Relation.EqvGen.trans _ _ _ h01
      (Relation.EqvGen.trans _ _ _ h12
        (Relation.EqvGen.trans _ _ _ h23
          (Relation.EqvGen.trans _ _ _ h34
            (Relation.EqvGen.trans _ _ _ h45
              (Relation.EqvGen.trans _ _ _ h56
                (Relation.EqvGen.trans _ _ _ h67 h78))))))⟩


theorem ortho_piccirillo_simple_and_projects : ∃ P_pic : PLKnot,
      P_pic.vertices = piccirilloOrthoVerts ∧
      P_pic.IsSimple ∧
      ProjectsPolygonalTo P_pic.vertices piccirilloDiagram :=
by
  
  let peel8Step (rec : List (ℤ × ℤ × ℤ) → List (List (ℤ × ℤ × ℤ)))
      (L : List (ℤ × ℤ × ℤ)) : List (List (ℤ × ℤ × ℤ)) :=
    match L with
    | x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: xs =>
        [x0, x1, x2, x3, x4, x5, x6, x7] :: rec xs
    | _ => [L]
  let peel8 : ℕ → List (ℤ × ℤ × ℤ) → List (List (ℤ × ℤ × ℤ)) :=
    Nat.rec (fun L => [L]) (fun _ ih => peel8Step ih)
  have hPeel8Len : ∀ (m : ℕ) (L : List (ℤ × ℤ × ℤ)),
      ((peel8 m L).map List.length).sum = L.length := by
    intro m
    induction m with
    | zero =>
      intro L
      simp [peel8]
    | succ m ih =>
      intro L
      change ((peel8Step (peel8 m) L).map List.length).sum = L.length
      rcases L with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, xs⟩⟩⟩⟩⟩⟩⟩⟩
      · simp [peel8Step]
      · simp [peel8Step]
      · simp [peel8Step]
      · simp [peel8Step]
      · simp [peel8Step]
      · simp [peel8Step]
      · simp [peel8Step]
      · simp [peel8Step]
      · simp [peel8Step, ih xs]
        omega
  have hPeel8GetD : ∀ (m : ℕ) (L : List (ℤ × ℤ × ℤ)) (k : ℕ), k < 8 * (m + 1) →
      ((peel8 m L).getD (k / 8) []).getD (k % 8) (0, 0, 0) = L.getD k (0, 0, 0) := by
    intro m
    induction m with
    | zero =>
      intro L k hk
      have hd0 : k / 8 = 0 := by omega
      have hm0 : k % 8 = k := by omega
      change ([L].getD (k / 8) []).getD (k % 8) (0, 0, 0) = L.getD k (0, 0, 0)
      simp [hd0, hm0]
    | succ m ih =>
      intro L k hk
      have hShort : ∀ M : List (ℤ × ℤ × ℤ), M.length < 8 →
          ([M].getD (k / 8) []).getD (k % 8) (0, 0, 0) = M.getD k (0, 0, 0) := by
        intro M hM
        by_cases hk8 : k < 8
        · have hd0 : k / 8 = 0 := by omega
          have hm0 : k % 8 = k := by omega
          simp [hd0, hm0]
        · cases hdiv : k / 8 with
          | zero => omega
          | succ q =>
            rw [List.getD_eq_default M (0, 0, 0) (by omega)]
            rfl
      change ((peel8Step (peel8 m) L).getD (k / 8) []).getD (k % 8) (0, 0, 0) = L.getD k (0, 0, 0)
      rcases L with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, xs⟩⟩⟩⟩⟩⟩⟩⟩
      · exact hShort [] (by simp)
      · exact hShort [x0] (by simp)
      · exact hShort [x0, x1] (by simp)
      · exact hShort [x0, x1, x2] (by simp)
      · exact hShort [x0, x1, x2, x3] (by simp)
      · exact hShort [x0, x1, x2, x3, x4] (by simp)
      · exact hShort [x0, x1, x2, x3, x4, x5] (by simp)
      · exact hShort [x0, x1, x2, x3, x4, x5, x6] (by simp)
      · dsimp only [peel8Step]
        by_cases hk8 : k < 8
        · interval_cases k <;> rfl
        · let k' : ℕ := k - 8
          have hk_eq : k = k' + 8 := by omega
          have hd1 : k / 8 = k' / 8 + 1 := by omega
          have hm1 : k % 8 = k' % 8 := by omega
          have hk' : k' < 8 * (m + 1) := by omega
          have hxs := ih xs k' hk'
          rw [hd1, hm1]
          have hget_tail : (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: xs).getD k (0, 0, 0) =
              xs.getD k' (0, 0, 0) := by
            rw [hk_eq]
            rfl
          rw [hget_tail, ← hxs]
          simp
  have hChunk8GetD : ∀ (k : ℕ), k < 258 →
      ((peel8 32 piccirilloOrthoZ3).getD (k / 8) []).getD (k % 8) (0, 0, 0) =
        piccirilloOrthoZ3.getD k (0, 0, 0) := by
    intro k hk
    exact hPeel8GetD 32 piccirilloOrthoZ3 k (by omega)
  have hZ3Len_chunk : ((peel8 32 piccirilloOrthoZ3).map List.length).sum = 258 := by
    dsimp only [peel8, peel8Step]
    decide
  have hZ3Len : piccirilloOrthoZ3.length = 258 := by
    rw [← hPeel8Len 32 piccirilloOrthoZ3, hZ3Len_chunk]
  have hVLen : piccirilloOrthoVerts.length = 258 := by
    simp [piccirilloOrthoVerts, hZ3Len]
  have hVNe : piccirilloOrthoVerts.length ≠ 0 := by omega
  have hz3_0 : ∀ q : ℤ × ℤ × ℤ, z3ToR3 q 0 = (q.1 : ℝ) := by
    intro q; simp [z3ToR3, BraidClosure.mkR3]
  have hz3_1 : ∀ q : ℤ × ℤ × ℤ, z3ToR3 q 1 = (q.2.1 : ℝ) := by
    intro q; simp [z3ToR3, BraidClosure.mkR3]
  have hz3_2 : ∀ q : ℤ × ℤ × ℤ, z3ToR3 q 2 = (q.2.2 : ℝ) := by
    intro q; simp [z3ToR3, BraidClosure.mkR3]
  have hVert_eq : ∀ (k : ℕ) (hk : k < piccirilloOrthoVerts.length),
      piccirilloOrthoVerts[k]'hk = z3ToR3 (piccirilloOrthoZ3.getD k (0, 0, 0)) := by
    intro k hk
    have hkZ : k < piccirilloOrthoZ3.length := by omega
    rw [List.getD_eq_getElem _ _ hkZ]
    simp [piccirilloOrthoVerts]
  
  have hRed_period : ∀ (s : ℝ) (m : ℤ),
      (s + (m : ℝ) * (piccirilloOrthoVerts.length : ℝ)) -
        (piccirilloOrthoVerts.length : ℝ) *
          (Int.floor ((s + (m : ℝ) * (piccirilloOrthoVerts.length : ℝ)) /
            (piccirilloOrthoVerts.length : ℝ)) : ℝ) =
      s - (piccirilloOrthoVerts.length : ℝ) *
        (Int.floor (s / (piccirilloOrthoVerts.length : ℝ)) : ℝ) := by
    intro s m
    have hdiv : (s + (m : ℝ) * (piccirilloOrthoVerts.length : ℝ)) /
        (piccirilloOrthoVerts.length : ℝ) =
        s / (piccirilloOrthoVerts.length : ℝ) + (m : ℝ) := by
      rw [hVLen]; push_cast; ring
    rw [hdiv, Int.floor_add_intCast]
    push_cast
    ring
  have hPeriod : ∀ (s : ℝ) (m : ℤ),
      plCurve piccirilloOrthoVerts (s + (m : ℝ) * 258) = plCurve piccirilloOrthoVerts s := by
    intro s m
    have hm258 : (258 : ℝ) = (piccirilloOrthoVerts.length : ℝ) := by rw [hVLen]; norm_num
    rw [hm258]
    unfold plCurve
    simp only [hVNe, ↓reduceDIte, hRed_period]
  
  have hDecomp : ∀ s : ℝ, ∃ (m : ℤ) (k : ℕ) (α : ℝ),
      k < 258 ∧ 0 ≤ α ∧ α < 1 ∧ s = (k : ℝ) + α + (m : ℝ) * 258 := by
    intro s
    let m : ℤ := Int.floor (s / 258)
    let s₀ : ℝ := s - (m : ℝ) * 258
    have hm_le : (m : ℝ) ≤ s / 258 := Int.floor_le (s / 258)
    have hm_lt : s / 258 < (m : ℝ) + 1 := Int.lt_floor_add_one (s / 258)
    have hs₀_lo : 0 ≤ s₀ := by dsimp [s₀]; linarith
    have hs₀_hi : s₀ < 258 := by dsimp [s₀]; linarith
    let k_int : ℤ := Int.floor s₀
    have hk_nonneg : 0 ≤ k_int := Int.floor_nonneg.mpr hs₀_lo
    have hk_lt : k_int < 258 := Int.floor_lt.mpr (by exact_mod_cast hs₀_hi)
    let k : ℕ := k_int.toNat
    have hk_eq : (k : ℤ) = k_int := Int.toNat_of_nonneg hk_nonneg
    have hk_bound : k < 258 := by omega
    let α : ℝ := s₀ - (k : ℝ)
    have hk_real : (k : ℝ) = (k_int : ℝ) := by exact_mod_cast hk_eq
    have hα_lo : 0 ≤ α := by
      dsimp [α]; rw [hk_real]; have := Int.floor_le s₀; linarith
    have hα_hi : α < 1 := by
      dsimp [α]; rw [hk_real]; have := Int.lt_floor_add_one s₀; linarith
    refine ⟨m, k, α, hk_bound, hα_lo, hα_hi, ?_⟩
    dsimp [α, s₀]
    ring
  
  have hCurve_eval : ∀ (k : ℕ) (α : ℝ), k < 258 → 0 ≤ α → α < 1 →
      plCurve piccirilloOrthoVerts ((k : ℝ) + α) =
        (1 - α) • z3ToR3 (piccirilloOrthoZ3.getD k (0, 0, 0)) +
          α • z3ToR3 (piccirilloOrthoZ3.getD ((k + 1) % 258) (0, 0, 0)) := by
    intro k α hk hα0 hα1
    have hk_le : (k : ℝ) ≤ 257 := by exact_mod_cast (by omega : k ≤ 257)
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hfl_div : Int.floor (((k : ℝ) + α) / (piccirilloOrthoVerts.length : ℝ)) = 0 := by
      rw [hVLen]; push_cast
      rw [Int.floor_eq_iff]; push_cast
      constructor <;> linarith
    have hfl_s : Int.floor ((k : ℝ) + α) = (k : ℤ) := by
      rw [Int.floor_eq_iff]; push_cast
      constructor <;> linarith
    unfold plCurve
    simp only [hVNe, ↓reduceDIte, hfl_div, Int.cast_zero, mul_zero, sub_zero,
      hfl_s, Int.toNat_natCast, add_sub_cancel_left]
    have hkV : k % piccirilloOrthoVerts.length < piccirilloOrthoVerts.length :=
      Nat.mod_lt _ (Nat.pos_of_ne_zero hVNe)
    have hk1V : (k + 1) % piccirilloOrthoVerts.length < piccirilloOrthoVerts.length :=
      Nat.mod_lt _ (Nat.pos_of_ne_zero hVNe)
    rw [hVert_eq _ hkV, hVert_eq _ hk1V]
    have hmod0 : k % piccirilloOrthoVerts.length = k := by
      rw [hVLen]; exact Nat.mod_eq_of_lt hk
    have hmod1 : (k + 1) % piccirilloOrthoVerts.length = (k + 1) % 258 := by
      rw [hVLen]
    rw [hmod0, hmod1]
  have hEvalXY : ∀ (k : ℕ) (α : ℝ), k < 258 → 0 ≤ α → α < 1 →
      let p := piccirilloOrthoZ3.getD k (0, 0, 0)
      let q := piccirilloOrthoZ3.getD ((k + 1) % 258) (0, 0, 0)
      projXY (plCurve piccirilloOrthoVerts ((k : ℝ) + α)) =
        ((1 - α) * (p.1 : ℝ) + α * (q.1 : ℝ), (1 - α) * (p.2.1 : ℝ) + α * (q.2.1 : ℝ)) := by
    intro k α hk hα0 hα1
    dsimp only [projXY]
    rw [hCurve_eval k α hk hα0 hα1]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hz3_0, hz3_1]
  have hEvalZ : ∀ (k : ℕ) (α : ℝ), k < 258 → 0 ≤ α → α < 1 →
      let p := piccirilloOrthoZ3.getD k (0, 0, 0)
      let q := piccirilloOrthoZ3.getD ((k + 1) % 258) (0, 0, 0)
      projZ (plCurve piccirilloOrthoVerts ((k : ℝ) + α)) =
        (1 - α) * (p.2.2 : ℝ) + α * (q.2.2 : ℝ) := by
    intro k α hk hα0 hα1
    dsimp only [projZ]
    rw [hCurve_eval k α hk hα0 hα1]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hz3_2]
  
  have hDerivMid : ∀ k : ℕ, k < 258 →
      let p := piccirilloOrthoZ3.getD k (0, 0, 0)
      let q := piccirilloOrthoZ3.getD ((k + 1) % 258) (0, 0, 0)
      deriv (projXY ∘ plCurve piccirilloOrthoVerts) ((k : ℝ) + 1 / 2) =
        ((q.1 : ℝ) - (p.1 : ℝ), (q.2.1 : ℝ) - (p.2.1 : ℝ)) := by
    intro k hk
    dsimp only
    let p := piccirilloOrthoZ3.getD k (0, 0, 0)
    let q := piccirilloOrthoZ3.getD ((k + 1) % 258) (0, 0, 0)
    let x₀ : ℝ := (k : ℝ) + 1 / 2
    let g : ℝ → ℝ × ℝ := fun x =>
      ((p.1 : ℝ) + (x - (k : ℝ)) * ((q.1 : ℝ) - (p.1 : ℝ)),
       (p.2.1 : ℝ) + (x - (k : ℝ)) * ((q.2.1 : ℝ) - (p.2.1 : ℝ)))
    have hU : Set.Ioo (k : ℝ) ((k : ℝ) + 1) ∈ nhds x₀ :=
      Ioo_mem_nhds (by dsimp [x₀]; linarith) (by dsimp [x₀]; linarith)
    have hEv : (projXY ∘ plCurve piccirilloOrthoVerts) =ᶠ[nhds x₀] g := by
      apply Filter.eventuallyEq_of_mem hU
      intro x hx
      have hx_eq : x = (k : ℝ) + (x - (k : ℝ)) := by ring
      have hα0 : 0 ≤ x - (k : ℝ) := by linarith [hx.1]
      have hα1 : x - (k : ℝ) < 1 := by linarith [hx.2]
      change projXY (plCurve piccirilloOrthoVerts x) = g x
      rw [hx_eq, hEvalXY k (x - (k : ℝ)) hk hα0 hα1]
      dsimp [g, p, q]
      ext <;> ring
    have hd1 : HasDerivAt (fun x : ℝ => (p.1 : ℝ) + (x - (k : ℝ)) * ((q.1 : ℝ) - (p.1 : ℝ)))
        (1 * ((q.1 : ℝ) - (p.1 : ℝ))) x₀ :=
      (((hasDerivAt_id' x₀).sub_const (k : ℝ)).mul_const ((q.1 : ℝ) - (p.1 : ℝ))).const_add
        (p.1 : ℝ)
    rw [one_mul] at hd1
    have hd2 : HasDerivAt (fun x : ℝ => (p.2.1 : ℝ) + (x - (k : ℝ)) * ((q.2.1 : ℝ) - (p.2.1 : ℝ)))
        (1 * ((q.2.1 : ℝ) - (p.2.1 : ℝ))) x₀ :=
      (((hasDerivAt_id' x₀).sub_const (k : ℝ)).mul_const ((q.2.1 : ℝ) - (p.2.1 : ℝ))).const_add
        (p.2.1 : ℝ)
    rw [one_mul] at hd2
    have hdg : HasDerivAt g ((q.1 : ℝ) - (p.1 : ℝ), (q.2.1 : ℝ) - (p.2.1 : ℝ)) x₀ :=
      hd1.prodMk hd2
    exact (hdg.congr_of_eventuallyEq hEv).deriv
  
  have hC1 :
      (let chunks := peel8 32 piccirilloOrthoZ3
       (List.range 33).all (fun b =>
         (List.range 8).all (fun r =>
           let k := 8 * b + r
           if k < 258 then
             let p := (chunks.getD (k / 8) []).getD (k % 8) (0, 0, 0)
             let k1 := (k + 1) % 258
             let q := (chunks.getD (k1 / 8) []).getD (k1 % 8) (0, 0, 0)
             decide (p.1 ≠ q.1 ∨ p.2.1 ≠ q.2.1)
           else true))) = true := by
    dsimp only [peel8, peel8Step]
    decide
  have hC2 :
      (let chunks := peel8 32 piccirilloOrthoZ3
       (List.range 33).all (fun b =>
         (List.range 8).all (fun r =>
           let k := 8 * b + r
           if k < 258 then
             let p := (chunks.getD (k / 8) []).getD (k % 8) (0, 0, 0)
             let k1 := (k + 1) % 258
             let q := (chunks.getD (k1 / 8) []).getD (k1 % 8) (0, 0, 0)
             let k2 := (k + 2) % 258
             let w := (chunks.getD (k2 / 8) []).getD (k2 % 8) (0, 0, 0)
             decide (0 ≤ (q.1 - p.1) * (w.1 - q.1) + (q.2.1 - p.2.1) * (w.2.1 - q.2.1))
           else true))) = true := by
    dsimp only [peel8, peel8Step]
    decide
  let pairOk (e₁ e₂ : ℕ × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × Bool) : Bool :=
    let k₁ := e₁.1
    let p₁ := e₁.2.1
    let q₁ := e₁.2.2.1
    let b₁ := e₁.2.2.2
    let k₂ := e₂.1
    let p₂ := e₂.2.1
    let q₂ := e₂.2.2.1
    let b₂ := e₂.2.2.2
    (k₁ == k₂) ||
    ((k₁ + 1) % 258 == k₂) ||
    ((k₂ + 1) % 258 == k₁) ||
    decide (max p₁.1 q₁.1 < min p₂.1 q₂.1) ||
    decide (max p₂.1 q₂.1 < min p₁.1 q₁.1) ||
    decide (max p₁.2.1 q₁.2.1 < min p₂.2.1 q₂.2.1) ||
    decide (max p₂.2.1 q₂.2.1 < min p₁.2.1 q₁.2.1) ||
    (decide (p₁.1 + q₁.1 = p₂.1 + q₂.1) &&
     decide (p₁.2.1 + q₁.2.1 = p₂.2.1 + q₂.2.1) &&
     decide ((q₁.1 - p₁.1) * (q₂.2.1 - p₂.2.1) - (q₁.2.1 - p₁.2.1) * (q₂.1 - p₂.1) ≠ 0) &&
     decide (p₁.2.2 = q₁.2.2) &&
     decide (p₂.2.2 = q₂.2.2) &&
     decide (p₁.2.2 ≠ p₂.2.2) &&
     b₁ && b₂)
  have hC3 :
      (let chunks := peel8 32 piccirilloOrthoZ3
       let edgeChunks := (List.range 33).map (fun b =>
         (List.range 8).filterMap (fun r =>
           let k := 8 * b + r
           if k < 258 then
             let k1 := (k + 1) % 258
             some (k,
                   (chunks.getD (k / 8) []).getD (k % 8) (0, 0, 0),
                   (chunks.getD (k1 / 8) []).getD (k1 % 8) (0, 0, 0),
                   (List.range 110).any (fun i => piccirilloTauFloor.getD i 0 == k))
           else none))
       edgeChunks.all (fun c₁ => c₁.all (fun e₁ =>
         edgeChunks.all (fun c₂ => c₂.all (fun e₂ => pairOk e₁ e₂))))) = true := by
    dsimp only [pairOk, peel8, peel8Step]
    decide
  have hEdgeNe : ∀ k : ℕ, k < 258 →
      let p := piccirilloOrthoZ3.getD k (0, 0, 0)
      let q := piccirilloOrthoZ3.getD ((k + 1) % 258) (0, 0, 0)
      p.1 ≠ q.1 ∨ p.2.1 ≠ q.2.1 := by
    intro k hk
    dsimp only
    have hb : k / 8 < 33 := by omega
    have hr : k % 8 < 8 := by omega
    have hk_eq : 8 * (k / 8) + k % 8 = k := Nat.div_add_mod k 8
    have hk1_lt : (k + 1) % 258 < 258 := Nat.mod_lt _ (by omega)
    have h1 := (List.all_eq_true.mp hC1) (k / 8) (List.mem_range.mpr hb)
    have h2 := (List.all_eq_true.mp h1) (k % 8) (List.mem_range.mpr hr)
    simp only [hk_eq, hk, ↓reduceIte, hChunk8GetD k hk, hChunk8GetD _ hk1_lt, decide_eq_true_eq] at h2
    exact h2
  have hTurnDot : ∀ k : ℕ, k < 258 →
      let p := piccirilloOrthoZ3.getD k (0, 0, 0)
      let q := piccirilloOrthoZ3.getD ((k + 1) % 258) (0, 0, 0)
      let r := piccirilloOrthoZ3.getD ((k + 2) % 258) (0, 0, 0)
      0 ≤ (q.1 - p.1) * (r.1 - q.1) + (q.2.1 - p.2.1) * (r.2.1 - q.2.1) := by
    intro k hk
    dsimp only
    have hb : k / 8 < 33 := by omega
    have hr : k % 8 < 8 := by omega
    have hk_eq : 8 * (k / 8) + k % 8 = k := Nat.div_add_mod k 8
    have hk1_lt : (k + 1) % 258 < 258 := Nat.mod_lt _ (by omega)
    have hk2_lt : (k + 2) % 258 < 258 := Nat.mod_lt _ (by omega)
    have h1 := (List.all_eq_true.mp hC2) (k / 8) (List.mem_range.mpr hb)
    have h2 := (List.all_eq_true.mp h1) (k % 8) (List.mem_range.mpr hr)
    simp only [hk_eq, hk, ↓reduceIte, hChunk8GetD k hk, hChunk8GetD _ hk1_lt,
      hChunk8GetD _ hk2_lt, decide_eq_true_eq] at h2
    exact h2
  have hAdjDisj : ∀ (k : ℕ) (α β : ℝ), k < 258 → 0 ≤ α → α < 1 → 0 ≤ β →
      let p := piccirilloOrthoZ3.getD k (0, 0, 0)
      let q := piccirilloOrthoZ3.getD ((k + 1) % 258) (0, 0, 0)
      let r := piccirilloOrthoZ3.getD ((k + 2) % 258) (0, 0, 0)
      (1 - α) * (p.1 : ℝ) + α * (q.1 : ℝ) = (1 - β) * (q.1 : ℝ) + β * (r.1 : ℝ) →
      (1 - α) * (p.2.1 : ℝ) + α * (q.2.1 : ℝ) = (1 - β) * (q.2.1 : ℝ) + β * (r.2.1 : ℝ) →
      False := by
    intro k α β hk hα0 hα1 hβ0
    dsimp only
    intro hx hy
    let p := piccirilloOrthoZ3.getD k (0, 0, 0)
    let q := piccirilloOrthoZ3.getD ((k + 1) % 258) (0, 0, 0)
    let r := piccirilloOrthoZ3.getD ((k + 2) % 258) (0, 0, 0)
    have hne : p.1 ≠ q.1 ∨ p.2.1 ≠ q.2.1 := hEdgeNe k hk
    have hdot_int : 0 ≤ (q.1 - p.1) * (r.1 - q.1) + (q.2.1 - p.2.1) * (r.2.1 - q.2.1) :=
      hTurnDot k hk
    have hdot : (0 : ℝ) ≤ ((q.1 : ℝ) - (p.1 : ℝ)) * ((r.1 : ℝ) - (q.1 : ℝ)) +
        ((q.2.1 : ℝ) - (p.2.1 : ℝ)) * ((r.2.1 : ℝ) - (q.2.1 : ℝ)) := by
      exact_mod_cast hdot_int
    have hsq_pos : 0 < ((q.1 : ℝ) - (p.1 : ℝ)) ^ 2 + ((q.2.1 : ℝ) - (p.2.1 : ℝ)) ^ 2 := by
      rcases hne with hne1 | hne2
      · have h1 : (q.1 : ℝ) - (p.1 : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne1.symm)
        positivity
      · have h2 : (q.2.1 : ℝ) - (p.2.1 : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne2.symm)
        positivity
    have heq : (1 - α) * (((q.1 : ℝ) - (p.1 : ℝ)) ^ 2 + ((q.2.1 : ℝ) - (p.2.1 : ℝ)) ^ 2) +
        β * (((q.1 : ℝ) - (p.1 : ℝ)) * ((r.1 : ℝ) - (q.1 : ℝ)) +
             ((q.2.1 : ℝ) - (p.2.1 : ℝ)) * ((r.2.1 : ℝ) - (q.2.1 : ℝ))) = 0 := by
      dsimp only [p, q, r]
      linear_combination
        -((q.1 : ℝ) - (p.1 : ℝ)) * hx - ((q.2.1 : ℝ) - (p.2.1 : ℝ)) * hy
    have hterm1 : 0 < (1 - α) * (((q.1 : ℝ) - (p.1 : ℝ)) ^ 2 + ((q.2.1 : ℝ) - (p.2.1 : ℝ)) ^ 2) :=
      mul_pos (by linarith) hsq_pos
    have hterm2 : 0 ≤ β * (((q.1 : ℝ) - (p.1 : ℝ)) * ((r.1 : ℝ) - (q.1 : ℝ)) +
        ((q.2.1 : ℝ) - (p.2.1 : ℝ)) * ((r.2.1 : ℝ) - (q.2.1 : ℝ))) :=
      mul_nonneg hβ0 hdot
    linarith
  have hConvMin : ∀ (a b α : ℝ), 0 ≤ α → α ≤ 1 → min a b ≤ (1 - α) * a + α * b := by
    intro a b α h0 h1
    calc min a b = (1 - α) * min a b + α * min a b := by ring
      _ ≤ (1 - α) * a + α * b := add_le_add
          (mul_le_mul_of_nonneg_left (min_le_left a b) (by linarith))
          (mul_le_mul_of_nonneg_left (min_le_right a b) h0)
  have hConvMax : ∀ (a b α : ℝ), 0 ≤ α → α ≤ 1 → (1 - α) * a + α * b ≤ max a b := by
    intro a b α h0 h1
    calc (1 - α) * a + α * b ≤ (1 - α) * max a b + α * max a b := add_le_add
          (mul_le_mul_of_nonneg_left (le_max_left a b) (by linarith))
          (mul_le_mul_of_nonneg_left (le_max_right a b) h0)
      _ = max a b := by ring
  have hBBoxDisj : ∀ (a₁ b₁ a₂ b₂ : ℤ) (α₁ α₂ : ℝ),
      0 ≤ α₁ → α₁ ≤ 1 → 0 ≤ α₂ → α₂ ≤ 1 →
      max a₁ b₁ < min a₂ b₂ →
      (1 - α₁) * (a₁ : ℝ) + α₁ * (b₁ : ℝ) ≠ (1 - α₂) * (a₂ : ℝ) + α₂ * (b₂ : ℝ) := by
    intro a₁ b₁ a₂ b₂ α₁ α₂ hα₁0 hα₁1 hα₂0 hα₂1 hlt
    have hltR : ((max a₁ b₁ : ℤ) : ℝ) < ((min a₂ b₂ : ℤ) : ℝ) := by exact_mod_cast hlt
    rw [Int.cast_max, Int.cast_min] at hltR
    have h1 := hConvMax (a₁ : ℝ) (b₁ : ℝ) α₁ hα₁0 hα₁1
    have h2 := hConvMin (a₂ : ℝ) (b₂ : ℝ) α₂ hα₂0 hα₂1
    linarith
  have hDoubleClass : ∀ (k₁ k₂ : ℕ) (α₁ α₂ : ℝ),
      k₁ < 258 → k₂ < 258 → 0 ≤ α₁ → α₁ < 1 → 0 ≤ α₂ → α₂ < 1 →
      let p₁ := piccirilloOrthoZ3.getD k₁ (0, 0, 0)
      let q₁ := piccirilloOrthoZ3.getD ((k₁ + 1) % 258) (0, 0, 0)
      let p₂ := piccirilloOrthoZ3.getD k₂ (0, 0, 0)
      let q₂ := piccirilloOrthoZ3.getD ((k₂ + 1) % 258) (0, 0, 0)
      (1 - α₁) * (p₁.1 : ℝ) + α₁ * (q₁.1 : ℝ) = (1 - α₂) * (p₂.1 : ℝ) + α₂ * (q₂.1 : ℝ) →
      (1 - α₁) * (p₁.2.1 : ℝ) + α₁ * (q₁.2.1 : ℝ) = (1 - α₂) * (p₂.2.1 : ℝ) + α₂ * (q₂.2.1 : ℝ) →
      (k₁ = k₂ ∧ α₁ = α₂) ∨
      (α₁ = 1 / 2 ∧ α₂ = 1 / 2 ∧
       (∃ i₁ : ℕ, i₁ < 110 ∧ piccirilloTauFloor.getD i₁ 0 = k₁) ∧
       (∃ i₂ : ℕ, i₂ < 110 ∧ piccirilloTauFloor.getD i₂ 0 = k₂) ∧
       (1 - α₁) * (p₁.2.2 : ℝ) + α₁ * (q₁.2.2 : ℝ) ≠
         (1 - α₂) * (p₂.2.2 : ℝ) + α₂ * (q₂.2.2 : ℝ)) := by
    intro k₁ k₂ α₁ α₂ hk₁ hk₂ hα₁0 hα₁1 hα₂0 hα₂1
    dsimp only
    intro hx hy
    let chunks := peel8 32 piccirilloOrthoZ3
    let mkChunk (b : ℕ) :=
      (List.range 8).filterMap (fun r =>
        let k := 8 * b + r
        if k < 258 then
          let k1 := (k + 1) % 258
          some (k,
                (chunks.getD (k / 8) []).getD (k % 8) (0, 0, 0),
                (chunks.getD (k1 / 8) []).getD (k1 % 8) (0, 0, 0),
                (List.range 110).any (fun i => piccirilloTauFloor.getD i 0 == k))
        else none)
    let edgeChunks := (List.range 33).map mkChunk
    have hC3' : (edgeChunks.all (fun c₁ => c₁.all (fun e₁ =>
        edgeChunks.all (fun c₂ => c₂.all (fun e₂ => pairOk e₁ e₂))))) = true := hC3
    let e₁ := (k₁,
               piccirilloOrthoZ3.getD k₁ (0, 0, 0),
               piccirilloOrthoZ3.getD ((k₁ + 1) % 258) (0, 0, 0),
               (List.range 110).any (fun i => piccirilloTauFloor.getD i 0 == k₁))
    let e₂ := (k₂,
               piccirilloOrthoZ3.getD k₂ (0, 0, 0),
               piccirilloOrthoZ3.getD ((k₂ + 1) % 258) (0, 0, 0),
               (List.range 110).any (fun i => piccirilloTauFloor.getD i 0 == k₂))
    have hc₁_mem : mkChunk (k₁ / 8) ∈ edgeChunks :=
      List.mem_map.mpr ⟨k₁ / 8, List.mem_range.mpr (by omega), rfl⟩
    have he₁_mem : e₁ ∈ mkChunk (k₁ / 8) := by
      refine List.mem_filterMap.mpr ⟨k₁ % 8, List.mem_range.mpr (by omega), ?_⟩
      have hk_eq : 8 * (k₁ / 8) + k₁ % 8 = k₁ := Nat.div_add_mod k₁ 8
      have hk1_lt : (k₁ + 1) % 258 < 258 := Nat.mod_lt _ (by omega)
      simp only [hk_eq, hk₁, ↓reduceIte, chunks, hChunk8GetD k₁ hk₁, hChunk8GetD _ hk1_lt]
      rfl
    have hc₂_mem : mkChunk (k₂ / 8) ∈ edgeChunks :=
      List.mem_map.mpr ⟨k₂ / 8, List.mem_range.mpr (by omega), rfl⟩
    have he₂_mem : e₂ ∈ mkChunk (k₂ / 8) := by
      refine List.mem_filterMap.mpr ⟨k₂ % 8, List.mem_range.mpr (by omega), ?_⟩
      have hk_eq : 8 * (k₂ / 8) + k₂ % 8 = k₂ := Nat.div_add_mod k₂ 8
      have hk2_lt : (k₂ + 1) % 258 < 258 := Nat.mod_lt _ (by omega)
      simp only [hk_eq, hk₂, ↓reduceIte, chunks, hChunk8GetD k₂ hk₂, hChunk8GetD _ hk2_lt]
      rfl
    have hp1 := (List.all_eq_true.mp hC3') _ hc₁_mem
    have hp2 := (List.all_eq_true.mp hp1) _ he₁_mem
    have hp3 := (List.all_eq_true.mp hp2) _ hc₂_mem
    have hpair := (List.all_eq_true.mp hp3) _ he₂_mem
    dsimp only [pairOk, e₁, e₂] at hpair
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      or_assoc, and_assoc] at hpair
    rcases hpair with hEqK | hAdj12 | hAdj21 | hBX1 | hBX2 | hBY1 | hBY2 | hCross
    · subst hEqK
      left
      refine ⟨rfl, ?_⟩
      let p₁ := piccirilloOrthoZ3.getD k₁ (0, 0, 0)
      let q₁ := piccirilloOrthoZ3.getD ((k₁ + 1) % 258) (0, 0, 0)
      rcases hEdgeNe k₁ hk₁ with hne1 | hne2
      · have hd : (q₁.1 : ℝ) - (p₁.1 : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne1.symm)
        have hmul : (α₁ - α₂) * ((q₁.1 : ℝ) - (p₁.1 : ℝ)) = 0 := by
          dsimp only [p₁, q₁]; linear_combination hx
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hd)
      · have hd : (q₁.2.1 : ℝ) - (p₁.2.1 : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne2.symm)
        have hmul : (α₁ - α₂) * ((q₁.2.1 : ℝ) - (p₁.2.1 : ℝ)) = 0 := by
          dsimp only [p₁, q₁]; linear_combination hy
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hd)
    · exfalso
      have hmod2 : (k₂ + 1) % 258 = (k₁ + 2) % 258 := by omega
      rw [hmod2, ← hAdj12] at hx hy
      exact hAdjDisj k₁ α₁ α₂ hk₁ hα₁0 hα₁1 hα₂0 hx hy
    · exfalso
      have hmod2 : (k₁ + 1) % 258 = (k₂ + 2) % 258 := by omega
      have hx' := hx.symm
      have hy' := hy.symm
      rw [hmod2, ← hAdj21] at hx' hy'
      exact hAdjDisj k₂ α₂ α₁ hk₂ hα₂0 hα₂1 hα₁0 hx' hy'
    · exfalso
      exact hBBoxDisj _ _ _ _ α₁ α₂ hα₁0 (le_of_lt hα₁1) hα₂0 (le_of_lt hα₂1) hBX1 hx
    · exfalso
      exact hBBoxDisj _ _ _ _ α₂ α₁ hα₂0 (le_of_lt hα₂1) hα₁0 (le_of_lt hα₁1) hBX2 hx.symm
    · exfalso
      exact hBBoxDisj _ _ _ _ α₁ α₂ hα₁0 (le_of_lt hα₁1) hα₂0 (le_of_lt hα₂1) hBY1 hy
    · exfalso
      exact hBBoxDisj _ _ _ _ α₂ α₁ hα₂0 (le_of_lt hα₂1) hα₁0 (le_of_lt hα₁1) hBY2 hy.symm
    · right
      rcases hCross with ⟨hMidX, hMidY, hDetNe, hZ1, hZ2, hZ12, hb₁, hb₂⟩
      let p₁ := piccirilloOrthoZ3.getD k₁ (0, 0, 0)
      let q₁ := piccirilloOrthoZ3.getD ((k₁ + 1) % 258) (0, 0, 0)
      let p₂ := piccirilloOrthoZ3.getD k₂ (0, 0, 0)
      let q₂ := piccirilloOrthoZ3.getD ((k₂ + 1) % 258) (0, 0, 0)
      have hMidXR : (p₁.1 : ℝ) + (q₁.1 : ℝ) = (p₂.1 : ℝ) + (q₂.1 : ℝ) := by exact_mod_cast hMidX
      have hMidYR : (p₁.2.1 : ℝ) + (q₁.2.1 : ℝ) = (p₂.2.1 : ℝ) + (q₂.2.1 : ℝ) := by
        exact_mod_cast hMidY
      let detR : ℝ :=
        ((q₁.1 : ℝ) - (p₁.1 : ℝ)) * ((q₂.2.1 : ℝ) - (p₂.2.1 : ℝ)) -
        ((q₁.2.1 : ℝ) - (p₁.2.1 : ℝ)) * ((q₂.1 : ℝ) - (p₂.1 : ℝ))
      have hDetNeR : detR ≠ 0 := by
        dsimp only [detR]; exact_mod_cast hDetNe
      have hc1 : (α₁ - 1 / 2) * detR = 0 := by
        dsimp only [detR, p₁, q₁, p₂, q₂]
        linear_combination
          ((q₂.2.1 : ℝ) - (p₂.2.1 : ℝ)) * hx - ((q₂.1 : ℝ) - (p₂.1 : ℝ)) * hy -
            ((1 / 2 : ℝ) * ((q₂.2.1 : ℝ) - (p₂.2.1 : ℝ))) * hMidXR +
            ((1 / 2 : ℝ) * ((q₂.1 : ℝ) - (p₂.1 : ℝ))) * hMidYR
      have hc2 : (α₂ - 1 / 2) * detR = 0 := by
        dsimp only [detR, p₁, q₁, p₂, q₂]
        linear_combination
          ((q₁.2.1 : ℝ) - (p₁.2.1 : ℝ)) * hx - ((q₁.1 : ℝ) - (p₁.1 : ℝ)) * hy -
            ((1 / 2 : ℝ) * ((q₁.2.1 : ℝ) - (p₁.2.1 : ℝ))) * hMidXR +
            ((1 / 2 : ℝ) * ((q₁.1 : ℝ) - (p₁.1 : ℝ))) * hMidYR
      have hα₁_half : α₁ = 1 / 2 := by
        have := (mul_eq_zero.mp hc1).resolve_right hDetNeR
        linarith
      have hα₂_half : α₂ = 1 / 2 := by
        have := (mul_eq_zero.mp hc2).resolve_right hDetNeR
        linarith
      have hi₁ : ∃ i₁ : ℕ, i₁ < 110 ∧ piccirilloTauFloor.getD i₁ 0 = k₁ := by
        simpa only [List.any_eq_true, List.mem_range, beq_iff_eq] using hb₁
      have hi₂ : ∃ i₂ : ℕ, i₂ < 110 ∧ piccirilloTauFloor.getD i₂ 0 = k₂ := by
        simpa only [List.any_eq_true, List.mem_range, beq_iff_eq] using hb₂
      have hZNe : (1 - α₁) * (p₁.2.2 : ℝ) + α₁ * (q₁.2.2 : ℝ) ≠
          (1 - α₂) * (p₂.2.2 : ℝ) + α₂ * (q₂.2.2 : ℝ) := by
        have hZ1R : (p₁.2.2 : ℝ) = (q₁.2.2 : ℝ) := by exact_mod_cast hZ1
        have hZ2R : (p₂.2.2 : ℝ) = (q₂.2.2 : ℝ) := by exact_mod_cast hZ2
        have hZ12R : (p₁.2.2 : ℝ) ≠ (p₂.2.2 : ℝ) := by exact_mod_cast hZ12
        dsimp only [p₁, q₁, p₂, q₂] at hZ1R hZ2R hZ12R ⊢
        rw [← hZ1R, ← hZ2R]
        intro heq
        apply hZ12R
        linarith
      exact ⟨hα₁_half, hα₂_half, hi₁, hi₂, hZNe⟩
  clear hC1 hC2 hC3 pairOk hPeel8Len hPeel8GetD hZ3Len_chunk
  
  let orthoPicTau : ℤ → ℝ := fun k =>
    let q : ℤ := (k - 1) / 110
    let r : ℕ := ((k - 1) % 110).toNat
    (piccirilloTauFloor.getD r 0 : ℝ) + 1 / 2 + (q : ℝ) * 258
  have hDiagLen : piccirilloDiagram.length = 55 := by decide
  have hInsertMem : ∀ (x y : ℕ) (l : List ℕ),
      y ∈ insertSortedNat x l ↔ y = x ∨ y ∈ l := by
    intro x y l
    induction l with
    | nil => simp only [insertSortedNat, List.mem_singleton, List.not_mem_nil, or_false]
    | cons b bs ih =>
      unfold insertSortedNat
      split_ifs
      · simp only [List.mem_cons]
      · simp only [List.mem_cons, ih, or_left_comm]
  have hBleFalse : ∀ u v : ℕ, Nat.ble u v = false → v ≤ u := by
    intro u
    induction u with
    | zero => intro v h; simp [Nat.ble] at h
    | succ u ih =>
      intro v h
      cases v with
      | zero => exact Nat.zero_le _
      | succ v => exact Nat.succ_le_succ (ih v h)
  have hInsertSorted : ∀ (x : ℕ) (l : List ℕ),
      l.Pairwise (· ≤ ·) → (insertSortedNat x l).Pairwise (· ≤ ·) := by
    intro x l hl
    induction l with
    | nil => simp [insertSortedNat]
    | cons b bs ih =>
      rcases List.pairwise_cons.mp hl with ⟨hb_all, hbs⟩
      unfold insertSortedNat
      split_ifs with hle
      · have hx : x ≤ b := Nat.le_of_ble_eq_true hle
        rw [List.pairwise_cons, List.pairwise_cons]
        refine ⟨fun y hy => ?_, hb_all, hbs⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hx
        · exact le_trans hx (hb_all y hy')
      · have hb : b ≤ x := by
          cases hble : Nat.ble x b
          · exact hBleFalse x b hble
          · exact False.elim (hle hble)
        rw [List.pairwise_cons]
        refine ⟨fun y hy => ?_, ih hbs⟩
        rcases (hInsertMem x y bs).mp hy with rfl | hy'
        · exact hb
        · exact hb_all y hy'
  have hSortSorted : ∀ l : List ℕ, (sortNatList l).Pairwise (· ≤ ·) := by
    intro l
    induction l with
    | nil => simp [sortNatList]
    | cons x xs ih => exact hInsertSorted x _ ih
  have hInsertCount : ∀ (x a : ℕ) (l : List ℕ),
      (insertSortedNat x l).count a = (x :: l).count a := by
    intro x a l
    induction l with
    | nil => rfl
    | cons b bs ih =>
      unfold insertSortedNat
      split_ifs
      · simp only [List.count_cons]
      · simp only [List.count_cons, ih]
        omega
  have hSortCount : ∀ (l : List ℕ) (a : ℕ), (sortNatList l).count a = l.count a := by
    intro l a
    induction l with
    | nil => rfl
    | cons x xs ih => simp only [sortNatList, hInsertCount, List.count_cons, ih]
  have hSortedEq : ∀ (l₁ l₂ : List ℕ),
      l₁.Pairwise (· ≤ ·) → l₂.Pairwise (· ≤ ·) →
      (∀ a : ℕ, l₁.count a = l₂.count a) → l₁ = l₂ := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ _ _ hcnt
      cases l₂ with
      | nil => rfl
      | cons b bs =>
        have := hcnt b
        simp at this
    | cons a as ih =>
      intro l₂ hl₁ hl₂ hcnt
      cases l₂ with
      | nil =>
        have := hcnt a
        simp at this
      | cons b bs =>
        rcases List.pairwise_cons.mp hl₁ with ⟨ha_le, has⟩
        rcases List.pairwise_cons.mp hl₂ with ⟨hb_le, hbs⟩
        have hab_eq : a = b := by
          have h1 : a ∈ b :: bs := List.count_pos_iff.mp (by rw [← hcnt a]; simp)
          have h2 : b ∈ a :: as := List.count_pos_iff.mp (by rw [hcnt b]; simp)
          have hab : b ≤ a := by
            rcases List.mem_cons.mp h1 with rfl | hmem
            · exact le_rfl
            · exact hb_le a hmem
          have hba : a ≤ b := by
            rcases List.mem_cons.mp h2 with rfl | hmem
            · exact le_rfl
            · exact ha_le b hmem
          omega
        subst hab_eq
        congr 1
        apply ih bs has hbs
        intro x
        have hx := hcnt x
        simp only [List.count_cons] at hx
        omega
  have hRangeMapSorted : ∀ n : ℕ, ((List.range n).map (fun k => k + 1)).Pairwise (· ≤ ·) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.pairwise_append]
      refine ⟨ih, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
      rcases List.mem_map.mp ha with ⟨k, hk, rfl⟩
      rw [List.mem_singleton.mp hb]
      have hk_lt : k < n := List.mem_range.mp hk
      omega
  have hRangeDupSorted : ∀ n : ℕ,
      ((List.range n).flatMap (fun k => [k + 1, k + 1])).Pairwise (· ≤ ·) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.pairwise_append]
      refine ⟨ih, by simp, fun a ha b hb => ?_⟩
      rcases List.mem_flatMap.mp ha with ⟨k, hk, hka⟩
      have hk_lt : k < n := List.mem_range.mp hk
      have ha_eq : a = k + 1 := by simp at hka; exact hka
      have hb_eq : b = n + 1 := by simp at hb; exact hb
      omega
  have hSingleDiag : isSingleKnotDiagramBool piccirilloDiagram = true := by
    have hSplitD2 : piccirilloDiagram =
        piccirilloDiagram.take 28 ++ piccirilloDiagram.drop 28 :=
      (List.take_append_drop 28 piccirilloDiagram).symm
    let Dq1 := piccirilloDiagram.take 14
    let Dq2 := (piccirilloDiagram.drop 14).take 14
    let Dq3 := (piccirilloDiagram.drop 28).take 14
    let Dq4 := piccirilloDiagram.drop 42
    have hSplitD4 : piccirilloDiagram = Dq1 ++ Dq2 ++ Dq3 ++ Dq4 := by decide
    let A₁ := diagramAllArcsFlat Dq1
    let A₂ := diagramAllArcsFlat Dq2
    let A₃ := diagramAllArcsFlat Dq3
    let A₄ := diagramAllArcsFlat Dq4
    let T₁ := (List.range 28).flatMap (fun k => [k + 1, k + 1])
    let T₂ := (List.range 27).flatMap (fun k => [28 + k + 1, 28 + k + 1])
    let T₃ := (List.range 28).flatMap (fun k => [55 + k + 1, 55 + k + 1])
    let T₄ := (List.range 27).flatMap (fun k => [83 + k + 1, 83 + k + 1])
    have hA_eq : diagramAllArcsFlat piccirilloDiagram = A₁ ++ A₂ ++ A₃ ++ A₄ := by
      unfold diagramAllArcsFlat
      conv_lhs => rw [hSplitD4]
      simp only [List.flatMap_append, A₁, A₂, A₃, A₄, diagramAllArcsFlat]
    have hRange55 : List.range 55 = List.range 28 ++ (List.range 27).map (28 + ·) :=
      @List.range_add 28 27
    have hRange110 : List.range 110 = List.range 55 ++ (List.range 55).map (55 + ·) :=
      @List.range_add 55 55
    have hT_eq : (List.range 110).flatMap (fun k => [k + 1, k + 1]) = T₁ ++ T₂ ++ T₃ ++ T₄ := by
      rw [hRange110, hRange55, List.map_append, List.map_map,
        List.flatMap_append, List.flatMap_append, List.flatMap_append,
        List.flatMap_map, List.flatMap_map, List.flatMap_map]
      dsimp only [T₁, T₂, T₃, T₄, Function.comp_def]
      simp only [List.append_assoc, ← Nat.add_assoc]
    have hBnd1 :
        (A₁.all (fun x => decide (x < 112)) &&
         A₂.all (fun x => decide (x < 112)) &&
         A₃.all (fun x => decide (x < 112)) &&
         A₄.all (fun x => decide (x < 112)) &&
         T₁.all (fun x => decide (x < 112)) &&
         T₂.all (fun x => decide (x < 112)) &&
         T₃.all (fun x => decide (x < 112)) &&
         T₄.all (fun x => decide (x < 112)) &&
         (List.range 112).all (fun a =>
           A₁.count a + A₂.count a + A₃.count a + A₄.count a ==
             T₁.count a + T₂.count a + T₃.count a + T₄.count a)) =
        true := by
      dsimp only [A₁, A₂, A₃, A₄, T₁, T₂, T₃, T₄, Dq1, Dq2, Dq3, Dq4]
      decide
    simp only [Bool.and_eq_true, and_assoc] at hBnd1
    rcases hBnd1 with ⟨hA1_lt, hA2_lt, hA3_lt, hA4_lt, hT1_lt, hT2_lt, hT3_lt, hT4_lt, hCnt112⟩
    have hSortArcs : sortNatList (diagramAllArcsFlat piccirilloDiagram) =
        (List.range (2 * piccirilloDiagram.length)).flatMap (fun k => [k + 1, k + 1]) := by
      rw [hDiagLen]
      change sortNatList (diagramAllArcsFlat piccirilloDiagram) =
        (List.range 110).flatMap (fun k => [k + 1, k + 1])
      apply hSortedEq _ _ (hSortSorted _) (hRangeDupSorted 110)
      intro a
      rw [hSortCount, hA_eq, hT_eq]
      simp only [List.count_append]
      by_cases ha : a < 112
      · have h := (List.all_eq_true.mp hCnt112) a (List.mem_range.mpr ha)
        have h' := beq_iff_eq.mp h
        omega
      · have not_mem_of_all : ∀ (L : List ℕ),
            (L.all (fun x => decide (x < 112))) = true → L.count a = 0 := by
          intro L hAll
          apply List.count_eq_zero_of_not_mem
          intro hmem
          have hlt : a < 112 :=
            of_decide_eq_true ((List.all_eq_true.mp hAll) a hmem)
          exact ha hlt
        rw [not_mem_of_all A₁ hA1_lt, not_mem_of_all A₂ hA2_lt,
          not_mem_of_all A₃ hA3_lt, not_mem_of_all A₄ hA4_lt,
          not_mem_of_all T₁ hT1_lt, not_mem_of_all T₂ hT2_lt,
          not_mem_of_all T₃ hT3_lt, not_mem_of_all T₄ hT4_lt]
    let B₁ := (piccirilloDiagram.take 28).flatMap (fun c => [c.1, crossingOverIn c])
    let B₂ := (piccirilloDiagram.drop 28).flatMap (fun c => [c.1, crossingOverIn c])
    let U₁ := (List.range 55).map (fun k => k + 1)
    let U₂ := (List.range 55).map (fun k => 55 + k + 1)
    have hB_eq : piccirilloDiagram.flatMap (fun c => [c.1, crossingOverIn c]) = B₁ ++ B₂ := by
      conv_lhs => rw [hSplitD2]
      exact List.flatMap_append
    have hU_eq : (List.range 110).map (fun k => k + 1) = U₁ ++ U₂ := by
      rw [hRange110, List.map_append, List.map_map]
      rfl
    have hBnd2 :
        (B₁.all (fun x => decide (x < 112)) &&
         B₂.all (fun x => decide (x < 112)) &&
         U₁.all (fun x => decide (x < 112)) &&
         U₂.all (fun x => decide (x < 112)) &&
         (List.range 112).all (fun a => B₁.count a + B₂.count a == U₁.count a + U₂.count a)) =
        true := by
      dsimp only [B₁, B₂, U₁, U₂]
      decide
    simp only [Bool.and_eq_true, and_assoc] at hBnd2
    rcases hBnd2 with ⟨hB1_lt, hB2_lt, hU1_lt, hU2_lt, hCntB112⟩
    have hSortIn : sortNatList (piccirilloDiagram.flatMap (fun c => [c.1, crossingOverIn c])) =
        (List.range (2 * piccirilloDiagram.length)).map (fun k => k + 1) := by
      rw [hDiagLen]
      change sortNatList (piccirilloDiagram.flatMap (fun c => [c.1, crossingOverIn c])) =
        (List.range 110).map (fun k => k + 1)
      apply hSortedEq _ _ (hSortSorted _) (hRangeMapSorted 110)
      intro a
      rw [hSortCount, hB_eq, hU_eq, List.count_append, List.count_append]
      by_cases ha : a < 112
      · have h := (List.all_eq_true.mp hCntB112) a (List.mem_range.mpr ha)
        exact beq_iff_eq.mp h
      · have not_mem_of_all : ∀ (L : List ℕ),
            (L.all (fun x => decide (x < 112))) = true → L.count a = 0 := by
          intro L hAll
          apply List.count_eq_zero_of_not_mem
          intro hmem
          have hlt : a < 112 :=
            of_decide_eq_true ((List.all_eq_true.mp hAll) a hmem)
          exact ha hlt
        rw [not_mem_of_all B₁ hB1_lt, not_mem_of_all B₂ hB2_lt,
          not_mem_of_all U₁ hU1_lt, not_mem_of_all U₂ hU2_lt]
    have hAll55 :
        (piccirilloDiagram.all (fun c =>
          (c.2.2.1 == (c.1 % 110) + 1) &&
          (crossingOverOut c == (crossingOverIn c % 110) + 1))) = true := by decide
    unfold isSingleKnotDiagramBool isWellFormedDiagramBool
    dsimp only
    rw [hSortArcs, hSortIn, hDiagLen]
    simp only [beq_self_eq_true, Bool.and_true]
    exact hAll55
  clear hBleFalse hInsertMem hInsertSorted hSortSorted hInsertCount hSortCount hSortedEq
    hRangeMapSorted hRangeDupSorted
  have hTauPeriod : ∀ (k m : ℤ), orthoPicTau (k + 110 * m) = orthoPicTau k + (m : ℝ) * 258 := by
    intro k m
    dsimp only [orthoPicTau]
    have hrew : k + 110 * m - 1 = (k - 1) + m * 110 := by ring
    rw [hrew, Int.add_mul_ediv_right _ m (by norm_num : (110 : ℤ) ≠ 0),
      Int.add_mul_emod_self_right]
    push_cast
    ring
  have hTauMonoBool :
      ((List.range 109).all (fun i =>
        decide (piccirilloTauFloor.getD i 0 < piccirilloTauFloor.getD (i + 1) 0))) = true := by
    decide
  have hTau109 : piccirilloTauFloor.getD 109 0 = 257 := by decide
  have hTau0 : piccirilloTauFloor.getD 0 0 = 2 := by decide
  have hTauStrictMono : StrictMono orthoPicTau := by
    apply strictMono_int_of_lt_succ
    intro k
    dsimp only [orthoPicTau]
    let n : ℤ := k - 1
    let q : ℤ := n / 110
    let rem : ℤ := n % 110
    have hrem0 : 0 ≤ rem := Int.emod_nonneg n (by norm_num)
    have hrem110 : rem < 110 := Int.emod_lt_of_pos n (by norm_num)
    have hn_eq : n = 110 * q + rem := (Int.mul_ediv_add_emod n 110).symm
    have hk1_sub : k + 1 - 1 = n + 1 := by dsimp [n]; ring
    rw [hk1_sub]
    by_cases hlt109 : rem < 109
    · have hn1 : n + 1 = (rem + 1) + q * 110 := by linarith
      have hdiv1 : (n + 1) / 110 = q := by
        rw [hn1, Int.add_mul_ediv_right _ q (by norm_num : (110 : ℤ) ≠ 0)]
        have : (rem + 1) / 110 = 0 := by omega
        omega
      have hmod1 : (n + 1) % 110 = rem + 1 := by
        rw [hn1, Int.add_mul_emod_self_right]
        omega
      have htonat : (rem + 1).toNat = rem.toNat + 1 := by omega
      have hi_lt : rem.toNat < 109 := by omega
      have hstep_nat : piccirilloTauFloor.getD rem.toNat 0 <
          piccirilloTauFloor.getD (rem.toNat + 1) 0 := by
        simpa only [decide_eq_true_eq] using
          (List.all_eq_true.mp hTauMonoBool) rem.toNat (List.mem_range.mpr hi_lt)
      have hstep_real : (piccirilloTauFloor.getD rem.toNat 0 : ℝ) <
          (piccirilloTauFloor.getD (rem.toNat + 1) 0 : ℝ) := by exact_mod_cast hstep_nat
      change (piccirilloTauFloor.getD rem.toNat 0 : ℝ) + 1 / 2 + (q : ℝ) * 258 <
        (piccirilloTauFloor.getD ((n + 1) % 110).toNat 0 : ℝ) + 1 / 2 +
          (((n + 1) / 110 : ℤ) : ℝ) * 258
      rw [hdiv1, hmod1, htonat]
      linarith
    · have hrem_eq : rem = 109 := by omega
      have hn1 : n + 1 = 0 + (q + 1) * 110 := by linarith
      have hdiv1 : (n + 1) / 110 = q + 1 := by
        rw [hn1, Int.add_mul_ediv_right _ (q + 1) (by norm_num : (110 : ℤ) ≠ 0)]
        norm_num
      have hmod1 : (n + 1) % 110 = 0 := by
        rw [hn1, Int.add_mul_emod_self_right]
        norm_num
      have htonat0 : rem.toNat = 109 := by omega
      change (piccirilloTauFloor.getD rem.toNat 0 : ℝ) + 1 / 2 + (q : ℝ) * 258 <
        (piccirilloTauFloor.getD ((n + 1) % 110).toNat 0 : ℝ) + 1 / 2 +
          (((n + 1) / 110 : ℤ) : ℝ) * 258
      rw [htonat0, hdiv1, hmod1]
      change (piccirilloTauFloor.getD 109 0 : ℝ) + 1 / 2 + (q : ℝ) * 258 <
        (piccirilloTauFloor.getD 0 0 : ℝ) + 1 / 2 + ((q + 1 : ℤ) : ℝ) * 258
      rw [hTau109, hTau0]
      push_cast
      linarith
  have hTauNotInt : ∀ k j : ℤ, orthoPicTau k ≠ (j : ℝ) := by
    intro k j heq
    dsimp only [orthoPicTau] at heq
    let N_int : ℤ :=
      (piccirilloTauFloor.getD (((k - 1) % 110).toNat) 0 : ℤ) + ((k - 1) / 110) * 258
    have h2 : ((2 * N_int + 1 : ℤ) : ℝ) = ((2 * j : ℤ) : ℝ) := by
      dsimp [N_int]; push_cast; linarith
    have h2_int : 2 * N_int + 1 = 2 * j := by exact_mod_cast h2
    omega
  have hTauRev : ∀ (m : ℤ) (i : ℕ), i < 110 →
      (piccirilloTauFloor.getD i 0 : ℝ) + 1 / 2 + (m : ℝ) * 258 =
        orthoPicTau (110 * m + (i : ℤ) + 1) := by
    intro m i hi
    dsimp only [orthoPicTau]
    have hrew : 110 * m + (i : ℤ) + 1 - 1 = (i : ℤ) + m * 110 := by ring
    have hdiv : ((i : ℤ) + m * 110) / 110 = m := by
      rw [Int.add_mul_ediv_right _ m (by norm_num : (110 : ℤ) ≠ 0)]
      have : (i : ℤ) / 110 = 0 := by omega
      omega
    have hmod : (((i : ℤ) + m * 110) % 110).toNat = i := by
      rw [Int.add_mul_emod_self_right]
      omega
    rw [hrew, hdiv, hmod]
  let checkCrossAt (chunks : List (List (ℤ × ℤ × ℤ))) (r : ℕ) : Bool :=
    let c := piccirilloDiagram.getD r (0, 0, 0, 0, false)
    let a_u := c.1
    let a_o := crossingOverIn c
    let k_u := piccirilloTauFloor.getD (a_u - 1) 0
    let k_o := piccirilloTauFloor.getD (a_o - 1) 0
    let k_u1 := (k_u + 1) % 258
    let k_o1 := (k_o + 1) % 258
    let p_u := (chunks.getD (k_u / 8) []).getD (k_u % 8) (0, 0, 0)
    let q_u := (chunks.getD (k_u1 / 8) []).getD (k_u1 % 8) (0, 0, 0)
    let p_o := (chunks.getD (k_o / 8) []).getD (k_o % 8) (0, 0, 0)
    let q_o := (chunks.getD (k_o1 / 8) []).getD (k_o1 % 8) (0, 0, 0)
    let detZ : ℤ := (q_o.1 - p_o.1) * (q_u.2.1 - p_u.2.1) - (q_o.2.1 - p_o.2.1) * (q_u.1 - p_u.1)
    decide (1 ≤ a_u) && decide (a_u ≤ 110) &&
    decide (1 ≤ a_o) && decide (a_o ≤ 110) &&
    decide (k_u < 258) && decide (k_o < 258) &&
    decide (p_u.1 + q_u.1 = p_o.1 + q_o.1) &&
    decide (p_u.2.1 + q_u.2.1 = p_o.2.1 + q_o.2.1) &&
    decide (p_u.2.2 = 0) && decide (q_u.2.2 = 0) &&
    decide (p_o.2.2 = 1) && decide (q_o.2.2 = 1) &&
    ((List.range 55).all (fun r' =>
      (r' == r) ||
      (let c' := piccirilloDiagram.getD r' (0, 0, 0, 0, false)
       let k_u' := piccirilloTauFloor.getD (c'.1 - 1) 0
       let k_u1' := (k_u' + 1) % 258
       let p_u' := (chunks.getD (k_u' / 8) []).getD (k_u' % 8) (0, 0, 0)
       let q_u' := (chunks.getD (k_u1' / 8) []).getD (k_u1' % 8) (0, 0, 0)
       decide (p_u.1 + q_u.1 ≠ p_u'.1 + q_u'.1 ∨ p_u.2.1 + q_u.2.1 ≠ p_u'.2.1 + q_u'.2.1)))) &&
    ((crossingIsPos c && decide (0 < detZ)) || (!crossingIsPos c && decide (detZ < 0)))
  have hCrossAll :
      (let chunks := peel8 32 piccirilloOrthoZ3
       (List.range 55).all (checkCrossAt chunks)) = true := by
    dsimp only [checkCrossAt, peel8, peel8Step]
    decide
  
  have hMaster2D : ∀ s t : ℝ,
      projXY (plCurve piccirilloOrthoVerts s) = projXY (plCurve piccirilloOrthoVerts t) →
      (∃ m : ℤ, s - t = (m : ℝ) * 258) ∨
      ((∃ ℓ₁ : ℤ, s = orthoPicTau ℓ₁) ∧
       (∃ ℓ₂ : ℤ, t = orthoPicTau ℓ₂) ∧
       projZ (plCurve piccirilloOrthoVerts s) ≠ projZ (plCurve piccirilloOrthoVerts t)) := by
    intro s t hXY
    obtain ⟨m₁, k₁, α₁, hk₁, hα₁0, hα₁1, hs_eq⟩ := hDecomp s
    obtain ⟨m₂, k₂, α₂, hk₂, hα₂0, hα₂1, ht_eq⟩ := hDecomp t
    have hs_pl : plCurve piccirilloOrthoVerts s =
        plCurve piccirilloOrthoVerts ((k₁ : ℝ) + α₁) := by
      rw [hs_eq]; exact hPeriod ((k₁ : ℝ) + α₁) m₁
    have ht_pl : plCurve piccirilloOrthoVerts t =
        plCurve piccirilloOrthoVerts ((k₂ : ℝ) + α₂) := by
      rw [ht_eq]; exact hPeriod ((k₂ : ℝ) + α₂) m₂
    rw [hs_pl, ht_pl, hEvalXY k₁ α₁ hk₁ hα₁0 hα₁1, hEvalXY k₂ α₂ hk₂ hα₂0 hα₂1] at hXY
    injection hXY with hx hy
    rcases hDoubleClass k₁ k₂ α₁ α₂ hk₁ hk₂ hα₁0 hα₁1 hα₂0 hα₂1 hx hy with
      ⟨hk_eq, hα_eq⟩ | ⟨hα₁_half, hα₂_half, ⟨i₁, hi₁, hki₁⟩, ⟨i₂, hi₂, hki₂⟩, hZNe⟩
    · left
      refine ⟨m₁ - m₂, ?_⟩
      rw [hs_eq, ht_eq, hk_eq, hα_eq]
      push_cast
      ring
    · right
      refine ⟨⟨110 * m₁ + (i₁ : ℤ) + 1, ?_⟩, ⟨110 * m₂ + (i₂ : ℤ) + 1, ?_⟩, ?_⟩
      · rw [hs_eq, ← hki₁, hα₁_half]
        exact hTauRev m₁ i₁ hi₁
      · rw [ht_eq, ← hki₂, hα₂_half]
        exact hTauRev m₂ i₂ hi₂
      · rw [hs_pl, ht_pl, hEvalZ k₁ α₁ hk₁ hα₁0 hα₁1, hEvalZ k₂ α₂ hk₂ hα₂0 hα₂1]
        exact hZNe
  have hNotRangeTau : ∀ (j : ℤ) (s : ℝ),
      s ∈ Set.Ioo (orthoPicTau j) (orthoPicTau (j + 1)) → ∀ ℓ : ℤ, s ≠ orthoPicTau ℓ := by
    intro j s hs ℓ heq
    by_cases hle : ℓ ≤ j
    · have := hTauStrictMono.monotone hle
      linarith [hs.1]
    · have hge : j + 1 ≤ ℓ := by omega
      have := hTauStrictMono.monotone hge
      linarith [hs.2]
  
  let P_pic : PLKnot := {
    vertices := piccirilloOrthoVerts
    three_le := by omega
  }
  have hSimp_pic : P_pic.IsSimple := by
    intro s t hs ht hEq
    change plCurve piccirilloOrthoVerts s = plCurve piccirilloOrthoVerts t at hEq
    have hs0 : 0 ≤ s := hs.1
    have hs1 : s < 258 := by simpa [P_pic, hVLen] using hs.2
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t < 258 := by simpa [P_pic, hVLen] using ht.2
    rcases hMaster2D s t (congrArg projXY hEq) with ⟨m, hm⟩ | ⟨_, _, hZNe⟩
    · have hm_lo : (-1 : ℝ) < (m : ℝ) := by linarith
      have hm_hi : (m : ℝ) < 1 := by linarith
      have hm_lo_z : (-1 : ℤ) < m := by exact_mod_cast hm_lo
      have hm_hi_z : m < 1 := by exact_mod_cast hm_hi
      have hm0 : m = 0 := by omega
      rw [hm0] at hm
      push_cast at hm
      linarith
    · exact False.elim (hZNe (congrArg projZ hEq))
  
  have hProjPoly : ProjectsPolygonalTo piccirilloOrthoVerts piccirilloDiagram := by
    refine ⟨by omega, hSingleDiag, ?_, ?_, orthoPicTau, hTauStrictMono, ?_, hTauNotInt, ?_, ?_, ?_⟩
    · intro k
      have hk : k.val < 258 := by omega
      have hk1V : (k.val + 1) % piccirilloOrthoVerts.length < piccirilloOrthoVerts.length :=
        Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)
      rw [hVert_eq _ hk1V, hVert_eq _ k.isLt]
      have hmod1 : (k.val + 1) % piccirilloOrthoVerts.length = (k.val + 1) % 258 :=
        congrArg ((k.val + 1) % ·) hVLen
      rw [hmod1]
      dsimp only [projXY]
      rw [hz3_0, hz3_1, hz3_0, hz3_1]
      intro hEqXY
      injection hEqXY with hx hy
      have hxZ : (piccirilloOrthoZ3.getD ((k.val + 1) % 258) (0, 0, 0)).1 =
          (piccirilloOrthoZ3.getD k.val (0, 0, 0)).1 := by exact_mod_cast hx
      have hyZ : (piccirilloOrthoZ3.getD ((k.val + 1) % 258) (0, 0, 0)).2.1 =
          (piccirilloOrthoZ3.getD k.val (0, 0, 0)).2.1 := by exact_mod_cast hy
      rcases hEdgeNe k.val hk with hne1 | hne2
      · exact hne1 hxZ.symm
      · exact hne2 hyZ.symm
    · intro j t hXY
      rcases hMaster2D (j : ℝ) t hXY with ⟨m, hm⟩ | ⟨⟨ℓ₁, hℓ₁⟩, _, _⟩
      · refine ⟨m, ?_⟩
        rw [hVLen]; push_cast; exact hm
      · exact False.elim (hTauNotInt ℓ₁ j hℓ₁.symm)
    · intro k
      rw [hDiagLen, hVLen]
      have h110 : ((2 * 55 : ℕ) : ℤ) = 110 * 1 := by norm_num
      rw [h110, hTauPeriod k 1]
      push_cast
      ring
    · intro j k s hs t ht hXY
      rcases hMaster2D s t hXY with ⟨m, hm⟩ | ⟨⟨ℓ₁, hℓ₁⟩, _, _⟩
      · refine ⟨m, ?_⟩
        rw [hVLen]; push_cast; exact hm
      · exact False.elim (hNotRangeTau j s hs ℓ₁ hℓ₁)
    · intro j k s hs hXY
      rcases hMaster2D s (orthoPicTau k) hXY with ⟨m, hm⟩ | ⟨⟨ℓ₁, hℓ₁⟩, _, _⟩
      · have hs_tau : s = orthoPicTau (k + 110 * m) := by
          rw [hTauPeriod k m]
          linarith
        exact hNotRangeTau j s hs (k + 110 * m) hs_tau
      · exact hNotRangeTau j s hs ℓ₁ hℓ₁
    · intro r
      have hr55 : r.val < 55 := by omega
      have hCrossAll' : ((List.range 55).all (checkCrossAt (peel8 32 piccirilloOrthoZ3))) = true :=
        hCrossAll
      have hcr := (List.all_eq_true.mp hCrossAll') r.val (List.mem_range.mpr hr55)
      dsimp only [checkCrossAt] at hcr
      rw [List.getD_eq_getElem _ _ r.isLt] at hcr
      simp only [Bool.and_eq_true, and_assoc] at hcr
      rcases hcr with ⟨hau1, hau110, hao1, hao110, hku, hko,
        hMidX, hMidY, hzu1, hzu2, hzo1, hzo2, hDistAll, hDetSign⟩
      simp only [decide_eq_true_eq]
        at hau1 hau110 hao1 hao110 hku hko hMidX hMidY hzu1 hzu2 hzo1 hzo2
      let c := piccirilloDiagram[r.val]'r.isLt
      let a_u := c.1
      let a_o := crossingOverIn c
      let k_u := piccirilloTauFloor.getD (a_u - 1) 0
      let k_o := piccirilloTauFloor.getD (a_o - 1) 0
      have hku1 : (k_u + 1) % 258 < 258 := Nat.mod_lt _ (by omega)
      have hko1 : (k_o + 1) % 258 < 258 := Nat.mod_lt _ (by omega)
      rw [hChunk8GetD k_u hku, hChunk8GetD _ hku1, hChunk8GetD k_o hko, hChunk8GetD _ hko1]
        at hMidX hMidY hDetSign
      rw [hChunk8GetD k_u hku] at hzu1
      rw [hChunk8GetD _ hku1] at hzu2
      rw [hChunk8GetD k_o hko] at hzo1
      rw [hChunk8GetD _ hko1] at hzo2
      rw [hChunk8GetD k_u hku, hChunk8GetD _ hku1] at hDistAll
      let p_u := piccirilloOrthoZ3.getD k_u (0, 0, 0)
      let q_u := piccirilloOrthoZ3.getD ((k_u + 1) % 258) (0, 0, 0)
      let p_o := piccirilloOrthoZ3.getD k_o (0, 0, 0)
      let q_o := piccirilloOrthoZ3.getD ((k_o + 1) % 258) (0, 0, 0)
      have hu_eq : orthoPicTau (a_u : ℤ) = (k_u : ℝ) + 1 / 2 := by
        have h := (hTauRev 0 (a_u - 1) (by dsimp only [a_u, c]; omega)).symm
        have ha : (110 * (0 : ℤ) + ((a_u - 1 : ℕ) : ℤ) + 1) = (a_u : ℤ) := by
          dsimp only [a_u, c]; omega
        rw [ha] at h
        simpa [k_u] using h
      have ho_eq : orthoPicTau (a_o : ℤ) = (k_o : ℝ) + 1 / 2 := by
        have h := (hTauRev 0 (a_o - 1) (by dsimp only [a_o, c]; omega)).symm
        have ha : (110 * (0 : ℤ) + ((a_o - 1 : ℕ) : ℤ) + 1) = (a_o : ℤ) := by
          dsimp only [a_o, c]; omega
        rw [ha] at h
        simpa [k_o] using h
      have hHalf0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
      have hHalf1 : (1 / 2 : ℝ) < 1 := by norm_num
      refine ⟨?_, ?_, ?_, ?_⟩
      · change projXY (plCurve piccirilloOrthoVerts (orthoPicTau (a_u : ℤ))) =
          projXY (plCurve piccirilloOrthoVerts (orthoPicTau (a_o : ℤ)))
        rw [hu_eq, ho_eq, hEvalXY k_u (1 / 2) hku hHalf0 hHalf1,
          hEvalXY k_o (1 / 2) hko hHalf0 hHalf1]
        have hMidXR : (p_u.1 : ℝ) + (q_u.1 : ℝ) = (p_o.1 : ℝ) + (q_o.1 : ℝ) := by
          exact_mod_cast hMidX
        have hMidYR : (p_u.2.1 : ℝ) + (q_u.2.1 : ℝ) = (p_o.2.1 : ℝ) + (q_o.2.1 : ℝ) := by
          exact_mod_cast hMidY
        dsimp only [p_u, q_u, p_o, q_o] at hMidXR hMidYR ⊢
        ext <;> linarith
      · change projZ (plCurve piccirilloOrthoVerts (orthoPicTau (a_u : ℤ))) <
          projZ (plCurve piccirilloOrthoVerts (orthoPicTau (a_o : ℤ)))
        rw [hu_eq, ho_eq, hEvalZ k_u (1 / 2) hku hHalf0 hHalf1,
          hEvalZ k_o (1 / 2) hko hHalf0 hHalf1]
        have hzu1R : (p_u.2.2 : ℝ) = 0 := by exact_mod_cast hzu1
        have hzu2R : (q_u.2.2 : ℝ) = 0 := by exact_mod_cast hzu2
        have hzo1R : (p_o.2.2 : ℝ) = 1 := by exact_mod_cast hzo1
        have hzo2R : (q_o.2.2 : ℝ) = 1 := by exact_mod_cast hzo2
        dsimp only [p_u, q_u, p_o, q_o] at hzu1R hzu2R hzo1R hzo2R ⊢
        linarith
      · intro r' hr'
        have hr'55 : r'.val < 55 := by omega
        have hcr' := (List.all_eq_true.mp hCrossAll') r'.val (List.mem_range.mpr hr'55)
        dsimp only [checkCrossAt] at hcr'
        rw [List.getD_eq_getElem _ _ r'.isLt] at hcr'
        simp only [Bool.and_eq_true, and_assoc] at hcr'
        rcases hcr' with ⟨hau1', hau110', _, _, hku', _, _, _, _, _, _, _, _, _⟩
        simp only [decide_eq_true_eq] at hau1' hau110' hku'
        let c' := piccirilloDiagram[r'.val]'r'.isLt
        let k_u' := piccirilloTauFloor.getD (c'.1 - 1) 0
        have hku1' : (k_u' + 1) % 258 < 258 := Nat.mod_lt _ (by omega)
        have hu'_eq : orthoPicTau (c'.1 : ℤ) = (k_u' : ℝ) + 1 / 2 := by
          have h := (hTauRev 0 (c'.1 - 1) (by dsimp only [c']; omega)).symm
          have ha : (110 * (0 : ℤ) + ((c'.1 - 1 : ℕ) : ℤ) + 1) = (c'.1 : ℤ) := by
            dsimp only [c']; omega
          rw [ha] at h
          simpa [k_u'] using h
        have hdist := (List.all_eq_true.mp hDistAll) r'.val (List.mem_range.mpr hr'55)
        rw [List.getD_eq_getElem _ _ r'.isLt] at hdist
        simp only [Bool.or_eq_true, beq_iff_eq] at hdist
        have hval_ne : r'.val ≠ r.val := fun heq => hr' (Fin.ext heq)
        have hne_sum_b := hdist.resolve_left hval_ne
        rw [hChunk8GetD k_u' hku', hChunk8GetD _ hku1', decide_eq_true_eq] at hne_sum_b
        change projXY (plCurve piccirilloOrthoVerts (orthoPicTau (a_u : ℤ))) ≠
          projXY (plCurve piccirilloOrthoVerts (orthoPicTau (c'.1 : ℤ)))
        rw [hu_eq, hu'_eq, hEvalXY k_u (1 / 2) hku hHalf0 hHalf1,
          hEvalXY k_u' (1 / 2) hku' hHalf0 hHalf1]
        intro hEqXY
        injection hEqXY with hx hy
        let p_u' := piccirilloOrthoZ3.getD k_u' (0, 0, 0)
        let q_u' := piccirilloOrthoZ3.getD ((k_u' + 1) % 258) (0, 0, 0)
        rcases hne_sum_b with hneX | hneY
        · apply hneX
          have hR : (p_u.1 : ℝ) + (q_u.1 : ℝ) = (p_u'.1 : ℝ) + (q_u'.1 : ℝ) := by
            dsimp only [p_u, q_u, p_u', q_u'] at hx ⊢
            linarith
          exact_mod_cast hR
        · apply hneY
          have hR : (p_u.2.1 : ℝ) + (q_u.2.1 : ℝ) = (p_u'.2.1 : ℝ) + (q_u'.2.1 : ℝ) := by
            dsimp only [p_u, q_u, p_u', q_u'] at hy ⊢
            linarith
          exact_mod_cast hR
      · change (let vo := deriv (projXY ∘ plCurve piccirilloOrthoVerts) (orthoPicTau (a_o : ℤ))
                let vu := deriv (projXY ∘ plCurve piccirilloOrthoVerts) (orthoPicTau (a_u : ℤ))
                let det := vo.1 * vu.2 - vo.2 * vu.1
                if crossingIsPos c then 0 < det else det < 0)
        rw [ho_eq, hu_eq, hDerivMid k_o hko, hDerivMid k_u hku]
        dsimp only
        let detZ : ℤ :=
          (q_o.1 - p_o.1) * (q_u.2.1 - p_u.2.1) - (q_o.2.1 - p_o.2.1) * (q_u.1 - p_u.1)
        have hdet_eq :
            ((q_o.1 : ℝ) - (p_o.1 : ℝ)) * ((q_u.2.1 : ℝ) - (p_u.2.1 : ℝ)) -
              ((q_o.2.1 : ℝ) - (p_o.2.1 : ℝ)) * ((q_u.1 : ℝ) - (p_u.1 : ℝ)) =
            (detZ : ℝ) := by
          dsimp only [detZ]; push_cast; ring
        dsimp only [p_u, q_u, p_o, q_o] at hdet_eq
        rw [hdet_eq]
        cases hpos : crossingIsPos c
        · rw [hpos] at hDetSign
          simp only [Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_or,
            Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hDetSign ⊢
          exact_mod_cast hDetSign
        · rw [hpos] at hDetSign
          simp only [Bool.true_and, Bool.not_true, Bool.false_and, Bool.or_false,
            ↓reduceIte, decide_eq_true_eq] at hDetSign ⊢
          exact_mod_cast hDetSign
  exact ⟨P_pic, rfl, hSimp_pic, hProjPoly⟩


theorem frame8_to_polygonal_piccirillo_chain (hAvoidIso : AvoidPLChainIsoProp)
    (B₈ G₈ : Knot) (hChk8 : IsFrame8Checkpoint B₈ G₈) :
    ∃ B_end G_end : Knot, ∃ b_end : ℤ, ∃ P_end P_pic : PLKnot, ∃ ε_end : ℝ,
      RBGAnnulusChain B₈ (-2) G₈ 0 B_end b_end G_end 0 ∧
      (∀ θ : ℝ, 4 ≤ ‖G_end.curve θ‖) ∧
      P_end.IsSimple ∧
      P_pic.IsSimple ∧
      ValidRoundingRadius P_end.vertices ε_end ∧
      G_end.curve = smoothCornerRound P_end.vertices ε_end ∧
      PLDeltaEquiv P_end P_pic ∧
      ProjectsPolygonalTo P_pic.vertices piccirilloDiagram :=
by
  have hChain_trans : ∀ {B₁ G₁ B₂ G₂ B₃ G₃ : Knot} {b₁ g₁ b₂ g₂ b₃ g₃ : ℤ},
      RBGAnnulusChain B₁ b₁ G₁ g₁ B₂ b₂ G₂ g₂ →
      RBGAnnulusChain B₂ b₂ G₂ g₂ B₃ b₃ G₃ g₃ →
      RBGAnnulusChain B₁ b₁ G₁ g₁ B₃ b₃ G₃ g₃ := by
    intro B₁ G₁ B₂ G₂ B₃ G₃ b₁ g₁ b₂ g₂ b₃ g₃ h₁ h₂
    induction h₁ with
    | refl => exact h₂
    | step _ _ _ _ _ _ _ _ _ _ _ _ hStep _ ih =>
        exact RBGAnnulusChain.step _ _ _ _ _ _ _ _ _ _ _ _ hStep (ih h₂)
  have hBand : GeneralBandSumStepProp := rbg_polygonal_band_sum_engine
  obtain ⟨B₁₀, G₁₀, hChk10, hChain1, hLk10⟩ :=
    frame8_slide2_and_swave_to_frame10 hAvoidIso hBand B₈ G₈ hChk8
  obtain ⟨B_high, G_high, P_high, P_g12, ε_end,
      hChain2, hSimp_high, hSimp_g12, hVerts_g12, hValid_high, hG_high_eq, hG_high_z,
      hDelta_high_g12⟩ :=
    frame10_five_slides_and_high_lift hAvoidIso hBand B₁₀ G₁₀ hChk10 hLk10
  obtain ⟨P_pic, hVerts_pic, hSimp_pic, hProjPoly⟩ := ortho_piccirillo_simple_and_projects
  have hDelta_g12_pic : PLDeltaEquiv P_g12 P_pic :=
    g12_clean_delta_equiv_ortho_piccirillo P_g12 P_pic hSimp_g12 hSimp_pic hVerts_g12 hVerts_pic
  have hBdd : BddAbove ((fun θ : ℝ => ‖G_high.curve θ‖) '' Set.Icc (0 : ℝ) (2 * Real.pi)) :=
    isCompact_Icc.bddAbove_image G_high.smooth.continuous.norm.continuousOn
  rcases hBdd with ⟨B₀, hB₀⟩
  let B_bound : ℝ := max B₀ 0
  have hNorm_le : ∀ θ : ℝ, ‖G_high.curve θ‖ ≤ B_bound := by
    intro θ
    have hp : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
    let k : ℤ := Int.floor (θ / (2 * Real.pi))
    let θ₀ : ℝ := θ - (k : ℝ) * (2 * Real.pi)
    have hPer : Function.Periodic G_high.curve (2 * Real.pi) := G_high.periodic
    have hEq : G_high.curve θ₀ = G_high.curve θ := hPer.sub_int_mul_eq k
    have hθ₀_mem : θ₀ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
      constructor
      · have hle : (k : ℝ) ≤ θ / (2 * Real.pi) := Int.floor_le _
        have hmul : (k : ℝ) * (2 * Real.pi) ≤ θ := (le_div_iff₀ hp).mp hle
        linarith
      · have hlt : θ / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
        have hmul : θ < ((k : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ hp).mp hlt
        linarith
    rw [← hEq]
    exact le_trans (hB₀ ⟨θ₀, hθ₀_mem, rfl⟩) (le_max_left B₀ 0)
  let C : ℝ := B_bound + 5
  let v_shift : R3 := BraidClosure.mkR3 C 0 0
  have hv0 : v_shift 0 = C := by simp [v_shift, BraidClosure.mkR3]
  have hv2 : v_shift 2 = 0 := by simp [v_shift, BraidClosure.mkR3]
  have hSmoothTrans : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition :=
    Real.smoothTransition.contDiff
  have hSmoothSymm : ContDiff ℝ (⊤ : ℕ∞) symmStep := by
    unfold symmStep
    exact ((hSmoothTrans.add contDiff_const).sub
      (hSmoothTrans.comp (contDiff_const.sub contDiff_id))).div_const 2
  have hSymm0 : symmStep 0 = 0 := by
    unfold symmStep
    rw [Real.smoothTransition.zero_of_nonpos (by norm_num),
      sub_zero, Real.smoothTransition.one_of_one_le (by norm_num)]
    norm_num
  have hSymm1 : symmStep 1 = 1 := by
    unfold symmStep
    rw [Real.smoothTransition.one_of_one_le (by norm_num),
      sub_self, Real.smoothTransition.zero_of_nonpos (by norm_num)]
    norm_num
  have hProj2_eq : ∀ x : R3, inscribedProjR3 2 x = x 2 := by
    intro x
    rfl
  have hSmoothShearScalar : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × R3 => symmStep p.1 * Real.smoothTransition (4 * p.2 2 - 2)) := by
    have hZ : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × R3 => p.2 2) :=
      (inscribedProjR3 2).contDiff.comp contDiff_snd
    exact (hSmoothSymm.comp contDiff_fst).mul
      (hSmoothTrans.comp ((contDiff_const.mul hZ).sub contDiff_const))
  let Ψ_shear : AmbientIsotopy := {
    H := fun t x => x + (symmStep t * Real.smoothTransition (4 * x 2 - 2)) • v_shift
    Hinv := fun t x => x - (symmStep t * Real.smoothTransition (4 * x 2 - 2)) • v_shift
    smooth := contDiff_snd.add (hSmoothShearScalar.smul contDiff_const)
    smooth_inv := contDiff_snd.sub (hSmoothShearScalar.smul contDiff_const)
    inv_left := by
      intro t x
      have hz : (x + (symmStep t * Real.smoothTransition (4 * x 2 - 2)) • v_shift) 2 = x 2 := by
        simp [hv2]
      rw [hz]
      exact add_sub_cancel_right _ _
    inv_right := by
      intro t x
      have hz : (x - (symmStep t * Real.smoothTransition (4 * x 2 - 2)) • v_shift) 2 = x 2 := by
        simp [hv2]
      rw [hz]
      exact sub_add_cancel _ _
    start := by
      funext x
      simp [hSymm0]
  }
  have hFix_torus : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ rbgTorus3, Ψ_shear.H t x = x := by
    intro t _ x hx
    have hx2 : x 2 ≤ 1 / 16 := (abs_le.mp hx.2.2).2
    have harg : 4 * x 2 - 2 ≤ 0 := by linarith
    change x + (symmStep t * Real.smoothTransition (4 * x 2 - 2)) • v_shift = x
    rw [Real.smoothTransition.zero_of_nonpos harg, mul_zero, zero_smul, add_zero]
  have hShear_high : ∀ x : R3, 3 / 4 ≤ x 2 → Ψ_shear.H 1 x = x + v_shift := by
    intro x hx
    have harg : 1 ≤ 4 * x 2 - 2 := by linarith
    change x + (symmStep 1 * Real.smoothTransition (4 * x 2 - 2)) • v_shift = x + v_shift
    rw [hSymm1, Real.smoothTransition.one_of_one_le harg, mul_one, one_smul]
  have hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) (Ψ_shear.H 1) :=
    Ψ_shear.smooth.comp (contDiff_const.prodMk contDiff_id)
  have hφ_inv_smooth : ContDiff ℝ (⊤ : ℕ∞) (Ψ_shear.Hinv 1) :=
    Ψ_shear.smooth_inv.comp (contDiff_const.prodMk contDiff_id)
  let B_end : Knot := {
    curve := fun θ => Ψ_shear.H 1 (B_high.curve θ)
    smooth := hφ_smooth.comp B_high.smooth
    periodic := by
      intro t
      rw [B_high.periodic t]
    injOn := by
      intro s hs t ht hst
      have hsub : B_high.curve s = B_high.curve t := by
        have h1 := congrArg (Ψ_shear.Hinv 1) hst
        rw [Ψ_shear.inv_left 1, Ψ_shear.inv_left 1] at h1
        exact h1
      exact B_high.injOn hs ht hsub
    immersion := by
      intro t h0
      let γ : ℝ → R3 := fun s => Ψ_shear.H 1 (B_high.curve s)
      have hγ_diff : DifferentiableAt ℝ γ t :=
        ((hφ_smooth.comp B_high.smooth).differentiable (by decide)).differentiableAt
      have hφ_inv_diff : DifferentiableAt ℝ (Ψ_shear.Hinv 1) (γ t) :=
        (hφ_inv_smooth.differentiable (by decide)).differentiableAt
      have hComp : HasDerivAt ((Ψ_shear.Hinv 1) ∘ γ)
          (fderiv ℝ (Ψ_shear.Hinv 1) (γ t) (deriv γ t)) t :=
        HasFDerivAt.comp_hasDerivAt t hφ_inv_diff.hasFDerivAt hγ_diff.hasDerivAt
      have hEqFn : (Ψ_shear.Hinv 1) ∘ γ = B_high.curve := by
        funext s
        exact Ψ_shear.inv_left 1 (B_high.curve s)
      rw [hEqFn] at hComp
      have hDerivB : deriv B_high.curve t = fderiv ℝ (Ψ_shear.Hinv 1) (γ t) (deriv γ t) :=
        hComp.deriv
      change deriv γ t = 0 at h0
      rw [h0, ContinuousLinearMap.map_zero] at hDerivB
      exact B_high.immersion t hDerivB
  }
  let G_end : Knot := {
    curve := fun θ => G_high.curve θ + v_shift
    smooth := G_high.smooth.add contDiff_const
    periodic := by
      intro t
      rw [G_high.periodic t]
    injOn := by
      intro s hs t ht hst
      exact G_high.injOn hs ht (add_right_cancel hst)
    immersion := by
      intro t
      change deriv (fun s => G_high.curve s + v_shift) t ≠ 0
      rw [deriv_add_const]
      exact G_high.immersion t
  }
  have hB_img : Ψ_shear.H 1 '' Set.range B_high.curve = Set.range B_end.curve :=
    (Set.range_comp (Ψ_shear.H 1) B_high.curve).symm
  have hG_img : Ψ_shear.H 1 '' Set.range G_high.curve = Set.range G_end.curve := by
    rw [← Set.range_comp]
    congr 1
    funext θ
    exact hShear_high (G_high.curve θ) (hG_high_z (G_high.curve θ) ⟨θ, rfl⟩)
  have hStep_shear : RBGAnnulusStep B_high 0 G_high 0 B_end 0 G_end 0 :=
    RBGAnnulusStep.isotopy B_high 0 G_high 0 B_end G_end Ψ_shear hFix_torus hB_img hG_img
  have hChain_total : RBGAnnulusChain B₈ (-2) G₈ 0 B_end 0 G_end 0 :=
    hChain_trans hChain1
      (hChain_trans hChain2
        (RBGAnnulusChain.step B_high 0 G_high 0 B_end 0 G_end 0 B_end 0 G_end 0
          hStep_shear (RBGAnnulusChain.refl B_end 0 G_end 0)))
  have hG_far : ∀ θ : ℝ, 4 ≤ ‖G_end.curve θ‖ := by
    intro θ
    have h0_le : |(G_high.curve θ) 0| ≤ ‖G_high.curve θ‖ :=
      PiLp.norm_apply_le (G_high.curve θ) 0
    have h0_lo : -B_bound ≤ (G_high.curve θ) 0 :=
      le_trans (neg_le_neg (le_trans h0_le (hNorm_le θ))) (neg_abs_le ((G_high.curve θ) 0))
    have hEnd0 : (G_end.curve θ) 0 = (G_high.curve θ) 0 + C := by
      change (G_high.curve θ + v_shift) 0 = (G_high.curve θ) 0 + C
      simp [hv0]
    have h5_le : 5 ≤ (G_end.curve θ) 0 := by
      rw [hEnd0]
      dsimp [C]
      linarith
    have hAbs_le : |(G_end.curve θ) 0| ≤ ‖G_end.curve θ‖ :=
      PiLp.norm_apply_le (G_end.curve θ) 0
    have hCoord_le : (G_end.curve θ) 0 ≤ |(G_end.curve θ) 0| := le_abs_self _
    linarith
  let A_shift : R3 →ᵃ[ℝ] R3 := {
    toFun := fun x => x + v_shift
    linear := LinearMap.id
    map_vadd' := fun p v => by
      simp [vadd_eq_add, add_assoc, add_left_comm]
  }
  have hA_apply : ∀ x : R3, A_shift x = x + v_shift := fun _ => rfl
  have hA_inj : Function.Injective A_shift := fun x y hxy => add_right_cancel hxy
  have hA_det : 0 < LinearMap.det A_shift.linear := by
    change 0 < LinearMap.det (LinearMap.id : R3 →ₗ[ℝ] R3)
    rw [LinearMap.det_id]
    exact zero_lt_one
  obtain ⟨P_end, hPend_verts, hSimp_end, hDelta_high_end⟩ :=
    pl_gl3_pos_affine_delta_equiv P_high hSimp_high A_shift hA_det
  have hV_ne : P_high.vertices.length ≠ 0 := by
    have h3 := P_high.three_le
    omega
  have hAffComb : ∀ (α : ℝ) (u w : R3),
      (1 - α) • (u + v_shift) + α • (w + v_shift) = ((1 - α) • u + α • w) + v_shift := by
    intro α u w
    rw [smul_add, smul_add, sub_smul, sub_smul, one_smul, one_smul]
    abel
  have hPlCurve_shift : ∀ t : ℝ,
      plCurve (P_high.vertices.map A_shift) t = A_shift (plCurve P_high.vertices t) := by
    intro t
    unfold plCurve
    simp only [List.length_map, hV_ne, ↓reduceDIte, List.getElem_map, hA_apply]
    exact hAffComb _ _ _
  have hCornerTri_shift : ∀ (k : Fin (P_high.vertices.map A_shift).length),
      cornerTri (P_high.vertices.map A_shift) ε_end k =
        A_shift '' cornerTri P_high.vertices ε_end ⟨k.val, by simpa using k.isLt⟩ := by
    intro k
    unfold cornerTri
    rw [AffineMap.image_convexHull]
    congr 1
    simp only [Set.image_insert_eq, Set.image_singleton, List.getElem_map, hPlCurve_shift]
  have hTruncSeg_shift : ∀ (j : Fin (P_high.vertices.map A_shift).length),
      truncSeg (P_high.vertices.map A_shift) ε_end j =
        A_shift '' truncSeg P_high.vertices ε_end ⟨j.val, by simpa using j.isLt⟩ := by
    intro j
    unfold truncSeg
    rw [image_segment ℝ A_shift, hPlCurve_shift, hPlCurve_shift]
  have hValid_end : ValidRoundingRadius P_end.vertices ε_end := by
    rw [hPend_verts]
    rcases hValid_high with ⟨hLen, hEpsPos, hEpsLe, hTriTri, hTriSeg⟩
    refine ⟨by simpa using hLen, hEpsPos, hEpsLe, ?_, ?_⟩
    · intro i j hij
      rw [hCornerTri_shift i, hCornerTri_shift j]
      apply Set.disjoint_image_of_injective hA_inj
      apply hTriTri
      intro heq
      apply hij
      exact Fin.ext (Fin.mk.inj heq)
    · intro k j hjk hmod
      rw [hCornerTri_shift k, hTruncSeg_shift j]
      apply Set.disjoint_image_of_injective hA_inj
      apply hTriSeg
      · exact hjk
      · simpa using hmod
  have hG_end_eq : G_end.curve = smoothCornerRound P_end.vertices ε_end := by
    funext θ
    change G_high.curve θ + v_shift = smoothCornerRound P_end.vertices ε_end θ
    rw [hG_high_eq, hPend_verts]
    unfold smoothCornerRound
    simp only [List.length_map, hV_ne, ↓reduceDIte, List.getElem_map, hA_apply,
      add_sub_add_right_eq_sub]
    abel
  have hDelta_end_pic : PLDeltaEquiv P_end P_pic :=
    ⟨hSimp_end, hSimp_pic,
      Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hDelta_high_end.2.2)
        (Relation.EqvGen.trans _ _ _ hDelta_high_g12.2.2 hDelta_g12_pic.2.2)⟩
  exact ⟨B_end, G_end, 0, P_end, P_pic, ε_end,
    hChain_total, hG_far, hSimp_end, hSimp_pic, hValid_end, hG_end_eq, hDelta_end_pic,
    hProjPoly⟩


theorem piccirillo_rbg_annulus_3d_realization : ∃ B_init G_init B_end G_end : Knot, ∃ b_end : ℤ,
      RepresentsDiagram B_init mirrorConwayDiagram ∧
      Disjoint (Set.range B_init.curve) rbgInitAvoid3 ∧
      IsStdMeridian G_init ∧
      RBGAnnulusChain B_init 0 G_init 0 B_end b_end G_end 0 ∧
      (∀ θ : ℝ, 4 ≤ ‖G_end.curve θ‖) ∧
      RepresentsDiagram G_end piccirilloDiagram :=
by
  have hChain_trans : ∀ {B₁ G₁ B₂ G₂ B₃ G₃ : Knot} {b₁ g₁ b₂ g₂ b₃ g₃ : ℤ},
      RBGAnnulusChain B₁ b₁ G₁ g₁ B₂ b₂ G₂ g₂ →
      RBGAnnulusChain B₂ b₂ G₂ g₂ B₃ b₃ G₃ g₃ →
      RBGAnnulusChain B₁ b₁ G₁ g₁ B₃ b₃ G₃ g₃ := by
    intro B₁ G₁ B₂ G₂ B₃ G₃ b₁ g₁ b₂ g₂ b₃ g₃ h₁ h₂
    induction h₁ with
    | refl => exact h₂
    | step _ _ _ _ _ _ _ _ _ _ _ _ hStep _ ih =>
        exact RBGAnnulusChain.step _ _ _ _ _ _ _ _ _ _ _ _ hStep (ih h₂)
  obtain ⟨B_init, G_init, B₈, G₈, hB_diag, hB_avoid, hG_merid, hChk8, hChain1⟩ :=
    conway_to_frame8_annulus_chain avoiding_pl_chain_ambient_isotopy
  obtain ⟨B_end, G_end, b_end, P_end, P_pic, ε_end,
      hChain2, hG_far, hSimp_end, hSimp_pic, hValid_end, hG_end_eq, hDelta, hProjPoly⟩ :=
    frame8_to_polygonal_piccirillo_chain avoiding_pl_chain_ambient_isotopy B₈ G₈ hChk8
  obtain ⟨ε_pic, K_pic, hValid_pic, hK_pic_eq, hProj_pic⟩ :=
    polygonal_projection_rounds_to_smooth_diagram P_pic piccirilloDiagram hSimp_pic hProjPoly
  obtain ⟨Φ_pic, hΦ_pic⟩ :=
    pl_delta_equiv_rounded_smooth_isotopic P_end P_pic hDelta ε_end ε_pic
      hValid_end hValid_pic G_end K_pic hG_end_eq hK_pic_eq
  exact ⟨B_init, G_init, B_end, G_end, b_end,
    hB_diag, hB_avoid, hG_merid,
    hChain_trans hChain1 hChain2,
    hG_far,
    ⟨Φ_pic, K_pic, hΦ_pic, hProj_pic⟩⟩


theorem conway_piccirillo_trace_sibling (C : Knot)
    (hC_diag : RepresentsDiagram C conwayDiagram)
    (hC_trace : ZeroTraceEmbedsInR4 C) :
    ∃ K' : Knot, RepresentsDiagram K' piccirilloDiagram ∧ ZeroTraceEmbedsInR4 K' :=
by
  rcases hC_diag with ⟨Φ₀, C₀, hΦ₀, hC₀_proj⟩
  have hC₀_trace : ZeroTraceEmbedsInR4 C₀ :=
    zero_trace_of_ambient_isotopy C C₀ ⟨Φ₀, hΦ₀⟩ hC_trace
  obtain ⟨B_init, G_init, B_end, G_end, b_end,
      hB_diag, hB_avoid, hG_merid, h_chain, hG_far, hG_end_diag⟩ :=
    piccirillo_rbg_annulus_3d_realization
  rcases hB_diag with ⟨Φ_B, B_planar, hΦ_B, hB_proj⟩
  obtain ⟨C_star, _, hC_star_trace, hΦ_mid⟩ :=
    conway_mirror_and_diagram_unique C₀ B_planar hC₀_proj hC₀_trace hB_proj
  have hB_planar_trace : ZeroTraceEmbedsInR4 B_planar :=
    zero_trace_of_ambient_isotopy C_star B_planar hΦ_mid hC_star_trace
  let Φ_B_inv : AmbientIsotopy := {
    H := Φ_B.Hinv
    Hinv := Φ_B.H
    smooth := Φ_B.smooth_inv
    smooth_inv := Φ_B.smooth
    inv_left := Φ_B.inv_right
    inv_right := Φ_B.inv_left
    start := by
      funext x
      calc Φ_B.Hinv 0 x = Φ_B.Hinv 0 (Φ_B.H 0 x) := by rw [Φ_B.start]; rfl
        _ = x := Φ_B.inv_left 0 x
  }
  have hΦ_B_inv : Φ_B_inv.H 1 '' Set.range B_planar.curve = Set.range B_init.curve := by
    change Φ_B.Hinv 1 '' Set.range B_planar.curve = Set.range B_init.curve
    rw [← hΦ_B, Set.image_image]
    simp only [Φ_B.inv_left 1, Set.image_id']
  have hB_trace : ZeroTraceEmbedsInR4 B_init :=
    zero_trace_of_ambient_isotopy B_planar B_init ⟨Φ_B_inv, hΦ_B_inv⟩ hB_planar_trace
  have hG_end_trace : ZeroTraceEmbedsInR4 G_end :=
    rbg_annulus_chain_to_zero_trace B_init G_init B_end G_end b_end
      hB_trace hB_avoid hG_merid h_chain hG_far
  exact ⟨G_end, hG_end_diag, hG_end_trace⟩

