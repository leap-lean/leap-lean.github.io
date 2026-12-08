import ChallengeDeps
import Mathlib
import Submission.Shared.Part05
import Submission.TraceSibling.Part03
import Submission.TraceSibling.Part04

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem normalized_mirror_pair_matched_14_cell_complex (hWind : WindingEngineSpec)
    (hTri : ∀ Q : List (ℝ × ℝ), IsSimplePoly2D Q →
      ∃ (ε : ℤ) (tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
        PolyTriangulationData Q ε tris)
    (P₁ P₂ : PLKnot)
    (hNorm₁ : IsNormalizedMirrorPolygon P₁)
    (hNorm₂ : IsNormalizedMirrorPolygon P₂)
    (R₁ : ℝ) (hR₁ : 0 < R₁)
    (hInHalf₁ : P₁.image ⊆ openCube3 (R₁ / 2)) :
    ∃ (R₂ : ℝ)
      (knotEdges3D : List ((R3 × R3) × (R3 × R3)))
      (skelEdges2D : List (((ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ))))
      (Q₁ Q₂ : Fin 14 → List (ℝ × ℝ)),
      0 < R₂ ∧
      (P₁.image = ⋃ e ∈ knotEdges3D, segment ℝ e.1.1 e.1.2) ∧
      (P₂.image = ⋃ e ∈ knotEdges3D, segment ℝ e.2.1 e.2.2) ∧
      (∀ e ∈ knotEdges3D,
        projZ e.1.1 = projZ e.2.1 ∧
        projZ e.1.2 = projZ e.2.2 ∧
        ((projXY e.1.1, projXY e.1.2), (projXY e.2.1, projXY e.2.2)) ∈ skelEdges2D) ∧
      (∀ e ∈ skelEdges2D, e.1.1 ≠ e.1.2 ∧ e.2.1 ≠ e.2.2) ∧
      (∀ e ∈ skelEdges2D,
        ∃ f : Fin 14, ∃ i : Fin (Q₁ f).length, ∃ hlen : (Q₁ f).length = (Q₂ f).length,
          let i1 := (i.val + 1) % (Q₁ f).length
          let a₁ := (Q₁ f)[i.val]'i.isLt
          let b₁ := (Q₁ f)[i1]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
          let a₂ := (Q₂ f)[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen)
          let b₂ := (Q₂ f)[i1]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen)
          e = ((a₁, b₁), (a₂, b₂)) ∨ e = ((b₁, a₁), (b₂, a₂))) ∧
      (∀ e₁ ∈ skelEdges2D, ∀ e₂ ∈ skelEdges2D,
        (e₁.1.1 = e₂.1.1 ↔ e₁.2.1 = e₂.2.1) ∧
        (e₁.1.1 = e₂.1.2 ↔ e₁.2.1 = e₂.2.2) ∧
        (e₁.1.2 = e₂.1.1 ↔ e₁.2.2 = e₂.2.1) ∧
        (e₁.1.2 = e₂.1.2 ↔ e₁.2.2 = e₂.2.2)) ∧
      (∀ e₁ ∈ skelEdges2D, ∀ e₂ ∈ skelEdges2D, ∀ p ∈ openSegment ℝ e₁.1.1 e₁.1.2,
        p ∉ ({e₂.1.1, e₂.1.2} : Set (ℝ × ℝ)) ∧
        (p ∈ openSegment ℝ e₂.1.1 e₂.1.2 →
          (e₁ = e₂ ∨ (e₁.1 = (e₂.1.2, e₂.1.1) ∧ e₁.2 = (e₂.2.2, e₂.2.1))))) ∧
      (∀ e₁ ∈ skelEdges2D, ∀ e₂ ∈ skelEdges2D, ∀ p ∈ openSegment ℝ e₁.2.1 e₁.2.2,
        p ∉ ({e₂.2.1, e₂.2.2} : Set (ℝ × ℝ)) ∧
        (p ∈ openSegment ℝ e₂.2.1 e₂.2.2 →
          (e₁ = e₂ ∨ (e₁.1 = (e₂.1.2, e₂.1.1) ∧ e₁.2 = (e₂.2.2, e₂.2.1))))) ∧
      (∀ f : Fin 14,
        ∃ hlen : (Q₁ f).length = (Q₂ f).length,
          (∀ p ∈ Q₁ f, p ∈ closedSquare2 R₁) ∧
          (∀ p ∈ Q₂ f, p ∈ closedSquare2 R₂) ∧
          IsSimplePoly2D (Q₁ f) ∧
          IsSimplePoly2D (Q₂ f) ∧
          (∃ x₁ ∉ polyEdgeSet2D (Q₁ f), wRay (Q₁ f) x₁ = 1) ∧
          (∃ x₂ ∉ polyEdgeSet2D (Q₂ f), wRay (Q₂ f) x₂ = 1) ∧
          ∀ i : Fin (Q₁ f).length,
            let i1 := (i.val + 1) % (Q₁ f).length
            let a₁ := (Q₁ f)[i.val]'i.isLt
            let b₁ := (Q₁ f)[i1]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
            let a₂ := (Q₂ f)[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen)
            let b₂ := (Q₂ f)[i1]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen)
            (((a₁, b₁), (a₂, b₂)) ∈ skelEdges2D ∨ ((b₁, a₁), (b₂, a₂)) ∈ skelEdges2D)) ∧
      (∀ (tris₁ : Fin 14 → List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
        (∀ f : Fin 14, PolyTriangulationData (Q₁ f) 1 (tris₁ f)) →
        (⋃ f : Fin 14, ⋃ t ∈ tris₁ f, triHull2D t) = closedSquare2 R₁ ∧
        ∀ f g : Fin 14, f ≠ g →
          (⋃ t ∈ tris₁ f, triHull2D t) ∩ (⋃ t ∈ tris₁ g, triHull2D t) ⊆
            polyEdgeSet2D (Q₁ f) ∩ polyEdgeSet2D (Q₁ g)) ∧
      (∀ (tris₂ : Fin 14 → List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
        (∀ f : Fin 14, PolyTriangulationData (Q₂ f) 1 (tris₂ f)) →
        (⋃ f : Fin 14, ⋃ t ∈ tris₂ f, triHull2D t) = closedSquare2 R₂ ∧
        ∀ f g : Fin 14, f ≠ g →
          (⋃ t ∈ tris₂ f, triHull2D t) ∩ (⋃ t ∈ tris₂ g, triHull2D t) ⊆
            polyEdgeSet2D (Q₂ f) ∩ polyEdgeSet2D (Q₂ g)) :=
by
  rcases hNorm₁ with ⟨hSimpP₁, hNP₁, τ₁, k_ray₁, η_ray₁, hRest₁⟩
  have hData₁ : NormalizedMirrorData P₁ τ₁ k_ray₁ η_ray₁ := ⟨hSimpP₁, hNP₁, hRest₁⟩
  rcases hNorm₂ with ⟨hSimpP₂, hNP₂, τ₂, k_ray₂, η_ray₂, hRest₂⟩
  have hData₂ : NormalizedMirrorData P₂ τ₂ k_ray₂ η_ray₂ := ⟨hSimpP₂, hNP₂, hRest₂⟩
  let S₂ : ℝ := (P₂.vertices.map (fun v : R3 => ‖v‖)).sum
  let R₂ : ℝ := 2 * (S₂ + 1)
  have hListNonneg₂ : ∀ x ∈ P₂.vertices.map (fun v : R3 => ‖v‖), (0 : ℝ) ≤ x := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨v, _, rfl⟩
    exact norm_nonneg v
  have hS₂_nonneg : 0 ≤ S₂ := List.sum_nonneg hListNonneg₂
  have hR₂ : 0 < R₂ := by dsimp only [R₂]; linarith
  have hInHalf₂ : P₂.image ⊆ openCube3 (R₂ / 2) := by
    rintro y ⟨t, ht, rfl⟩
    have hn3 : 3 ≤ P₂.vertices.length := P₂.three_le
    have hn_ne : P₂.vertices.length ≠ 0 := by omega
    have hn_pos : 0 < P₂.vertices.length := by omega
    have hn_rpos : (0 : ℝ) < (P₂.vertices.length : ℝ) := Nat.cast_pos.mpr hn_pos
    rcases ht with ⟨ht0, htn⟩
    have hdiv_nonneg : 0 ≤ t / (P₂.vertices.length : ℝ) := div_nonneg ht0 (le_of_lt hn_rpos)
    have hdiv_lt_one : t / (P₂.vertices.length : ℝ) < 1 := (div_lt_one hn_rpos).mpr htn
    have hfloor_div : Int.floor (t / (P₂.vertices.length : ℝ)) = 0 := by
      rw [Int.floor_eq_iff]
      norm_num
      exact ⟨hdiv_nonneg, hdiv_lt_one⟩
    let s : ℝ := t - (P₂.vertices.length : ℝ) * (Int.floor (t / (P₂.vertices.length : ℝ)) : ℝ)
    have hs_eq : s = t := by
      dsimp only [s]
      rw [hfloor_div]
      ring
    have hs0 : 0 ≤ s := by linarith
    let k : ℕ := (Int.floor s).toNat
    have hfloor_s_nonneg : 0 ≤ Int.floor s := Int.floor_nonneg.mpr hs0
    have hk_int : (k : ℤ) = Int.floor s := Int.toNat_of_nonneg hfloor_s_nonneg
    have hk_real : (k : ℝ) = (Int.floor s : ℝ) := by exact_mod_cast hk_int
    let α : ℝ := s - (k : ℝ)
    have hα0 : 0 ≤ α := by
      dsimp only [α]
      rw [hk_real]
      linarith [Int.floor_le s]
    have hα1 : α < 1 := by
      dsimp only [α]
      rw [hk_real]
      linarith [Int.lt_floor_add_one s]
    have h1α0 : 0 ≤ 1 - α := by linarith
    let v₀ : R3 := P₂.vertices[k % P₂.vertices.length]'(Nat.mod_lt _ hn_pos)
    let v₁ : R3 := P₂.vertices[(k + 1) % P₂.vertices.length]'(Nat.mod_lt _ hn_pos)
    have hcurve_eq : plCurve P₂.vertices t = (1 - α) • v₀ + α • v₁ := by
      simp only [plCurve, hn_ne, ↓reduceDIte]
      rfl
    have hv₀_le : ‖v₀‖ ≤ S₂ :=
      List.single_le_sum hListNonneg₂ ‖v₀‖ (List.mem_map.mpr ⟨v₀, List.getElem_mem _, rfl⟩)
    have hv₁_le : ‖v₁‖ ≤ S₂ :=
      List.single_le_sum hListNonneg₂ ‖v₁‖ (List.mem_map.mpr ⟨v₁, List.getElem_mem _, rfl⟩)
    have hnorm_lt : ‖plCurve P₂.vertices t‖ < R₂ / 2 := by
      rw [hcurve_eq]
      have htri : ‖(1 - α) • v₀ + α • v₁‖ ≤ (1 - α) * ‖v₀‖ + α * ‖v₁‖ := by
        calc ‖(1 - α) • v₀ + α • v₁‖
            ≤ ‖(1 - α) • v₀‖ + ‖α • v₁‖ := norm_add_le _ _
          _ = ‖1 - α‖ * ‖v₀‖ + ‖α‖ * ‖v₁‖ := by rw [norm_smul, norm_smul]
          _ = (1 - α) * ‖v₀‖ + α * ‖v₁‖ := by
              rw [Real.norm_of_nonneg h1α0, Real.norm_of_nonneg hα0]
      have hcomb : (1 - α) * ‖v₀‖ + α * ‖v₁‖ ≤ S₂ := by
        calc (1 - α) * ‖v₀‖ + α * ‖v₁‖
            ≤ (1 - α) * S₂ + α * S₂ :=
              add_le_add (mul_le_mul_of_nonneg_left hv₀_le h1α0)
                (mul_le_mul_of_nonneg_left hv₁_le hα0)
          _ = S₂ := by ring
      dsimp only [R₂]
      linarith
    intro i
    have hcoord : |plCurve P₂.vertices t i| ≤ ‖plCurve P₂.vertices t‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (plCurve P₂.vertices t) i
    exact lt_of_le_of_lt hcoord hnorm_lt
  let tc : TargetCounts :=
    ((max (baseZ0CountsArc2 τ₁ k_ray₁).1 (baseZ0CountsArc2 τ₂ k_ray₂).1,
      max (baseZ0CountsArc2 τ₁ k_ray₁).2 (baseZ0CountsArc2 τ₂ k_ray₂).2),
     fun idx => max (baseZ0CountStd τ₁ (idx.val + 1)) (baseZ0CountStd τ₂ (idx.val + 1)))
  have hPosTc : ValidPosTarget tc := by
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [tc, baseZ0CountsArc2]; omega
    · dsimp only [tc, baseZ0CountsArc2]; omega
    · intro idx; dsimp only [tc, baseZ0CountStd]; omega
  have hValidTc₁ : ValidTargetFor τ₁ k_ray₁ tc :=
    ⟨hPosTc, Nat.le_max_left _ _, Nat.le_max_left _ _, fun _ => Nat.le_max_left _ _⟩
  have hValidTc₂ : ValidTargetFor τ₂ k_ray₂ tc :=
    ⟨hPosTc, Nat.le_max_right _ _, Nat.le_max_right _ _, fun _ => Nat.le_max_right _ _⟩
  obtain ⟨hComb, hWindSum⟩ := combinatorial_14_cell_incidence tc hPosTc
  obtain ⟨hEta₁, hImg₁, hLenZ₁, hLenK₁, hKnot₁, hSqV₁, hInj₁, hOpen₁, hArc₁, hSimp₁⟩ :=
    single_normalized_polygon_arc_and_skel_geometry P₁ τ₁ k_ray₁ η_ray₁ R₁ tc
      hData₁ hR₁ hInHalf₁ hValidTc₁ hComb
  obtain ⟨hEta₂, hImg₂, hLenZ₂, hLenK₂, hKnot₂, hSqV₂, hInj₂, hOpen₂, hArc₂, hSimp₂⟩ :=
    single_normalized_polygon_arc_and_skel_geometry P₂ τ₂ k_ray₂ η_ray₂ R₂ tc
      hData₂ hR₂ hInHalf₂ hValidTc₂ hComb
  let ev₁ := evalSkelVert P₁ τ₁ k_ray₁ η_ray₁ R₁ tc
  let ev₂ := evalSkelVert P₂ τ₂ k_ray₂ η_ray₂ R₂ tc
  let Q₁ : Fin 14 → List (ℝ × ℝ) := singleFacePoly2D P₁ τ₁ k_ray₁ η_ray₁ R₁ tc
  let Q₂ : Fin 14 → List (ℝ × ℝ) := singleFacePoly2D P₂ τ₂ k_ray₂ η_ray₂ R₂ tc
  rcases hComb with ⟨hEdgeValid, hEdgeUniq, hPolyComb, hEdgeInPoly⟩
  have hCombFull : CombinatorialCellSpec tc := ⟨hEdgeValid, hEdgeUniq, hPolyComb, hEdgeInPoly⟩
  have hSq₁ : ∀ f : Fin 14, ∀ p ∈ Q₁ f, p ∈ closedSquare2 R₁ := by
    intro f p hp
    rcases List.mem_map.mp hp with ⟨v, hv, rfl⟩
    exact hSqV₁ v ((hPolyComb f).2.2.1 v hv)
  have hSq₂ : ∀ f : Fin 14, ∀ p ∈ Q₂ f, p ∈ closedSquare2 R₂ := by
    intro f p hp
    rcases List.mem_map.mp hp with ⟨v, hv, rfl⟩
    exact hSqV₂ v ((hPolyComb f).2.2.1 v hv)
  have hPosWind₁ :=
    single_normalized_polygon_positive_winding P₁ τ₁ k_ray₁ η_ray₁ R₁ tc
      hWind hData₁ hR₁ hInHalf₁ hValidTc₁ hCombFull hSimp₁ hSq₁ hArc₁
  have hPosWind₂ :=
    single_normalized_polygon_positive_winding P₂ τ₂ k_ray₂ η_ray₂ R₂ tc
      hWind hData₂ hR₂ hInHalf₂ hValidTc₂ hCombFull hSimp₂ hSq₂ hArc₂
  let edges3D₁ := singleKnotEdges3D P₁ τ₁ k_ray₁ η_ray₁ tc
  let edges3D₂ := singleKnotEdges3D P₂ τ₂ k_ray₂ η_ray₂ tc
  have hLen12 : edges3D₁.length = edges3D₂.length := hLenZ₁.trans hLenZ₂.symm
  let knotEdges3D : List ((R3 × R3) × (R3 × R3)) :=
    (List.finRange edges3D₁.length).map (fun i =>
      (edges3D₁[i.val]'i.isLt, edges3D₂[i.val]'(hLen12 ▸ i.isLt)))
  let skelEdges2D : List (((ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ))) :=
    (skelEdgeIDs tc).map (fun uv => ((ev₁ uv.1, ev₁ uv.2), (ev₂ uv.1, ev₂ uv.2)))
  have hValEquiv : ∀ u v : SkelVert, ValidSkelVert tc u → ValidSkelVert tc v →
      (ev₁ u = ev₁ v ↔ ev₂ u = ev₂ v) := by
    intro u v hu hv
    constructor
    · intro h1
      exact congrArg ev₂ (hInj₁ u v hu hv h1)
    · intro h2
      exact congrArg ev₁ (hInj₂ u v hu hv h2)
  refine ⟨R₂, knotEdges3D, skelEdges2D, Q₁, Q₂, hR₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · 
    rw [hImg₁]
    ext x
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨e₁, he₁, hx⟩
      rcases List.mem_iff_getElem.mp he₁ with ⟨idx, hidx, rfl⟩
      refine ⟨(edges3D₁[idx]'hidx, edges3D₂[idx]'(hLen12 ▸ hidx)), ?_, hx⟩
      exact List.mem_map.mpr ⟨⟨idx, hidx⟩, List.mem_finRange _, rfl⟩
    · rintro ⟨e, he, hx⟩
      rcases List.mem_map.mp he with ⟨i, _, rfl⟩
      exact ⟨edges3D₁[i.val]'i.isLt, List.getElem_mem _, hx⟩
  · 
    rw [hImg₂]
    ext x
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨e₂, he₂, hx⟩
      rcases List.mem_iff_getElem.mp he₂ with ⟨idx, hidx₂, rfl⟩
      have hidx₁ : idx < edges3D₁.length := hLen12.symm ▸ hidx₂
      refine ⟨(edges3D₁[idx]'hidx₁, edges3D₂[idx]'hidx₂), ?_, hx⟩
      exact List.mem_map.mpr ⟨⟨idx, hidx₁⟩, List.mem_finRange _, rfl⟩
    · rintro ⟨e, he, hx⟩
      rcases List.mem_map.mp he with ⟨i, _, rfl⟩
      exact ⟨edges3D₂[i.val]'(hLen12 ▸ i.isLt), List.getElem_mem _, hx⟩
  · 
    intro e he
    rcases List.mem_map.mp he with ⟨i, _, rfl⟩
    have hiZ : i.val < (allKnotSegZPairs tc).length := hLenZ₁ ▸ i.isLt
    have hiK : i.val < (skelKnotEdgeIDs tc).length := hLenK₁ ▸ i.isLt
    have hi2 : i.val < edges3D₂.length := hLen12 ▸ i.isLt
    obtain ⟨hz11, hz12, hxy11, hxy12⟩ := hKnot₁ i.val i.isLt hiZ hiK
    obtain ⟨hz21, hz22, hxy21, hxy22⟩ := hKnot₂ i.val hi2 hiZ hiK
    refine ⟨hz11.trans hz21.symm, hz12.trans hz22.symm, ?_⟩
    dsimp only
    rw [hxy11, hxy12, hxy21, hxy22]
    have huv_mem : (skelKnotEdgeIDs tc)[i.val]'hiK ∈ skelEdgeIDs tc :=
      List.mem_append_left _ (List.getElem_mem _)
    exact List.mem_map_of_mem huv_mem
  · 
    intro e he
    rcases List.mem_map.mp he with ⟨uv, huv, rfl⟩
    obtain ⟨hvu, hvv, hne⟩ := hEdgeValid uv huv
    exact ⟨fun h1 => hne (hInj₁ uv.1 uv.2 hvu hvv h1),
           fun h2 => hne (hInj₂ uv.1 uv.2 hvu hvv h2)⟩
  · 
    intro e he
    rcases List.mem_map.mp he with ⟨uv, huv, rfl⟩
    obtain ⟨f, i, hor⟩ := hEdgeInPoly uv huv
    have hlenQ₁ : (Q₁ f).length = (polyVertIDs tc f).length := List.length_map _
    have hlenQ₂ : (Q₂ f).length = (polyVertIDs tc f).length := List.length_map _
    have hlen : (Q₁ f).length = (Q₂ f).length := hlenQ₁.trans hlenQ₂.symm
    let iQ : Fin (Q₁ f).length := ⟨i.val, hlenQ₁.symm ▸ i.isLt⟩
    refine ⟨f, iQ, hlen, ?_⟩
    have ha₁ : (Q₁ f)[iQ.val]'iQ.isLt = ev₁ ((polyVertIDs tc f)[i.val]'i.isLt) := by
      simp [Q₁, singleFacePoly2D, iQ, ev₁]
    have hb₁ : (Q₁ f)[(iQ.val + 1) % (Q₁ f).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt iQ.isLt)) =
        ev₁ ((polyVertIDs tc f)[(i.val + 1) % (polyVertIDs tc f).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) := by
      simp [Q₁, singleFacePoly2D, iQ, ev₁]
    have ha₂ : (Q₂ f)[iQ.val]'(Nat.lt_of_lt_of_eq iQ.isLt hlen) =
        ev₂ ((polyVertIDs tc f)[i.val]'i.isLt) := by
      simp [Q₂, singleFacePoly2D, iQ, ev₂]
    have hb₂ : (Q₂ f)[(iQ.val + 1) % (Q₁ f).length]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt iQ.isLt)) hlen) =
        ev₂ ((polyVertIDs tc f)[(i.val + 1) % (polyVertIDs tc f).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) := by
      simp [Q₁, Q₂, singleFacePoly2D, iQ, ev₂]
    dsimp only
    rw [ha₁, hb₁, ha₂, hb₂]
    rcases hor with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · 
    intro e₁ he₁ e₂ he₂
    rcases List.mem_map.mp he₁ with ⟨uv₁, huv₁, rfl⟩
    rcases List.mem_map.mp he₂ with ⟨uv₂, huv₂, rfl⟩
    obtain ⟨hu₁, hv₁, _⟩ := hEdgeValid uv₁ huv₁
    obtain ⟨hu₂, hv₂, _⟩ := hEdgeValid uv₂ huv₂
    exact ⟨hValEquiv uv₁.1 uv₂.1 hu₁ hu₂,
           hValEquiv uv₁.1 uv₂.2 hu₁ hv₂,
           hValEquiv uv₁.2 uv₂.1 hv₁ hu₂,
           hValEquiv uv₁.2 uv₂.2 hv₁ hv₂⟩
  · 
    intro e₁ he₁ e₂ he₂ p hp
    rcases List.mem_iff_getElem.mp he₁ with ⟨idx₁, hidx₁, rfl⟩
    rcases List.mem_iff_getElem.mp he₂ with ⟨idx₂, hidx₂, rfl⟩
    have hk₁_lt : idx₁ < (skelEdgeIDs tc).length := by simpa [skelEdges2D] using hidx₁
    have hk₂_lt : idx₂ < (skelEdgeIDs tc).length := by simpa [skelEdges2D] using hidx₂
    let k₁ : Fin (skelEdgeIDs tc).length := ⟨idx₁, hk₁_lt⟩
    let k₂ : Fin (skelEdgeIDs tc).length := ⟨idx₂, hk₂_lt⟩
    have hget₁ : skelEdges2D[idx₁]'hidx₁ =
        ((ev₁ ((skelEdgeIDs tc)[k₁.val]'k₁.isLt).1, ev₁ ((skelEdgeIDs tc)[k₁.val]'k₁.isLt).2),
         (ev₂ ((skelEdgeIDs tc)[k₁.val]'k₁.isLt).1, ev₂ ((skelEdgeIDs tc)[k₁.val]'k₁.isLt).2)) := by
      simp [skelEdges2D, k₁]
    have hget₂ : skelEdges2D[idx₂]'hidx₂ =
        ((ev₁ ((skelEdgeIDs tc)[k₂.val]'k₂.isLt).1, ev₁ ((skelEdgeIDs tc)[k₂.val]'k₂.isLt).2),
         (ev₂ ((skelEdgeIDs tc)[k₂.val]'k₂.isLt).1, ev₂ ((skelEdgeIDs tc)[k₂.val]'k₂.isLt).2)) := by
      simp [skelEdges2D, k₂]
    rw [hget₁] at hp
    obtain ⟨hNotEnd, hOv⟩ := hOpen₁ k₁ k₂ p hp
    rw [hget₁, hget₂]
    refine ⟨hNotEnd, fun hp₂ => ?_⟩
    have hk_eq : idx₁ = idx₂ := congrArg Fin.val (hOv hp₂)
    subst hk_eq
    exact Or.inl rfl
  · 
    intro e₁ he₁ e₂ he₂ p hp
    rcases List.mem_iff_getElem.mp he₁ with ⟨idx₁, hidx₁, rfl⟩
    rcases List.mem_iff_getElem.mp he₂ with ⟨idx₂, hidx₂, rfl⟩
    have hk₁_lt : idx₁ < (skelEdgeIDs tc).length := by simpa [skelEdges2D] using hidx₁
    have hk₂_lt : idx₂ < (skelEdgeIDs tc).length := by simpa [skelEdges2D] using hidx₂
    let k₁ : Fin (skelEdgeIDs tc).length := ⟨idx₁, hk₁_lt⟩
    let k₂ : Fin (skelEdgeIDs tc).length := ⟨idx₂, hk₂_lt⟩
    have hget₁ : skelEdges2D[idx₁]'hidx₁ =
        ((ev₁ ((skelEdgeIDs tc)[k₁.val]'k₁.isLt).1, ev₁ ((skelEdgeIDs tc)[k₁.val]'k₁.isLt).2),
         (ev₂ ((skelEdgeIDs tc)[k₁.val]'k₁.isLt).1, ev₂ ((skelEdgeIDs tc)[k₁.val]'k₁.isLt).2)) := by
      simp [skelEdges2D, k₁]
    have hget₂ : skelEdges2D[idx₂]'hidx₂ =
        ((ev₁ ((skelEdgeIDs tc)[k₂.val]'k₂.isLt).1, ev₁ ((skelEdgeIDs tc)[k₂.val]'k₂.isLt).2),
         (ev₂ ((skelEdgeIDs tc)[k₂.val]'k₂.isLt).1, ev₂ ((skelEdgeIDs tc)[k₂.val]'k₂.isLt).2)) := by
      simp [skelEdges2D, k₂]
    rw [hget₁] at hp
    obtain ⟨hNotEnd, hOv⟩ := hOpen₂ k₁ k₂ p hp
    rw [hget₁, hget₂]
    refine ⟨hNotEnd, fun hp₂ => ?_⟩
    have hk_eq : idx₁ = idx₂ := congrArg Fin.val (hOv hp₂)
    subst hk_eq
    exact Or.inl rfl
  · 
    intro f
    have hlenQ₁ : (Q₁ f).length = (polyVertIDs tc f).length := List.length_map _
    have hlenQ₂ : (Q₂ f).length = (polyVertIDs tc f).length := List.length_map _
    have hlen : (Q₁ f).length = (Q₂ f).length := hlenQ₁.trans hlenQ₂.symm
    refine ⟨hlen, hSq₁ f, hSq₂ f, hSimp₁ f, hSimp₂ f, hPosWind₁ f, hPosWind₂ f, ?_⟩
    intro i
    let iP : Fin (polyVertIDs tc f).length := ⟨i.val, hlenQ₁ ▸ i.isLt⟩
    have ha₁ : (Q₁ f)[i.val]'i.isLt = ev₁ ((polyVertIDs tc f)[iP.val]'iP.isLt) := by
      simp [Q₁, singleFacePoly2D, iP, ev₁]
    have hb₁ : (Q₁ f)[(i.val + 1) % (Q₁ f).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
        ev₁ ((polyVertIDs tc f)[(iP.val + 1) % (polyVertIDs tc f).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt iP.isLt))) := by
      simp [Q₁, singleFacePoly2D, iP, ev₁]
    have ha₂ : (Q₂ f)[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen) =
        ev₂ ((polyVertIDs tc f)[iP.val]'iP.isLt) := by
      simp [Q₂, singleFacePoly2D, iP, ev₂]
    have hb₂ : (Q₂ f)[(i.val + 1) % (Q₁ f).length]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen) =
        ev₂ ((polyVertIDs tc f)[(iP.val + 1) % (polyVertIDs tc f).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt iP.isLt))) := by
      simp [Q₁, Q₂, singleFacePoly2D, iP, ev₂]
    dsimp only
    rw [ha₁, hb₁, ha₂, hb₂]
    rcases (hPolyComb f).2.2.2 iP with hmem | hmem
    · exact Or.inl (List.mem_map_of_mem hmem)
    · exact Or.inr (List.mem_map_of_mem hmem)
  · 
    intro tris₁ hPT₁
    exact fourteen_cell_winding_partition_of_square
      R₁ (η_ray₁ / 2) Q₁ tris₁ hWind hR₁ hEta₁.1 hEta₁.2 hSimp₁ hSq₁
      (fun x => hWindSum ev₁ x (fun a b => hWind.1 a b x)) hPT₁
  · 
    intro tris₂ hPT₂
    exact fourteen_cell_winding_partition_of_square
      R₂ (η_ray₂ / 2) Q₂ tris₂ hWind hR₂ hEta₂.1 hEta₂.2 hSimp₂ hSq₂
      (fun x => hWindSum ev₂ x (fun a b => hWind.1 a b x)) hPT₂


theorem paste_polygon_pairings_and_lift_3d_cube (R₁ R₂ : ℝ) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (skelEdges2D : List (((ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ))))
    (Q₁ Q₂ : Fin 14 → List (ℝ × ℝ))
    (tris₁ uTris₁ tris₂ uTris₂ : Fin 14 → List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
    (Φ₁ Φ₂ : Fin 14 → (ℝ × ℝ → ℝ × ℝ))
    (hSkelNe : ∀ e ∈ skelEdges2D, e.1.1 ≠ e.1.2 ∧ e.2.1 ≠ e.2.2)
    (hSkelInPoly : ∀ e ∈ skelEdges2D,
      ∃ f : Fin 14, ∃ i : Fin (Q₁ f).length, ∃ hlen : (Q₁ f).length = (Q₂ f).length,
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
    (hPolys : ∀ f : Fin 14,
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
    (hCov₁ : (⋃ f : Fin 14, ⋃ t ∈ tris₁ f, triHull2D t) = closedSquare2 R₁)
    (hDisj₁ : ∀ f g : Fin 14, f ≠ g →
      (⋃ t ∈ tris₁ f, triHull2D t) ∩ (⋃ t ∈ tris₁ g, triHull2D t) ⊆
        polyEdgeSet2D (Q₁ f) ∩ polyEdgeSet2D (Q₁ g))
    (hDisj₂ : ∀ f g : Fin 14, f ≠ g →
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
  let halfPlaneSet2D : List ((ℝ × ℝ) × ℝ) → Set (ℝ × ℝ) :=
    fun H => {p : ℝ × ℝ | ∀ h ∈ H, h.1.1 * p.1 + h.1.2 * p.2 ≤ h.2}
  let evalAff2D : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → ℝ × ℝ → ℝ × ℝ :=
    fun m p => (m.1.1 * p.1 + m.1.2 * p.2 + m.2.2.1, m.2.1.1 * p.1 + m.2.1.2 * p.2 + m.2.2.2)
  let detAff2D : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → ℝ :=
    fun m => m.1.1 * m.2.1.2 - m.1.2 * m.2.1.1
  let triHP : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → List ((ℝ × ℝ) × ℝ) :=
    fun t =>
      let a := t.1
      let b := t.2.1
      let c := t.2.2
      [((b.2 - a.2, -(b.1 - a.1)), (b.2 - a.2) * a.1 - (b.1 - a.1) * a.2),
       ((c.2 - b.2, -(c.1 - b.1)), (c.2 - b.2) * b.1 - (c.1 - b.1) * b.2),
       ((a.2 - c.2, -(a.1 - c.1)), (a.2 - c.2) * c.1 - (a.1 - c.1) * c.2)]
  have get_congr : ∀ (l : List (ℝ × ℝ)) {j k : ℕ} (h : j = k)
      (hj : j < l.length) (hk : k < l.length), l[j]'hj = l[k]'hk := by
    intro l j k h hj hk; subst h; rfl
  
  have hHPConv : ∀ H : List ((ℝ × ℝ) × ℝ), Convex ℝ (halfPlaneSet2D H) := by
    intro H x hx y hy u v hu hv huv h hh
    have hx' := hx h hh
    have hy' := hy h hh
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    calc h.1.1 * (u * x.1 + v * y.1) + h.1.2 * (u * x.2 + v * y.2)
        = u * (h.1.1 * x.1 + h.1.2 * x.2) + v * (h.1.1 * y.1 + h.1.2 * y.2) := by ring
      _ ≤ u * h.2 + v * h.2 :=
          add_le_add (mul_le_mul_of_nonneg_left hx' hu) (mul_le_mul_of_nonneg_left hy' hv)
      _ = h.2 := by linear_combination h.2 * huv
  have hTriHP : ∀ t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) →
      triHull2D t = halfPlaneSet2D (triHP t) := by
    rintro ⟨a, b, c⟩ hD
    dsimp only at hD
    have hMem : ∀ p : ℝ × ℝ,
        p ∈ halfPlaneSet2D (triHP (a, b, c)) ↔
          0 ≤ det2D (b - a) (p - a) ∧
          0 ≤ det2D (c - b) (p - b) ∧
          0 ≤ det2D (a - c) (p - c) := by
      intro p
      have i1 : (b.2 - a.2) * p.1 + -(b.1 - a.1) * p.2 ≤
          (b.2 - a.2) * a.1 - (b.1 - a.1) * a.2 ↔ 0 ≤ det2D (b - a) (p - a) := by
        have e1 : ((b.2 - a.2) * a.1 - (b.1 - a.1) * a.2) -
            ((b.2 - a.2) * p.1 + -(b.1 - a.1) * p.2) = det2D (b - a) (p - a) := by
          dsimp [det2D]; ring
        rw [← sub_nonneg, e1]
      have i2 : (c.2 - b.2) * p.1 + -(c.1 - b.1) * p.2 ≤
          (c.2 - b.2) * b.1 - (c.1 - b.1) * b.2 ↔ 0 ≤ det2D (c - b) (p - b) := by
        have e2 : ((c.2 - b.2) * b.1 - (c.1 - b.1) * b.2) -
            ((c.2 - b.2) * p.1 + -(c.1 - b.1) * p.2) = det2D (c - b) (p - b) := by
          dsimp [det2D]; ring
        rw [← sub_nonneg, e2]
      have i3 : (a.2 - c.2) * p.1 + -(a.1 - c.1) * p.2 ≤
          (a.2 - c.2) * c.1 - (a.1 - c.1) * c.2 ↔ 0 ≤ det2D (a - c) (p - c) := by
        have e3 : ((a.2 - c.2) * c.1 - (a.1 - c.1) * c.2) -
            ((a.2 - c.2) * p.1 + -(a.1 - c.1) * p.2) = det2D (a - c) (p - c) := by
          dsimp [det2D]; ring
        rw [← sub_nonneg, e3]
      constructor
      · intro hp
        exact ⟨i1.mp (hp _ (.head _)),
          i2.mp (hp _ (.tail _ (.head _))),
          i3.mp (hp _ (.tail _ (.tail _ (.head _))))⟩
      · rintro ⟨h1, h2, h3⟩ h hh
        rcases hh with _ | ⟨_, _ | ⟨_, _ | ⟨_, hh⟩⟩⟩
        · exact i1.mpr h1
        · exact i2.mpr h2
        · exact i3.mpr h3
        · nomatch hh
    apply Set.Subset.antisymm
    · refine convexHull_min ?_ (hHPConv (triHP (a, b, c)))
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with hp | hp | hp <;> rw [hp]
      · rw [hMem]
        refine ⟨by dsimp [det2D]; ring_nf; rfl, ?_, by dsimp [det2D]; ring_nf; rfl⟩
        have : det2D (c - b) (a - b) = det2D (b - a) (c - a) := by dsimp [det2D]; ring
        linarith
      · rw [hMem]
        refine ⟨by dsimp [det2D]; ring_nf; rfl, by dsimp [det2D]; ring_nf; rfl, ?_⟩
        have : det2D (a - c) (b - c) = det2D (b - a) (c - a) := by dsimp [det2D]; ring
        linarith
      · rw [hMem]
        exact ⟨hD.le, by dsimp [det2D]; ring_nf; rfl, by dsimp [det2D]; ring_nf; rfl⟩
    · intro p hp
      rw [hMem] at hp
      rcases hp with ⟨hN₂, hN₀, hN₁⟩
      let D := det2D (b - a) (c - a)
      have hD_pos : 0 < D := hD
      have hD_ne : D ≠ 0 := hD_pos.ne'
      let N₀ := det2D (c - b) (p - b)
      let N₁ := det2D (a - c) (p - c)
      let N₂ := det2D (b - a) (p - a)
      have hN_sum : N₀ + N₁ + N₂ = D := by dsimp [N₀, N₁, N₂, D, det2D]; ring
      have hN_x : N₀ * a.1 + N₁ * b.1 + N₂ * c.1 = D * p.1 := by
        dsimp [N₀, N₁, N₂, D, det2D]; ring
      have hN_y : N₀ * a.2 + N₁ * b.2 + N₂ * c.2 = D * p.2 := by
        dsimp [N₀, N₁, N₂, D, det2D]; ring
      let w₀ := N₀ / D
      let w₁ := N₁ / D
      let w₂ := N₂ / D
      have hw₀ : 0 ≤ w₀ := div_nonneg hN₀ hD_pos.le
      have hw₁ : 0 ≤ w₁ := div_nonneg hN₁ hD_pos.le
      have hw₂ : 0 ≤ w₂ := div_nonneg hN₂ hD_pos.le
      have hw_sum : w₀ + w₁ + w₂ = 1 := by
        dsimp [w₀, w₁, w₂]
        rw [← add_div, ← add_div, hN_sum, div_self hD_ne]
      have ha : a ∈ triHull2D (a, b, c) :=
        subset_convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) (by simp)
      have hb : b ∈ triHull2D (a, b, c) :=
        subset_convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) (by simp)
      have hc : c ∈ triHull2D (a, b, c) :=
        subset_convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) (by simp)
      have hconv : Convex ℝ (triHull2D (a, b, c)) :=
        convex_convexHull ℝ ({a, b, c} : Set (ℝ × ℝ))
      by_cases hw12 : w₁ + w₂ = 0
      · have hw₁0 : w₁ = 0 := by linarith
        have hw₂0 : w₂ = 0 := by linarith
        have hN₁0 : N₁ = 0 := by
          dsimp [w₁] at hw₁0
          exact (div_eq_zero_iff.mp hw₁0).resolve_right hD_ne
        have hN₂0 : N₂ = 0 := by
          dsimp [w₂] at hw₂0
          exact (div_eq_zero_iff.mp hw₂0).resolve_right hD_ne
        have hN₀D : N₀ = D := by linarith
        rw [hN₁0, hN₂0, hN₀D] at hN_x hN_y
        have hp_a : p = a := by
          ext
          · exact mul_left_cancel₀ hD_ne (by linarith)
          · exact mul_left_cancel₀ hD_ne (by linarith)
        rw [hp_a]; exact ha
      · have hw12_pos : 0 < w₁ + w₂ := lt_of_le_of_ne (by linarith) (Ne.symm hw12)
        have hw12_ne : w₁ + w₂ ≠ 0 := hw12_pos.ne'
        let q : ℝ × ℝ := (w₁ / (w₁ + w₂)) • b + (w₂ / (w₁ + w₂)) • c
        have hq : q ∈ triHull2D (a, b, c) :=
          hconv hb hc (div_nonneg hw₁ hw12_pos.le) (div_nonneg hw₂ hw12_pos.le)
            (by rw [← add_div, div_self hw12_ne])
        have hp_eq : w₀ • a + (w₁ + w₂) • q = p := by
          ext
          · simp only [q, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
            calc w₀ * a.1 + (w₁ + w₂) * (w₁ / (w₁ + w₂) * b.1 + w₂ / (w₁ + w₂) * c.1)
                = w₀ * a.1 + w₁ * b.1 + w₂ * c.1 := by field_simp [hw12_ne]; ring
              _ = (N₀ * a.1 + N₁ * b.1 + N₂ * c.1) / D := by dsimp [w₀, w₁, w₂]; ring
              _ = p.1 := by rw [hN_x, mul_div_cancel_left₀ _ hD_ne]
          · simp only [q, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
            calc w₀ * a.2 + (w₁ + w₂) * (w₁ / (w₁ + w₂) * b.2 + w₂ / (w₁ + w₂) * c.2)
                = w₀ * a.2 + w₁ * b.2 + w₂ * c.2 := by field_simp [hw12_ne]; ring
              _ = (N₀ * a.2 + N₁ * b.2 + N₂ * c.2) / D := by dsimp [w₀, w₁, w₂]; ring
              _ = p.2 := by rw [hN_y, mul_div_cancel_left₀ _ hD_ne]
        rw [← hp_eq]
        exact hconv ha hq hw₀ hw12_pos.le (by linarith)
  
  let D₁ : Fin 14 → Set (ℝ × ℝ) := fun f => ⋃ t ∈ tris₁ f, triHull2D t
  let D₂ : Fin 14 → Set (ℝ × ℝ) := fun f => ⋃ t ∈ tris₂ f, triHull2D t
  have hSinglePair : ∀ f : Fin 14,
      ∃ (Ψ : ℝ × ℝ → ℝ × ℝ)
        (cells : List (List ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))))
        (hlen : (Q₁ f).length = (Q₂ f).length),
        Set.BijOn Ψ (D₁ f) (D₂ f) ∧
        polyEdgeSet2D (Q₁ f) ⊆ D₁ f ∧
        (∀ p ∈ D₁ f, Ψ p ∈ polyEdgeSet2D (Q₂ f) → p ∈ polyEdgeSet2D (Q₁ f)) ∧
        (∀ i : Fin (Q₁ f).length, ∀ α ∈ Set.Icc (0 : ℝ) 1,
          let i1 := (i.val + 1) % (Q₁ f).length
          let a₁ := (Q₁ f)[i.val]'i.isLt
          let b₁ := (Q₁ f)[i1]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
          let a₂ := (Q₂ f)[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen)
          let b₂ := (Q₂ f)[i1]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen)
          Ψ ((1 - α) • a₁ + α • b₁) = (1 - α) • a₂ + α • b₂) ∧
        (∀ i : Fin (Q₁ f).length,
          let i1 := (i.val + 1) % (Q₁ f).length
          let a₁ := (Q₁ f)[i.val]'i.isLt
          let b₁ := (Q₁ f)[i1]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
          let a₂ := (Q₂ f)[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen)
          let b₂ := (Q₂ f)[i1]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen)
          (((a₁, b₁), (a₂, b₂)) ∈ skelEdges2D ∨ ((b₁, a₁), (b₂, a₂)) ∈ skelEdges2D)) ∧
        (⋃ c ∈ cells, halfPlaneSet2D c.1) = D₁ f ∧
        (∀ c ∈ cells, 0 < detAff2D c.2 ∧ ∀ p ∈ halfPlaneSet2D c.1, Ψ p = evalAff2D c.2 p) := by
    intro f
    obtain ⟨hlen, _, _, _, _, hParab₁, hParab₂, hEdges⟩ := hPolys f
    obtain ⟨huLen₁, hUCov₁, hTrisCCW₁, _, hBij₁, hPolyEdge₁, hAff₁, hBdry₁⟩ := hParab₁
    obtain ⟨huLen₂, hUCov₂, _, hUTrisCCW₂, hBij₂, hPolyEdge₂, hAff₂, hBdry₂⟩ := hParab₂
    let M := (Q₁ f).length
    let C := parabolaPoly M
    let convC : Set (ℝ × ℝ) := convexHull ℝ {p | p ∈ C}
    have hC_eq : parabolaPoly (Q₂ f).length = C := by dsimp [C, M]; rw [← hlen]
    have hBij₂' : Set.BijOn (Φ₂ f) convC (D₂ f) := by simpa only [hC_eq] using hBij₂
    have hUCov₂' : (⋃ u ∈ uTris₂ f, triHull2D u) = convC := by simpa only [hC_eq] using hUCov₂
    have hPolyEdge₂' : Φ₂ f '' polyEdgeSet2D C = polyEdgeSet2D (Q₂ f) := by
      simpa only [hC_eq] using hPolyEdge₂
    let inv₁ : ℝ × ℝ → ℝ × ℝ := Function.invFunOn (Φ₁ f) convC
    have hInv : Set.InvOn inv₁ (Φ₁ f) convC (D₁ f) := hBij₁.invOn_invFunOn
    have hMapsInv : Set.MapsTo inv₁ (D₁ f) convC := by
      intro p hp
      rcases hBij₁.surjOn hp with ⟨c, hc, rfl⟩
      rw [hInv.1 hc]
      exact hc
    have hBijInv : Set.BijOn inv₁ (D₁ f) convC := hInv.symm.bijOn hMapsInv hBij₁.mapsTo
    let Ψ : ℝ × ℝ → ℝ × ℝ := fun p => Φ₂ f (inv₁ p)
    have hBijΨ : Set.BijOn Ψ (D₁ f) (D₂ f) := hBij₂'.comp hBijInv
    have hPolyCSub : polyEdgeSet2D C ⊆ convC := by
      intro z hz
      simp only [polyEdgeSet2D, Set.mem_iUnion] at hz
      rcases hz with ⟨i, hi⟩
      exact (convex_convexHull ℝ {p | p ∈ C}).segment_subset
        (subset_convexHull ℝ _ (List.getElem_mem _))
        (subset_convexHull ℝ _ (List.getElem_mem _)) hi
    have hPolyQ₁Sub : polyEdgeSet2D (Q₁ f) ⊆ D₁ f := by
      dsimp only [D₁]
      rw [← hPolyEdge₁, ← hBij₁.image_eq]
      exact Set.image_mono hPolyCSub
    have hPullback : ∀ p ∈ D₁ f, Ψ p ∈ polyEdgeSet2D (Q₂ f) → p ∈ polyEdgeSet2D (Q₁ f) := by
      intro p hp hΨp
      rw [← hPolyEdge₂'] at hΨp
      rcases hΨp with ⟨c', hc', hEq⟩
      have hc_mem : inv₁ p ∈ convC := hMapsInv hp
      have hc'_eq : c' = inv₁ p := hBij₂'.injOn (hPolyCSub hc') hc_mem hEq
      rw [← hPolyEdge₁, ← hInv.2 hp, ← hc'_eq]
      exact ⟨c', hc', rfl⟩
    have hEdgeAff : ∀ i : Fin (Q₁ f).length, ∀ α ∈ Set.Icc (0 : ℝ) 1,
        let i1 := (i.val + 1) % (Q₁ f).length
        let a₁ := (Q₁ f)[i.val]'i.isLt
        let b₁ := (Q₁ f)[i1]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
        let a₂ := (Q₂ f)[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen)
        let b₂ := (Q₂ f)[i1]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen)
        Ψ ((1 - α) • a₁ + α • b₁) = (1 - α) • a₂ + α • b₂ := by
      intro i α hα
      dsimp only
      let i1 := (i.val + 1) % M
      let ci : ℝ × ℝ := ((i.val : ℝ), (i.val : ℝ) ^ 2)
      let ci1 : ℝ × ℝ := ((i1 : ℝ), (i1 : ℝ) ^ 2)
      have hci : ci ∈ convC :=
        subset_convexHull ℝ _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
      have hci1 : ci1 ∈ convC :=
        subset_convexHull ℝ _
          (List.mem_ofFn.mpr ⟨⟨i1, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩, rfl⟩)
      have hcα : (1 - α) • ci + α • ci1 ∈ convC :=
        (convex_convexHull ℝ _) hci hci1 (by linarith [hα.2]) hα.1 (by ring)
      have h1 : Φ₁ f ((1 - α) • ci + α • ci1) =
          (1 - α) • (Q₁ f)[i.val]'i.isLt +
            α • (Q₁ f)[i1]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) :=
        hBdry₁ i α hα
      have hj_eq : (i.val + 1) % (Q₂ f).length = (i.val + 1) % (Q₁ f).length := by rw [← hlen]
      have h2 := hBdry₂ ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hlen⟩ α hα
      dsimp only at h2
      rw [get_congr (Q₂ f) hj_eq _
        (Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen)] at h2
      rw [hj_eq] at h2
      dsimp only [Ψ]
      rw [← h1, hInv.1 hcα]
      exact h2
    have hPairCell : ∀ (k₁ : Fin (tris₁ f).length) (k₂ : Fin (tris₂ f).length),
        let hk₂ : k₂.val < (uTris₂ f).length := by rw [huLen₂]; exact k₂.isLt
        ∃ c : List ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
          halfPlaneSet2D c.1 =
            {p : ℝ × ℝ | p ∈ triHull2D ((tris₁ f)[k₁.val]'k₁.isLt) ∧
              inv₁ p ∈ triHull2D ((uTris₂ f)[k₂.val]'hk₂)} ∧
          0 < detAff2D c.2 ∧
          ∀ p ∈ halfPlaneSet2D c.1, Ψ p = evalAff2D c.2 p := by
      intro k₁ k₂
      let hk₁ : k₁.val < (uTris₁ f).length := by rw [huLen₁]; exact k₁.isLt
      let hk₂ : k₂.val < (uTris₂ f).length := by rw [huLen₂]; exact k₂.isLt
      dsimp only
      let t₁ := (tris₁ f)[k₁.val]'k₁.isLt
      let u₁ := (uTris₁ f)[k₁.val]'hk₁
      let u₂ := (uTris₂ f)[k₂.val]'hk₂
      obtain ⟨hImg_u₁, m00, m01, m10, m11, b0, b1, hΔ₁, hΦ₁_u₁⟩ := hAff₁ k₁ hk₁
      obtain ⟨_, r00, r01, r10, r11, d0, d1, hΔ₂, hΦ₂_u₂⟩ := hAff₂ k₂ hk₂
      let Δ₁ := m00 * m11 - m01 * m10
      have hΔ₁_pos : 0 < Δ₁ := hΔ₁
      have hΔ₁_ne : Δ₁ ≠ 0 := hΔ₁_pos.ne'
      let n00 := m11 / Δ₁
      let n01 := -m01 / Δ₁
      let n10 := -m10 / Δ₁
      let n11 := m00 / Δ₁
      let c0 := -(n00 * b0 + n01 * b1)
      let c1 := -(n10 * b0 + n11 * b1)
      let α₁_inv : ℝ × ℝ → ℝ × ℝ :=
        fun q => (n00 * q.1 + n01 * q.2 + c0, n10 * q.1 + n11 * q.2 + c1)
      have hLeftInvα : ∀ r : ℝ × ℝ,
          α₁_inv (m00 * r.1 + m01 * r.2 + b0, m10 * r.1 + m11 * r.2 + b1) = r := by
        intro r
        ext
        · dsimp [α₁_inv, n00, n01, c0]; field_simp [hΔ₁_ne]; dsimp [Δ₁]; ring
        · dsimp [α₁_inv, n10, n11, c1]; field_simp [hΔ₁_ne]; dsimp [Δ₁]; ring
      have hInvEqOnT₁ : ∀ p ∈ triHull2D t₁, inv₁ p = α₁_inv p := by
        intro p hp
        rw [← hImg_u₁] at hp
        rcases hp with ⟨r, hr, rfl⟩
        have hr_conv : r ∈ convC := by
          dsimp only [convC, C, M]
          rw [← hUCov₁]
          exact Set.mem_biUnion (List.getElem_mem _) hr
        rw [hInv.1 hr_conv, hΦ₁_u₁ r hr, hLeftInvα r]
      let pb : List ((ℝ × ℝ) × ℝ) :=
        (triHP u₂).map (fun h =>
          ((h.1.1 * n00 + h.1.2 * n10, h.1.1 * n01 + h.1.2 * n11),
           h.2 - h.1.1 * c0 - h.1.2 * c1))
      have hPbSet : ∀ p : ℝ × ℝ,
          p ∈ halfPlaneSet2D pb ↔ α₁_inv p ∈ halfPlaneSet2D (triHP u₂) := by
        intro p
        simp only [halfPlaneSet2D, pb, Set.mem_setOf_eq, List.mem_map]
        constructor
        · intro hpb h hh
          have h' := hpb _ ⟨h, hh, rfl⟩
          dsimp only [α₁_inv] at h' ⊢
          linarith [show (h.1.1 * n00 + h.1.2 * n10) * p.1 + (h.1.1 * n01 + h.1.2 * n11) * p.2 +
            (h.1.1 * c0 + h.1.2 * c1) =
            h.1.1 * (n00 * p.1 + n01 * p.2 + c0) + h.1.2 * (n10 * p.1 + n11 * p.2 + c1) by ring]
        · rintro hpb _ ⟨h, hh, rfl⟩
          have h' := hpb h hh
          dsimp only [α₁_inv] at h' ⊢
          linarith [show (h.1.1 * n00 + h.1.2 * n10) * p.1 + (h.1.1 * n01 + h.1.2 * n11) * p.2 +
            (h.1.1 * c0 + h.1.2 * c1) =
            h.1.1 * (n00 * p.1 + n01 * p.2 + c0) + h.1.2 * (n10 * p.1 + n11 * p.2 + c1) by ring]
      have ht₁_ccw : 0 < det2D (t₁.2.1 - t₁.1) (t₁.2.2 - t₁.1) :=
        (hTrisCCW₁ t₁ (List.getElem_mem _)).2.2.2
      have hu₂_ccw : 0 < det2D (u₂.2.1 - u₂.1) (u₂.2.2 - u₂.1) :=
        hUTrisCCW₂ u₂ (List.getElem_mem _)
      let m_comp : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) :=
        ((r00 * n00 + r01 * n10, r00 * n01 + r01 * n11),
         (r10 * n00 + r11 * n10, r10 * n01 + r11 * n11),
         (r00 * c0 + r01 * c1 + d0, r10 * c0 + r11 * c1 + d1))
      refine ⟨(triHP t₁ ++ pb, m_comp), ?_, ?_, ?_⟩
      · ext p
        simp only [halfPlaneSet2D, Set.mem_setOf_eq, List.mem_append]
        have hSplit : (∀ h, h ∈ triHP t₁ ∨ h ∈ pb → h.1.1 * p.1 + h.1.2 * p.2 ≤ h.2) ↔
            p ∈ halfPlaneSet2D (triHP t₁) ∧ p ∈ halfPlaneSet2D pb := by
          simp only [halfPlaneSet2D, Set.mem_setOf_eq]
          exact ⟨fun h => ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩,
            fun ⟨h1, h2⟩ x hx => hx.elim (h1 x) (h2 x)⟩
        rw [hSplit, ← hTriHP t₁ ht₁_ccw, hPbSet, ← hTriHP u₂ hu₂_ccw]
        exact and_congr_right fun hp => by rw [hInvEqOnT₁ p hp]
      · have hdet_eq : detAff2D m_comp = (r00 * r11 - r01 * r10) / Δ₁ := by
          dsimp [detAff2D, m_comp, n00, n01, n10, n11]
          field_simp [hΔ₁_ne]; dsimp [Δ₁]; ring
        rw [hdet_eq]
        exact div_pos hΔ₂ hΔ₁_pos
      · intro p hp
        have hp_t₁ : p ∈ triHull2D t₁ := by
          rw [hTriHP t₁ ht₁_ccw]
          intro h hh
          exact hp h (List.mem_append_left _ hh)
        have hp_pb : p ∈ halfPlaneSet2D pb := fun h hh => hp h (List.mem_append_right _ hh)
        have hα_u₂ : α₁_inv p ∈ triHull2D u₂ := by
          rw [hTriHP u₂ hu₂_ccw, ← hPbSet]
          exact hp_pb
        dsimp only [Ψ]
        rw [hInvEqOnT₁ p hp_t₁, hΦ₂_u₂ (α₁_inv p) hα_u₂]
        ext <;> (dsimp [evalAff2D, m_comp, α₁_inv]; ring)
    choose cellFn hCellFn using hPairCell
    let cells := (List.finRange (tris₁ f).length).flatMap (fun k₁ =>
      (List.finRange (tris₂ f).length).map (fun k₂ => cellFn k₁ k₂))
    refine ⟨Ψ, cells, hlen, hBijΨ, hPolyQ₁Sub, hPullback, hEdgeAff, hEdges, ?_, ?_⟩
    · apply Set.Subset.antisymm
      · intro p hp
        simp only [cells, Set.mem_iUnion, List.mem_flatMap, List.mem_map,
          List.mem_finRange, true_and] at hp
        rcases hp with ⟨c, ⟨k₁, k₂, rfl⟩, hpc⟩
        rw [(hCellFn k₁ k₂).1] at hpc
        exact Set.mem_biUnion (List.getElem_mem _) hpc.1
      · intro p hp
        have hp' : ∃ t ∈ tris₁ f, p ∈ triHull2D t := by simpa [D₁] using hp
        rcases hp' with ⟨t, ht_mem, hpt⟩
        rcases List.mem_iff_getElem.mp ht_mem with ⟨i₁, hi₁, rfl⟩
        let k₁ : Fin (tris₁ f).length := ⟨i₁, hi₁⟩
        have hinv_conv : inv₁ p ∈ convC := hMapsInv hp
        rw [← hUCov₂'] at hinv_conv
        simp only [Set.mem_iUnion] at hinv_conv
        rcases hinv_conv with ⟨u, hu_mem, hinv_u⟩
        rcases List.mem_iff_getElem.mp hu_mem with ⟨i₂, hi₂, rfl⟩
        let k₂ : Fin (tris₂ f).length := ⟨i₂, by rw [← huLen₂]; exact hi₂⟩
        simp only [cells, Set.mem_iUnion, List.mem_flatMap, List.mem_map,
          List.mem_finRange, true_and]
        refine ⟨cellFn k₁ k₂, ⟨k₁, k₂, rfl⟩, ?_⟩
        rw [(hCellFn k₁ k₂).1]
        exact ⟨hpt, hinv_u⟩
    · intro c hc
      simp only [cells, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hc
      rcases hc with ⟨k₁, k₂, rfl⟩
      exact (hCellFn k₁ k₂).2
  choose Ψ cells hlenFace hFaces using hSinglePair
  
  have seg_param_inj : ∀ {u v : ℝ × ℝ} {α β : ℝ}, u ≠ v →
      (1 - α) • u + α • v = (1 - β) • u + β • v → α = β := by
    intro u v α β huv hEq
    have h1 : (α - β) * (v.1 - u.1) = 0 := by
      have := congr_arg Prod.fst hEq
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at this
      linarith
    have h2 : (α - β) * (v.2 - u.2) = 0 := by
      have := congr_arg Prod.snd hEq
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at this
      linarith
    rcases mul_eq_zero.mp h1 with hαβ | hvx
    · linarith
    · rcases mul_eq_zero.mp h2 with hαβ | hvy
      · linarith
      · exfalso; apply huv; ext <;> linarith
  have icc_trichotomy : ∀ {α : ℝ}, α ∈ Set.Icc (0 : ℝ) 1 →
      α = 0 ∨ α = 1 ∨ (0 < α ∧ α < 1) := by
    rintro α ⟨h0, h1⟩
    rcases eq_or_lt_of_le h0 with rfl | h0'
    · exact Or.inl rfl
    · rcases eq_or_lt_of_le h1 with rfl | h1'
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨h0', h1'⟩)
  have hSkelTransfer :
      ∀ (L : List (((ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ)))),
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
    intro L hNe hEnd hOpen e₁ he₁ e₂ he₂ α₁ hα₁ α₂ hα₂ hEq
    rcases icc_trichotomy hα₁ with rfl | rfl | ⟨hα₁0, hα₁1⟩ <;>
      rcases icc_trichotomy hα₂ with rfl | rfl | ⟨hα₂0, hα₂1⟩
    · simp only [sub_zero, one_smul, zero_smul, add_zero] at hEq ⊢
      exact (hEnd e₁ he₁ e₂ he₂).1 hEq
    · simp only [sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add] at hEq ⊢
      exact (hEnd e₁ he₁ e₂ he₂).2.1 hEq
    · exfalso
      simp only [sub_zero, one_smul, zero_smul, add_zero] at hEq
      have hp₂ : (1 - α₂) • e₂.1.1 + α₂ • e₂.1.2 ∈ openSegment ℝ e₂.1.1 e₂.1.2 :=
        ⟨1 - α₂, α₂, by linarith, hα₂0, by ring, rfl⟩
      rw [← hEq] at hp₂
      exact (hOpen e₂ he₂ e₁ he₁ e₁.1.1 hp₂).1 (by simp)
    · simp only [sub_self, zero_smul, one_smul, zero_add, sub_zero, add_zero] at hEq ⊢
      exact (hEnd e₁ he₁ e₂ he₂).2.2.1 hEq
    · simp only [sub_self, zero_smul, one_smul, zero_add] at hEq ⊢
      exact (hEnd e₁ he₁ e₂ he₂).2.2.2 hEq
    · exfalso
      simp only [sub_self, zero_smul, one_smul, zero_add] at hEq
      have hp₂ : (1 - α₂) • e₂.1.1 + α₂ • e₂.1.2 ∈ openSegment ℝ e₂.1.1 e₂.1.2 :=
        ⟨1 - α₂, α₂, by linarith, hα₂0, by ring, rfl⟩
      rw [← hEq] at hp₂
      exact (hOpen e₂ he₂ e₁ he₁ e₁.1.2 hp₂).1 (by simp)
    · exfalso
      simp only [sub_zero, one_smul, zero_smul, add_zero] at hEq
      have hp₁ : (1 - α₁) • e₁.1.1 + α₁ • e₁.1.2 ∈ openSegment ℝ e₁.1.1 e₁.1.2 :=
        ⟨1 - α₁, α₁, by linarith, hα₁0, by ring, rfl⟩
      rw [hEq] at hp₁
      exact (hOpen e₁ he₁ e₂ he₂ e₂.1.1 hp₁).1 (by simp)
    · exfalso
      simp only [sub_self, zero_smul, one_smul, zero_add] at hEq
      have hp₁ : (1 - α₁) • e₁.1.1 + α₁ • e₁.1.2 ∈ openSegment ℝ e₁.1.1 e₁.1.2 :=
        ⟨1 - α₁, α₁, by linarith, hα₁0, by ring, rfl⟩
      rw [hEq] at hp₁
      exact (hOpen e₁ he₁ e₂ he₂ e₂.1.2 hp₁).1 (by simp)
    · have hp₁ : (1 - α₁) • e₁.1.1 + α₁ • e₁.1.2 ∈ openSegment ℝ e₁.1.1 e₁.1.2 :=
        ⟨1 - α₁, α₁, by linarith, hα₁0, by ring, rfl⟩
      have hp₂ : (1 - α₁) • e₁.1.1 + α₁ • e₁.1.2 ∈ openSegment ℝ e₂.1.1 e₂.1.2 := by
        rw [hEq]; exact ⟨1 - α₂, α₂, by linarith, hα₂0, by ring, rfl⟩
      rcases (hOpen e₁ he₁ e₂ he₂ _ hp₁).2 hp₂ with rfl | ⟨hRev₁, hRev₂⟩
      · have hα_eq : α₁ = α₂ := seg_param_inj (hNe e₁ he₁) hEq
        rw [hα_eq]
      · have hEq' : (1 - (1 - α₁)) • e₂.1.1 + (1 - α₁) • e₂.1.2 =
            (1 - α₂) • e₂.1.1 + α₂ • e₂.1.2 := by
          have h11 : e₁.1.1 = e₂.1.2 := congr_arg Prod.fst hRev₁
          have h12 : e₁.1.2 = e₂.1.1 := congr_arg Prod.snd hRev₁
          rw [h11, h12] at hEq
          calc (1 - (1 - α₁)) • e₂.1.1 + (1 - α₁) • e₂.1.2
              = (1 - α₁) • e₂.1.2 + α₁ • e₂.1.1 := by ext <;> simp <;> ring
            _ = (1 - α₂) • e₂.1.1 + α₂ • e₂.1.2 := hEq
        have hα_rev : 1 - α₁ = α₂ := seg_param_inj (hNe e₂ he₂) hEq'
        have h21 : e₁.2.1 = e₂.2.2 := congr_arg Prod.fst hRev₂
        have h22 : e₁.2.2 = e₂.2.1 := congr_arg Prod.snd hRev₂
        rw [h21, h22, ← hα_rev]
        ext <;> simp <;> ring
  have hFwdTransfer : ∀ e₁ ∈ skelEdges2D, ∀ e₂ ∈ skelEdges2D,
      ∀ α₁ ∈ Set.Icc (0 : ℝ) 1, ∀ α₂ ∈ Set.Icc (0 : ℝ) 1,
      (1 - α₁) • e₁.1.1 + α₁ • e₁.1.2 = (1 - α₂) • e₂.1.1 + α₂ • e₂.1.2 →
      (1 - α₁) • e₁.2.1 + α₁ • e₁.2.2 = (1 - α₂) • e₂.2.1 + α₂ • e₂.2.2 :=
    hSkelTransfer skelEdges2D (fun e he => (hSkelNe e he).1)
      (fun e₁ he₁ e₂ he₂ =>
        ⟨(hSkelEnd e₁ he₁ e₂ he₂).1.mp, (hSkelEnd e₁ he₁ e₂ he₂).2.1.mp,
         (hSkelEnd e₁ he₁ e₂ he₂).2.2.1.mp, (hSkelEnd e₁ he₁ e₂ he₂).2.2.2.mp⟩)
      hSkelOpen₁
  have hBwdTransfer : ∀ e₁ ∈ skelEdges2D, ∀ e₂ ∈ skelEdges2D,
      ∀ α₁ ∈ Set.Icc (0 : ℝ) 1, ∀ α₂ ∈ Set.Icc (0 : ℝ) 1,
      (1 - α₁) • e₁.2.1 + α₁ • e₁.2.2 = (1 - α₂) • e₂.2.1 + α₂ • e₂.2.2 →
      (1 - α₁) • e₁.1.1 + α₁ • e₁.1.2 = (1 - α₂) • e₂.1.1 + α₂ • e₂.1.2 := by
    intro e₁ he₁ e₂ he₂ α₁ hα₁ α₂ hα₂ hEq
    refine hSkelTransfer (skelEdges2D.map Prod.swap)
      (by
        intro s hs
        rcases List.mem_map.mp hs with ⟨e, he, rfl⟩
        exact (hSkelNe e he).2)
      (by
        intro s₁ hs₁ s₂ hs₂
        rcases List.mem_map.mp hs₁ with ⟨a, ha, rfl⟩
        rcases List.mem_map.mp hs₂ with ⟨b, hb, rfl⟩
        exact ⟨(hSkelEnd a ha b hb).1.mpr, (hSkelEnd a ha b hb).2.1.mpr,
          (hSkelEnd a ha b hb).2.2.1.mpr, (hSkelEnd a ha b hb).2.2.2.mpr⟩)
      (by
        intro s₁ hs₁ s₂ hs₂ p hp
        rcases List.mem_map.mp hs₁ with ⟨a, ha, rfl⟩
        rcases List.mem_map.mp hs₂ with ⟨b, hb, rfl⟩
        obtain ⟨hNotEnd, hInt⟩ := hSkelOpen₂ a ha b hb p hp
        refine ⟨hNotEnd, fun hp' => ?_⟩
        rcases hInt hp' with rfl | ⟨h1, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h2, h1⟩)
      e₁.swap (List.mem_map_of_mem he₁) e₂.swap (List.mem_map_of_mem he₂) α₁ hα₁ α₂ hα₂ hEq
  have hEdgeToSkel : ∀ f : Fin 14, ∀ p ∈ polyEdgeSet2D (Q₁ f),
      ∃ e ∈ skelEdges2D, ∃ β ∈ Set.Icc (0 : ℝ) 1,
        p = (1 - β) • e.1.1 + β • e.1.2 ∧
        Ψ f p = (1 - β) • e.2.1 + β • e.2.2 := by
    intro f p hp
    simp only [polyEdgeSet2D, Set.mem_iUnion] at hp
    rcases hp with ⟨i, u, v, hu, hv, huv, rfl⟩
    have hv_icc : v ∈ Set.Icc (0 : ℝ) 1 := ⟨hv, by linarith⟩
    have hu_eq : u = 1 - v := by linarith
    rw [hu_eq]
    have hAff := (hFaces f).2.2.2.1 i v hv_icc
    have hMemSkel := (hFaces f).2.2.2.2.1 i
    dsimp only at hAff hMemSkel
    rcases hMemSkel with hFwd | hRev
    · exact ⟨_, hFwd, v, hv_icc, rfl, hAff⟩
    · refine ⟨_, hRev, 1 - v, ⟨by linarith, by linarith⟩, ?_, ?_⟩
      · ext <;> simp <;> ring
      · rw [hAff]; ext <;> simp <;> ring
  have hOverlap : ∀ f g : Fin 14, ∀ p ∈ D₁ f, p ∈ D₁ g → Ψ f p = Ψ g p := by
    intro f g p hpf hpg
    by_cases hfg : f = g
    · subst hfg; rfl
    · have hp_edges := hDisj₁ f g hfg ⟨hpf, hpg⟩
      obtain ⟨e₁, he₁, β₁, hβ₁, hp₁, hΨ₁⟩ := hEdgeToSkel f p hp_edges.1
      obtain ⟨e₂, he₂, β₂, hβ₂, hp₂, hΨ₂⟩ := hEdgeToSkel g p hp_edges.2
      rw [hΨ₁, hΨ₂]
      exact hFwdTransfer e₁ he₁ e₂ he₂ β₁ hβ₁ β₂ hβ₂ (hp₁.symm.trans hp₂)
  let f₂D : ℝ × ℝ → ℝ × ℝ := fun p =>
    @dite (ℝ × ℝ) (∃ f : Fin 14, p ∈ D₁ f) (Classical.propDecidable _)
      (fun hp => Ψ (Classical.choose hp) p) (fun _ => (0, 0))
  have hf₂D_eq : ∀ f : Fin 14, ∀ p ∈ D₁ f, f₂D p = Ψ f p := by
    intro f p hpf
    have hp : ∃ g : Fin 14, p ∈ D₁ g := ⟨f, hpf⟩
    dsimp only [f₂D]
    rw [dif_pos hp]
    exact hOverlap (Classical.choose hp) f p (Classical.choose_spec hp) hpf
  have hInj₂D : Set.InjOn f₂D (closedSquare2 R₁) := by
    intro u hu v hv hEq
    rw [← hCov₁] at hu hv
    simp only [Set.mem_iUnion] at hu hv
    rcases hu with ⟨f, t_u, htu, hut⟩
    rcases hv with ⟨g, t_v, htv, hvt⟩
    have huf : u ∈ D₁ f := Set.mem_biUnion htu hut
    have hvg : v ∈ D₁ g := Set.mem_biUnion htv hvt
    rw [hf₂D_eq f u huf, hf₂D_eq g v hvg] at hEq
    by_cases hfg : f = g
    · subst hfg
      exact (hFaces f).1.injOn huf hvg hEq
    · have hCodMem : Ψ f u ∈ D₂ f ∩ D₂ g :=
        ⟨(hFaces f).1.mapsTo huf, hEq ▸ (hFaces g).1.mapsTo hvg⟩
      have hCodEdges := hDisj₂ f g hfg hCodMem
      have hu_edge : u ∈ polyEdgeSet2D (Q₁ f) := (hFaces f).2.2.1 u huf hCodEdges.1
      have hv_edge : v ∈ polyEdgeSet2D (Q₁ g) :=
        (hFaces g).2.2.1 v hvg (hEq ▸ hCodEdges.2)
      obtain ⟨e₁, he₁, β₁, hβ₁, hu₁, hΨ₁⟩ := hEdgeToSkel f u hu_edge
      obtain ⟨e₂, he₂, β₂, hβ₂, hv₂, hΨ₂⟩ := hEdgeToSkel g v hv_edge
      rw [hu₁, hv₂]
      exact hBwdTransfer e₁ he₁ e₂ he₂ β₁ hβ₁ β₂ hβ₂ (hΨ₁.symm.trans (hEq.trans hΨ₂))
  let allCells := (List.finRange 14).flatMap cells
  have hCovAllCells : (⋃ c ∈ allCells, halfPlaneSet2D c.1) = closedSquare2 R₁ := by
    rw [← hCov₁]
    ext p
    simp only [allCells, Set.mem_iUnion, List.mem_flatMap, List.mem_finRange, true_and]
    constructor
    · rintro ⟨c, ⟨f, hcf⟩, hpc⟩
      have hpD : p ∈ D₁ f := by
        rw [← (hFaces f).2.2.2.2.2.1]
        exact Set.mem_biUnion hcf hpc
      simp only [D₁, Set.mem_iUnion] at hpD
      exact ⟨f, hpD⟩
    · rintro ⟨f, t, ht, hpt⟩
      have hpf : p ∈ D₁ f := Set.mem_biUnion ht hpt
      rw [← (hFaces f).2.2.2.2.2.1] at hpf
      simp only [Set.mem_iUnion] at hpf
      rcases hpf with ⟨c, hcf, hpc⟩
      exact ⟨c, ⟨f, hcf⟩, hpc⟩
  have hAllCellsAff : ∀ c ∈ allCells,
      0 < detAff2D c.2 ∧ ∀ p ∈ halfPlaneSet2D c.1, f₂D p = evalAff2D c.2 p := by
    intro c hc
    simp only [allCells, List.mem_flatMap, List.mem_finRange, true_and] at hc
    rcases hc with ⟨f, hcf⟩
    obtain ⟨hdet, heval⟩ := (hFaces f).2.2.2.2.2.2 c hcf
    refine ⟨hdet, fun p hp => ?_⟩
    have hpD : p ∈ D₁ f := by
      rw [← (hFaces f).2.2.2.2.2.1]
      exact Set.mem_biUnion hcf hp
    rw [hf₂D_eq f p hpD, heval p hp]
  have hClosedHP : ∀ H : List ((ℝ × ℝ) × ℝ), IsClosed (halfPlaneSet2D H) := by
    intro H
    have hEq : halfPlaneSet2D H = ⋂ h ∈ H, {p : ℝ × ℝ | h.1.1 * p.1 + h.1.2 * p.2 ≤ h.2} := by
      ext p; simp [halfPlaneSet2D]
    rw [hEq]
    exact isClosed_biInter fun h _ => isClosed_le (by fun_prop) continuous_const
  have hCont₂D : ContinuousOn f₂D (closedSquare2 R₁) := by
    rw [continuousOn_iff_isClosed]
    intro t ht
    let u : Set (ℝ × ℝ) := ⋃ c ∈ allCells, (evalAff2D c.2 ⁻¹' t ∩ halfPlaneSet2D c.1)
    have hu_closed : IsClosed u := by
      refine allCells.finite_toSet.isClosed_biUnion fun c _ => ?_
      have hContAff : Continuous (evalAff2D c.2) := by
        dsimp [evalAff2D]; fun_prop
      exact (ht.preimage hContAff).inter (hClosedHP c.1)
    refine ⟨u, hu_closed, ?_⟩
    ext p
    simp only [u, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion]
    constructor
    · rintro ⟨hft, hpSq⟩
      have hpSq' : p ∈ ⋃ c ∈ allCells, halfPlaneSet2D c.1 := by
        rw [hCovAllCells]; exact hpSq
      simp only [Set.mem_iUnion] at hpSq'
      rcases hpSq' with ⟨c, hc, hpc⟩
      refine ⟨⟨c, hc, ?_, hpc⟩, hpSq⟩
      rw [← (hAllCellsAff c hc).2 p hpc]; exact hft
    · rintro ⟨⟨c, hc, hct, hpc⟩, hpSq⟩
      rw [(hAllCellsAff c hc).2 p hpc]
      exact ⟨hct, hpSq⟩
  have hSkel2D : ∀ e ∈ skelEdges2D, ∀ α ∈ Set.Icc (0 : ℝ) 1,
      f₂D ((1 - α) • e.1.1 + α • e.1.2) = (1 - α) • e.2.1 + α • e.2.2 := by
    intro e he α hα
    obtain ⟨f, i, hlen_e, he_cases⟩ := hSkelInPoly e he
    let i1 := (i.val + 1) % (Q₁ f).length
    let a₁ := (Q₁ f)[i.val]'i.isLt
    let b₁ := (Q₁ f)[i1]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
    let a₂ := (Q₂ f)[i.val]'(Nat.lt_of_lt_of_eq i.isLt (hlenFace f))
    let b₂ := (Q₂ f)[i1]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) (hlenFace f))
    rcases he_cases with rfl | rfl
    · have hp_edge : (1 - α) • a₁ + α • b₁ ∈ polyEdgeSet2D (Q₁ f) := by
        simp only [polyEdgeSet2D, Set.mem_iUnion]
        exact ⟨i, 1 - α, α, by linarith [hα.2], hα.1, by ring, rfl⟩
      have hp_D₁ : (1 - α) • a₁ + α • b₁ ∈ D₁ f := (hFaces f).2.1 hp_edge
      rw [hf₂D_eq f _ hp_D₁]
      exact (hFaces f).2.2.2.1 i α hα
    · let β := 1 - α
      have hβ : β ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
      have hp_swap : (1 - α) • b₁ + α • a₁ = (1 - β) • a₁ + β • b₁ := by
        dsimp [β]; ext <;> simp <;> ring
      have hp_edge : (1 - β) • a₁ + β • b₁ ∈ polyEdgeSet2D (Q₁ f) := by
        simp only [polyEdgeSet2D, Set.mem_iUnion]
        exact ⟨i, 1 - β, β, by linarith [hβ.2], hβ.1, by ring, rfl⟩
      have hp_D₁ : (1 - β) • a₁ + β • b₁ ∈ D₁ f := (hFaces f).2.1 hp_edge
      rw [hp_swap, hf₂D_eq f _ hp_D₁, (hFaces f).2.2.2.1 i β hβ]
      dsimp [β, a₂, b₂]; ext <;> simp <;> ring
  
  let F : R3 → R3 := fun x =>
    BraidClosure.mkR3 (f₂D (projXY x)).1 (f₂D (projXY x)).2 (projZ x)
  have hContProjXY : Continuous projXY :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).prodMk
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1)
  have hContProjZ : Continuous projZ :=
    PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2
  have hContMkR3 : Continuous (fun q : (ℝ × ℝ) × ℝ => BraidClosure.mkR3 q.1.1 q.1.2 q.2) := by
    unfold BraidClosure.mkR3
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · dsimp; exact continuous_fst.comp continuous_fst
    · dsimp; exact continuous_snd.comp continuous_fst
    · dsimp; exact continuous_snd
  have hMapsCubeSq : Set.MapsTo projXY (closedCube3 R₁) (closedSquare2 R₁) :=
    fun x hx => ⟨hx 0, hx 1⟩
  have hContF : ContinuousOn F (closedCube3 R₁) := by
    have hF_comp : F = (fun q : (ℝ × ℝ) × ℝ => BraidClosure.mkR3 q.1.1 q.1.2 q.2) ∘
        (fun x : R3 => (f₂D (projXY x), projZ x)) := rfl
    rw [hF_comp]
    exact hContMkR3.comp_continuousOn
      ((hCont₂D.comp hContProjXY.continuousOn hMapsCubeSq).prodMk hContProjZ.continuousOn)
  have hInjF : Set.InjOn F (closedCube3 R₁) := by
    intro x hx y hy hEq
    have h0 : (F x) 0 = (F y) 0 := congr_arg (fun v : R3 => v 0) hEq
    have h1 : (F x) 1 = (F y) 1 := congr_arg (fun v : R3 => v 1) hEq
    have h2 : (F x) 2 = (F y) 2 := congr_arg (fun v : R3 => v 2) hEq
    simp only [F, BraidClosure.mkR3, projZ, Fin.val_zero, Fin.val_one, Fin.val_two,
      ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one] at h0 h1 h2
    have hxy : projXY x = projXY y :=
      hInj₂D (hMapsCubeSq hx) (hMapsCubeSq hy) (Prod.ext h0 h1)
    ext i
    fin_cases i
    · exact congr_arg Prod.fst hxy
    · exact congr_arg Prod.snd hxy
    · exact h2
  let planes : List (R3 × ℝ) :=
    (allCells.flatMap Prod.fst).map (fun h => (BraidClosure.mkR3 h.1.1 h.1.2 0, h.2))
  have hInnerPlane : ∀ (ν₁ ν₂ : ℝ) (x : R3),
      inner ℝ (BraidClosure.mkR3 ν₁ ν₂ 0) x = ν₁ * (projXY x).1 + ν₂ * (projXY x).2 := by
    intro ν₁ ν₂ x
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [BraidClosure.mkR3, projXY]
    ring
  refine ⟨F, ⟨hR₁, hContF, hInjF, planes, ?_⟩, ?_⟩
  · intro C hC_cube hC_conv hOneSided
    rcases C.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · exact ⟨AffineMap.id ℝ R3, by simp, Set.eqOn_empty F _⟩
    · have hx₀_sq : projXY x₀ ∈ closedSquare2 R₁ := hMapsCubeSq (hC_cube hx₀)
      rw [← hCovAllCells] at hx₀_sq
      simp only [Set.mem_iUnion] at hx₀_sq
      rcases hx₀_sq with ⟨c_init, hc_init, _⟩
      let m := allCells.length
      have hm_pos : 0 < m := List.length_pos_of_mem hc_init
      have hExistsCell : ∃ c ∈ allCells, ∀ x ∈ C, projXY x ∈ halfPlaneSet2D c.1 := by
        by_contra hNoCell
        push_neg at hNoCell
        have hViol : ∀ idx : Fin m,
            ∃ x ∈ C, ∃ h ∈ (allCells[idx.val]'idx.isLt).1,
              h.2 < h.1.1 * (projXY x).1 + h.1.2 * (projXY x).2 := by
          intro idx
          obtain ⟨x, hxC, hxNot⟩ := hNoCell (allCells[idx.val]'idx.isLt) (List.getElem_mem _)
          simp only [halfPlaneSet2D, Set.mem_setOf_eq, not_forall, not_le] at hxNot
          rcases hxNot with ⟨h, hh, hlt⟩
          exact ⟨x, hxC, h, hh, hlt⟩
        choose x_fn hx_mem h_fn hh_mem hh_gt using hViol
        have hGeAll : ∀ idx : Fin m, ∀ x ∈ C,
            (h_fn idx).2 ≤ (h_fn idx).1.1 * (projXY x).1 + (h_fn idx).1.2 * (projXY x).2 := by
          intro idx x hxC
          let p_idx : R3 × ℝ := (BraidClosure.mkR3 (h_fn idx).1.1 (h_fn idx).1.2 0, (h_fn idx).2)
          have hp_mem : p_idx ∈ planes := by
            simp only [planes, List.mem_map, List.mem_flatMap]
            exact ⟨h_fn idx, ⟨allCells[idx.val]'idx.isLt, List.getElem_mem _, hh_mem idx⟩, rfl⟩
          rcases hOneSided p_idx hp_mem with hLe | hGe
          · exfalso
            have hAt := hLe (x_fn idx) (hx_mem idx)
            dsimp only [p_idx] at hAt
            rw [hInnerPlane] at hAt
            linarith [hh_gt idx]
          · have hAt := hGe x hxC
            dsimp only [p_idx] at hAt
            rw [hInnerPlane] at hAt
            exact hAt
        have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
        have hm_inv_pos : 0 < (1 / (m : ℝ)) := one_div_pos.mpr (Nat.cast_pos.mpr hm_pos)
        have hw_sum : ∑ _j : Fin m, (1 / (m : ℝ)) = 1 := by
          simp [Finset.sum_const, hm_ne]
        let x_star : R3 := ∑ j : Fin m, (1 / (m : ℝ)) • x_fn j
        have hx_star_C : x_star ∈ C :=
          hC_conv.sum_mem (fun _ _ => hm_inv_pos.le) hw_sum (fun j _ => hx_mem j)
        have hx_star_sq : projXY x_star ∈ closedSquare2 R₁ := hMapsCubeSq (hC_cube hx_star_C)
        rw [← hCovAllCells] at hx_star_sq
        simp only [Set.mem_iUnion] at hx_star_sq
        rcases hx_star_sq with ⟨c₀, hc₀_mem, hx_star_c₀⟩
        rcases List.mem_iff_getElem.mp hc₀_mem with ⟨i₀, hi₀, rfl⟩
        let idx₀ : Fin m := ⟨i₀, hi₀⟩
        have hStarLe : (h_fn idx₀).1.1 * (projXY x_star).1 +
            (h_fn idx₀).1.2 * (projXY x_star).2 ≤ (h_fn idx₀).2 :=
          hx_star_c₀ (h_fn idx₀) (hh_mem idx₀)
        let ν₀ : R3 := BraidClosure.mkR3 (h_fn idx₀).1.1 (h_fn idx₀).1.2 0
        have hStarInner : inner ℝ ν₀ x_star =
            ∑ j : Fin m, (1 / (m : ℝ)) *
              ((h_fn idx₀).1.1 * (projXY (x_fn j)).1 + (h_fn idx₀).1.2 * (projXY (x_fn j)).2) := by
          dsimp only [x_star]
          rw [inner_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [inner_smul_right, hInnerPlane]
        have hRhsSum : (h_fn idx₀).2 = ∑ _j : Fin m, (1 / (m : ℝ)) * (h_fn idx₀).2 := by
          rw [← Finset.sum_mul, hw_sum, one_mul]
        have hSumLt : ∑ _j : Fin m, (1 / (m : ℝ)) * (h_fn idx₀).2 <
            ∑ j : Fin m, (1 / (m : ℝ)) *
              ((h_fn idx₀).1.1 * (projXY (x_fn j)).1 + (h_fn idx₀).1.2 * (projXY (x_fn j)).2) := by
          refine Finset.sum_lt_sum (fun j _ => ?_) ⟨idx₀, Finset.mem_univ idx₀, ?_⟩
          · exact mul_le_mul_of_nonneg_left (hGeAll idx₀ (x_fn j) (hx_mem j)) hm_inv_pos.le
          · exact mul_lt_mul_of_pos_left (hh_gt idx₀) hm_inv_pos
        rw [← hRhsSum, ← hStarInner, hInnerPlane] at hSumLt
        linarith
      rcases hExistsCell with ⟨c₀, hc₀, hC_in_c₀⟩
      obtain ⟨hDet_c₀, hEval_c₀⟩ := hAllCellsAff c₀ hc₀
      let m00 := c₀.2.1.1
      let m01 := c₀.2.1.2
      let m10 := c₀.2.2.1.1
      let m11 := c₀.2.2.1.2
      let b0 := c₀.2.2.2.1
      let b1 := c₀.2.2.2.2
      let L : R3 →ₗ[ℝ] R3 := {
        toFun := fun x => BraidClosure.mkR3 (m00 * x 0 + m01 * x 1) (m10 * x 0 + m11 * x 1) (x 2)
        map_add' := fun x y => by ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
        map_smul' := fun r x => by ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
      }
      let A : R3 →ᵃ[ℝ] R3 := L.toAffineMap + AffineMap.const ℝ R3 (BraidClosure.mkR3 b0 b1 0)
      have hALin : A.linear = L := by
        simp [A, AffineMap.add_linear, LinearMap.toAffineMap_linear, AffineMap.const_linear]
      have hDetL : LinearMap.det L = detAff2D c₀.2 := by
        let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
        rw [← LinearMap.det_toMatrix b L, Matrix.det_fin_three]
        simp [b, L, detAff2D, m00, m01, m10, m11, LinearMap.toMatrix_apply,
          OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
          EuclideanSpace.basisFun_apply, EuclideanSpace.single, Pi.single_apply,
          BraidClosure.mkR3]
      refine ⟨A, ?_, ?_⟩
      · rw [hALin, hDetL]; exact hDet_c₀
      · intro x hxC
        have hf_eq : f₂D (projXY x) = evalAff2D c₀.2 (projXY x) := hEval_c₀ (projXY x) (hC_in_c₀ x hxC)
        ext i
        fin_cases i
        · have h0 := congr_arg Prod.fst hf_eq
          simpa [F, A, L, evalAff2D, projXY, projZ, m00, m01, b0, BraidClosure.mkR3] using h0
        · have h1 := congr_arg Prod.snd hf_eq
          simpa [F, A, L, evalAff2D, projXY, projZ, m10, m11, b1, BraidClosure.mkR3] using h1
        · simp [F, A, L, projZ, BraidClosure.mkR3]
  · intro e he α hα z₀ z₁
    let x := BraidClosure.mkR3
      ((1 - α) * e.1.1.1 + α * e.1.2.1)
      ((1 - α) * e.1.1.2 + α * e.1.2.2)
      ((1 - α) * z₀ + α * z₁)
    have hxy : projXY x = (1 - α) • e.1.1 + α • e.1.2 := by
      ext <;> simp [x, projXY, BraidClosure.mkR3]
    have hz : projZ x = (1 - α) * z₀ + α * z₁ := by
      simp [x, projZ, BraidClosure.mkR3]
    change F x = _
    dsimp only [F]
    rw [hxy, hz, hSkel2D e he α hα]
    rfl


theorem normalized_mirror_polygons_cube_pl_embed (P₁ P₂ : PLKnot)
    (hNorm₁ : IsNormalizedMirrorPolygon P₁)
    (hNorm₂ : IsNormalizedMirrorPolygon P₂)
    (R : ℝ) (hR : 0 < R)
    (hInHalf : P₁.image ⊆ openCube3 (R / 2)) :
    ∃ F : R3 → R3,
      IsOrientPreservingCubePLEmbed R F ∧
      F '' P₁.image = P₂.image :=
by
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
    normalized_mirror_pair_matched_14_cell_complex
      hWind hTriOnly P₁ P₂ hNorm₁ hNorm₂ R hR hInHalf
  have hEx₁ : ∀ f : Fin 14,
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
  have hEx₂ : ∀ f : Fin 14,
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
  have hPolysHomeo : ∀ f : Fin 14,
      ∃ hlen : (Q₁ f).length = (Q₂ f).length,
        (∀ p ∈ Q₁ f, p ∈ closedSquare2 R) ∧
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
    paste_polygon_pairings_and_lift_3d_cube
      R R₂ hR hR₂ skelEdges2D Q₁ Q₂ tris₁ uTris₁ tris₂ uTris₂ Φ₁ Φ₂
      hSkelNe hSkelInPoly hSkelEnd hSkelOpen₁ hSkelOpen₂
      hPolysHomeo hCov₁ hDisj₁ hDisj₂
  refine ⟨F, hPL_F, ?_⟩
  have hMkR3Comb : ∀ (A B : R3) (α : ℝ),
      BraidClosure.mkR3
        ((1 - α) * (projXY A).1 + α * (projXY B).1)
        ((1 - α) * (projXY A).2 + α * (projXY B).2)
        ((1 - α) * projZ A + α * projZ B) =
      (1 - α) • A + α • B := by
    intro A B α
    ext i
    fin_cases i <;> simp [BraidClosure.mkR3, projXY, projZ]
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


theorem conway_mirror_and_diagram_unique (C₀ B_init : Knot)
    (hC₀_proj : ProjectsDirectlyTo C₀ conwayDiagram)
    (hC₀_trace : ZeroTraceEmbedsInR4 C₀)
    (hB_proj : ProjectsDirectlyTo B_init mirrorConwayDiagram) :
    ∃ C_star : Knot,
      ProjectsDirectlyTo C_star mirrorConwayDiagram ∧
      ZeroTraceEmbedsInR4 C_star ∧
      (∃ Φ : AmbientIsotopy, Φ.H 1 '' Set.range C_star.curve = Set.range B_init.curve) :=
by
  have hSmooth_symm : ∀ {A B : Set R3},
      SmoothlyAmbIsotopicSet A B → SmoothlyAmbIsotopicSet B A := by
    rintro A B ⟨Φ, hΦ⟩
    refine ⟨{
      H := Φ.Hinv
      Hinv := Φ.H
      smooth := Φ.smooth_inv
      smooth_inv := Φ.smooth
      inv_left := Φ.inv_right
      inv_right := Φ.inv_left
      start := by
        funext x
        calc Φ.Hinv 0 x = Φ.Hinv 0 (Φ.H 0 x) := by rw [Φ.start]; rfl
          _ = x := Φ.inv_left 0 x
    }, ?_⟩
    rw [← hΦ, Set.image_image]
    simp only [Φ.inv_left 1, Set.image_id']
  have hSmooth_trans : ∀ {A B C : Set R3},
      SmoothlyAmbIsotopicSet A B →
      SmoothlyAmbIsotopicSet B C →
      SmoothlyAmbIsotopicSet A C := by
    rintro A B C ⟨Φ₁, hΦ₁⟩ ⟨Φ₂, hΦ₂⟩
    refine ⟨{
      H := fun t x => Φ₂.H t (Φ₁.H t x)
      Hinv := fun t z => Φ₁.Hinv t (Φ₂.Hinv t z)
      smooth := by
        rw [show (Function.uncurry fun t x => Φ₂.H t (Φ₁.H t x)) =
          ((Function.uncurry Φ₂.H) ∘ fun p : ℝ × R3 => (p.1, Function.uncurry Φ₁.H p)) from rfl]
        exact Φ₂.smooth.comp (contDiff_fst.prodMk Φ₁.smooth)
      smooth_inv := by
        rw [show (Function.uncurry fun t z => Φ₁.Hinv t (Φ₂.Hinv t z)) =
          ((Function.uncurry Φ₁.Hinv) ∘ fun p : ℝ × R3 => (p.1, Function.uncurry Φ₂.Hinv p)) from rfl]
        exact Φ₁.smooth_inv.comp (contDiff_fst.prodMk Φ₂.smooth_inv)
      inv_left := fun t x => by
        rw [Φ₂.inv_left, Φ₁.inv_left]
      inv_right := fun t z => by
        rw [Φ₁.inv_right, Φ₂.inv_right]
      start := by
        funext x
        simp [Φ₁.start, Φ₂.start]
    }, ?_⟩
    dsimp only
    rw [← Set.image_image, hΦ₁, hΦ₂]
  obtain ⟨C_star, hC_star_proj, hC_star_trace⟩ :=
    conway_reflectZ_projection_and_trace C₀ hC₀_proj hC₀_trace
  obtain ⟨C_al, hIso_C1, hC_al⟩ :=
    spherical_mobius_east_ray_align C_star hC_star_proj
  obtain ⟨B_al, hIso_B1, hB_al⟩ :=
    spherical_mobius_east_ray_align B_init hB_proj
  obtain ⟨P₀_C, P_C, ε_C, K_C, hSimp0_C, hVal_C, hKC, hIso_C2, hDelta_C, hNorm_C⟩ :=
    east_aligned_knot_to_flat_polygon C_al hC_al
  obtain ⟨P₀_B, P_B, ε_B, K_B, hSimp0_B, hVal_B, hKB, hIso_B2, hDelta_B, hNorm_B⟩ :=
    east_aligned_knot_to_flat_polygon B_al hB_al
  let S : ℝ := (P_C.vertices.map (fun v : R3 => ‖v‖)).sum
  let R : ℝ := 2 * (S + 1)
  have hListNonneg : ∀ x ∈ P_C.vertices.map (fun v : R3 => ‖v‖), (0 : ℝ) ≤ x := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨v, _, rfl⟩
    exact norm_nonneg v
  have hS_nonneg : 0 ≤ S := List.sum_nonneg hListNonneg
  have hR : 0 < R := by dsimp only [R]; linarith
  have hInHalf : P_C.image ⊆ openCube3 (R / 2) := by
    rintro y ⟨t, ht, rfl⟩
    have hn3 : 3 ≤ P_C.vertices.length := P_C.three_le
    have hn_ne : P_C.vertices.length ≠ 0 := by omega
    have hn_pos : 0 < P_C.vertices.length := by omega
    have hn_rpos : (0 : ℝ) < (P_C.vertices.length : ℝ) := Nat.cast_pos.mpr hn_pos
    rcases ht with ⟨ht0, htn⟩
    have hdiv_nonneg : 0 ≤ t / (P_C.vertices.length : ℝ) := div_nonneg ht0 (le_of_lt hn_rpos)
    have hdiv_lt_one : t / (P_C.vertices.length : ℝ) < 1 := (div_lt_one hn_rpos).mpr htn
    have hfloor_div : Int.floor (t / (P_C.vertices.length : ℝ)) = 0 := by
      rw [Int.floor_eq_iff]
      norm_num
      exact ⟨hdiv_nonneg, hdiv_lt_one⟩
    let s : ℝ := t - (P_C.vertices.length : ℝ) * (Int.floor (t / (P_C.vertices.length : ℝ)) : ℝ)
    have hs_eq : s = t := by
      dsimp only [s]
      rw [hfloor_div]
      ring
    have hs0 : 0 ≤ s := by linarith
    let k : ℕ := (Int.floor s).toNat
    have hfloor_s_nonneg : 0 ≤ Int.floor s := Int.floor_nonneg.mpr hs0
    have hk_int : (k : ℤ) = Int.floor s := Int.toNat_of_nonneg hfloor_s_nonneg
    have hk_real : (k : ℝ) = (Int.floor s : ℝ) := by exact_mod_cast hk_int
    let α : ℝ := s - (k : ℝ)
    have hα0 : 0 ≤ α := by
      dsimp only [α]
      rw [hk_real]
      linarith [Int.floor_le s]
    have hα1 : α < 1 := by
      dsimp only [α]
      rw [hk_real]
      linarith [Int.lt_floor_add_one s]
    have h1α0 : 0 ≤ 1 - α := by linarith
    let v₀ : R3 := P_C.vertices[k % P_C.vertices.length]'(Nat.mod_lt _ hn_pos)
    let v₁ : R3 := P_C.vertices[(k + 1) % P_C.vertices.length]'(Nat.mod_lt _ hn_pos)
    have hcurve_eq : plCurve P_C.vertices t = (1 - α) • v₀ + α • v₁ := by
      simp only [plCurve, hn_ne, ↓reduceDIte]
      rfl
    have hv₀_le : ‖v₀‖ ≤ S :=
      List.single_le_sum hListNonneg ‖v₀‖ (List.mem_map.mpr ⟨v₀, List.getElem_mem _, rfl⟩)
    have hv₁_le : ‖v₁‖ ≤ S :=
      List.single_le_sum hListNonneg ‖v₁‖ (List.mem_map.mpr ⟨v₁, List.getElem_mem _, rfl⟩)
    have hnorm_lt : ‖plCurve P_C.vertices t‖ < R / 2 := by
      rw [hcurve_eq]
      have htri : ‖(1 - α) • v₀ + α • v₁‖ ≤ (1 - α) * ‖v₀‖ + α * ‖v₁‖ := by
        calc ‖(1 - α) • v₀ + α • v₁‖
            ≤ ‖(1 - α) • v₀‖ + ‖α • v₁‖ := norm_add_le _ _
          _ = ‖1 - α‖ * ‖v₀‖ + ‖α‖ * ‖v₁‖ := by rw [norm_smul, norm_smul]
          _ = (1 - α) * ‖v₀‖ + α * ‖v₁‖ := by
              rw [Real.norm_of_nonneg h1α0, Real.norm_of_nonneg hα0]
      have hcomb : (1 - α) * ‖v₀‖ + α * ‖v₁‖ ≤ S := by
        calc (1 - α) * ‖v₀‖ + α * ‖v₁‖
            ≤ (1 - α) * S + α * S :=
              add_le_add (mul_le_mul_of_nonneg_left hv₀_le h1α0)
                (mul_le_mul_of_nonneg_left hv₁_le hα0)
          _ = S := by ring
      dsimp only [R]
      linarith
    intro i
    have hcoord : |plCurve P_C.vertices t i| ≤ ‖plCurve P_C.vertices t‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (plCurve P_C.vertices t) i
    exact lt_of_le_of_lt hcoord hnorm_lt
  have hInFull : P_C.image ⊆ openCube3 R := by
    intro y hy i
    exact lt_trans (hInHalf hy i) (by linarith)
  obtain ⟨F, hPL_F, hF_img⟩ :=
    normalized_mirror_polygons_cube_pl_embed P_C P_B hNorm_C hNorm_B R hR hInHalf
  obtain ⟨P_small, Q_F, A₀, hSimple_small, hSimple_QF, hDet_A₀, hQF_img, hDelta_PC_small,
      hDelta_QF_map⟩ :=
    cube_pl_embed_reduces_to_single_affine P_C hNorm_C.1 R hR hInFull F hPL_F
  obtain ⟨Q_small, hQ_verts, _, hDelta_small_A⟩ :=
    pl_gl3_pos_affine_delta_equiv P_small hSimple_small A₀ hDet_A₀
  have hDelta_QF_Qsmall : PLDeltaEquiv Q_F Q_small :=
    hDelta_QF_map Q_small hQ_verts
  have hDelta_QF_PB : PLDeltaEquiv Q_F P_B :=
    pl_same_image_delta_equiv Q_F P_B hSimple_QF hNorm_B.1 (hQF_img.trans hF_img)
  have h01 : Relation.EqvGen PLDeltaStep P₀_C.vertices P_C.vertices := hDelta_C.2.2
  have h12 : Relation.EqvGen PLDeltaStep P_C.vertices P_small.vertices := hDelta_PC_small.2.2
  have h23 : Relation.EqvGen PLDeltaStep P_small.vertices Q_small.vertices := hDelta_small_A.2.2
  have h34 : Relation.EqvGen PLDeltaStep Q_small.vertices Q_F.vertices :=
    Relation.EqvGen.symm _ _ hDelta_QF_Qsmall.2.2
  have h45 : Relation.EqvGen PLDeltaStep Q_F.vertices P_B.vertices := hDelta_QF_PB.2.2
  have h56 : Relation.EqvGen PLDeltaStep P_B.vertices P₀_B.vertices :=
    Relation.EqvGen.symm _ _ hDelta_B.2.2
  have hDelta_0 : PLDeltaEquiv P₀_C P₀_B :=
    ⟨hSimp0_C, hSimp0_B,
      Relation.EqvGen.trans _ _ _ h01
        (Relation.EqvGen.trans _ _ _ h12
          (Relation.EqvGen.trans _ _ _ h23
            (Relation.EqvGen.trans _ _ _ h34
              (Relation.EqvGen.trans _ _ _ h45 h56))))⟩
  have hIso_mid : SmoothlyAmbIsotopicSet (Set.range K_C.curve) (Set.range K_B.curve) :=
    pl_delta_equiv_rounded_smooth_isotopic P₀_C P₀_B hDelta_0
      ε_C ε_B hVal_C hVal_B K_C K_B hKC hKB
  have hIso_final : SmoothlyAmbIsotopicSet (Set.range C_star.curve) (Set.range B_init.curve) :=
    hSmooth_trans hIso_C1
      (hSmooth_trans hIso_C2
        (hSmooth_trans hIso_mid
          (hSmooth_trans (hSmooth_symm hIso_B2) (hSmooth_symm hIso_B1))))
  exact ⟨C_star, hC_star_proj, hC_star_trace, hIso_final⟩


theorem rbg_annulus_gauss_shrink_birth_extract : RBGGaussHomotopyInv ∧
    (∀ (K : Knot) (m : ℤ) (τ : ℝ × (ℝ × ℝ) → R3)
        (f₀ : R3 × ℝ → R3 × ℝ) (f₂ : (ℝ × ℝ) × (ℝ × ℝ) → R3 × ℝ) (S : Set R3),
      HasRBGHandle K m τ f₀ f₂ →
      IsClosed S →
      Disjoint (Set.range K.curve) S →
      ∃ η ∈ Set.Ioo (0 : ℝ) 1,
        HasRBGHandle K m (fun p => τ (p.1, (η * p.2.1, η * p.2.2))) f₀
          (fun p => f₂ (p.1, (η * p.2.1, η * p.2.2))) ∧
        Disjoint ((fun p => τ (p.1, (η * p.2.1, η * p.2.2))) '' Set.prod Set.univ (openDisk2 1)) S) ∧
    (∀ (B_init G_init : Knot),
      ZeroTraceEmbedsInR4 B_init →
      Disjoint (Set.range B_init.curve) rbgInitAvoid3 →
      IsStdMeridian G_init →
      RBGTraceEmbedsInR4 B_init 0 G_init 0) ∧
    (∀ (B_end G_end : Knot) (b_end : ℤ),
      RBGTraceEmbedsInR4 B_end b_end G_end 0 →
      (∀ θ : ℝ, 4 ≤ ‖G_end.curve θ‖) →
      ZeroTraceEmbedsInR4 G_end) :=
by
  
  have hGauss : RBGGaussHomotopyInv := by
    have norm_sq_r3 : ∀ v : R3, ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 := by
      intro v
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
    have norm_eq_sqrt_r3 : ∀ v : R3, ‖v‖ = Real.sqrt ((v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2) := by
      intro v
      rw [← norm_sq_r3, Real.sqrt_sq (norm_nonneg v)]
    have swap_int : ∀ {a b c d : ℝ}, a ≤ b → c ≤ d → ∀ {f : ℝ → ℝ → ℝ},
        Continuous (Function.uncurry f) →
        (∫ x in a..b, ∫ y in c..d, f x y) = ∫ y in c..d, ∫ x in a..b, f x y := by
      intro a b c d hab hcd f hf
      simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
      apply MeasureTheory.integral_integral_swap
      rw [MeasureTheory.Measure.prod_restrict]
      exact (hf.continuousOn.integrableOn_compact
        ((isCompact_Icc : IsCompact (Set.Icc a b)).prod
          (isCompact_Icc : IsCompact (Set.Icc c d)))).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    have biot_savart_deriv :
        ∀ {a b r : ℝ → R3} {a' b' r' : R3} {x : ℝ},
          HasDerivAt a a' x → HasDerivAt b b' x → HasDerivAt r r' x → r x ≠ 0 →
          HasDerivAt (fun y => det3Vec (a y) (b y) (r y) / ‖r y‖ ^ 3)
            (((det3Vec a' (b x) (r x) + det3Vec (a x) b' (r x) + det3Vec (a x) (b x) r') * ‖r x‖ ^ 2 -
                3 * (r x 0 * r' 0 + r x 1 * r' 1 + r x 2 * r' 2) * det3Vec (a x) (b x) (r x)) /
              ‖r x‖ ^ 5) x := by
      intro a b r a' b' r' x ha hb hr hr0
      have ha_i : ∀ i : Fin 3, HasDerivAt (fun y => a y i) (a' i) x :=
        fun i => (inscribedProjR3 i).hasFDerivAt.comp_hasDerivAt x ha
      have hb_i : ∀ i : Fin 3, HasDerivAt (fun y => b y i) (b' i) x :=
        fun i => (inscribedProjR3 i).hasFDerivAt.comp_hasDerivAt x hb
      have hr_i : ∀ i : Fin 3, HasDerivAt (fun y => r y i) (r' i) x :=
        fun i => (inscribedProjR3 i).hasFDerivAt.comp_hasDerivAt x hr
      have h_num : HasDerivAt (fun y => det3Vec (a y) (b y) (r y))
          (det3Vec a' (b x) (r x) + det3Vec (a x) b' (r x) + det3Vec (a x) (b x) r') x := by
        have hraw :=
          ((ha_i 0).mul (((hb_i 1).mul (hr_i 2)).sub ((hb_i 2).mul (hr_i 1)))).sub
            ((ha_i 1).mul (((hb_i 0).mul (hr_i 2)).sub ((hb_i 2).mul (hr_i 0)))) |>.add
            ((ha_i 2).mul (((hb_i 0).mul (hr_i 1)).sub ((hb_i 1).mul (hr_i 0))))
        have hfn :
            ((fun y => a y 0) * (((fun y => b y 1) * fun y => r y 2) - (fun y => b y 2) * fun y => r y 1) -
              (fun y => a y 1) * (((fun y => b y 0) * fun y => r y 2) - (fun y => b y 2) * fun y => r y 0) +
              (fun y => a y 2) * (((fun y => b y 0) * fun y => r y 1) - (fun y => b y 1) * fun y => r y 0)) =
            (fun y => det3Vec (a y) (b y) (r y)) := by
          funext y
          dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
          unfold det3Vec
          ring
        rw [hfn] at hraw
        convert hraw using 1
        dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
        unfold det3Vec
        ring
      have hr_pos : 0 < ‖r x‖ := norm_pos_iff.mpr hr0
      have hr_ne : ‖r x‖ ≠ 0 := hr_pos.ne'
      have hS_eq : (r x 0) ^ 2 + (r x 1) ^ 2 + (r x 2) ^ 2 = ‖r x‖ ^ 2 := (norm_sq_r3 (r x)).symm
      have hS_ne : (r x 0) ^ 2 + (r x 1) ^ 2 + (r x 2) ^ 2 ≠ 0 := by rw [hS_eq]; positivity
      have hS_deriv : HasDerivAt (fun y => (r y 0) ^ 2 + (r y 1) ^ 2 + (r y 2) ^ 2)
          (2 * (r x 0 * r' 0 + r x 1 * r' 1 + r x 2 * r' 2)) x := by
        convert (((hr_i 0).pow 2).add ((hr_i 1).pow 2)).add ((hr_i 2).pow 2) using 1
        norm_num
        ring
      have h_norm : HasDerivAt (fun y => ‖r y‖)
          ((r x 0 * r' 0 + r x 1 * r' 1 + r x 2 * r' 2) / ‖r x‖) x := by
        have h_eq_fn : (fun y => ‖r y‖) = (fun y => Real.sqrt ((r y 0) ^ 2 + (r y 1) ^ 2 + (r y 2) ^ 2)) :=
          funext (fun y => norm_eq_sqrt_r3 (r y))
        rw [h_eq_fn]
        convert hS_deriv.sqrt hS_ne using 1
        rw [← norm_eq_sqrt_r3 (r x)]
        field_simp [hr_ne]
      have h_den : HasDerivAt (fun y => ‖r y‖ ^ 3)
          (3 * ‖r x‖ * (r x 0 * r' 0 + r x 1 * r' 1 + r x 2 * r' 2)) x := by
        convert h_norm.pow 3 using 1
        norm_num
        field_simp [hr_ne]
      convert h_num.div h_den (pow_ne_zero 3 hr_ne) using 1
      field_simp [hr_ne]
    have extract_partials :
        ∀ (g : ℝ × ℝ → R3), ContDiff ℝ (⊤ : ℕ∞) g →
          (∀ u x : ℝ, g (u, x + 2 * Real.pi) = g (u, x)) →
          ∃ (V T M : ℝ × ℝ → R3),
            Continuous V ∧ Continuous T ∧ Continuous M ∧
            (∀ u x : ℝ, V (u, x + 2 * Real.pi) = V (u, x)) ∧
            (∀ u x : ℝ, T (u, x + 2 * Real.pi) = T (u, x)) ∧
            (∀ u x : ℝ, HasDerivAt (fun u' => g (u', x)) (V (u, x)) u) ∧
            (∀ u x : ℝ, HasDerivAt (fun x' => g (u, x')) (T (u, x)) x) ∧
            (∀ u x : ℝ, HasDerivAt (fun u' => T (u', x)) (M (u, x)) u) ∧
            (∀ u x : ℝ, HasDerivAt (fun x' => V (u, x')) (M (u, x)) x) := by
      intro g hg hper
      have hdg : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ g) := hg.fderiv_right (by simp)
      have hddg : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ (fderiv ℝ g)) := hdg.fderiv_right (by simp)
      let app10 : ((ℝ × ℝ) →L[ℝ] R3) →L[ℝ] R3 := ContinuousLinearMap.apply ℝ R3 (1, 0)
      let app01 : ((ℝ × ℝ) →L[ℝ] R3) →L[ℝ] R3 := ContinuousLinearMap.apply ℝ R3 (0, 1)
      let V : ℝ × ℝ → R3 := fun p => app10 (fderiv ℝ g p)
      let T : ℝ × ℝ → R3 := fun p => app01 (fderiv ℝ g p)
      let M : ℝ × ℝ → R3 := fun p => app01 (fderiv ℝ (fderiv ℝ g) p (1, 0))
      have h_per_fderiv : ∀ u x : ℝ, fderiv ℝ g (u, x + 2 * Real.pi) = fderiv ℝ g (u, x) := by
        intro u x
        let sh : ℝ × ℝ → ℝ × ℝ := fun p => p + (0, 2 * Real.pi)
        have h_comp : g ∘ sh = g := by
          funext ⟨u', x'⟩
          change g (u' + 0, x' + 2 * Real.pi) = g (u', x')
          rw [add_zero]
          exact hper u' x'
        have hsh_fderiv : HasFDerivAt sh (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (u, x) :=
          (hasFDerivAt_id (u, x)).add_const (0, 2 * Real.pi)
        have hg_fderiv : HasFDerivAt g (fderiv ℝ g (sh (u, x))) (sh (u, x)) :=
          (hg.differentiable (by simp)).differentiableAt.hasFDerivAt
        have h_chain := hg_fderiv.comp (u, x) hsh_fderiv
        rw [h_comp, ContinuousLinearMap.comp_id] at h_chain
        have h_pt : sh (u, x) = (u, x + 2 * Real.pi) := by ext <;> simp [sh]
        rw [h_pt] at h_chain
        exact h_chain.fderiv.symm
      refine ⟨V, T, M,
        app10.continuous.comp hdg.continuous,
        app01.continuous.comp hdg.continuous,
        app01.continuous.comp ((ContinuousLinearMap.apply ℝ ((ℝ × ℝ) →L[ℝ] R3) (1, 0)).continuous.comp hddg.continuous),
        fun u x => congrArg app10 (h_per_fderiv u x),
        fun u x => congrArg app01 (h_per_fderiv u x),
        ?_, ?_, ?_, ?_⟩
      · intro u x
        have hin : HasDerivAt (fun u' : ℝ => (u', x)) (1, 0) u :=
          (hasDerivAt_id u).prodMk (hasDerivAt_const u x)
        exact (hg.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt u hin
      · intro u x
        have hin : HasDerivAt (fun x' : ℝ => (u, x')) (0, 1) x :=
          (hasDerivAt_const x u).prodMk (hasDerivAt_id x)
        exact (hg.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt x hin
      · intro u x
        have hin : HasDerivAt (fun u' : ℝ => (u', x)) (1, 0) u :=
          (hasDerivAt_id u).prodMk (hasDerivAt_const u x)
        have hdf := (hdg.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt u hin
        exact app01.hasFDerivAt.comp_hasDerivAt u hdf
      · intro u x
        have hin : HasDerivAt (fun x' : ℝ => (u, x')) (0, 1) x :=
          (hasDerivAt_const x u).prodMk (hasDerivAt_id x)
        have hdf := (hdg.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt x hin
        have hv : HasDerivAt (fun x' => V (u, x')) (app10 ((fderiv ℝ (fderiv ℝ g) (u, x)) (0, 1))) x :=
          app10.hasFDerivAt.comp_hasDerivAt x hdf
        have hsymm : app10 ((fderiv ℝ (fderiv ℝ g) (u, x)) (0, 1)) = M (u, x) :=
          ((hg.contDiffAt (x := (u, x))).isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)
        rwa [hsymm] at hv
    intro γ₁ γ₂ hγ₁ hper₁ hγ₂ hper₂ hdisj
    let χ := Real.smoothTransition
    let g₁ : ℝ × ℝ → R3 := fun p => γ₁ (χ p.1, p.2)
    let g₂ : ℝ × ℝ → R3 := fun p => γ₂ (χ p.1, p.2)
    have hg₁_smooth : ContDiff ℝ (⊤ : ℕ∞) g₁ :=
      hγ₁.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
    have hg₂_smooth : ContDiff ℝ (⊤ : ℕ∞) g₂ :=
      hγ₂.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
    have hg₁_per : ∀ u s : ℝ, g₁ (u, s + 2 * Real.pi) = g₁ (u, s) := fun u s => hper₁ (χ u) s
    have hg₂_per : ∀ u t : ℝ, g₂ (u, t + 2 * Real.pi) = g₂ (u, t) := fun u t => hper₂ (χ u) t
    have hg_disj : ∀ u s t : ℝ, g₁ (u, s) - g₂ (u, t) ≠ 0 := by
      intro u s t
      exact sub_ne_zero.mpr (hdisj (χ u) ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩ s t)
    have hχ0 : χ 0 = 0 := Real.smoothTransition.zero_of_nonpos le_rfl
    have hχ1 : χ 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
    have h_end1_0 : (fun s => γ₁ (0, s)) = (fun s => g₁ (0, s)) := by funext s; simp [g₁, hχ0]
    have h_end1_1 : (fun s => γ₁ (1, s)) = (fun s => g₁ (1, s)) := by funext s; simp [g₁, hχ1]
    have h_end2_0 : (fun t => γ₂ (0, t)) = (fun t => g₂ (0, t)) := by funext t; simp [g₂, hχ0]
    have h_end2_1 : (fun t => γ₂ (1, t)) = (fun t => g₂ (1, t)) := by funext t; simp [g₂, hχ1]
    rw [h_end1_0, h_end1_1, h_end2_0, h_end2_1]
    obtain ⟨V₁, A, A_u, hV₁_c, hA_c, hAu_c, hV₁_per, hA_per, hg₁_u, hg₁_s, hA_u, hV₁_s⟩ :=
      extract_partials g₁ hg₁_smooth hg₁_per
    obtain ⟨V₂, B, B_u, hV₂_c, hB_c, hBu_c, hV₂_per, hB_per, hg₂_u, hg₂_t, hB_u, hV₂_t⟩ :=
      extract_partials g₂ hg₂_smooth hg₂_per
    have h_fields :
        ∃ (K K_u F₁ F₁_s F₂ F₂_t : ℝ × (ℝ × ℝ) → ℝ),
          Continuous K ∧ Continuous K_u ∧ Continuous F₁ ∧ Continuous F₁_s ∧ Continuous F₂ ∧ Continuous F₂_t ∧
          (∀ u s t : ℝ, K (u, (s, t)) =
            det3Vec (A (u, s)) (B (u, t)) (g₁ (u, s) - g₂ (u, t)) / ‖g₁ (u, s) - g₂ (u, t)‖ ^ 3) ∧
          (∀ u s t : ℝ, F₁ (u, (s + 2 * Real.pi, t)) = F₁ (u, (s, t))) ∧
          (∀ u s t : ℝ, F₂ (u, (s, t + 2 * Real.pi)) = F₂ (u, (s, t))) ∧
          (∀ u s t : ℝ, HasDerivAt (fun u' => K (u', (s, t))) (K_u (u, (s, t))) u) ∧
          (∀ u s t : ℝ, HasDerivAt (fun s' => F₁ (u, (s', t))) (F₁_s (u, (s, t))) s) ∧
          (∀ u s t : ℝ, HasDerivAt (fun t' => F₂ (u, (s, t'))) (F₂_t (u, (s, t))) t) ∧
          (∀ u s t : ℝ, K_u (u, (s, t)) = F₁_s (u, (s, t)) - F₂_t (u, (s, t))) := by
      let p_us : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun p => (p.1, p.2.1)
      let p_ut : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun p => (p.1, p.2.2)
      have hp_us : Continuous p_us := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
      have hp_ut : Continuous p_ut := continuous_fst.prodMk (continuous_snd.comp continuous_snd)
      let R_fn : ℝ × (ℝ × ℝ) → R3 := fun p => g₁ (p_us p) - g₂ (p_ut p)
      let W_fn : ℝ × (ℝ × ℝ) → R3 := fun p => V₁ (p_us p) - V₂ (p_ut p)
      have hR_c : Continuous R_fn := (hg₁_smooth.continuous.comp hp_us).sub (hg₂_smooth.continuous.comp hp_ut)
      have hW_c : Continuous W_fn := (hV₁_c.comp hp_us).sub (hV₂_c.comp hp_ut)
      have hdet_c : ∀ {X Y Z : ℝ × (ℝ × ℝ) → R3},
          Continuous X → Continuous Y → Continuous Z →
          Continuous (fun p => det3Vec (X p) (Y p) (Z p)) := by
        intro X Y Z hX hY hZ
        have hc : ∀ (F : ℝ × (ℝ × ℝ) → R3) (i : Fin 3), Continuous F → Continuous (fun p => F p i) :=
          fun F i hF => (inscribedProjR3 i).continuous.comp hF
        unfold det3Vec
        exact ((hc X 0 hX).mul (((hc Y 1 hY).mul (hc Z 2 hZ)).sub ((hc Y 2 hY).mul (hc Z 1 hZ)))).sub
          ((hc X 1 hX).mul (((hc Y 0 hY).mul (hc Z 2 hZ)).sub ((hc Y 2 hY).mul (hc Z 0 hZ)))) |>.add
          ((hc X 2 hX).mul (((hc Y 0 hY).mul (hc Z 1 hZ)).sub ((hc Y 1 hY).mul (hc Z 0 hZ))))
      have hdot_c : ∀ {X Y : ℝ × (ℝ × ℝ) → R3},
          Continuous X → Continuous Y →
          Continuous (fun p => X p 0 * Y p 0 + X p 1 * Y p 1 + X p 2 * Y p 2) := by
        intro X Y hX hY
        have hc : ∀ (F : ℝ × (ℝ × ℝ) → R3) (i : Fin 3), Continuous F → Continuous (fun p => F p i) :=
          fun F i hF => (inscribedProjR3 i).continuous.comp hF
        exact (((hc X 0 hX).mul (hc Y 0 hY)).add ((hc X 1 hX).mul (hc Y 1 hY))).add ((hc X 2 hX).mul (hc Y 2 hY))
      have hR_ne : ∀ p, R_fn p ≠ 0 := fun p => hg_disj p.1 p.2.1 p.2.2
      have hR_norm3_ne : ∀ p, ‖R_fn p‖ ^ 3 ≠ 0 := fun p => pow_ne_zero 3 (norm_ne_zero_iff.mpr (hR_ne p))
      have hR_norm5_ne : ∀ p, ‖R_fn p‖ ^ 5 ≠ 0 := fun p => pow_ne_zero 5 (norm_ne_zero_iff.mpr (hR_ne p))
      let A_p := fun p => A (p_us p)
      let B_p := fun p => B (p_ut p)
      let Au_p := fun p => A_u (p_us p)
      let Bu_p := fun p => B_u (p_ut p)
      have hAp_c : Continuous A_p := hA_c.comp hp_us
      have hBp_c : Continuous B_p := hB_c.comp hp_ut
      have hAup_c : Continuous Au_p := hAu_c.comp hp_us
      have hBup_c : Continuous Bu_p := hBu_c.comp hp_ut
      let K : ℝ × (ℝ × ℝ) → ℝ := fun p => det3Vec (A_p p) (B_p p) (R_fn p) / ‖R_fn p‖ ^ 3
      let F₁ : ℝ × (ℝ × ℝ) → ℝ := fun p => det3Vec (W_fn p) (B_p p) (R_fn p) / ‖R_fn p‖ ^ 3
      let F₂ : ℝ × (ℝ × ℝ) → ℝ := fun p => det3Vec (A_p p) (W_fn p) (R_fn p) / ‖R_fn p‖ ^ 3
      let K_u : ℝ × (ℝ × ℝ) → ℝ := fun p =>
        ((det3Vec (Au_p p) (B_p p) (R_fn p) + det3Vec (A_p p) (Bu_p p) (R_fn p) +
            det3Vec (A_p p) (B_p p) (W_fn p)) * ‖R_fn p‖ ^ 2 -
          3 * (R_fn p 0 * W_fn p 0 + R_fn p 1 * W_fn p 1 + R_fn p 2 * W_fn p 2) *
            det3Vec (A_p p) (B_p p) (R_fn p)) / ‖R_fn p‖ ^ 5
      let F₁_s : ℝ × (ℝ × ℝ) → ℝ := fun p =>
        ((det3Vec (Au_p p) (B_p p) (R_fn p) + det3Vec (W_fn p) 0 (R_fn p) +
            det3Vec (W_fn p) (B_p p) (A_p p)) * ‖R_fn p‖ ^ 2 -
          3 * (R_fn p 0 * A_p p 0 + R_fn p 1 * A_p p 1 + R_fn p 2 * A_p p 2) *
            det3Vec (W_fn p) (B_p p) (R_fn p)) / ‖R_fn p‖ ^ 5
      let F₂_t : ℝ × (ℝ × ℝ) → ℝ := fun p =>
        ((det3Vec 0 (W_fn p) (R_fn p) + det3Vec (A_p p) (-Bu_p p) (R_fn p) +
            det3Vec (A_p p) (W_fn p) (-B_p p)) * ‖R_fn p‖ ^ 2 -
          3 * (R_fn p 0 * (-B_p p) 0 + R_fn p 1 * (-B_p p) 1 + R_fn p 2 * (-B_p p) 2) *
            det3Vec (A_p p) (W_fn p) (R_fn p)) / ‖R_fn p‖ ^ 5
      have hK_c : Continuous K := (hdet_c hAp_c hBp_c hR_c).div (hR_c.norm.pow 3) hR_norm3_ne
      have hF₁_c : Continuous F₁ := (hdet_c hW_c hBp_c hR_c).div (hR_c.norm.pow 3) hR_norm3_ne
      have hF₂_c : Continuous F₂ := (hdet_c hAp_c hW_c hR_c).div (hR_c.norm.pow 3) hR_norm3_ne
      have hKu_c : Continuous K_u :=
        (((((hdet_c hAup_c hBp_c hR_c).add (hdet_c hAp_c hBup_c hR_c)).add (hdet_c hAp_c hBp_c hW_c)).mul
            (hR_c.norm.pow 2)).sub
          ((continuous_const.mul (hdot_c hR_c hW_c)).mul (hdet_c hAp_c hBp_c hR_c))).div
          (hR_c.norm.pow 5) hR_norm5_ne
      have hF₁s_c : Continuous F₁_s :=
        (((((hdet_c hAup_c hBp_c hR_c).add (hdet_c hW_c continuous_const hR_c)).add (hdet_c hW_c hBp_c hAp_c)).mul
            (hR_c.norm.pow 2)).sub
          ((continuous_const.mul (hdot_c hR_c hAp_c)).mul (hdet_c hW_c hBp_c hR_c))).div
          (hR_c.norm.pow 5) hR_norm5_ne
      have hF₂t_c : Continuous F₂_t :=
        (((((hdet_c continuous_const hW_c hR_c).add (hdet_c hAp_c hBup_c.neg hR_c)).add (hdet_c hAp_c hW_c hBp_c.neg)).mul
            (hR_c.norm.pow 2)).sub
          ((continuous_const.mul (hdot_c hR_c hBp_c.neg)).mul (hdet_c hAp_c hW_c hR_c))).div
          (hR_c.norm.pow 5) hR_norm5_ne
      refine ⟨K, K_u, F₁, F₁_s, F₂, F₂_t, hK_c, hKu_c, hF₁_c, hF₁s_c, hF₂_c, hF₂t_c,
        fun u s t => rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro u s t
        simp only [F₁, W_fn, B_p, R_fn, p_us, p_ut, hV₁_per, hg₁_per]
      · intro u s t
        simp only [F₂, A_p, W_fn, R_fn, p_us, p_ut, hV₂_per, hg₂_per]
      · intro u s t
        exact biot_savart_deriv (hA_u u s) (hB_u u t) ((hg₁_u u s).sub (hg₂_u u t)) (hg_disj u s t)
      · intro u s t
        have hWs : HasDerivAt (fun s' => V₁ (u, s') - V₂ (u, t)) (A_u (u, s)) s := by
          simpa using (hV₁_s u s).sub_const (V₂ (u, t))
        have hRs : HasDerivAt (fun s' => g₁ (u, s') - g₂ (u, t)) (A (u, s)) s := by
          simpa using (hg₁_s u s).sub_const (g₂ (u, t))
        exact biot_savart_deriv hWs (hasDerivAt_const s (B (u, t))) hRs (hg_disj u s t)
      · intro u s t
        have hWt : HasDerivAt (fun t' => V₁ (u, s) - V₂ (u, t')) (-B_u (u, t)) t := by
          simpa using (hV₂_t u t).const_sub (V₁ (u, s))
        have hRt : HasDerivAt (fun t' => g₁ (u, s) - g₂ (u, t')) (-B (u, t)) t := by
          simpa using (hg₂_t u t).const_sub (g₁ (u, s))
        exact biot_savart_deriv (hasDerivAt_const t (A (u, s))) hWt hRt (hg_disj u s t)
      · intro u s t
        simp only [K_u, F₁_s, F₂_t, norm_sq_r3]
        rw [div_sub_div_same]
        congr 1
        have hz : ∀ i : Fin 3, (0 : R3) i = 0 := fun _ => rfl
        have hneg : ∀ (v : R3) (i : Fin 3), (-v) i = -(v i) := fun _ _ => rfl
        unfold det3Vec
        simp only [hz, hneg]
        ring
    obtain ⟨K, K_u, F₁, F₁_s, F₂, F₂_t, hK_c, hKu_c, hF₁_c, hF₁s_c, hF₂_c, hF₂t_c,
      hK_def, hF₁_per, hF₂_per, hK_deriv, hF₁_deriv, hF₂_deriv, h_div⟩ := h_fields
    have h_two_pi_le : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    have h_gl_eq : ∀ u : ℝ,
        gaussLinking (fun s => g₁ (u, s)) (fun t => g₂ (u, t)) =
          (1 / (4 * Real.pi)) * ∫ s in (0 : ℝ)..(2 * Real.pi), ∫ t in (0 : ℝ)..(2 * Real.pi), K (u, (s, t)) := by
      intro u
      unfold gaussLinking
      congr 1
      refine intervalIntegral.integral_congr (fun s _ => intervalIntegral.integral_congr (fun t _ => ?_))
      rw [(hg₁_s u s).deriv, (hg₂_t u t).deriv, hK_def u s t]
    rw [h_gl_eq 1, h_gl_eq 0]
    congr 1
    have h_inner_zero : ∀ u : ℝ,
        (∫ s in (0 : ℝ)..(2 * Real.pi), ∫ t in (0 : ℝ)..(2 * Real.pi), K_u (u, (s, t))) = 0 := by
      intro u
      have h_step1 :
          (∫ s in (0 : ℝ)..(2 * Real.pi), ∫ t in (0 : ℝ)..(2 * Real.pi), K_u (u, (s, t))) =
          (∫ s in (0 : ℝ)..(2 * Real.pi),
            ((∫ t in (0 : ℝ)..(2 * Real.pi), F₁_s (u, (s, t))) -
             (∫ t in (0 : ℝ)..(2 * Real.pi), F₂_t (u, (s, t))))) := by
        refine intervalIntegral.integral_congr (fun s _ => ?_)
        simp_rw [h_div u s]
        apply intervalIntegral.integral_sub
        · exact (hF₁s_c.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
        · exact (hF₂t_c.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
      have h_F₂_zero : ∀ s : ℝ, (∫ t in (0 : ℝ)..(2 * Real.pi), F₂_t (u, (s, t))) = 0 := by
        intro s
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF₂_deriv u s t)
          ((hF₂t_c.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)]
        have hp := hF₂_per u s 0
        rw [zero_add] at hp
        linarith
      simp_rw [h_F₂_zero, sub_zero] at h_step1
      rw [h_step1]
      have h_F₁s_uncurry : Continuous (Function.uncurry (fun s t : ℝ => F₁_s (u, (s, t)))) :=
        hF₁s_c.comp (continuous_const.prodMk continuous_id)
      rw [swap_int h_two_pi_le h_two_pi_le h_F₁s_uncurry]
      have h_F₁_zero : ∀ t : ℝ, (∫ s in (0 : ℝ)..(2 * Real.pi), F₁_s (u, (s, t))) = 0 := by
        intro t
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hF₁_deriv u s t)
          ((hF₁s_c.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))).intervalIntegrable _ _)]
        have hp := hF₁_per u 0 t
        rw [zero_add] at hp
        linarith
      simp [h_F₁_zero]
    have h_lhs_zero :
        (∫ u in (0 : ℝ)..1, ∫ s in (0 : ℝ)..(2 * Real.pi), ∫ t in (0 : ℝ)..(2 * Real.pi), K_u (u, (s, t))) = 0 := by
      simp [h_inner_zero]
    have h_inner_cont : Continuous (Function.uncurry (fun u s : ℝ => ∫ t in (0 : ℝ)..(2 * Real.pi), K_u (u, (s, t)))) := by
      apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      exact hKu_c.comp ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
    rw [swap_int zero_le_one h_two_pi_le h_inner_cont] at h_lhs_zero
    have h_swap2 : ∀ s : ℝ,
        (∫ u in (0 : ℝ)..1, ∫ t in (0 : ℝ)..(2 * Real.pi), K_u (u, (s, t))) =
        (∫ t in (0 : ℝ)..(2 * Real.pi), (K (1, (s, t)) - K (0, (s, t)))) := by
      intro s
      have h_cont_ut : Continuous (Function.uncurry (fun u t : ℝ => K_u (u, (s, t)))) :=
        hKu_c.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
      rw [swap_int zero_le_one h_two_pi_le h_cont_ut]
      refine intervalIntegral.integral_congr (fun t _ => ?_)
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hK_deriv u s t)
        ((hKu_c.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))).intervalIntegrable _ _)
    simp_rw [h_swap2] at h_lhs_zero
    have h_split_t : ∀ s : ℝ,
        (∫ t in (0 : ℝ)..(2 * Real.pi), (K (1, (s, t)) - K (0, (s, t)))) =
        (∫ t in (0 : ℝ)..(2 * Real.pi), K (1, (s, t))) - (∫ t in (0 : ℝ)..(2 * Real.pi), K (0, (s, t))) := by
      intro s
      exact intervalIntegral.integral_sub
        ((hK_c.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)
        ((hK_c.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)
    simp_rw [h_split_t] at h_lhs_zero
    have h_int_K_cont : ∀ u : ℝ, Continuous (fun s : ℝ => ∫ t in (0 : ℝ)..(2 * Real.pi), K (u, (s, t))) := by
      intro u
      apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      exact hK_c.comp (continuous_const.prodMk continuous_id)
    rw [intervalIntegral.integral_sub ((h_int_K_cont 1).intervalIntegrable _ _)
      ((h_int_K_cont 0).intervalIntegrable _ _)] at h_lhs_zero
    exact sub_eq_zero.mp h_lhs_zero
  
  have hShrinkBoth :
      (∀ (K : Knot) (m : ℤ) (τ : ℝ × (ℝ × ℝ) → R3) (S : Set R3),
        IsFramedTube K m τ →
        IsClosed S →
        Disjoint (Set.range K.curve) S →
        ∃ η ∈ Set.Ioo (0 : ℝ) 1,
          IsFramedTube K m (fun p => τ (p.1, (η * p.2.1, η * p.2.2))) ∧
          Disjoint ((fun p => τ (p.1, (η * p.2.1, η * p.2.2))) '' Set.prod Set.univ (openDisk2 1)) S) ∧
      (∀ (f₂ : (ℝ × ℝ) × (ℝ × ℝ) → R3 × ℝ) (η : ℝ),
        η ∈ Set.Ioo (0 : ℝ) 1 →
        (ContDiffOn ℝ (⊤ : ℕ∞) f₂ handle2 ∧
          Set.InjOn f₂ handle2 ∧
          ∀ p ∈ handle2, DifferentiableAt ℝ f₂ p ∧ Function.Bijective (fderiv ℝ f₂ p)) →
        (ContDiffOn ℝ (⊤ : ℕ∞) (fun p => f₂ (p.1, (η * p.2.1, η * p.2.2))) handle2 ∧
          Set.InjOn (fun p => f₂ (p.1, (η * p.2.1, η * p.2.2))) handle2 ∧
          ∀ p ∈ handle2,
            DifferentiableAt ℝ (fun p => f₂ (p.1, (η * p.2.1, η * p.2.2))) p ∧
            Function.Bijective (fderiv ℝ (fun p => f₂ (p.1, (η * p.2.1, η * p.2.2))) p))) := by
    have mod_two_pi : ∀ θ : ℝ, ∃ k : ℤ, θ - (k : ℝ) * (2 * Real.pi) ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
      intro θ
      have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
      let k : ℤ := Int.floor (θ / (2 * Real.pi))
      refine ⟨k, ?_, ?_⟩
      · have hle := (le_div_iff₀ h2pi).mp (Int.floor_le (θ / (2 * Real.pi)))
        linarith
      · have hlt := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (θ / (2 * Real.pi)))
        linarith
    constructor
    · intro K m τ S ⟨hτ_smooth, hτ_per, hτ_core, hτ_inj, hτ_det, hτ_lk⟩ hClosed hDisj
      have hτ_per_int : ∀ (k : ℤ) (θ : ℝ) (w : ℝ × ℝ),
          τ (θ + (k : ℝ) * (2 * Real.pi), w) = τ (θ, w) := by
        intro k
        induction k using Int.induction_on with
        | zero => intro θ w; simp
        | succ i ih =>
            intro θ w
            push_cast at ih ⊢
            rw [show θ + ((i : ℝ) + 1) * (2 * Real.pi) = (θ + (i : ℝ) * (2 * Real.pi)) + 2 * Real.pi by ring,
              hτ_per, ih]
        | pred i ih =>
            intro θ w
            push_cast at ih ⊢
            rw [← hτ_per (θ + (-(i : ℝ) - 1) * (2 * Real.pi)),
              show θ + (-(i : ℝ) - 1) * (2 * Real.pi) + 2 * Real.pi = θ + (-(i : ℝ)) * (2 * Real.pi) by ring,
              ih]
      let U : Set (ℝ × (ℝ × ℝ)) := τ ⁻¹' Sᶜ
      have hU_open : IsOpen U := hClosed.isOpen_compl.preimage hτ_smooth.continuous
      have h_core_U : ∀ θ : ℝ, (θ, ((0 : ℝ), (0 : ℝ))) ∈ U := by
        intro θ
        show τ (θ, (0, 0)) ∉ S
        rw [hτ_core]
        exact Set.disjoint_left.mp hDisj ⟨θ, rfl⟩
      have h_ex_ball : ∀ θ : ℝ, ∃ r : ℝ, 0 < r ∧ Metric.ball (θ, ((0 : ℝ), (0 : ℝ))) r ⊆ U :=
        fun θ => Metric.isOpen_iff.mp hU_open _ (h_core_U θ)
      choose r hr_pos hr_sub using h_ex_ball
      obtain ⟨t, _, ht_cov⟩ :=
        (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) (2 * Real.pi))).elim_nhds_subcover
          (fun θ => Metric.ball θ (r θ)) (fun θ _ => Metric.ball_mem_nhds θ (hr_pos θ))
      have h0_cov := ht_cov (⟨le_rfl, by positivity⟩ : (0 : ℝ) ∈ Set.Icc 0 (2 * Real.pi))
      rw [Set.mem_iUnion₂] at h0_cov
      rcases h0_cov with ⟨i₀, hi₀, _⟩
      have ht_ne : t.Nonempty := ⟨i₀, hi₀⟩
      let η₀ : ℝ := t.inf' ht_ne r
      have hη₀_pos : 0 < η₀ := (Finset.lt_inf'_iff ht_ne).mpr (fun i _ => hr_pos i)
      let η : ℝ := min (η₀ / 2) (1 / 2)
      have hη_pos : 0 < η := lt_min (by linarith) (by norm_num)
      have hη_lt1 : η < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      have hη_ne : η ≠ 0 := hη_pos.ne'
      have h_disk_scale : ∀ {R : ℝ} {w : ℝ × ℝ}, 0 < R → w ∈ openDisk2 R → (η * w.1, η * w.2) ∈ openDisk2 R := by
        intro R w hR hw
        have hw' : w.1 ^ 2 + w.2 ^ 2 < R ^ 2 := hw
        show (η * w.1) ^ 2 + (η * w.2) ^ 2 < R ^ 2
        have hη_sq : η ^ 2 < 1 := by nlinarith
        nlinarith [sq_nonneg w.1, sq_nonneg w.2]
      let S_η : ℝ × (ℝ × ℝ) →L[ℝ] ℝ × (ℝ × ℝ) :=
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
          (((η • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (η • ContinuousLinearMap.snd ℝ ℝ ℝ)).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
      refine ⟨η, ⟨hη_pos, hη_lt1⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · exact hτ_smooth.comp S_η.contDiff
      · intro θ w
        exact hτ_per θ (η * w.1, η * w.2)
      · intro θ
        simp [mul_zero, hτ_core]
      · rintro ⟨θ₁, w₁⟩ ⟨hθ₁, hw₁⟩ ⟨θ₂, w₂⟩ ⟨hθ₂, hw₂⟩ h_eq
        have hp₁ : (θ₁, (η * w₁.1, η * w₁.2)) ∈ Set.prod (Set.Ico 0 (2 * Real.pi)) (openDisk2 1) :=
          ⟨hθ₁, h_disk_scale one_pos hw₁⟩
        have hp₂ : (θ₂, (η * w₂.1, η * w₂.2)) ∈ Set.prod (Set.Ico 0 (2 * Real.pi)) (openDisk2 1) :=
          ⟨hθ₂, h_disk_scale one_pos hw₂⟩
        have h_inj : (θ₁, (η * w₁.1, η * w₁.2)) = (θ₂, (η * w₂.1, η * w₂.2)) :=
          hτ_inj hp₁ hp₂ h_eq
        have hθ : θ₁ = θ₂ := congrArg Prod.fst h_inj
        have hw_fst : η * w₁.1 = η * w₂.1 := congrArg (fun p => p.2.1) h_inj
        have hw_snd : η * w₁.2 = η * w₂.2 := congrArg (fun p => p.2.2) h_inj
        ext
        · exact hθ
        · exact mul_left_cancel₀ hη_ne hw_fst
        · exact mul_left_cancel₀ hη_ne hw_snd
      · intro θ w hw
        have hw' : (η * w.1, η * w.2) ∈ openDisk2 1 := h_disk_scale one_pos hw
        have h_fd :
            fderiv ℝ (fun p : ℝ × (ℝ × ℝ) => τ (p.1, (η * p.2.1, η * p.2.2))) (θ, w) =
              (fderiv ℝ τ (θ, (η * w.1, η * w.2))).comp S_η := by
          have hdτ : DifferentiableAt ℝ τ (S_η (θ, w)) :=
            (hτ_smooth.differentiable (by simp)).differentiableAt
          exact (hdτ.hasFDerivAt.comp (θ, w) S_η.hasFDerivAt).fderiv
        dsimp only
        rw [h_fd]
        set L₀ := fderiv ℝ τ (θ, (η * w.1, η * w.2))
        have he1 : S_η (1, (0, 0)) = (1, (0, 0)) := by ext <;> simp [S_η]
        have he2 : S_η (0, (1, 0)) = η • ((0 : ℝ), ((1 : ℝ), (0 : ℝ))) := by ext <;> simp [S_η]
        have he3 : S_η (0, (0, 1)) = η • ((0 : ℝ), ((0 : ℝ), (1 : ℝ))) := by ext <;> simp [S_η]
        simp only [ContinuousLinearMap.comp_apply, he1, he2, he3, map_smul]
        have h_det_scale : ∀ (u v z : R3), det3Vec u (η • v) (η • z) = η ^ 2 * det3Vec u v z := by
          intro u v z
          have hsm : ∀ (x : R3) (i : Fin 3), (η • x) i = η * x i := fun _ _ => rfl
          unfold det3Vec
          simp only [hsm]
          ring
        rw [h_det_scale]
        exact mul_pos (sq_pos_of_pos hη_pos) (hτ_det θ _ hw')
      · let γ₁ : ℝ × ℝ → R3 := fun p => K.curve p.2
        let γ₂ : ℝ × ℝ → R3 := fun p => τ (p.2, ((1 - p.1) * (1 / 2) + p.1 * (η * (1 / 2)), 0))
        have hγ₁_sm : ContDiff ℝ (⊤ : ℕ∞) γ₁ := K.smooth.comp contDiff_snd
        have hγ₂_sm : ContDiff ℝ (⊤ : ℕ∞) γ₂ :=
          hτ_smooth.comp (contDiff_snd.prodMk
            ((((contDiff_const.sub contDiff_fst).mul contDiff_const).add
              (contDiff_fst.mul contDiff_const)).prodMk contDiff_const))
        have h_hom := hGauss γ₁ γ₂ hγ₁_sm (fun _ s => K.periodic s) hγ₂_sm (fun _ t => hτ_per t _) ?_
        · have h1 : (fun t : ℝ => γ₂ (1, t)) = (fun θ : ℝ => τ (θ, (η * (1 / 2), η * 0))) := by
            funext t
            dsimp only [γ₂]
            congr 1
            ext <;> ring
          have h0 : (fun t : ℝ => γ₂ (0, t)) = (fun θ : ℝ => τ (θ, (1 / 2, 0))) := by
            funext t
            dsimp only [γ₂]
            congr 1
            ext <;> ring
          rw [h1, h0] at h_hom
          exact h_hom.trans hτ_lk
        · intro u ⟨hu0, hu1⟩ s t h_eq
          obtain ⟨ks, hks⟩ := mod_two_pi s
          obtain ⟨kt, hkt⟩ := mod_two_pi t
          let s₀ := s - (ks : ℝ) * (2 * Real.pi)
          let t₀ := t - (kt : ℝ) * (2 * Real.pi)
          let ru := (1 - u) * (1 / 2) + u * (η * (1 / 2))
          have hru_pos : 0 < ru := by dsimp only [ru]; nlinarith
          have hru_lt1 : ru < 1 := by dsimp only [ru]; nlinarith
          have hs_eq : K.curve s = τ (s₀, (0, 0)) := by
            rw [← hτ_core s]
            conv_lhs => rw [show s = s₀ + (ks : ℝ) * (2 * Real.pi) by dsimp only [s₀]; ring]
            exact hτ_per_int ks s₀ (0, 0)
          have ht_eq : γ₂ (u, t) = τ (t₀, (ru, 0)) := by
            change τ (t, (ru, 0)) = τ (t₀, (ru, 0))
            conv_lhs => rw [show t = t₀ + (kt : ℝ) * (2 * Real.pi) by dsimp only [t₀]; ring]
            exact hτ_per_int kt t₀ (ru, 0)
          rw [show γ₁ (u, s) = K.curve s from rfl, hs_eq, ht_eq] at h_eq
          have h0_disk : ((0 : ℝ), (0 : ℝ)) ∈ openDisk2 1 := by show (0 : ℝ) ^ 2 + 0 ^ 2 < 1 ^ 2; norm_num
          have hru_disk : (ru, (0 : ℝ)) ∈ openDisk2 1 := by show ru ^ 2 + 0 ^ 2 < 1 ^ 2; nlinarith
          have hp_s : (s₀, ((0 : ℝ), (0 : ℝ))) ∈ Set.prod (Set.Ico 0 (2 * Real.pi)) (openDisk2 1) :=
            ⟨hks, h0_disk⟩
          have hp_t : (t₀, (ru, (0 : ℝ))) ∈ Set.prod (Set.Ico 0 (2 * Real.pi)) (openDisk2 1) :=
            ⟨hkt, hru_disk⟩
          have hinj : (s₀, ((0 : ℝ), (0 : ℝ))) = (t₀, (ru, (0 : ℝ))) := hτ_inj hp_s hp_t h_eq
          have hru_zero : (0 : ℝ) = ru := congrArg (fun p => p.2.1) hinj
          linarith
      · rw [Set.disjoint_left]
        rintro _ ⟨⟨θ, w⟩, ⟨_, hw⟩, rfl⟩
        dsimp only
        have hw_sq : w.1 ^ 2 + w.2 ^ 2 < 1 ^ 2 := hw
        obtain ⟨k, hk⟩ := mod_two_pi θ
        let θ₀ := θ - (k : ℝ) * (2 * Real.pi)
        have h_per_eq : τ (θ, (η * w.1, η * w.2)) = τ (θ₀, (η * w.1, η * w.2)) := by
          conv_lhs => rw [show θ = θ₀ + (k : ℝ) * (2 * Real.pi) by dsimp only [θ₀]; ring]
          exact hτ_per_int k θ₀ _
        rw [h_per_eq]
        have hθ₀_cov := ht_cov ⟨hk.1, le_of_lt hk.2⟩
        rw [Set.mem_iUnion₂] at hθ₀_cov
        rcases hθ₀_cov with ⟨i, hi_t, hi_ball⟩
        have hη_lt_ri : η < r i :=
          lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le (by linarith) (Finset.inf'_le r hi_t))
        have hw1_abs : |w.1| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg w.2]
        have hw2_abs : |w.2| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg w.1]
        have h_in_ball : (θ₀, (η * w.1, η * w.2)) ∈ Metric.ball (i, ((0 : ℝ), (0 : ℝ))) (r i) := by
          rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff]
          refine ⟨Metric.mem_ball.mp hi_ball, ?_, ?_⟩
          · rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos hη_pos]; nlinarith
          · rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos hη_pos]; nlinarith
        exact hr_sub i h_in_ball
    · intro f₂ η ⟨hη_pos, hη_lt1⟩ ⟨hf_smooth, hf_inj, hf_diff⟩
      have hη_ne : η ≠ 0 := hη_pos.ne'
      let T_η : (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) × (ℝ × ℝ) :=
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)).prod
          (((η • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (η • ContinuousLinearMap.snd ℝ ℝ ℝ)).comp
            (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)))
      let T_inv : (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) × (ℝ × ℝ) :=
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)).prod
          (((η⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (η⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)).comp
            (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)))
      have hT_left : ∀ p, T_inv (T_η p) = p := by
        intro p; ext <;> simp [T_η, T_inv, hη_ne]
      have hT_right : ∀ p, T_η (T_inv p) = p := by
        intro p; ext <;> simp [T_η, T_inv, hη_ne]
      have hT_bij : Function.Bijective T_η :=
        ⟨Function.LeftInverse.injective hT_left, Function.RightInverse.surjective hT_right⟩
      have hT_maps : Set.MapsTo T_η handle2 handle2 := by
        rintro ⟨z, w⟩ ⟨hz, hw⟩
        refine ⟨hz, ?_⟩
        have hw' : w.1 ^ 2 + w.2 ^ 2 < (1 / 2 : ℝ) ^ 2 := hw
        show (η * w.1) ^ 2 + (η * w.2) ^ 2 < (1 / 2 : ℝ) ^ 2
        have hη_sq : η ^ 2 < 1 := by nlinarith
        nlinarith [sq_nonneg w.1, sq_nonneg w.2]
      refine ⟨hf_smooth.comp T_η.contDiff.contDiffOn hT_maps, ?_, ?_⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        exact hT_bij.1 (hf_inj (hT_maps hp₁) (hT_maps hp₂) heq)
      · intro p hp
        obtain ⟨hd, hbij⟩ := hf_diff (T_η p) (hT_maps hp)
        refine ⟨hd.comp p T_η.differentiableAt, ?_⟩
        have hfd : fderiv ℝ (fun q : (ℝ × ℝ) × (ℝ × ℝ) => f₂ (q.1, (η * q.2.1, η * q.2.2))) p =
            (fderiv ℝ f₂ (T_η p)).comp T_η :=
          (hd.hasFDerivAt.comp p T_η.hasFDerivAt).fderiv
        rw [hfd]
        exact hbij.comp hT_bij
  
  have hMeridBirth :
      ∀ (G_init : Knot) (f₀_orig : R3 × ℝ → R3 × ℝ),
        IsStdMeridian G_init →
        (ContDiffOn ℝ (⊤ : ℕ∞) f₀_orig lowerHalf4 ∧
          Set.InjOn f₀_orig lowerHalf4 ∧
          ∀ q ∈ lowerHalf4, DifferentiableAt ℝ f₀_orig q ∧ Function.Bijective (fderiv ℝ f₀_orig q)) →
        ∃ (τ_G : ℝ × (ℝ × ℝ) → R3) (f₀ : R3 × ℝ → R3 × ℝ) (f_G : (ℝ × ℝ) × (ℝ × ℝ) → R3 × ℝ),
          HasRBGHandle G_init 0 τ_G f₀ f_G ∧
          τ_G '' Set.prod Set.univ (openDisk2 1) ⊆
            {x : R3 | (x 0 - 1) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 ≤ (3 / 8 : ℝ) ^ 2} ∧
          (∀ q ∈ rbgHalf4,
            q.1 ∉ {x : R3 | (x 0 - 1) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 ≤ (3 / 8 : ℝ) ^ 2} →
            f₀ q = f₀_orig q) ∧
          f₀ '' rbgHalf4 ⊆ f₀_orig '' lowerHalf4 ∧
          f_G '' handle2 ⊆
            f₀_orig '' {q ∈ lowerHalf4 | q.1 ∈ {x : R3 | (x 0 - 1) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 ≤ (3 / 8 : ℝ) ^ 2}} := by
    have mkR3_0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun x y z => by simp [BraidClosure.mkR3]
    have mkR3_1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun x y z => by simp [BraidClosure.mkR3]
    have mkR3_2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun x y z => by simp [BraidClosure.mkR3]
    have ext_r3 : ∀ {u v : R3}, u 0 = v 0 → u 1 = v 1 → u 2 = v 2 → u = v := by
      intro u v h0 h1 h2
      ext i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
    let e₀ : R3 := BraidClosure.mkR3 1 0 0
    let e₁ : R3 := BraidClosure.mkR3 0 1 0
    let e₂ : R3 := BraidClosure.mkR3 0 0 1
    let mkR3CLM : ℝ × (ℝ × ℝ) →L[ℝ] R3 :=
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).smulRight e₀ +
        (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight e₁ +
         ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight e₂)
    have h_mkR3CLM : ∀ x y z : ℝ, mkR3CLM (x, (y, z)) = BraidClosure.mkR3 x y z := by
      intro x y z
      apply ext_r3 <;> simp [mkR3CLM, e₀, e₁, e₂, mkR3_0, mkR3_1, mkR3_2]
    intro G_init f₀_orig hG_merid ⟨hf₀_smooth, hf₀_inj, hf₀_diff⟩
    let B_mer : Set R3 := {x : R3 | (x 0 - 1) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 ≤ (3 / 8 : ℝ) ^ 2}
    let τ_G : ℝ × (ℝ × ℝ) → R3 := fun p =>
      BraidClosure.mkR3 (1 + (1 / 4 + (1 / 32) * p.2.1) * Real.cos p.1)
        ((1 / 32) * p.2.2)
        ((1 / 4 + (1 / 32) * p.2.1) * Real.sin p.1)
    have hτ_G_clm : τ_G = fun p : ℝ × (ℝ × ℝ) =>
        mkR3CLM (1 + (1 / 4 + (1 / 32) * p.2.1) * Real.cos p.1,
          ((1 / 32) * p.2.2, (1 / 4 + (1 / 32) * p.2.1) * Real.sin p.1)) := by
      funext p; exact (h_mkR3CLM _ _ _).symm
    have hτ_G_smooth : ContDiff ℝ (⊤ : ℕ∞) τ_G := by
      rw [hτ_G_clm]
      have hρ : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (ℝ × ℝ) => 1 / 4 + (1 / 32) * p.2.1) :=
        contDiff_const.add (contDiff_const.mul (contDiff_fst.comp contDiff_snd))
      exact mkR3CLM.contDiff.comp
        ((contDiff_const.add (hρ.mul (Real.contDiff_cos.comp contDiff_fst))).prodMk
          ((contDiff_const.mul (contDiff_snd.comp contDiff_snd)).prodMk
            (hρ.mul (Real.contDiff_sin.comp contDiff_fst))))
    have hτ_G_ball516 : ∀ θ : ℝ, ∀ w ∈ openDisk2 1,
        ((τ_G (θ, w)) 0 - 1) ^ 2 + ((τ_G (θ, w)) 1) ^ 2 + ((τ_G (θ, w)) 2) ^ 2 < (5 / 16 : ℝ) ^ 2 := by
      intro θ w hw
      have hw_sq : w.1 ^ 2 + w.2 ^ 2 < 1 ^ 2 := hw
      have hw1_lt : w.1 < 1 := by nlinarith [sq_nonneg (w.1 - 1), sq_nonneg w.2]
      have hw1_gt : -1 < w.1 := by nlinarith [sq_nonneg (w.1 + 1), sq_nonneg w.2]
      simp only [τ_G, mkR3_0, mkR3_1, mkR3_2]
      have h_cs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
      calc (1 + (1 / 4 + 1 / 32 * w.1) * Real.cos θ - 1) ^ 2 + (1 / 32 * w.2) ^ 2 +
            ((1 / 4 + 1 / 32 * w.1) * Real.sin θ) ^ 2
          = (1 / 4 + 1 / 32 * w.1) ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) + (1 / 32 * w.2) ^ 2 := by ring
        _ = (1 / 4 + 1 / 32 * w.1) ^ 2 + (1 / 32 * w.2) ^ 2 := by rw [h_cs, mul_one]
        _ < (5 / 16 : ℝ) ^ 2 := by nlinarith
    have hτ_G_in_Bmer : τ_G '' Set.prod Set.univ (openDisk2 1) ⊆ B_mer := by
      rintro _ ⟨⟨θ, w⟩, ⟨_, hw⟩, rfl⟩
      show ((τ_G (θ, w)) 0 - 1) ^ 2 + ((τ_G (θ, w)) 1) ^ 2 + ((τ_G (θ, w)) 2) ^ 2 ≤ (3 / 8 : ℝ) ^ 2
      linarith [hτ_G_ball516 θ w hw]
    have hτ_G_disj_torus : Disjoint (τ_G '' Set.prod Set.univ (openDisk2 1)) rbgTorus3 := by
      rw [Set.disjoint_left]
      rintro _ ⟨⟨θ, w⟩, ⟨_, hw⟩, rfl⟩ ⟨h_lo, h_hi, h_z⟩
      have hw_sq : w.1 ^ 2 + w.2 ^ 2 < 1 ^ 2 := hw
      have hw1_lt : w.1 < 1 := by nlinarith [sq_nonneg (w.1 - 1), sq_nonneg w.2]
      have hw1_gt : -1 < w.1 := by nlinarith [sq_nonneg (w.1 + 1), sq_nonneg w.2]
      have hw2_sq : w.2 ^ 2 < 1 := by nlinarith [sq_nonneg w.1]
      simp only [τ_G, mkR3_0, mkR3_1, mkR3_2] at h_lo h_hi h_z
      let ρ := (1 / 4 : ℝ) + (1 / 32) * w.1
      have hρ_lo : (7 / 32 : ℝ) < ρ := by dsimp only [ρ]; linarith
      have hρ_hi : ρ < 9 / 32 := by dsimp only [ρ]; linarith
      have hz_sq : (ρ * Real.sin θ) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by
        have hz_abs : |ρ * Real.sin θ| ≤ 1 / 16 := h_z
        rw [abs_le] at hz_abs
        nlinarith
      have h_cos_sq : (3 / 16 : ℝ) ^ 2 < (ρ * Real.cos θ) ^ 2 := by
        have h_cs : (ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2 = ρ ^ 2 := by
          calc (ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2
              = ρ ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
            _ = ρ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
        nlinarith
      rcases lt_or_gt_of_ne (show ρ * Real.cos θ ≠ 0 by intro h0; rw [h0] at h_cos_sq; norm_num at h_cos_sq) with h_neg | h_pos
      · have h_lt : ρ * Real.cos θ < -3 / 16 := by nlinarith
        have hx0_lo : 0 < 1 + ρ * Real.cos θ := by
          have hcos_ge : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
          nlinarith
        have hx0_hi : 1 + ρ * Real.cos θ < 13 / 16 := by linarith
        dsimp only [ρ] at hx0_lo hx0_hi
        nlinarith [sq_nonneg (1 / 32 * w.2)]
      · have h_gt : 3 / 16 < ρ * Real.cos θ := by nlinarith
        have hx0_gt : 19 / 16 < 1 + ρ * Real.cos θ := by linarith
        dsimp only [ρ] at hx0_gt
        nlinarith [sq_nonneg (1 / 32 * w.2)]
    have hτ_G_tube : IsFramedTube G_init 0 τ_G := by
      refine ⟨hτ_G_smooth, ?_, ?_, ?_, ?_, ?_⟩
      · intro θ w
        simp only [τ_G, Real.cos_add_two_pi, Real.sin_add_two_pi]
      · intro θ
        rw [hG_merid θ]
        simp [τ_G]
      · rintro ⟨θ₁, w₁⟩ ⟨hθ₁, hw₁⟩ ⟨θ₂, w₂⟩ ⟨hθ₂, hw₂⟩ h_eq
        have hw₁_sq : w₁.1 ^ 2 + w₁.2 ^ 2 < 1 ^ 2 := hw₁
        have hw₂_sq : w₂.1 ^ 2 + w₂.2 ^ 2 < 1 ^ 2 := hw₂
        have hw₁_gt : -1 < w₁.1 := by nlinarith [sq_nonneg (w₁.1 + 1), sq_nonneg w₁.2]
        have hw₂_gt : -1 < w₂.1 := by nlinarith [sq_nonneg (w₂.1 + 1), sq_nonneg w₂.2]
        have hc0 := congrArg (fun x : R3 => x 0) h_eq
        have hc1 := congrArg (fun x : R3 => x 1) h_eq
        have hc2 := congrArg (fun x : R3 => x 2) h_eq
        simp only [τ_G, mkR3_0, mkR3_1, mkR3_2] at hc0 hc1 hc2
        have hw2_eq : w₁.2 = w₂.2 := by linarith
        let ρ₁ := (1 / 4 : ℝ) + (1 / 32) * w₁.1
        let ρ₂ := (1 / 4 : ℝ) + (1 / 32) * w₂.1
        have hρ₁_pos : 0 < ρ₁ := by dsimp only [ρ₁]; linarith
        have hρ₂_pos : 0 < ρ₂ := by dsimp only [ρ₂]; linarith
        have h_rcos : ρ₁ * Real.cos θ₁ = ρ₂ * Real.cos θ₂ := by dsimp only [ρ₁, ρ₂]; linarith
        have h_rsin : ρ₁ * Real.sin θ₁ = ρ₂ * Real.sin θ₂ := hc2
        have hρ_sq : ρ₁ ^ 2 = ρ₂ ^ 2 := by
          calc ρ₁ ^ 2 = (ρ₁ * Real.cos θ₁) ^ 2 + (ρ₁ * Real.sin θ₁) ^ 2 := by
                calc ρ₁ ^ 2 = ρ₁ ^ 2 * (Real.cos θ₁ ^ 2 + Real.sin θ₁ ^ 2) := by rw [Real.cos_sq_add_sin_sq, mul_one]
                  _ = _ := by ring
            _ = (ρ₂ * Real.cos θ₂) ^ 2 + (ρ₂ * Real.sin θ₂) ^ 2 := by rw [h_rcos, h_rsin]
            _ = ρ₂ ^ 2 := by
                calc (ρ₂ * Real.cos θ₂) ^ 2 + (ρ₂ * Real.sin θ₂) ^ 2
                    = ρ₂ ^ 2 * (Real.cos θ₂ ^ 2 + Real.sin θ₂ ^ 2) := by ring
                  _ = ρ₂ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
        have hρ_eq : ρ₁ = ρ₂ := by nlinarith
        have hw1_eq : w₁.1 = w₂.1 := by dsimp only [ρ₁, ρ₂] at hρ_eq; linarith
        rw [hρ_eq] at h_rcos h_rsin
        have h_cos : Real.cos θ₁ = Real.cos θ₂ := mul_left_cancel₀ hρ₂_pos.ne' h_rcos
        have h_sin : Real.sin θ₁ = Real.sin θ₂ := mul_left_cancel₀ hρ₂_pos.ne' h_rsin
        have h_exp : Complex.exp ((θ₁ : ℂ) * Complex.I) = Complex.exp ((θ₂ : ℂ) * Complex.I) := by
          rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
            ← Complex.ofReal_cos, ← Complex.ofReal_sin, h_cos, h_sin]
        obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h_exp
        have him := congrArg Complex.im hn
        simp only [Complex.mul_I_im, Complex.ofReal_re, Complex.add_im,
          show (↑n * (2 * ↑Real.pi * Complex.I)).im = (n : ℝ) * (2 * Real.pi) by simp [mul_assoc]] at him
        have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
        have hn_gt : (-1 : ℝ) < (n : ℝ) := by nlinarith [hθ₁.1, hθ₂.2]
        have hn_lt : (n : ℝ) < 1 := by nlinarith [hθ₁.2, hθ₂.1]
        have hn_gt_z : (-1 : ℤ) < n := by exact_mod_cast hn_gt
        have hn_lt_z : n < 1 := by exact_mod_cast hn_lt
        have hn0 : n = 0 := by omega
        have hθ_eq : θ₁ = θ₂ := by rw [hn0, Int.cast_zero, zero_mul, add_zero] at him; exact him
        ext
        · exact hθ_eq
        · exact hw1_eq
        · exact hw2_eq
      · intro θ w hw
        have hw_sq : w.1 ^ 2 + w.2 ^ 2 < 1 ^ 2 := hw
        have hw1_gt : -1 < w.1 := by nlinarith [sq_nonneg (w.1 + 1), sq_nonneg w.2]
        let dθ : ℝ × (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
        let dw₁ : ℝ × (ℝ × ℝ) →L[ℝ] ℝ :=
          (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
        let dw₂ : ℝ × (ℝ × ℝ) →L[ℝ] ℝ :=
          (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
        have hdθ_v : ∀ v, dθ v = v.1 := fun _ => rfl
        have hdw₁_v : ∀ v, dw₁ v = v.2.1 := fun _ => rfl
        have hdw₂_v : ∀ v, dw₂ v = v.2.2 := fun _ => rfl
        have hd_ρ : HasFDerivAt (fun p : ℝ × (ℝ × ℝ) => 1 / 4 + (1 / 32) * p.2.1)
            ((1 / 32 : ℝ) • dw₁) (θ, w) := by
          have hraw : HasFDerivAt (fun p : ℝ × (ℝ × ℝ) => 1 / 4 + (1 / 32) * dw₁ p) _ (θ, w) :=
            (hasFDerivAt_const (1 / 4 : ℝ) (θ, w)).add (dw₁.hasFDerivAt.const_mul (1 / 32 : ℝ))
          exact hraw.congr_fderiv (ContinuousLinearMap.ext fun v => by simp [hdw₁_v])
        have hd_cos : HasFDerivAt (fun p : ℝ × (ℝ × ℝ) => Real.cos p.1)
            ((-Real.sin θ) • dθ) (θ, w) := by
          have hraw : HasFDerivAt (Real.cos ∘ dθ) _ (θ, w) :=
            (Real.hasDerivAt_cos θ).comp_hasFDerivAt (θ, w) dθ.hasFDerivAt
          exact hraw.congr_fderiv (ContinuousLinearMap.ext fun v => by simp [hdθ_v, mul_comm])
        have hd_sin : HasFDerivAt (fun p : ℝ × (ℝ × ℝ) => Real.sin p.1)
            ((Real.cos θ) • dθ) (θ, w) := by
          have hraw : HasFDerivAt (Real.sin ∘ dθ) _ (θ, w) :=
            (Real.hasDerivAt_sin θ).comp_hasFDerivAt (θ, w) dθ.hasFDerivAt
          exact hraw.congr_fderiv (ContinuousLinearMap.ext fun v => by simp [hdθ_v, mul_comm])
        have hd_0 := (hasFDerivAt_const (1 : ℝ) (θ, w)).add (hd_ρ.mul hd_cos)
        have hd_1 : HasFDerivAt (fun p : ℝ × (ℝ × ℝ) => (1 / 32) * p.2.2) ((1 / 32 : ℝ) • dw₂) (θ, w) :=
          dw₂.hasFDerivAt.const_mul (1 / 32 : ℝ)
        have hd_2 := hd_ρ.mul hd_sin
        have hd_τ := (mkR3CLM.hasFDerivAt.comp (θ, w) (hd_0.prodMk (hd_1.prodMk hd_2))).congr_of_eventuallyEq
          (Filter.EventuallyEq.of_eq (by funext x; exact (h_mkR3CLM _ _ _).symm : τ_G = _))
        dsimp only
        rw [hd_τ.fderiv]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          add_apply, smul_apply, zero_apply,
          hdθ_v, hdw₁_v, hdw₂_v, h_mkR3CLM, smul_eq_mul]
        unfold det3Vec
        simp only [mkR3_0, mkR3_1, mkR3_2]
        have h_sc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
        nlinarith
      · rw [Int.cast_zero]
        let β_G : ℝ → R3 := fun t => τ_G (t, (1 / 2, 0))
        have hβ_smooth : ContDiff ℝ (⊤ : ℕ∞) β_G :=
          hτ_G_smooth.comp (contDiff_id.prodMk contDiff_const)
        have hG_y : ∀ s : ℝ, (G_init.curve s) 1 = 0 := by
          intro s; rw [hG_merid s]; exact mkR3_1 _ _ _
        have hβ_y : ∀ t : ℝ, (β_G t) 1 = 0 := by
          intro t; simp [β_G, τ_G, mkR3_1]
        have hdG_y : ∀ s : ℝ, (deriv G_init.curve s) 1 = 0 := by
          intro s
          have hd := (inscribedProjR3 1).hasFDerivAt.comp_hasDerivAt s
            (G_init.smooth.differentiable (by simp)).differentiableAt.hasDerivAt
          have hfn : ((inscribedProjR3 1) ∘ G_init.curve) = fun _ => (0 : ℝ) := funext hG_y
          rw [hfn] at hd
          exact hd.unique (hasDerivAt_const s 0)
        have hdβ_y : ∀ t : ℝ, (deriv β_G t) 1 = 0 := by
          intro t
          have hd := (inscribedProjR3 1).hasFDerivAt.comp_hasDerivAt t
            (hβ_smooth.differentiable (by simp)).differentiableAt.hasDerivAt
          have hfn : ((inscribedProjR3 1) ∘ β_G) = fun _ => (0 : ℝ) := funext hβ_y
          rw [hfn] at hd
          exact hd.unique (hasDerivAt_const t 0)
        change gaussLinking G_init.curve β_G = 0
        unfold gaussLinking
        have h_int_zero : ∀ s t : ℝ,
            det3Vec (deriv G_init.curve s) (deriv β_G t) (G_init.curve s - β_G t) /
              ‖G_init.curve s - β_G t‖ ^ 3 = 0 := by
          intro s t
          have hdiff_y : (G_init.curve s - β_G t) 1 = 0 := by
            change (G_init.curve s) 1 - (β_G t) 1 = 0
            rw [hG_y, hβ_y, sub_self]
          unfold det3Vec
          rw [hdG_y s, hdβ_y t, hdiff_y]
          ring
        simp_rw [h_int_zero]
        simp
    let arg_mer : R3 → ℝ := fun x =>
      ((x 0 - 1) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 - (5 / 16 : ℝ) ^ 2) / ((3 / 8 : ℝ) ^ 2 - (5 / 16 : ℝ) ^ 2)
    let χ_mer : R3 → ℝ := fun x => 1 - Real.smoothTransition (arg_mer x)
    let ψ_dip : R3 × ℝ → R3 × ℝ := fun q => (q.1, q.2 - 2 * χ_mer q.1)
    let ψ_dip_inv : R3 × ℝ → R3 × ℝ := fun q => (q.1, q.2 + 2 * χ_mer q.1)
    have h_coord : ∀ i : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x : R3 => x i) :=
      fun i => (inscribedProjR3 i).contDiff
    have h_arg_mer_sm : ContDiff ℝ (⊤ : ℕ∞) arg_mer :=
      ((((((h_coord 0).sub contDiff_const).pow 2).add ((h_coord 1).pow 2)).add ((h_coord 2).pow 2)).sub
        contDiff_const).div_const _
    have hχ_mer_sm : ContDiff ℝ (⊤ : ℕ∞) χ_mer :=
      contDiff_const.sub (Real.smoothTransition.contDiff.comp h_arg_mer_sm)
    have hψ_dip_sm : ContDiff ℝ (⊤ : ℕ∞) ψ_dip :=
      contDiff_fst.prodMk (contDiff_snd.sub (contDiff_const.mul (hχ_mer_sm.comp contDiff_fst)))
    have hψ_dip_inv_sm : ContDiff ℝ (⊤ : ℕ∞) ψ_dip_inv :=
      contDiff_fst.prodMk (contDiff_snd.add (contDiff_const.mul (hχ_mer_sm.comp contDiff_fst)))
    have hψ_left : ∀ q, ψ_dip_inv (ψ_dip q) = q := by intro q; ext <;> simp [ψ_dip, ψ_dip_inv]
    have hψ_right : ∀ q, ψ_dip (ψ_dip_inv q) = q := by intro q; ext <;> simp [ψ_dip, ψ_dip_inv]
    have hψ_maps : Set.MapsTo ψ_dip rbgHalf4 lowerHalf4 := by
      intro q hq
      have hs : q.2 < 0 := hq.1
      have hχ_nn : 0 ≤ χ_mer q.1 := by
        simp only [χ_mer]; linarith [Real.smoothTransition.le_one (arg_mer q.1)]
      show q.2 - 2 * χ_mer q.1 < 0
      linarith
    have hψ_bij_fderiv : ∀ q, Function.Bijective (fderiv ℝ ψ_dip q) := by
      intro q
      have hd1 : DifferentiableAt ℝ ψ_dip q := (hψ_dip_sm.differentiable (by simp)).differentiableAt
      have hd2 : DifferentiableAt ℝ ψ_dip_inv (ψ_dip q) := (hψ_dip_inv_sm.differentiable (by simp)).differentiableAt
      have hd3 : DifferentiableAt ℝ ψ_dip (ψ_dip_inv (ψ_dip q)) := (hψ_dip_sm.differentiable (by simp)).differentiableAt
      have hc1 : (fderiv ℝ ψ_dip_inv (ψ_dip q)).comp (fderiv ℝ ψ_dip q) = ContinuousLinearMap.id ℝ (R3 × ℝ) := by
        have hc := hd2.hasFDerivAt.comp q hd1.hasFDerivAt
        rw [show ψ_dip_inv ∘ ψ_dip = id from funext hψ_left] at hc
        exact hc.unique (hasFDerivAt_id q)
      have hc2 : (fderiv ℝ ψ_dip q).comp (fderiv ℝ ψ_dip_inv (ψ_dip q)) = ContinuousLinearMap.id ℝ (R3 × ℝ) := by
        have hc := hd3.hasFDerivAt.comp (ψ_dip q) hd2.hasFDerivAt
        rw [show ψ_dip ∘ ψ_dip_inv = id from funext hψ_right, hψ_left q] at hc
        exact hc.unique (hasFDerivAt_id (ψ_dip q))
      refine ⟨fun v₁ v₂ hv => ?_, fun w => ⟨fderiv ℝ ψ_dip_inv (ψ_dip q) w, ?_⟩⟩
      · have := congrArg (fderiv ℝ ψ_dip_inv (ψ_dip q)) hv
        simpa using (congrFun (congrArg DFunLike.coe hc1) v₁).symm.trans
          (this.trans (congrFun (congrArg DFunLike.coe hc1) v₂))
      · exact congrFun (congrArg DFunLike.coe hc2) w
    let f₀ : R3 × ℝ → R3 × ℝ := fun q => f₀_orig (ψ_dip q)
    let σ_fn : ℝ → ℝ := fun r => Real.smoothTransition ((r - 1 / 4) / (5 / 8))
    let γ_R : ℝ → ℝ := fun r => (1 / 4) * (r + σ_fn r * (1 - r))
    let γ_S : ℝ → ℝ := fun r => -1 - r * σ_fn r
    let R_fn : ℝ → ℝ → ℝ := fun r w₁ => γ_R r + (1 / 32) * w₁ * σ_fn r
    let S_fn : ℝ → ℝ → ℝ := fun r w₁ => γ_S r + (1 / 32) * w₁ * (1 - σ_fn r)
    let rad2 : ℝ × ℝ → ℝ := fun z => Real.sqrt (z.1 ^ 2 + z.2 ^ 2)
    let q_R : (ℝ × ℝ) → ℝ → ℝ := fun z w₁ =>
      if z = (0, 0) then 1 / 4 else R_fn (rad2 z) w₁ / rad2 z
    let Φ_G : (ℝ × ℝ) × (ℝ × ℝ) → R3 × ℝ := fun p =>
      (BraidClosure.mkR3 (1 + q_R p.1 p.2.1 * p.1.1) ((1 / 32) * p.2.2) (q_R p.1 p.2.1 * p.1.2),
       S_fn (rad2 p.1) p.2.1)
    let Φ_aff : (ℝ × ℝ) × (ℝ × ℝ) → R3 × ℝ := fun p =>
      (BraidClosure.mkR3 (1 + (1 / 4) * p.1.1) ((1 / 32) * p.2.2) ((1 / 4) * p.1.2),
       -1 + (1 / 32) * p.2.1)
    let Φ_nz : (ℝ × ℝ) × (ℝ × ℝ) → R3 × ℝ := fun p =>
      (BraidClosure.mkR3 (1 + R_fn (rad2 p.1) p.2.1 * (p.1.1 / rad2 p.1))
            ((1 / 32) * p.2.2)
            (R_fn (rad2 p.1) p.2.1 * (p.1.2 / rad2 p.1)),
       S_fn (rad2 p.1) p.2.1)
    have hσ_sm : ContDiff ℝ (⊤ : ℕ∞) σ_fn :=
      Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
    have hσ_nn : ∀ r, 0 ≤ σ_fn r := fun r => Real.smoothTransition.nonneg _
    have hσ_le1 : ∀ r, σ_fn r ≤ 1 := fun r => Real.smoothTransition.le_one _
    have hσ_zero : ∀ r, r ≤ 1 / 4 → σ_fn r = 0 := by
      intro r hr; exact Real.smoothTransition.zero_of_nonpos (by norm_num; linarith)
    have hσ_one : ∀ r, 7 / 8 ≤ r → σ_fn r = 1 := by
      intro r hr; exact Real.smoothTransition.one_of_one_le (by norm_num; linarith)
    have hσ_mono : Monotone σ_fn := by
      intro r₁ r₂ hr; exact Real.smoothTransition.monotone (by norm_num; linarith)
    have hσ_deriv_nn : ∀ r, 0 ≤ deriv σ_fn r := fun r => hσ_mono.deriv_nonneg
    have hσ_hasDeriv : ∀ r, HasDerivAt σ_fn (deriv σ_fn r) r :=
      fun r => (hσ_sm.differentiable (by simp)).differentiableAt.hasDerivAt
    have hσ_deriv_lt : ∀ r, r < 1 / 4 → deriv σ_fn r = 0 := by
      intro r hr
      have hev : σ_fn =ᶠ[nhds r] (fun _ => (0 : ℝ)) :=
        Filter.eventuallyEq_of_mem (isOpen_gt' (1 / 4 : ℝ) |>.mem_nhds hr) (fun x hx => hσ_zero x (le_of_lt hx))
      exact ((hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hev).deriv
    have hσ_deriv_gt : ∀ r, 7 / 8 < r → deriv σ_fn r = 0 := by
      intro r hr
      have hev : σ_fn =ᶠ[nhds r] (fun _ => (1 : ℝ)) :=
        Filter.eventuallyEq_of_mem (isOpen_lt' (7 / 8 : ℝ) |>.mem_nhds hr) (fun x hx => hσ_one x (le_of_lt hx))
      exact ((hasDerivAt_const r (1 : ℝ)).congr_of_eventuallyEq hev).deriv
    have hΦ_eq_aff : ∀ p : (ℝ × ℝ) × (ℝ × ℝ), p.1.1 ^ 2 + p.1.2 ^ 2 < (1 / 4 : ℝ) ^ 2 → Φ_G p = Φ_aff p := by
      intro p hp
      have hrad_lt : rad2 p.1 < 1 / 4 := by
        dsimp only [rad2]
        exact (Real.sqrt_lt' (by norm_num)).mpr hp
      have hσ0 : σ_fn (rad2 p.1) = 0 := hσ_zero _ (le_of_lt hrad_lt)
      have hqR : q_R p.1 p.2.1 = 1 / 4 := by
        dsimp only [q_R]
        split_ifs with hz
        · rfl
        · have hpos : 0 < p.1.1 ^ 2 + p.1.2 ^ 2 := by
            by_contra hle
            rw [not_lt] at hle
            exact hz (Prod.ext (by nlinarith [sq_nonneg p.1.1, sq_nonneg p.1.2])
                               (by nlinarith [sq_nonneg p.1.1, sq_nonneg p.1.2]))
          have hr_ne : rad2 p.1 ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
          simp only [R_fn, γ_R, hσ0]
          field_simp [hr_ne]
          ring
      simp only [Φ_G, Φ_aff, hqR, S_fn, γ_S, hσ0]
      ext1
      · rfl
      · ring
    have hΦ_eq_nz : ∀ p : (ℝ × ℝ) × (ℝ × ℝ), 0 < p.1.1 ^ 2 + p.1.2 ^ 2 → Φ_G p = Φ_nz p := by
      intro p hp
      have hz_ne : p.1 ≠ (0, 0) := by
        intro hz; rw [hz] at hp; norm_num at hp
      dsimp only [Φ_G, Φ_nz, q_R]
      rw [ite_eq_right_iff.mpr fun h => False.elim (hz_ne h)]
      congr 1
      apply ext_r3 <;> simp only [mkR3_0, mkR3_1, mkR3_2] <;> ring
    have hΦ_aff_sm : ContDiff ℝ (⊤ : ℕ∞) Φ_aff := by
      have h_fst1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1.1) := contDiff_fst.comp contDiff_fst
      have h_fst2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1.2) := contDiff_snd.comp contDiff_fst
      have h_snd1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.2.1) := contDiff_fst.comp contDiff_snd
      have h_snd2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.2.2) := contDiff_snd.comp contDiff_snd
      have h_eq : Φ_aff = fun p =>
          (mkR3CLM (1 + (1 / 4) * p.1.1, ((1 / 32) * p.2.2, (1 / 4) * p.1.2)), -1 + (1 / 32) * p.2.1) := by
        funext p; rw [h_mkR3CLM]
      rw [h_eq]
      exact (mkR3CLM.contDiff.comp
        ((contDiff_const.add (contDiff_const.mul h_fst1)).prodMk
          ((contDiff_const.mul h_snd2).prodMk (contDiff_const.mul h_fst2)))).prodMk
        (contDiff_const.add (contDiff_const.mul h_snd1))
    have hU₀_open : IsOpen {q : (ℝ × ℝ) × (ℝ × ℝ) | q.1.1 ^ 2 + q.1.2 ^ 2 < (1 / 4 : ℝ) ^ 2} :=
      isOpen_lt (((continuous_fst.comp continuous_fst).pow 2).add ((continuous_snd.comp continuous_fst).pow 2))
        continuous_const
    have hU₁_open : IsOpen {q : (ℝ × ℝ) × (ℝ × ℝ) | 0 < q.1.1 ^ 2 + q.1.2 ^ 2} :=
      isOpen_lt continuous_const
        (((continuous_fst.comp continuous_fst).pow 2).add ((continuous_snd.comp continuous_fst).pow 2))
    have hΦ_G_sm : ContDiff ℝ (⊤ : ℕ∞) Φ_G := by
      rw [contDiff_iff_contDiffAt]
      intro p
      by_cases hp0 : p.1 = (0, 0)
      · have hp_mem : p ∈ {q : (ℝ × ℝ) × (ℝ × ℝ) | q.1.1 ^ 2 + q.1.2 ^ 2 < (1 / 4 : ℝ) ^ 2} := by
          show p.1.1 ^ 2 + p.1.2 ^ 2 < (1 / 4 : ℝ) ^ 2
          rw [hp0]; norm_num
        exact hΦ_aff_sm.contDiffAt.congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (hU₀_open.mem_nhds hp_mem) (fun q hq => hΦ_eq_aff q hq))
      · have hp_pos : 0 < p.1.1 ^ 2 + p.1.2 ^ 2 := by
          by_contra hle
          rw [not_lt] at hle
          exact hp0 (Prod.ext (by nlinarith [sq_nonneg p.1.1, sq_nonneg p.1.2])
                              (by nlinarith [sq_nonneg p.1.1, sq_nonneg p.1.2]))
        have hr_ne : rad2 p.1 ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
        have hc_z1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.1.1) p :=
          (contDiff_fst.comp contDiff_fst).contDiffAt
        have hc_z2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.1.2) p :=
          (contDiff_snd.comp contDiff_fst).contDiffAt
        have hc_w1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.2.1) p :=
          (contDiff_fst.comp contDiff_snd).contDiffAt
        have hc_w2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.2.2) p :=
          (contDiff_snd.comp contDiff_snd).contDiffAt
        have hc_rad : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : (ℝ × ℝ) × (ℝ × ℝ) => rad2 q.1) p :=
          ((hc_z1.pow 2).add (hc_z2.pow 2)).sqrt hp_pos.ne'
        have hc_σ : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : (ℝ × ℝ) × (ℝ × ℝ) => σ_fn (rad2 q.1)) p :=
          hσ_sm.contDiffAt.comp p hc_rad
        have hc_R : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : (ℝ × ℝ) × (ℝ × ℝ) => R_fn (rad2 q.1) q.2.1) p :=
          (contDiffAt_const.mul (hc_rad.add (hc_σ.mul (contDiffAt_const.sub hc_rad)))).add
            ((contDiffAt_const.mul hc_w1).mul hc_σ)
        have hc_S : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : (ℝ × ℝ) × (ℝ × ℝ) => S_fn (rad2 q.1) q.2.1) p :=
          (contDiffAt_const.sub (hc_rad.mul hc_σ)).add
            ((contDiffAt_const.mul hc_w1).mul (contDiffAt_const.sub hc_σ))
        have hc_u1 := hc_z1.div hc_rad hr_ne
        have hc_u2 := hc_z2.div hc_rad hr_ne
        have hΦ_nz_clm : Φ_nz = fun q =>
            (mkR3CLM (1 + R_fn (rad2 q.1) q.2.1 * (q.1.1 / rad2 q.1),
              ((1 / 32) * q.2.2, R_fn (rad2 q.1) q.2.1 * (q.1.2 / rad2 q.1))),
             S_fn (rad2 q.1) q.2.1) := by
          funext q; rw [h_mkR3CLM]
        have hc_nz : ContDiffAt ℝ (⊤ : ℕ∞) Φ_nz p := by
          rw [hΦ_nz_clm]
          exact (mkR3CLM.contDiff.contDiffAt.comp p
            ((contDiffAt_const.add (hc_R.mul hc_u1)).prodMk
              ((contDiffAt_const.mul hc_w2).prodMk (hc_R.mul hc_u2)))).prodMk hc_S
        exact hc_nz.congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (hU₁_open.mem_nhds hp_pos) (fun q hq => hΦ_eq_nz q hq))
    have hR_pos_of_pos : ∀ {r w₁ : ℝ}, 0 < r → |w₁| < 1 / 2 → 0 < R_fn r w₁ := by
      intro r w₁ hr hw₁
      rw [abs_lt] at hw₁
      have hσ0 := hσ_nn r
      have hσ1 := hσ_le1 r
      have h_id : R_fn r w₁ = (1 / 4) * (1 - σ_fn r) * r + σ_fn r * (1 / 4 + (1 / 32) * w₁) := by
        simp only [R_fn, γ_R]; ring
      rw [h_id]
      by_cases h0 : σ_fn r = 0
      · rw [h0]; linarith
      · have hσ_pos : 0 < σ_fn r := lt_of_le_of_ne hσ0 (Ne.symm h0)
        nlinarith
    have hΦ_maps516 : ∀ p ∈ handle2,
        Φ_G p ∈ lowerHalf4 ∧
        (((Φ_G p).1) 0 - 1) ^ 2 + (((Φ_G p).1) 1) ^ 2 + (((Φ_G p).1) 2) ^ 2 < (5 / 16 : ℝ) ^ 2 := by
      rintro ⟨z, w⟩ ⟨hz, hw⟩
      have hz_sq : z.1 ^ 2 + z.2 ^ 2 < 2 ^ 2 := hz
      have hw_sq : w.1 ^ 2 + w.2 ^ 2 < (1 / 2 : ℝ) ^ 2 := hw
      have hw1_abs : |w.1| < 1 / 2 := by rw [abs_lt]; constructor <;> nlinarith [sq_nonneg w.2]
      have hw1_bounds := abs_lt.mp hw1_abs
      have hw2_sq : w.2 ^ 2 < (1 / 2 : ℝ) ^ 2 := by nlinarith [sq_nonneg w.1]
      let r := rad2 z
      have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
      have hr_lt2 : r < 2 := (Real.sqrt_lt' (by norm_num)).mpr hz_sq
      have hσ0 := hσ_nn r
      have hσ1 := hσ_le1 r
      refine ⟨?_, ?_⟩
      · show S_fn r w.1 < 0
        simp only [S_fn, γ_S]
        nlinarith
      · simp only [Φ_G, mkR3_0, mkR3_1, mkR3_2]
        have h_rad_eq : (1 + q_R z w.1 * z.1 - 1) ^ 2 + (q_R z w.1 * z.2) ^ 2 = (R_fn r w.1) ^ 2 := by
          dsimp only [q_R]
          split_ifs with hz0
          · subst hz0
            have hr0 : r = 0 := by simp [r, rad2]
            have hσ_z : σ_fn 0 = 0 := hσ_zero 0 (by norm_num)
            simp [hr0, R_fn, γ_R, hσ_z]
          · have hz_pos : 0 < z.1 ^ 2 + z.2 ^ 2 := by
              by_contra hle; rw [not_lt] at hle
              exact hz0 (Prod.ext (by nlinarith [sq_nonneg z.1, sq_nonneg z.2])
                                  (by nlinarith [sq_nonneg z.1, sq_nonneg z.2]))
            have hr_ne : r ≠ 0 := (Real.sqrt_pos.mpr hz_pos).ne'
            have hr_sq : r ^ 2 = z.1 ^ 2 + z.2 ^ 2 := Real.sq_sqrt (le_of_lt hz_pos)
            calc (1 + R_fn r w.1 / r * z.1 - 1) ^ 2 + (R_fn r w.1 / r * z.2) ^ 2
                = (R_fn r w.1) ^ 2 * (z.1 ^ 2 + z.2 ^ 2) / r ^ 2 := by ring
              _ = (R_fn r w.1) ^ 2 := by rw [← hr_sq]; field_simp [hr_ne]
        have hR_nn : 0 ≤ R_fn r w.1 := by
          rcases eq_or_lt_of_le hr_nn with hr0 | hr_pos
          · have hσ_z : σ_fn r = 0 := hσ_zero r (by linarith)
            dsimp only [R_fn, γ_R]
            rw [hσ_z, ← hr0]
            norm_num
          · exact le_of_lt (hR_pos_of_pos hr_pos hw1_abs)
        have hR_hi : R_fn r w.1 ≤ 17 / 64 := by
          by_cases hr1 : r ≤ 1
          · simp only [R_fn, γ_R]; nlinarith
          · rw [not_le] at hr1
            have hσ_1 : σ_fn r = 1 := hσ_one r (by linarith)
            simp only [R_fn, γ_R, hσ_1]
            linarith
        nlinarith
    have hΦ_maps : ∀ p ∈ handle2, Φ_G p ∈ lowerHalf4 ∧ (Φ_G p).1 ∈ B_mer := by
      intro p hp
      obtain ⟨h1, h2⟩ := hΦ_maps516 p hp
      exact ⟨h1, show (((Φ_G p).1) 0 - 1) ^ 2 + (((Φ_G p).1) 1) ^ 2 + (((Φ_G p).1) 2) ^ 2 ≤ (3 / 8 : ℝ) ^ 2 by linarith⟩
    have hΦ_inj : Set.InjOn Φ_G handle2 := by
      have h_no_lt : ∀ {r_a r_b w_a w_b : ℝ},
          0 ≤ r_a → r_a < r_b → r_b < 2 → |w_a| < 1 / 2 → |w_b| < 1 / 2 →
          R_fn r_a w_a = R_fn r_b w_b → S_fn r_a w_a = S_fn r_b w_b → False := by
        intro r_a r_b w_a w_b hra_nn hr_lt hrb_lt2 hwa hwb hR_eq hS_eq
        have hwa_b := abs_lt.mp hwa
        let c := σ_fn r_b
        have hc0 : 0 ≤ c := hσ_nn r_b
        have hc1 : c ≤ 1 := hσ_le1 r_b
        let φ : ℝ → ℝ := fun r => (1 - c) * γ_R r - c * γ_S r + (1 / 32) * w_a * σ_fn r
        have hφ_eq : φ r_a = φ r_b := by
          have h1 : φ r_a - (1 / 32) * c * w_a = (1 - c) * R_fn r_a w_a - c * S_fn r_a w_a := by
            dsimp only [φ, R_fn, S_fn]; ring
          have h2 : φ r_b - (1 / 32) * c * w_a = (1 - c) * R_fn r_b w_b - c * S_fn r_b w_b := by
            dsimp only [φ, R_fn, S_fn, c]; ring
          rw [hR_eq, hS_eq] at h1
          linarith
        rcases eq_or_lt_of_le hc0 with hc_zero | hc_pos
        · have hσ_b0 : σ_fn r_b = 0 := hc_zero.symm
          have hσ_a0 : σ_fn r_a = 0 := le_antisymm (hσ_b0 ▸ hσ_mono (le_of_lt hr_lt)) (hσ_nn r_a)
          simp only [R_fn, γ_R, hσ_a0, hσ_b0] at hR_eq
          linarith
        · rcases eq_or_lt_of_le hc1 with hc_one | hc_lt1
          · have hσ_b1 : σ_fn r_b = 1 := hc_one
            have hrb_gt : 1 / 4 < r_b := by
              by_contra hle; rw [not_lt] at hle
              have := hσ_zero r_b hle; linarith
            have hφ_form : ∀ r, φ r = 1 + (r + (1 / 32) * w_a) * σ_fn r := by
              intro r; dsimp only [φ, γ_R, γ_S, c]; rw [hσ_b1]; ring
            rw [hφ_form r_a, hφ_form r_b, hσ_b1, mul_one] at hφ_eq
            rcases eq_or_lt_of_le (hσ_nn r_a) with hσ_a0 | hσ_apos
            · rw [← hσ_a0] at hφ_eq
              linarith
            · have hra_gt : 1 / 4 < r_a := by
                by_contra hle; rw [not_lt] at hle
                have := hσ_zero r_a hle; linarith
              have hσ_ale1 : σ_fn r_a ≤ 1 := hσ_le1 r_a
              nlinarith
          · have hφ_deriv_pos : ∀ r : ℝ, 0 < deriv φ r := by
              intro r
              have hd_γR : HasDerivAt γ_R ((1 / 4) * (1 - σ_fn r) + (1 / 4) * (1 - r) * deriv σ_fn r) r := by
                have hraw := (((hasDerivAt_id r).add ((hσ_hasDeriv r).mul ((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)))).const_mul (1 / 4 : ℝ)).congr_of_eventuallyEq
                  (Filter.EventuallyEq.of_eq (by funext x; dsimp only [γ_R, id, Pi.add_apply, Pi.mul_apply, Pi.sub_apply] : γ_R = _))
                exact hraw.congr_deriv (by dsimp only [id, Pi.sub_apply]; ring)
              have hd_γS : HasDerivAt γ_S (-σ_fn r - r * deriv σ_fn r) r := by
                have hraw := ((hasDerivAt_const r (-1 : ℝ)).sub ((hasDerivAt_id r).mul (hσ_hasDeriv r))).congr_of_eventuallyEq
                  (Filter.EventuallyEq.of_eq (by funext x; dsimp only [γ_S, id, Pi.sub_apply, Pi.mul_apply] : γ_S = _))
                exact hraw.congr_deriv (by dsimp only [id]; ring)
              have hd_φ : HasDerivAt φ
                  (((1 / 4) * (1 - c) * (1 - σ_fn r) + c * σ_fn r) +
                   deriv σ_fn r * ((1 / 4) * (1 - c) * (1 - r) + c * r + (1 / 32) * w_a)) r := by
                have hraw := (((hd_γR.const_mul (1 - c)).sub (hd_γS.const_mul c)).add
                  ((hσ_hasDeriv r).const_mul ((1 / 32) * w_a))).congr_of_eventuallyEq
                  (Filter.EventuallyEq.of_eq (by funext x; dsimp only [φ, Pi.add_apply, Pi.sub_apply] : φ = _))
                exact hraw.congr_deriv (by ring)
              rw [hd_φ.deriv]
              have h_base_pos : 0 < (1 / 4) * (1 - c) * (1 - σ_fn r) + c * σ_fn r := by
                have h0 := hσ_nn r
                have h1 := hσ_le1 r
                by_cases h_half : σ_fn r ≤ 1 / 2
                · nlinarith
                · nlinarith
              by_cases hr_lo : r < 1 / 4
              · rw [hσ_deriv_lt r hr_lo]; linarith
              · by_cases hr_hi : 7 / 8 < r
                · rw [hσ_deriv_gt r hr_hi]; linarith
                · rw [not_lt] at hr_lo hr_hi
                  have h_brack_pos : 0 < (1 / 4) * (1 - c) * (1 - r) + c * r + (1 / 32) * w_a := by
                    nlinarith
                  exact add_pos_of_pos_of_nonneg h_base_pos (mul_nonneg (hσ_deriv_nn r) (le_of_lt h_brack_pos))
            exact absurd hφ_eq ((strictMono_of_deriv_pos hφ_deriv_pos hr_lt).ne)
      rintro ⟨z_a, w_a⟩ ⟨hza, hwa⟩ ⟨z_b, w_b⟩ ⟨hzb, hwb⟩ h_eq
      have hza_sq : z_a.1 ^ 2 + z_a.2 ^ 2 < 2 ^ 2 := hza
      have hzb_sq : z_b.1 ^ 2 + z_b.2 ^ 2 < 2 ^ 2 := hzb
      have hwa_sq : w_a.1 ^ 2 + w_a.2 ^ 2 < (1 / 2 : ℝ) ^ 2 := hwa
      have hwb_sq : w_b.1 ^ 2 + w_b.2 ^ 2 < (1 / 2 : ℝ) ^ 2 := hwb
      have hwa1_abs : |w_a.1| < 1 / 2 := by rw [abs_lt]; constructor <;> nlinarith [sq_nonneg w_a.2]
      have hwb1_abs : |w_b.1| < 1 / 2 := by rw [abs_lt]; constructor <;> nlinarith [sq_nonneg w_b.2]
      have hc0 := congrArg (fun q : R3 × ℝ => q.1 0) h_eq
      have hc1 := congrArg (fun q : R3 × ℝ => q.1 1) h_eq
      have hc2 := congrArg (fun q : R3 × ℝ => q.1 2) h_eq
      have hcs := congrArg Prod.snd h_eq
      simp only [Φ_G, mkR3_0, mkR3_1, mkR3_2] at hc0 hc1 hc2 hcs
      have hw2_eq : w_a.2 = w_b.2 := by linarith
      let r_a := rad2 z_a
      let r_b := rad2 z_b
      have hra_nn : 0 ≤ r_a := Real.sqrt_nonneg _
      have hrb_nn : 0 ≤ r_b := Real.sqrt_nonneg _
      have hra_lt2 : r_a < 2 := (Real.sqrt_lt' (by norm_num)).mpr hza_sq
      have hrb_lt2 : r_b < 2 := (Real.sqrt_lt' (by norm_num)).mpr hzb_sq
      have hq_norm : ∀ (z : ℝ × ℝ) (w₁ : ℝ), |w₁| < 1 / 2 →
          (q_R z w₁ * z.1) ^ 2 + (q_R z w₁ * z.2) ^ 2 = (R_fn (rad2 z) w₁) ^ 2 := by
        intro z w₁ hw₁
        dsimp only [q_R]
        split_ifs with hz0
        · subst hz0
          have hr0 : rad2 (0, 0) = 0 := by simp [rad2]
          have hσ0 : σ_fn 0 = 0 := hσ_zero 0 (by norm_num)
          simp [R_fn, γ_R, hr0, hσ0]
        · have hpos : 0 < z.1 ^ 2 + z.2 ^ 2 := by
            by_contra hle; rw [not_lt] at hle
            exact hz0 (Prod.ext (by nlinarith [sq_nonneg z.1, sq_nonneg z.2])
                                (by nlinarith [sq_nonneg z.1, sq_nonneg z.2]))
          have hr_ne : rad2 z ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
          have hr_sq : (rad2 z) ^ 2 = z.1 ^ 2 + z.2 ^ 2 := Real.sq_sqrt (le_of_lt hpos)
          calc (R_fn (rad2 z) w₁ / rad2 z * z.1) ^ 2 + (R_fn (rad2 z) w₁ / rad2 z * z.2) ^ 2
              = (R_fn (rad2 z) w₁) ^ 2 * (z.1 ^ 2 + z.2 ^ 2) / (rad2 z) ^ 2 := by ring
            _ = (R_fn (rad2 z) w₁) ^ 2 := by rw [← hr_sq]; field_simp [hr_ne]
      have hR_sq_eq : (R_fn r_a w_a.1) ^ 2 = (R_fn r_b w_b.1) ^ 2 := by
        rw [← hq_norm z_a w_a.1 hwa1_abs, ← hq_norm z_b w_b.1 hwb1_abs]
        have hx_eq : q_R z_a w_a.1 * z_a.1 = q_R z_b w_b.1 * z_b.1 := by linarith
        rw [hx_eq, hc2]
      have hRa_nn : 0 ≤ R_fn r_a w_a.1 := by
        rcases eq_or_lt_of_le hra_nn with hr0 | hr_pos
        · have hσ0 : σ_fn r_a = 0 := hσ_zero r_a (by linarith)
          dsimp only [R_fn, γ_R]
          rw [hσ0, ← hr0]
          norm_num
        · exact le_of_lt (hR_pos_of_pos hr_pos hwa1_abs)
      have hRb_nn : 0 ≤ R_fn r_b w_b.1 := by
        rcases eq_or_lt_of_le hrb_nn with hr0 | hr_pos
        · have hσ0 : σ_fn r_b = 0 := hσ_zero r_b (by linarith)
          dsimp only [R_fn, γ_R]
          rw [hσ0, ← hr0]
          norm_num
        · exact le_of_lt (hR_pos_of_pos hr_pos hwb1_abs)
      have hR_eq : R_fn r_a w_a.1 = R_fn r_b w_b.1 := by nlinarith
      have hr_eq : r_a = r_b := by
        rcases lt_trichotomy r_a r_b with hlt | heq | hgt
        · exact False.elim (h_no_lt hra_nn hlt hrb_lt2 hwa1_abs hwb1_abs hR_eq hcs)
        · exact heq
        · exact False.elim (h_no_lt hrb_nn hgt hra_lt2 hwb1_abs hwa1_abs hR_eq.symm hcs.symm)
      have hw1_eq : w_a.1 = w_b.1 := by
        have h_sum : 32 * ((R_fn r_a w_a.1 - R_fn r_b w_b.1) + (S_fn r_a w_a.1 - S_fn r_b w_b.1)) =
            w_a.1 - w_b.1 := by
          simp only [R_fn, S_fn, hr_eq]
          ring
        rw [hR_eq, hcs] at h_sum
        linarith
      have hqR_pos : ∀ (z : ℝ × ℝ) (w₁ : ℝ), |w₁| < 1 / 2 → z ∈ openDisk2 2 → 0 < q_R z w₁ := by
        intro z w₁ hw₁ _
        dsimp only [q_R]
        split_ifs with hz0
        · norm_num
        · have hpos : 0 < z.1 ^ 2 + z.2 ^ 2 := by
            by_contra hle; rw [not_lt] at hle
            exact hz0 (Prod.ext (by nlinarith [sq_nonneg z.1, sq_nonneg z.2])
                                (by nlinarith [sq_nonneg z.1, sq_nonneg z.2]))
          have hr_pos : 0 < rad2 z := Real.sqrt_pos.mpr hpos
          exact div_pos (hR_pos_of_pos hr_pos hw₁) hr_pos
      have hq_eq : q_R z_a w_a.1 = q_R z_b w_b.1 := by
        dsimp only [q_R]
        by_cases hza0 : z_a = (0, 0)
        · have hrb0 : r_b = 0 := by rw [← hr_eq]; simp [r_a, rad2, hza0]
          have hzb0 : z_b = (0, 0) := by
            have hsq0 : z_b.1 ^ 2 + z_b.2 ^ 2 = 0 := by
              by_contra hne
              have hpos : 0 < z_b.1 ^ 2 + z_b.2 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hne)
              exact (Real.sqrt_pos.mpr hpos).ne' hrb0
            exact Prod.ext (by nlinarith [sq_nonneg z_b.1, sq_nonneg z_b.2])
                           (by nlinarith [sq_nonneg z_b.1, sq_nonneg z_b.2])
          simp [hza0, hzb0]
        · have hza_pos : 0 < z_a.1 ^ 2 + z_a.2 ^ 2 := by
            by_contra hle; rw [not_lt] at hle
            exact hza0 (Prod.ext (by nlinarith [sq_nonneg z_a.1, sq_nonneg z_a.2])
                                 (by nlinarith [sq_nonneg z_a.1, sq_nonneg z_a.2]))
          have hra_pos : 0 < r_a := Real.sqrt_pos.mpr hza_pos
          have hzb0 : z_b ≠ (0, 0) := by
            intro hz0
            have hrb_z : r_b = 0 := by simp [r_b, rad2, hz0]
            linarith
          rw [ite_eq_right_iff.mpr fun h => False.elim (hza0 h),
              ite_eq_right_iff.mpr fun h => False.elim (hzb0 h)]
          change R_fn r_a w_a.1 / r_a = R_fn r_b w_b.1 / r_b
          rw [hR_eq, hr_eq]
      have hq_ne : q_R z_b w_b.1 ≠ 0 := (hqR_pos z_b w_b.1 hwb1_abs hzb).ne'
      rw [hq_eq] at hc0 hc2
      have hz1_eq : z_a.1 = z_b.1 := mul_left_cancel₀ hq_ne (by linarith)
      have hz2_eq : z_a.2 = z_b.2 := mul_left_cancel₀ hq_ne hc2
      ext
      · exact hz1_eq
      · exact hz2_eq
      · exact hw1_eq
      · exact hw2_eq
    have hΦ_bij_fderiv : ∀ p ∈ handle2, Function.Bijective (fderiv ℝ Φ_G p) := by
      rintro p ⟨hz, hw⟩
      let z := p.1
      let w := p.2
      have hw_sq : w.1 ^ 2 + w.2 ^ 2 < (1 / 2 : ℝ) ^ 2 := hw
      have hw1_abs : |w.1| < 1 / 2 := by rw [abs_lt]; constructor <;> nlinarith [sq_nonneg w.2]
      have hw1_b := abs_lt.mp hw1_abs
      let dz₁ : (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] ℝ :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))
      let dz₂ : (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] ℝ :=
        (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))
      let dw₁ : (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] ℝ :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))
      let dw₂ : (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] ℝ :=
        (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))
      have hdz₁_v : ∀ v, dz₁ v = v.1.1 := fun _ => rfl
      have hdz₂_v : ∀ v, dz₂ v = v.1.2 := fun _ => rfl
      have hdw₁_v : ∀ v, dw₁ v = v.2.1 := fun _ => rfl
      have hdw₂_v : ∀ v, dw₂ v = v.2.2 := fun _ => rfl
      by_cases hz0 : z = (0, 0)
      · have hp_U₀ : p ∈ {q : (ℝ × ℝ) × (ℝ × ℝ) | q.1.1 ^ 2 + q.1.2 ^ 2 < (1 / 4 : ℝ) ^ 2} := by
          show z.1 ^ 2 + z.2 ^ 2 < (1 / 4 : ℝ) ^ 2
          rw [hz0]; norm_num
        have hd_aff : HasFDerivAt Φ_aff
            ((mkR3CLM.comp (((1 / 4 : ℝ) • dz₁).prod (((1 / 32 : ℝ) • dw₂).prod ((1 / 4 : ℝ) • dz₂)))).prod
              ((1 / 32 : ℝ) • dw₁)) p := by
          have h_eq : Φ_aff = fun q =>
              (mkR3CLM (1 + (1 / 4) * q.1.1, ((1 / 32) * q.2.2, (1 / 4) * q.1.2)), -1 + (1 / 32) * q.2.1) := by
            funext q; rw [h_mkR3CLM]
          rw [h_eq]
          have h0 : HasFDerivAt (fun q : (ℝ × ℝ) × (ℝ × ℝ) => 1 + (1 / 4) * q.1.1) ((1 / 4 : ℝ) • dz₁) p := by
            have hr := ((hasFDerivAt_const (1 : ℝ) p).add (dz₁.hasFDerivAt.const_mul (1 / 4 : ℝ))).congr_of_eventuallyEq
              (Filter.EventuallyEq.of_eq (by funext q; rfl : (fun q : (ℝ × ℝ) × (ℝ × ℝ) => 1 + (1 / 4) * q.1.1) = _))
            exact hr.congr_fderiv (ContinuousLinearMap.ext fun v => by simp [hdz₁_v])
          have h1 : HasFDerivAt (fun q : (ℝ × ℝ) × (ℝ × ℝ) => (1 / 32) * q.2.2) ((1 / 32 : ℝ) • dw₂) p :=
            dw₂.hasFDerivAt.const_mul (1 / 32 : ℝ)
          have h2 : HasFDerivAt (fun q : (ℝ × ℝ) × (ℝ × ℝ) => (1 / 4) * q.1.2) ((1 / 4 : ℝ) • dz₂) p :=
            dz₂.hasFDerivAt.const_mul (1 / 4 : ℝ)
          have h3 : HasFDerivAt (fun q : (ℝ × ℝ) × (ℝ × ℝ) => -1 + (1 / 32) * q.2.1) ((1 / 32 : ℝ) • dw₁) p := by
            have hr := ((hasFDerivAt_const (-1 : ℝ) p).add (dw₁.hasFDerivAt.const_mul (1 / 32 : ℝ))).congr_of_eventuallyEq
              (Filter.EventuallyEq.of_eq (by funext q; rfl : (fun q : (ℝ × ℝ) × (ℝ × ℝ) => -1 + (1 / 32) * q.2.1) = _))
            exact hr.congr_fderiv (ContinuousLinearMap.ext fun v => by simp [hdw₁_v])
          exact (mkR3CLM.hasFDerivAt.comp p (h0.prodMk (h1.prodMk h2))).prodMk h3
        have hd_G := hd_aff.congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (hU₀_open.mem_nhds hp_U₀) (fun q hq => hΦ_eq_aff q hq))
        rw [hd_G.fderiv]
        let L_inv : R3 × ℝ → (ℝ × ℝ) × (ℝ × ℝ) := fun y =>
          ((4 * y.1 0, 4 * y.1 2), (32 * y.2, 32 * y.1 1))
        refine ⟨Function.LeftInverse.injective (g := L_inv) (fun v => ?_),
                Function.RightInverse.surjective (g := L_inv) (fun y => ?_)⟩
        · simp only [L_inv, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
            smul_apply, hdz₁_v, hdz₂_v, hdw₁_v, hdw₂_v, h_mkR3CLM, mkR3_0, mkR3_1, mkR3_2, smul_eq_mul]
          ext <;> ring
        · simp only [L_inv, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
            smul_apply, hdz₁_v, hdz₂_v, hdw₁_v, hdw₂_v, h_mkR3CLM, smul_eq_mul]
          refine Prod.ext (ext_r3 ?_ ?_ ?_) ?_ <;> simp only [mkR3_0, mkR3_1, mkR3_2] <;> ring
      · have hz_pos : 0 < z.1 ^ 2 + z.2 ^ 2 := by
          by_contra hle; rw [not_lt] at hle
          exact hz0 (Prod.ext (by nlinarith [sq_nonneg z.1, sq_nonneg z.2])
                              (by nlinarith [sq_nonneg z.1, sq_nonneg z.2]))
        let r := rad2 z
        have hr_pos : 0 < r := Real.sqrt_pos.mpr hz_pos
        have hr_ne : r ≠ 0 := hr_pos.ne'
        have hr_sq : r ^ 2 = z.1 ^ 2 + z.2 ^ 2 := Real.sq_sqrt (le_of_lt hz_pos)
        let u₁ := z.1 / r
        let u₂ := z.2 / r
        have hu_sq : u₁ ^ 2 + u₂ ^ 2 = 1 := by
          dsimp only [u₁, u₂]; field_simp [hr_ne]; linarith
        let R₀ := R_fn r w.1
        have hR₀_pos : 0 < R₀ := hR_pos_of_pos hr_pos hw1_abs
        have hR₀_ne : R₀ ≠ 0 := hR₀_pos.ne'
        let R_r := (1 / 4) * (1 - σ_fn r) + deriv σ_fn r * ((1 - r) / 4 + (1 / 32) * w.1)
        let R_w := (1 / 32) * σ_fn r
        let S_r := -σ_fn r + deriv σ_fn r * (-r - (1 / 32) * w.1)
        let S_w := (1 / 32) * (1 - σ_fn r)
        let det_RS := R_r * S_w - R_w * S_r
        have hdet_pos : 0 < det_RS := by
          have h32 : 32 * det_RS =
              ((1 / 4) * (1 - σ_fn r) ^ 2 + (σ_fn r) ^ 2) +
              deriv σ_fn r * (((1 - r) / 4) * (1 - σ_fn r) + r * σ_fn r + (1 / 32) * w.1) := by
            dsimp only [det_RS, R_r, R_w, S_r, S_w]; ring
          have h_quad : 1 / 5 ≤ (1 / 4) * (1 - σ_fn r) ^ 2 + (σ_fn r) ^ 2 := by
            nlinarith [sq_nonneg (σ_fn r - 1 / 5)]
          have h_term2 : 0 ≤ deriv σ_fn r * (((1 - r) / 4) * (1 - σ_fn r) + r * σ_fn r + (1 / 32) * w.1) := by
            by_cases hlo : r < 1 / 4
            · rw [hσ_deriv_lt r hlo, zero_mul]
            · by_cases hhi : 7 / 8 < r
              · rw [hσ_deriv_gt r hhi, zero_mul]
              · rw [not_lt] at hlo hhi
                have h0 := hσ_nn r
                have h1 := hσ_le1 r
                exact mul_nonneg (hσ_deriv_nn r) (by nlinarith)
          linarith
        have hdet_ne : det_RS ≠ 0 := hdet_pos.ne'
        let dr : (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] ℝ := u₁ • dz₁ + u₂ • dz₂
        let dR_clm : (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] ℝ := R_r • dr + R_w • dw₁
        let dS_clm : (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] ℝ := S_r • dr + S_w • dw₁
        let du₁ : (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] ℝ := (1 / r) • dz₁ - (u₁ / r) • dr
        let du₂ : (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] ℝ := (1 / r) • dz₂ - (u₂ / r) • dr
        have hdr_v : ∀ v, dr v = u₁ * v.1.1 + u₂ * v.1.2 := fun v => by
          simp [dr, hdz₁_v, hdz₂_v]
        have hd_z1 : HasFDerivAt (fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.1.1) dz₁ p := dz₁.hasFDerivAt
        have hd_z2 : HasFDerivAt (fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.1.2) dz₂ p := dz₂.hasFDerivAt
        have hd_w1 : HasFDerivAt (fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.2.1) dw₁ p := dw₁.hasFDerivAt
        have hd_w2 : HasFDerivAt (fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.2.2) dw₂ p := dw₂.hasFDerivAt
        have hd_sq : HasFDerivAt (fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.1.1 ^ 2 + q.1.2 ^ 2)
            ((2 * z.1) • dz₁ + (2 * z.2) • dz₂) p := by
          have hraw := ((hd_z1.pow 2).add (hd_z2.pow 2)).congr_of_eventuallyEq
            (Filter.EventuallyEq.of_eq (by funext q; rfl : (fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.1.1 ^ 2 + q.1.2 ^ 2) = _))
          exact hraw.congr_fderiv (ContinuousLinearMap.ext fun v => by dsimp only [z]; simp [hdz₁_v, hdz₂_v])
        have hd_rad : HasFDerivAt (fun q : (ℝ × ℝ) × (ℝ × ℝ) => rad2 q.1) dr p := by
          have hraw := (((hasDerivAt_id (z.1 ^ 2 + z.2 ^ 2)).sqrt hz_pos.ne').comp_hasFDerivAt p hd_sq).congr_of_eventuallyEq
            (Filter.EventuallyEq.of_eq (by funext q; rfl : (fun q : (ℝ × ℝ) × (ℝ × ℝ) => rad2 q.1) = _))
          refine hraw.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
          simp only [add_apply, smul_apply, hdr_v, hdz₁_v, hdz₂_v, smul_eq_mul, id_eq]
          have h_sqrt_eq : Real.sqrt (z.1 ^ 2 + z.2 ^ 2) = r := rfl
          rw [h_sqrt_eq]
          dsimp only [u₁, u₂]
          field_simp [hr_ne]
        have hd_σ : HasFDerivAt (fun q : (ℝ × ℝ) × (ℝ × ℝ) => σ_fn (rad2 q.1)) ((deriv σ_fn r) • dr) p := by
          have hraw : HasFDerivAt (σ_fn ∘ fun q : (ℝ × ℝ) × (ℝ × ℝ) => rad2 q.1) _ p :=
            (hσ_hasDeriv r).comp_hasFDerivAt p hd_rad
          exact hraw.congr_fderiv (ContinuousLinearMap.ext fun v => by simp)
        have hd_R : HasFDerivAt (fun q : (ℝ × ℝ) × (ℝ × ℝ) => R_fn (rad2 q.1) q.2.1) dR_clm p := by
          have hraw := ((hd_rad.add (hd_σ.mul ((hasFDerivAt_const (1 : ℝ) p).sub hd_rad))).const_mul (1 / 4 : ℝ)).add
            ((hd_w1.const_mul (1 / 32 : ℝ)).mul hd_σ)
          have hraw' : HasFDerivAt (fun q : (ℝ × ℝ) × (ℝ × ℝ) => R_fn (rad2 q.1) q.2.1) _ p :=
            hraw.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq (by
              funext q; dsimp only [R_fn, γ_R, Pi.add_apply, Pi.mul_apply, Pi.sub_apply]))
          refine hraw'.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
          dsimp only [dR_clm, R_r, R_w, r, z, w, Pi.sub_apply]
          simp only [add_apply, sub_apply, smul_apply, zero_apply, hdw₁_v, smul_eq_mul]
          ring
        have hd_S : HasFDerivAt (fun q : (ℝ × ℝ) × (ℝ × ℝ) => S_fn (rad2 q.1) q.2.1) dS_clm p := by
          have hraw := ((hasFDerivAt_const (-1 : ℝ) p).sub (hd_rad.mul hd_σ)).add
            ((hd_w1.const_mul (1 / 32 : ℝ)).mul ((hasFDerivAt_const (1 : ℝ) p).sub hd_σ))
          have hraw' : HasFDerivAt (fun q : (ℝ × ℝ) × (ℝ × ℝ) => S_fn (rad2 q.1) q.2.1) _ p :=
            hraw.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq (by
              funext q; dsimp only [S_fn, γ_S, Pi.add_apply, Pi.mul_apply, Pi.sub_apply]))
          refine hraw'.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
          dsimp only [dS_clm, S_r, S_w, r, z, w, Pi.sub_apply]
          simp only [add_apply, sub_apply, smul_apply, zero_apply, hdw₁_v, smul_eq_mul]
          ring
        have hd_inv_rad : HasFDerivAt (fun q : (ℝ × ℝ) × (ℝ × ℝ) => (rad2 q.1)⁻¹) ((-(1 / r ^ 2)) • dr) p := by
          have hraw : HasFDerivAt (Inv.inv ∘ fun q : (ℝ × ℝ) × (ℝ × ℝ) => rad2 q.1) _ p :=
            (hasDerivAt_inv hr_ne).comp_hasFDerivAt p hd_rad
          exact hraw.congr_fderiv (ContinuousLinearMap.ext fun v => by
            simp only [smul_apply, smul_eq_mul]; ring)
        have hd_u1 : HasFDerivAt (fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.1.1 / rad2 q.1) du₁ p := by
          have hraw : HasFDerivAt (fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.1.1 / rad2 q.1) _ p :=
            (hd_z1.mul hd_inv_rad).congr_of_eventuallyEq (Filter.EventuallyEq.of_eq (by
              funext q; exact (div_eq_mul_inv _ _).symm))
          refine hraw.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
          dsimp only [du₁, u₁, r, z]
          simp only [add_apply, sub_apply, smul_apply, hdz₁_v, smul_eq_mul]
          have hr_ne' : rad2 p.1 ≠ 0 := hr_ne
          field_simp [hr_ne']
          ring
        have hd_u2 : HasFDerivAt (fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.1.2 / rad2 q.1) du₂ p := by
          have hraw : HasFDerivAt (fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.1.2 / rad2 q.1) _ p :=
            (hd_z2.mul hd_inv_rad).congr_of_eventuallyEq (Filter.EventuallyEq.of_eq (by
              funext q; exact (div_eq_mul_inv _ _).symm))
          refine hraw.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
          dsimp only [du₂, u₂, r, z]
          simp only [add_apply, sub_apply, smul_apply, hdz₂_v, smul_eq_mul]
          have hr_ne' : rad2 p.1 ≠ 0 := hr_ne
          field_simp [hr_ne']
          ring
        have hd_Ru1 : HasFDerivAt (fun q : (ℝ × ℝ) × (ℝ × ℝ) => R_fn (rad2 q.1) q.2.1 * (q.1.1 / rad2 q.1))
            (R₀ • du₁ + u₁ • dR_clm) p :=
          (hd_R.mul hd_u1).congr_of_eventuallyEq
            (Filter.EventuallyEq.of_eq (by funext q; rfl : (fun q : (ℝ × ℝ) × (ℝ × ℝ) => R_fn (rad2 q.1) q.2.1 * (q.1.1 / rad2 q.1)) = _))
        have hd_Ru2 : HasFDerivAt (fun q : (ℝ × ℝ) × (ℝ × ℝ) => R_fn (rad2 q.1) q.2.1 * (q.1.2 / rad2 q.1))
            (R₀ • du₂ + u₂ • dR_clm) p :=
          (hd_R.mul hd_u2).congr_of_eventuallyEq
            (Filter.EventuallyEq.of_eq (by funext q; rfl : (fun q : (ℝ × ℝ) × (ℝ × ℝ) => R_fn (rad2 q.1) q.2.1 * (q.1.2 / rad2 q.1)) = _))
        let L_nz : (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] R3 × ℝ :=
          (mkR3CLM.comp ((R₀ • du₁ + u₁ • dR_clm).prod (((1 / 32 : ℝ) • dw₂).prod (R₀ • du₂ + u₂ • dR_clm)))).prod dS_clm
        have hd_nz : HasFDerivAt Φ_nz L_nz p := by
          have hΦ_nz_clm : Φ_nz = fun q =>
              (mkR3CLM (1 + R_fn (rad2 q.1) q.2.1 * (q.1.1 / rad2 q.1),
                ((1 / 32) * q.2.2, R_fn (rad2 q.1) q.2.1 * (q.1.2 / rad2 q.1))),
               S_fn (rad2 q.1) q.2.1) := by
            funext q; rw [h_mkR3CLM]
          rw [hΦ_nz_clm]
          have h0 : HasFDerivAt (fun q : (ℝ × ℝ) × (ℝ × ℝ) => 1 + R_fn (rad2 q.1) q.2.1 * (q.1.1 / rad2 q.1))
              (R₀ • du₁ + u₁ • dR_clm) p := by
            have hr := ((hasFDerivAt_const (1 : ℝ) p).add hd_Ru1).congr_of_eventuallyEq
              (Filter.EventuallyEq.of_eq (by funext q; rfl : (fun q : (ℝ × ℝ) × (ℝ × ℝ) => 1 + R_fn (rad2 q.1) q.2.1 * (q.1.1 / rad2 q.1)) = _))
            exact hr.congr_fderiv (ContinuousLinearMap.ext fun v => by simp)
          have h1 := hd_w2.const_mul (1 / 32 : ℝ)
          exact (mkR3CLM.hasFDerivAt.comp p (h0.prodMk (h1.prodMk hd_Ru2))).prodMk hd_S
        have hd_G := hd_nz.congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (hU₁_open.mem_nhds hz_pos) (fun q hq => hΦ_eq_nz q hq))
        rw [hd_G.fderiv]
        have hL_nz_apply : ∀ v : (ℝ × ℝ) × (ℝ × ℝ),
            let α := u₁ * v.1.1 + u₂ * v.1.2
            let β := -u₂ * v.1.1 + u₁ * v.1.2
            let dR_v := R_r * α + R_w * v.2.1
            let dS_v := S_r * α + S_w * v.2.1
            L_nz v =
              (BraidClosure.mkR3 (dR_v * u₁ - (R₀ / r) * β * u₂)
                    ((1 / 32) * v.2.2)
                    (dR_v * u₂ + (R₀ / r) * β * u₁),
               dS_v) := by
          intro v
          refine Prod.ext (ext_r3 ?_ ?_ ?_) ?_
          · simp only [L_nz, du₁, dR_clm,
              ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
              add_apply, sub_apply, smul_apply,
              hdr_v, hdz₁_v, hdw₁_v, hdw₂_v, h_mkR3CLM, mkR3_0, smul_eq_mul]
            field_simp [hr_ne]
            linear_combination -R₀ * v.1.1 * hu_sq
          · simp only [L_nz, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
              smul_apply, hdw₂_v, h_mkR3CLM, mkR3_1, smul_eq_mul]
          · simp only [L_nz, du₂, dR_clm,
              ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
              add_apply, sub_apply, smul_apply,
              hdr_v, hdz₂_v, hdw₁_v, hdw₂_v, h_mkR3CLM, mkR3_2, smul_eq_mul]
            field_simp [hr_ne]
            linear_combination -R₀ * v.1.2 * hu_sq
          · simp only [L_nz, dS_clm,
              ContinuousLinearMap.prod_apply, add_apply, smul_apply,
              hdr_v, hdw₁_v, smul_eq_mul]
        let L_inv : R3 × ℝ → (ℝ × ℝ) × (ℝ × ℝ) := fun y =>
          let A_y := u₁ * y.1 0 + u₂ * y.1 2
          let B_y := -u₂ * y.1 0 + u₁ * y.1 2
          let α_y := (S_w * A_y - R_w * y.2) / det_RS
          let dw₁_y := (-S_r * A_y + R_r * y.2) / det_RS
          let β_y := (r / R₀) * B_y
          ((α_y * u₁ - β_y * u₂, α_y * u₂ + β_y * u₁), (dw₁_y, 32 * y.1 1))
        refine ⟨Function.LeftInverse.injective (g := L_inv) (fun v => ?_),
                Function.RightInverse.surjective (g := L_inv) (fun y => ?_)⟩
        · rw [hL_nz_apply v]
          let α := u₁ * v.1.1 + u₂ * v.1.2
          let β := -u₂ * v.1.1 + u₁ * v.1.2
          let dR_v := R_r * α + R_w * v.2.1
          let dS_v := S_r * α + S_w * v.2.1
          dsimp only [L_inv]
          simp only [mkR3_0, mkR3_1, mkR3_2]
          have hA : u₁ * (dR_v * u₁ - R₀ / r * β * u₂) + u₂ * (dR_v * u₂ + R₀ / r * β * u₁) = dR_v := by
            linear_combination dR_v * hu_sq
          have hB : -u₂ * (dR_v * u₁ - R₀ / r * β * u₂) + u₁ * (dR_v * u₂ + R₀ / r * β * u₁) = (R₀ / r) * β := by
            linear_combination (R₀ / r) * β * hu_sq
          rw [hA, hB]
          have hα : (S_w * dR_v - R_w * dS_v) / det_RS = α := by
            rw [div_eq_iff hdet_ne]; dsimp only [dR_v, dS_v, det_RS]; ring
          have hdw₁ : (-S_r * dR_v + R_r * dS_v) / det_RS = v.2.1 := by
            rw [div_eq_iff hdet_ne]; dsimp only [dR_v, dS_v, det_RS]; ring
          have hβ : r / R₀ * (R₀ / r * β) = β := by field_simp [hr_ne, hR₀_ne]
          rw [hα, hdw₁, hβ]
          ext
          · dsimp only [α, β]; linear_combination v.1.1 * hu_sq
          · dsimp only [α, β]; linear_combination v.1.2 * hu_sq
          · rfl
          · ring
        · rw [hL_nz_apply (L_inv y)]
          let A_y := u₁ * y.1 0 + u₂ * y.1 2
          let B_y := -u₂ * y.1 0 + u₁ * y.1 2
          let α_y := (S_w * A_y - R_w * y.2) / det_RS
          let dw₁_y := (-S_r * A_y + R_r * y.2) / det_RS
          let β_y := (r / R₀) * B_y
          have h_α_eq : u₁ * (L_inv y).1.1 + u₂ * (L_inv y).1.2 = α_y := by
            dsimp only [L_inv, A_y, B_y, α_y, β_y]; linear_combination α_y * hu_sq
          have h_β_eq : -u₂ * (L_inv y).1.1 + u₁ * (L_inv y).1.2 = β_y := by
            dsimp only [L_inv, A_y, B_y, α_y, β_y]; linear_combination β_y * hu_sq
          have h_dR : R_r * α_y + R_w * dw₁_y = A_y := by
            dsimp only [α_y, dw₁_y]
            rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hdet_ne]
            dsimp only [det_RS]; ring
          have h_dS : S_r * α_y + S_w * dw₁_y = y.2 := by
            dsimp only [α_y, dw₁_y]
            rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hdet_ne]
            dsimp only [det_RS]; ring
          have h_Rβ : (R₀ / r) * β_y = B_y := by
            dsimp only [β_y]; field_simp [hr_ne, hR₀_ne]
          rw [h_α_eq, h_β_eq, show (L_inv y).2.1 = dw₁_y from rfl, show (L_inv y).2.2 = 32 * y.1 1 from rfl,
            h_dR, h_dS, h_Rβ]
          refine Prod.ext (ext_r3 ?_ ?_ ?_) rfl
          · rw [mkR3_0]; dsimp only [A_y, B_y]; linear_combination (y.1 0) * hu_sq
          · rw [mkR3_1]; ring
          · rw [mkR3_2]; dsimp only [A_y, B_y]; linear_combination (y.1 2) * hu_sq
    let f_G : (ℝ × ℝ) × (ℝ × ℝ) → R3 × ℝ := fun p => f₀_orig (Φ_G p)
    refine ⟨τ_G, f₀, f_G, ⟨hτ_G_tube, hτ_G_disj_torus, ?_, ?_, ?_, ?_⟩, hτ_G_in_Bmer, ?_, ?_, ?_⟩
    · refine ⟨hf₀_smooth.comp hψ_dip_sm.contDiffOn hψ_maps, ?_, ?_⟩
      · intro q₁ hq₁ q₂ hq₂ heq
        have hψ_eq := hf₀_inj (hψ_maps hq₁) (hψ_maps hq₂) heq
        have := congrArg ψ_dip_inv hψ_eq
        rwa [hψ_left, hψ_left] at this
      · intro q hq
        obtain ⟨hd_orig, hbij_orig⟩ := hf₀_diff (ψ_dip q) (hψ_maps hq)
        have hd_dip : DifferentiableAt ℝ ψ_dip q := (hψ_dip_sm.differentiable (by simp)).differentiableAt
        refine ⟨hd_orig.comp q hd_dip, ?_⟩
        have hfd : fderiv ℝ f₀ q = (fderiv ℝ f₀_orig (ψ_dip q)).comp (fderiv ℝ ψ_dip q) :=
          (hd_orig.hasFDerivAt.comp q hd_dip.hasFDerivAt).fderiv
        rw [hfd]
        exact hbij_orig.comp (hψ_bij_fderiv q)
    · have hΦ_maps_low : Set.MapsTo Φ_G handle2 lowerHalf4 := fun p hp => (hΦ_maps p hp).1
      refine ⟨hf₀_smooth.comp hΦ_G_sm.contDiffOn hΦ_maps_low, ?_, ?_⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        exact hΦ_inj hp₁ hp₂ (hf₀_inj (hΦ_maps_low hp₁) (hΦ_maps_low hp₂) heq)
      · intro p hp
        obtain ⟨hd_orig, hbij_orig⟩ := hf₀_diff (Φ_G p) (hΦ_maps_low hp)
        have hd_Φ : DifferentiableAt ℝ Φ_G p := (hΦ_G_sm.differentiable (by simp)).differentiableAt
        refine ⟨hd_orig.comp p hd_Φ, ?_⟩
        have hfd : fderiv ℝ f_G p = (fderiv ℝ f₀_orig (Φ_G p)).comp (fderiv ℝ Φ_G p) :=
          (hd_orig.hasFDerivAt.comp p hd_Φ.hasFDerivAt).fderiv
        rw [hfd]
        exact hbij_orig.comp (hΦ_bij_fderiv p hp)
    · intro θ r ⟨hr1, hr2⟩ w hw
      have hw1 : w ∈ openDisk2 1 := by
        have hw' : w.1 ^ 2 + w.2 ^ 2 < (1 / 2 : ℝ) ^ 2 := hw
        show w.1 ^ 2 + w.2 ^ 2 < 1 ^ 2
        nlinarith
      have hr_pos : 0 < r := by linarith
      have hr_ne : r ≠ 0 := hr_pos.ne'
      have h_z_sq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
        calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
            = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
          _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      have h_rad : rad2 (r * Real.cos θ, r * Real.sin θ) = r := by
        dsimp only [rad2]; rw [h_z_sq, Real.sqrt_sq (le_of_lt hr_pos)]
      have hz_ne0 : (r * Real.cos θ, r * Real.sin θ) ≠ (0, 0) := by
        intro hz0
        have h01 : r * Real.cos θ = 0 := congrArg Prod.fst hz0
        have h02 : r * Real.sin θ = 0 := congrArg Prod.snd hz0
        nlinarith
      have hσ1 : σ_fn r = 1 := hσ_one r (by linarith)
      have hχ1 : χ_mer (τ_G (θ, w)) = 1 := by
        have hb := hτ_G_ball516 θ w hw1
        have hst0 : Real.smoothTransition (arg_mer (τ_G (θ, w))) = 0 :=
          Real.smoothTransition.zero_of_nonpos (by dsimp only [arg_mer]; norm_num at *; linarith)
        simp [χ_mer, hst0]
      dsimp only [f_G, f₀]
      congr 1
      dsimp only [Φ_G, ψ_dip, q_R]
      rw [ite_eq_right_iff.mpr fun h => False.elim (hz_ne0 h), h_rad, hχ1]
      refine Prod.ext (ext_r3 ?_ ?_ ?_) ?_
      · simp only [τ_G, mkR3_0, R_fn, γ_R, hσ1]; field_simp [hr_ne]; ring
      · simp only [τ_G, mkR3_1]
      · simp only [τ_G, mkR3_2, R_fn, γ_R, hσ1]; field_simp [hr_ne]; ring
      · simp only [S_fn, γ_S, hσ1]; ring
    · intro q hq p hp hfp
      have hψ_eq_Φ : ψ_dip q = Φ_G p := hf₀_inj (hψ_maps hq) (hΦ_maps p hp).1 hfp
      have hq1_eq : (ψ_dip q).1 = (Φ_G p).1 := congrArg Prod.fst hψ_eq_Φ
      have hq1_ball : ((q.1) 0 - 1) ^ 2 + ((q.1) 1) ^ 2 + ((q.1) 2) ^ 2 < (5 / 16 : ℝ) ^ 2 := by
        change (((ψ_dip q).1) 0 - 1) ^ 2 + (((ψ_dip q).1) 1) ^ 2 + (((ψ_dip q).1) 2) ^ 2 < (5 / 16 : ℝ) ^ 2
        rw [hq1_eq]; exact (hΦ_maps516 p hp).2
      have hχ1 : χ_mer q.1 = 1 := by
        have hst0 : Real.smoothTransition (arg_mer q.1) = 0 :=
          Real.smoothTransition.zero_of_nonpos (by dsimp only [arg_mer]; norm_num at *; linarith)
        simp [χ_mer, hst0]
      have h_snd := congrArg Prod.snd hψ_eq_Φ
      dsimp only [ψ_dip, Φ_G] at h_snd
      rw [hχ1] at h_snd
      have hq_lt0 : q.2 < 0 := hq.1
      have hS_lt : S_fn (rad2 p.1) p.2.1 < -2 := by linarith
      by_contra h_le1
      rw [not_lt] at h_le1
      have hr_nn : 0 ≤ rad2 p.1 := Real.sqrt_nonneg _
      have hr_le1 : rad2 p.1 ≤ 1 := Real.sqrt_le_one.mpr h_le1
      have hw_sq : p.2.1 ^ 2 + p.2.2 ^ 2 < (1 / 2 : ℝ) ^ 2 := hp.2
      have hw1_gt : -1 / 2 < p.2.1 := by nlinarith [sq_nonneg (p.2.1 + 1 / 2), sq_nonneg p.2.2]
      have hσ0 := hσ_nn (rad2 p.1)
      have hσ1 := hσ_le1 (rad2 p.1)
      have hS_ge : -2 ≤ S_fn (rad2 p.1) p.2.1 := by
        have hid : S_fn (rad2 p.1) p.2.1 + 2 =
            (1 - σ_fn (rad2 p.1)) * (1 + (1 / 32) * p.2.1) + σ_fn (rad2 p.1) * (1 - rad2 p.1) := by
          simp only [S_fn, γ_S]; ring
        nlinarith
      linarith
    · intro q _ hq_not_B
      have h_gt : (3 / 8 : ℝ) ^ 2 < (q.1 0 - 1) ^ 2 + (q.1 1) ^ 2 + (q.1 2) ^ 2 :=
        not_le.mp hq_not_B
      have hst1 : Real.smoothTransition (arg_mer q.1) = 1 :=
        Real.smoothTransition.one_of_one_le (by dsimp only [arg_mer]; norm_num at *; linarith)
      have hdip_id : ψ_dip q = q := by ext <;> simp [ψ_dip, χ_mer, hst1]
      simp [f₀, hdip_id]
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨ψ_dip q, hψ_maps hq, rfl⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨Φ_G p, hΦ_maps p hp, rfl⟩
  
  have hAvoidBall :
      ∃ ψ_avoid : R3 × ℝ → R3 × ℝ,
        ContDiff ℝ (⊤ : ℕ∞) ψ_avoid ∧
        Set.InjOn ψ_avoid lowerHalf4 ∧
        (∀ q ∈ lowerHalf4, ψ_avoid q ∈ rbgHalf4) ∧
        (∀ q ∈ lowerHalf4, Function.Bijective (fderiv ℝ ψ_avoid q)) ∧
        (∀ (x : R3) (s : ℝ), x ∉ Metric.closedBall (0 : R3) 3 → ψ_avoid (x, s) = (x, s)) := by
    have norm_sq_r3 : ∀ v : R3, ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 := by
      intro v
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
    let arg_ball : R3 → ℝ := fun x => ((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 - 4) / 5
    let χ_ball : R3 → ℝ := fun x => 1 - Real.smoothTransition (arg_ball x)
    let ψ_avoid : R3 × ℝ → R3 × ℝ := fun q => (q.1, q.2 - 66 * χ_ball q.1)
    let ψ_inv : R3 × ℝ → R3 × ℝ := fun q => (q.1, q.2 + 66 * χ_ball q.1)
    have h_coord : ∀ i : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x : R3 => x i) :=
      fun i => (inscribedProjR3 i).contDiff
    have h_arg_smooth : ContDiff ℝ (⊤ : ℕ∞) arg_ball :=
      ((((h_coord 0).pow 2).add ((h_coord 1).pow 2)).add ((h_coord 2).pow 2) |>.sub contDiff_const).div_const 5
    have hχ_smooth : ContDiff ℝ (⊤ : ℕ∞) χ_ball :=
      contDiff_const.sub (Real.smoothTransition.contDiff.comp h_arg_smooth)
    have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ_avoid :=
      contDiff_fst.prodMk (contDiff_snd.sub (contDiff_const.mul (hχ_smooth.comp contDiff_fst)))
    have hψ_inv_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ_inv :=
      contDiff_fst.prodMk (contDiff_snd.add (contDiff_const.mul (hχ_smooth.comp contDiff_fst)))
    have h_left : ∀ q, ψ_inv (ψ_avoid q) = q := by
      intro q; ext <;> simp [ψ_avoid, ψ_inv]
    have h_right : ∀ q, ψ_avoid (ψ_inv q) = q := by
      intro q; ext <;> simp [ψ_avoid, ψ_inv]
    refine ⟨ψ_avoid, hψ_smooth, ?_, ?_, ?_, ?_⟩
    · intro q₁ _ q₂ _ h
      have := congrArg ψ_inv h
      rwa [h_left, h_left] at this
    · intro q hq
      have hs_lt : q.2 < 0 := hq
      have hχ_nonneg : 0 ≤ χ_ball q.1 := by
        simp only [χ_ball]; linarith [Real.smoothTransition.le_one (arg_ball q.1)]
      refine ⟨by simp only [ψ_avoid]; linarith, fun u hu => ?_⟩
      have hu_sq : u.1 ^ 2 + u.2 ^ 2 ≤ 1 := hu
      by_cases h_le4 : (q.1 0) ^ 2 + (q.1 1) ^ 2 + (q.1 2) ^ 2 ≤ 4
      · have h_st0 : Real.smoothTransition (arg_ball q.1) = 0 :=
          Real.smoothTransition.zero_of_nonpos (by simp only [arg_ball]; linarith)
        have h_s' : (ψ_avoid q).2 = q.2 - 66 := by
          simp [ψ_avoid, χ_ball, h_st0]
        rw [h_s']
        have h_vert : q.2 - 66 + 64 * (1 - u.1 ^ 2 - u.2 ^ 2) < -2 := by
          nlinarith [sq_nonneg u.1, sq_nonneg u.2]
        have h_vert_sq : 4 < (q.2 - 66 + 64 * (1 - u.1 ^ 2 - u.2 ^ 2)) ^ 2 := by nlinarith
        have h1 : 0 ≤ ((ψ_avoid q).1 0 - u.1) ^ 2 := sq_nonneg _
        have h2 : 0 ≤ ((ψ_avoid q).1 1 - u.2) ^ 2 := sq_nonneg _
        have h3 : 0 ≤ ((ψ_avoid q).1 2) ^ 2 := sq_nonneg _
        linarith
      · rw [not_le] at h_le4
        have h_fst : (ψ_avoid q).1 = q.1 := rfl
        rw [h_fst]
        have h_horiz : 1 < (q.1 0 - u.1) ^ 2 + (q.1 1 - u.2) ^ 2 + (q.1 2) ^ 2 := by
          nlinarith [sq_nonneg (q.1 0 - 2 * u.1), sq_nonneg (q.1 1 - 2 * u.2), sq_nonneg (q.1 2)]
        nlinarith [sq_nonneg ((ψ_avoid q).2 + 64 * (1 - u.1 ^ 2 - u.2 ^ 2))]
    · intro q _
      have hd1 : DifferentiableAt ℝ ψ_avoid q :=
        (hψ_smooth.differentiable (by simp)).differentiableAt
      have hd2 : DifferentiableAt ℝ ψ_inv (ψ_avoid q) :=
        (hψ_inv_smooth.differentiable (by simp)).differentiableAt
      have hd3 : DifferentiableAt ℝ ψ_avoid (ψ_inv (ψ_avoid q)) :=
        (hψ_smooth.differentiable (by simp)).differentiableAt
      have hcomp1 : (fderiv ℝ ψ_inv (ψ_avoid q)).comp (fderiv ℝ ψ_avoid q) =
          ContinuousLinearMap.id ℝ (R3 × ℝ) := by
        have hc := hd2.hasFDerivAt.comp q hd1.hasFDerivAt
        rw [show ψ_inv ∘ ψ_avoid = id from funext h_left] at hc
        exact hc.unique (hasFDerivAt_id q)
      have hcomp2 : (fderiv ℝ ψ_avoid q).comp (fderiv ℝ ψ_inv (ψ_avoid q)) =
          ContinuousLinearMap.id ℝ (R3 × ℝ) := by
        have hc := hd3.hasFDerivAt.comp (ψ_avoid q) hd2.hasFDerivAt
        rw [show ψ_avoid ∘ ψ_inv = id from funext h_right, h_left q] at hc
        exact hc.unique (hasFDerivAt_id (ψ_avoid q))
      refine ⟨fun v₁ v₂ hv => ?_, fun w => ⟨fderiv ℝ ψ_inv (ψ_avoid q) w, ?_⟩⟩
      · have := congrArg (fderiv ℝ ψ_inv (ψ_avoid q)) hv
        simpa using (congrFun (congrArg DFunLike.coe hcomp1) v₁).symm.trans
          (this.trans (congrFun (congrArg DFunLike.coe hcomp1) v₂))
      · exact congrFun (congrArg DFunLike.coe hcomp2) w
    · intro x s hx
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      have hx_sq : 9 < (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
        rw [← norm_sq_r3]
        nlinarith [norm_nonneg x]
      have h_st1 : Real.smoothTransition (arg_ball x) = 1 :=
        Real.smoothTransition.one_of_one_le (by simp only [arg_ball]; linarith)
      simp [ψ_avoid, χ_ball, h_st1]
  
  obtain ⟨hShrinkTube, hShrinkHdl⟩ := hShrinkBoth
  have disk_scale : ∀ {η R : ℝ} {w : ℝ × ℝ},
      η ∈ Set.Ioo (0 : ℝ) 1 → 0 < R → w ∈ openDisk2 R → (η * w.1, η * w.2) ∈ openDisk2 R := by
    intro η R w ⟨hη0, hη1⟩ hR hw
    have hw' : w.1 ^ 2 + w.2 ^ 2 < R ^ 2 := hw
    show (η * w.1) ^ 2 + (η * w.2) ^ 2 < R ^ 2
    have hη_sq : η ^ 2 < 1 := by nlinarith
    nlinarith [sq_nonneg w.1, sq_nonneg w.2]
  have hShrinkHandle :
      ∀ (K : Knot) (m : ℤ) (τ : ℝ × (ℝ × ℝ) → R3)
        (f₀ : R3 × ℝ → R3 × ℝ) (f₂ : (ℝ × ℝ) × (ℝ × ℝ) → R3 × ℝ) (S : Set R3),
      HasRBGHandle K m τ f₀ f₂ →
      IsClosed S →
      Disjoint (Set.range K.curve) S →
      ∃ η ∈ Set.Ioo (0 : ℝ) 1,
        HasRBGHandle K m (fun p => τ (p.1, (η * p.2.1, η * p.2.2))) f₀
          (fun p => f₂ (p.1, (η * p.2.1, η * p.2.2))) ∧
        Disjoint ((fun p => τ (p.1, (η * p.2.1, η * p.2.2))) '' Set.prod Set.univ (openDisk2 1)) S := by
    intro K m τ f₀ f₂ S ⟨hTube, hTor, hf₀, hf₂, hOv, hQuot⟩ hClosed hDisj
    obtain ⟨η, hη, hTube', hDisjS⟩ := hShrinkTube K m τ S hTube hClosed hDisj
    have h_sub_tube :
        (fun p : ℝ × (ℝ × ℝ) => τ (p.1, (η * p.2.1, η * p.2.2))) '' Set.prod Set.univ (openDisk2 1) ⊆
          τ '' Set.prod Set.univ (openDisk2 1) := by
      rintro _ ⟨⟨θ, w⟩, ⟨_, hw⟩, rfl⟩
      exact ⟨(θ, (η * w.1, η * w.2)), ⟨trivial, disk_scale hη one_pos hw⟩, rfl⟩
    refine ⟨η, hη, ⟨hTube', Disjoint.mono_left h_sub_tube hTor, hf₀, hShrinkHdl f₂ η hη hf₂, ?_, ?_⟩, hDisjS⟩
    · intro θ r hr w hw
      exact hOv θ r hr (η * w.1, η * w.2) (disk_scale hη (by norm_num) hw)
    · intro q hq p hp hfp
      exact hQuot q hq (p.1, (η * p.2.1, η * p.2.2)) ⟨hp.1, disk_scale hη (by norm_num) hp.2⟩ hfp
  refine ⟨hGauss, hShrinkHandle, ?_, ?_⟩
  · have collar_mem_rbgHalf4 :
        ∀ (x : R3) (s : ℝ), x ∉ rbgTorus3 → -1 < s → s < 0 → (x, s) ∈ rbgHalf4 := by
      intro x s hx hs_gt hs_lt
      refine ⟨hs_lt, fun u hu => ?_⟩
      by_contra h_le
      rw [not_lt] at h_le
      have hu_sq : u.1 ^ 2 + u.2 ^ 2 ≤ 1 := hu
      have hx2_sq : (x 2) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by
        nlinarith [sq_nonneg (x 0 - u.1), sq_nonneg (x 1 - u.2),
          sq_nonneg (s + 64 * (1 - u.1 ^ 2 - u.2 ^ 2))]
      have hx2_abs : |x 2| ≤ 1 / 16 := by
        rw [abs_le]; constructor <;> nlinarith
      have h_vert : s + 64 * (1 - u.1 ^ 2 - u.2 ^ 2) ≤ 1 / 16 := by
        nlinarith [sq_nonneg (x 0 - u.1), sq_nonneg (x 1 - u.2), sq_nonneg (x 2),
          sq_nonneg (s + 64 * (1 - u.1 ^ 2 - u.2 ^ 2) - 1 / 16)]
      have hu_lo : (1007 / 1024 : ℝ) ≤ u.1 ^ 2 + u.2 ^ 2 := by linarith
      have h_dxy : (x 0 - u.1) ^ 2 + (x 1 - u.2) ^ 2 ≤ 1 / 256 := by
        nlinarith [sq_nonneg (x 2), sq_nonneg (s + 64 * (1 - u.1 ^ 2 - u.2 ^ 2))]
      have hx_lo : (7 / 8 : ℝ) ^ 2 ≤ (x 0) ^ 2 + (x 1) ^ 2 := by
        nlinarith [sq_nonneg (u.1 + 8 * (x 0 - u.1)), sq_nonneg (u.2 + 8 * (x 1 - u.2))]
      have hx_hi : (x 0) ^ 2 + (x 1) ^ 2 ≤ (9 / 8 : ℝ) ^ 2 := by
        nlinarith [sq_nonneg (u.1 - 8 * (x 0 - u.1)), sq_nonneg (u.2 - 8 * (x 1 - u.2))]
      exact hx ⟨hx_lo, hx_hi, hx2_abs⟩
    have annulus_polar_decomp :
        ∀ z : ℝ × ℝ, 1 < z.1 ^ 2 + z.2 ^ 2 → z.1 ^ 2 + z.2 ^ 2 < 2 ^ 2 →
          ∃ θ : ℝ, ∃ r ∈ Set.Ioo (1 : ℝ) 2, z = (r * Real.cos θ, r * Real.sin θ) := by
      intro z hz_lo hz_hi
      let c : ℂ := ⟨z.1, z.2⟩
      have hc_sq : ‖c‖ ^ 2 = z.1 ^ 2 + z.2 ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_mk]; ring
      have hc_nonneg : 0 ≤ ‖c‖ := norm_nonneg c
      refine ⟨c.arg, ‖c‖, ⟨by nlinarith, by nlinarith⟩, ?_⟩
      ext
      · exact (Complex.norm_mul_cos_arg c).symm
      · exact (Complex.norm_mul_sin_arg c).symm
    have isClosed_avoid : IsClosed rbgInitAvoid3 := by
      have hc0 : Continuous (fun x : R3 => x 0) := (inscribedProjR3 0).continuous
      have hc1 : Continuous (fun x : R3 => x 1) := (inscribedProjR3 1).continuous
      have hc2 : Continuous (fun x : R3 => x 2) := (inscribedProjR3 2).continuous
      have h_rho : Continuous (fun x : R3 => (x 0) ^ 2 + (x 1) ^ 2) := (hc0.pow 2).add (hc1.pow 2)
      have h_tor : IsClosed rbgTorus3 :=
        (isClosed_le continuous_const h_rho).inter
          ((isClosed_le h_rho continuous_const).inter (isClosed_le hc2.abs continuous_const))
      have h_bmer : IsClosed {x : R3 | (x 0 - 1) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 ≤ (3 / 8 : ℝ) ^ 2} :=
        isClosed_le (((((hc0.sub continuous_const).pow 2).add (hc1.pow 2)).add (hc2.pow 2))) continuous_const
      exact h_tor.union h_bmer
    intro B_init G_init ⟨τ_B₀, f₀_orig, f_B₀, hTB₀_z, hf₀_orig, hf_B₀, hOv_B₀, hQuot_B₀⟩ hB_avoid hG_merid
    have hTB₀ : IsFramedTube B_init 0 τ_B₀ := by
      rcases hTB₀_z with ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨h1, h2, h3, h4, h5, by rw [Int.cast_zero]; exact h6⟩
    obtain ⟨η, hη, hTB, hDisj_TB_avoid⟩ :=
      hShrinkTube B_init 0 τ_B₀ rbgInitAvoid3 hTB₀ isClosed_avoid hB_avoid
    let τ_B : ℝ × (ℝ × ℝ) → R3 := fun p => τ_B₀ (p.1, (η * p.2.1, η * p.2.2))
    let f_B : (ℝ × ℝ) × (ℝ × ℝ) → R3 × ℝ := fun p => f_B₀ (p.1, (η * p.2.1, η * p.2.2))
    have hf_B := hShrinkHdl f_B₀ η hη hf_B₀
    let B_mer : Set R3 := {x : R3 | (x 0 - 1) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 ≤ (3 / 8 : ℝ) ^ 2}
    have hDisj_TB_torus : Disjoint (τ_B '' Set.prod Set.univ (openDisk2 1)) rbgTorus3 :=
      Disjoint.mono_right Set.subset_union_left hDisj_TB_avoid
    have hDisj_TB_Bmer : Disjoint (τ_B '' Set.prod Set.univ (openDisk2 1)) B_mer :=
      Disjoint.mono_right Set.subset_union_right hDisj_TB_avoid
    obtain ⟨τ_G, f₀, f_G, ⟨hTG, hDisj_TG_torus, hf₀, hf_G, hOv_G, hQuot_G⟩,
      hTG_sub_Bmer, hf₀_eq_out, hf₀_img_sub, hf_G_img_sub⟩ :=
      hMeridBirth G_init f₀_orig hG_merid hf₀_orig
    refine ⟨τ_B, τ_G, f₀, f_B, f_G, hTB, hTG, hDisj_TB_torus, hDisj_TG_torus,
      Disjoint.mono_right hTG_sub_Bmer hDisj_TB_Bmer, hf₀, hf_B, hf_G, ?_, ?_, hQuot_G, ?_⟩
    · intro θ r ⟨hr1, hr2⟩ w hw
      refine ⟨?_, hOv_G θ r ⟨hr1, hr2⟩ w hw⟩
      have hw1 : w ∈ openDisk2 1 := by
        have hw' : w.1 ^ 2 + w.2 ^ 2 < (1 / 2 : ℝ) ^ 2 := hw
        show w.1 ^ 2 + w.2 ^ 2 < 1 ^ 2; nlinarith
      have hx_mem : τ_B (θ, w) ∈ τ_B '' Set.prod Set.univ (openDisk2 1) := ⟨(θ, w), ⟨trivial, hw1⟩, rfl⟩
      have hx_not_tor : τ_B (θ, w) ∉ rbgTorus3 := Set.disjoint_left.mp hDisj_TB_torus hx_mem
      have hx_not_Bmer : τ_B (θ, w) ∉ B_mer := Set.disjoint_left.mp hDisj_TB_Bmer hx_mem
      have hq_mem : (τ_B (θ, w), 1 - r) ∈ rbgHalf4 :=
        collar_mem_rbgHalf4 (τ_B (θ, w)) (1 - r) hx_not_tor (by linarith) (by linarith)
      rw [hf₀_eq_out (τ_B (θ, w), 1 - r) hq_mem hx_not_Bmer]
      exact hOv_B₀ θ r ⟨hr1, hr2⟩ (η * w.1, η * w.2) (disk_scale hη (by norm_num) hw)
    · intro q hq p hp hfp
      obtain ⟨q₀, hq₀, hfq₀⟩ := hf₀_img_sub ⟨q, hq, rfl⟩
      exact hQuot_B₀ q₀ hq₀ (p.1, (η * p.2.1, η * p.2.2))
        ⟨hp.1, disk_scale hη (by norm_num) hp.2⟩ (hfq₀.trans hfp)
    · rw [Set.disjoint_left]
      rintro _ ⟨p, hp, rfl⟩ hy_G
      obtain ⟨q₀, ⟨hq₀_low, hq₀_Bmer⟩, hfq₀⟩ := hf_G_img_sub hy_G
      let p' : (ℝ × ℝ) × (ℝ × ℝ) := (p.1, (η * p.2.1, η * p.2.2))
      have hp'_mem : p' ∈ handle2 := ⟨hp.1, disk_scale hη (by norm_num) hp.2⟩
      have h_gt1 : 1 < p.1.1 ^ 2 + p.1.2 ^ 2 := hQuot_B₀ q₀ hq₀_low p' hp'_mem hfq₀
      have h_lt4 : p.1.1 ^ 2 + p.1.2 ^ 2 < 2 ^ 2 := hp.1
      obtain ⟨θ, r, hr, hp1_eq⟩ := annulus_polar_decomp p.1 h_gt1 h_lt4
      have h_ov : f_B p = f₀_orig (τ_B (θ, p.2), 1 - r) := by
        dsimp only [f_B, τ_B]
        conv_lhs => rw [show p = ((r * Real.cos θ, r * Real.sin θ), p.2) from Prod.ext hp1_eq rfl]
        exact hOv_B₀ θ r hr (η * p.2.1, η * p.2.2) (disk_scale hη (by norm_num) hp.2)
      have hq'_low : (τ_B (θ, p.2), 1 - r) ∈ lowerHalf4 := by
        show 1 - r < 0; linarith [hr.1]
      have hq_eq : q₀ = (τ_B (θ, p.2), 1 - r) :=
        hf₀_orig.2.1 hq₀_low hq'_low (hfq₀.trans h_ov)
      have hw1 : p.2 ∈ openDisk2 1 := by
        have hw' : p.2.1 ^ 2 + p.2.2 ^ 2 < (1 / 2 : ℝ) ^ 2 := hp.2
        show p.2.1 ^ 2 + p.2.2 ^ 2 < 1 ^ 2; nlinarith
      have h_in_tube : τ_B (θ, p.2) ∈ τ_B '' Set.prod Set.univ (openDisk2 1) :=
        ⟨(θ, p.2), ⟨trivial, hw1⟩, rfl⟩
      have h_in_Bmer : τ_B (θ, p.2) ∈ B_mer := by
        have h_fst_eq : q₀.1 = τ_B (θ, p.2) := congrArg Prod.fst hq_eq
        rw [← h_fst_eq]; exact hq₀_Bmer
      exact Set.disjoint_left.mp hDisj_TB_Bmer h_in_tube h_in_Bmer
  · intro B_end G_end b_end hTrace hFar
    rcases hTrace with ⟨_, τ_G₀, f₀, _, f_G₀, _, hTG₀, _, hDG_tor₀, _, hf₀, _, hf_G₀, hOv₀, _, hQG₀, _⟩
    have hG₀_hdl : HasRBGHandle G_end 0 τ_G₀ f₀ f_G₀ :=
      ⟨hTG₀, hDG_tor₀, hf₀, hf_G₀, fun θ r hr w hw => (hOv₀ θ r hr w hw).2, hQG₀⟩
    have hDisj_ball : Disjoint (Set.range G_end.curve) (Metric.closedBall (0 : R3) 3) := by
      rw [Set.disjoint_left]
      rintro _ ⟨θ, rfl⟩ hmem
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      linarith [hFar θ]
    obtain ⟨η, hη, ⟨hTG', _, _, hf_G', hOv', hQuot'⟩, hDisj_TG'_ball⟩ :=
      hShrinkHandle G_end 0 τ_G₀ f₀ f_G₀ (Metric.closedBall (0 : R3) 3)
        hG₀_hdl Metric.isClosed_closedBall hDisj_ball
    let τ_G' : ℝ × (ℝ × ℝ) → R3 := fun p => τ_G₀ (p.1, (η * p.2.1, η * p.2.2))
    let f_G' : (ℝ × ℝ) × (ℝ × ℝ) → R3 × ℝ := fun p => f_G₀ (p.1, (η * p.2.1, η * p.2.2))
    obtain ⟨ψ_avoid, hψ_sm, hψ_inj, hψ_maps, hψ_bij, hψ_id⟩ := hAvoidBall
    let f₀_new : R3 × ℝ → R3 × ℝ := fun q => f₀ (ψ_avoid q)
    have hTG'_zero : IsZeroFramedTube G_end τ_G' := by
      rcases hTG' with ⟨h1, h2, h3, h4, h5, h6⟩
      rw [Int.cast_zero] at h6
      exact ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨τ_G', f₀_new, f_G', hTG'_zero, ⟨?_, ?_, ?_⟩, hf_G', ?_, ?_⟩
    · exact hf₀.1.comp hψ_sm.contDiffOn hψ_maps
    · intro q₁ hq₁ q₂ hq₂ heq
      exact hψ_inj hq₁ hq₂ (hf₀.2.1 (hψ_maps q₁ hq₁) (hψ_maps q₂ hq₂) heq)
    · intro q hq
      obtain ⟨hd₀, hbij₀⟩ := hf₀.2.2 (ψ_avoid q) (hψ_maps q hq)
      have hdψ : DifferentiableAt ℝ ψ_avoid q := (hψ_sm.differentiable (by simp)).differentiableAt
      refine ⟨hd₀.comp q hdψ, ?_⟩
      have hfd : fderiv ℝ f₀_new q = (fderiv ℝ f₀ (ψ_avoid q)).comp (fderiv ℝ ψ_avoid q) :=
        (hd₀.hasFDerivAt.comp q hdψ.hasFDerivAt).fderiv
      rw [hfd]
      exact hbij₀.comp (hψ_bij q hq)
    · intro θ r hr w hw
      have hw1 : w ∈ openDisk2 1 := by
        have hw' : w.1 ^ 2 + w.2 ^ 2 < (1 / 2 : ℝ) ^ 2 := hw
        show w.1 ^ 2 + w.2 ^ 2 < 1 ^ 2; nlinarith
      have hx_not_ball : τ_G' (θ, w) ∉ Metric.closedBall (0 : R3) 3 :=
        Set.disjoint_left.mp hDisj_TG'_ball ⟨(θ, w), ⟨trivial, hw1⟩, rfl⟩
      dsimp only [f₀_new]
      rw [hψ_id (τ_G' (θ, w)) (1 - r) hx_not_ball]
      exact hOv' θ r hr w hw
    · intro q hq p hp hfp
      exact hQuot' (ψ_avoid q) (hψ_maps q hq) p hp hfp


theorem rbg_annulus_isotopy_preserves_trace : RBGGaussHomotopyInv →
    ∀ (B₁ : Knot) (b₁ : ℤ) (G₁ : Knot) (g₁ : ℤ) (B₂ G₂ : Knot) (Ψ : AmbientIsotopy),
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ rbgTorus3, Ψ.H t x = x) →
      Ψ.H 1 '' Set.range B₁.curve = Set.range B₂.curve →
      Ψ.H 1 '' Set.range G₁.curve = Set.range G₂.curve →
      RBGTraceEmbedsInR4 B₁ b₁ G₁ g₁ →
      RBGTraceEmbedsInR4 B₂ b₁ G₂ g₁ :=
by
  intro hGauss B₁ b₁ G₁ g₁ B₂ G₂ Ψ hFix hB hG
  have hP_pos : 0 < 2 * Real.pi := Real.two_pi_pos
  have h_modP : ∀ s : ℝ,
      s - (Int.floor (s / (2 * Real.pi)) : ℝ) * (2 * Real.pi) ∈ Set.Ico 0 (2 * Real.pi) := by
    intro s
    have h1 : (Int.floor (s / (2 * Real.pi)) : ℝ) * (2 * Real.pi) ≤ s :=
      (le_div_iff₀ hP_pos).mp (Int.floor_le _)
    have h2 : s < ((Int.floor (s / (2 * Real.pi)) : ℝ) + 1) * (2 * Real.pi) :=
      (div_lt_iff₀ hP_pos).mp (Int.lt_floor_add_one _)
    exact ⟨by linarith, by linarith⟩
  have h_smooth_deriv : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E),
      ContDiff ℝ (⊤ : ℕ∞) f → ContDiff ℝ (⊤ : ℕ∞) (deriv f) := by
    intro E _ _ f hf
    have h_top : ((⊤ : ℕ∞) : WithTop ℕ∞) = (⊤ : ℕ∞) + 1 := by simp
    rw [h_top, contDiff_succ_iff_deriv] at hf
    exact hf.2.2
  have h_per_deriv : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E),
      (∀ x : ℝ, f (x + 2 * Real.pi) = f x) → ∀ x : ℝ, deriv f (x + 2 * Real.pi) = deriv f x := by
    intro E _ _ f hper x
    rw [← deriv_comp_add_const f (2 * Real.pi) x]
    exact congrFun (congrArg deriv (funext hper)) x
  have h_tube_ne : ∀ {K : Knot} {m : ℤ} {τ : ℝ × (ℝ × ℝ) → R3},
      IsFramedTube K m τ → ∀ s t : ℝ, K.curve s ≠ τ (t, (1 / 2, 0)) := by
    rintro K m τ ⟨_, hτ_per, hτ_core, hτ_inj, _, _⟩ s t h_eq
    let s₀ := s - (Int.floor (s / (2 * Real.pi)) : ℝ) * (2 * Real.pi)
    let t₀ := t - (Int.floor (t / (2 * Real.pi)) : ℝ) * (2 * Real.pi)
    have hper0 : Function.Periodic (fun x => τ (x, (0, 0))) (2 * Real.pi) := fun x => hτ_per x (0, 0)
    have hper1 : Function.Periodic (fun x => τ (x, (1 / 2, 0))) (2 * Real.pi) :=
      fun x => hτ_per x (1 / 2, 0)
    have hs_eq : τ (s₀, (0, 0)) = K.curve s := by
      dsimp [s₀]
      rw [hper0.sub_int_mul_eq, hτ_core]
    have ht_eq : τ (t₀, (1 / 2, 0)) = τ (t, (1 / 2, 0)) := by
      dsimp [t₀]
      exact hper1.sub_int_mul_eq _
    have h_inj_eq := @hτ_inj (s₀, (0, 0))
      ⟨h_modP s, show ((0 : ℝ), (0 : ℝ)) ∈ openDisk2 1 by unfold openDisk2; norm_num⟩
      (t₀, (1 / 2, 0))
      ⟨h_modP t, show ((1 / 2 : ℝ), (0 : ℝ)) ∈ openDisk2 1 by unfold openDisk2; norm_num⟩
      (hs_eq.trans (h_eq.trans ht_eq.symm))
    have h_half : (0 : ℝ) = 1 / 2 := congrArg (fun p => p.2.1) h_inj_eq
    norm_num at h_half
  have h_det3_map : ∀ (A : R3 →L[ℝ] R3) (u v w : R3),
      det3Vec (A u) (A v) (A w) =
        det3Vec (A (BraidClosure.mkR3 1 0 0))
          (A (BraidClosure.mkR3 0 1 0))
          (A (BraidClosure.mkR3 0 0 1)) * det3Vec u v w := by
    intro A u v w
    let e₀ : R3 := BraidClosure.mkR3 1 0 0
    let e₁ : R3 := BraidClosure.mkR3 0 1 0
    let e₂ : R3 := BraidClosure.mkR3 0 0 1
    have h_decomp : ∀ z : R3, z = (z 0) • e₀ + (z 1) • e₁ + (z 2) • e₂ := by
      intro z
      ext i
      fin_cases i <;> simp [e₀, e₁, e₂, BraidClosure.mkR3]
    have hu : A u = (u 0) • A e₀ + (u 1) • A e₁ + (u 2) • A e₂ := by
      conv_lhs => rw [h_decomp u]
      simp [map_add, map_smul]
    have hv : A v = (v 0) • A e₀ + (v 1) • A e₁ + (v 2) • A e₂ := by
      conv_lhs => rw [h_decomp v]
      simp [map_add, map_smul]
    have hw : A w = (w 0) • A e₀ + (w 1) • A e₁ + (w 2) • A e₂ := by
      conv_lhs => rw [h_decomp w]
      simp [map_add, map_smul]
    change det3Vec (A u) (A v) (A w) = det3Vec (A e₀) (A e₁) (A e₂) * det3Vec u v w
    rw [hu, hv, hw]
    simp only [det3Vec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have h_push : ∀ (K : Knot) (m : ℤ) (τ : ℝ × (ℝ × ℝ) → R3)
      (f₀ : R3 × ℝ → R3 × ℝ) (f₂ : (ℝ × ℝ) × (ℝ × ℝ) → R3 × ℝ),
      HasRBGHandle K m τ f₀ f₂ →
      ∃ K_push : Knot,
        (∀ θ : ℝ, K_push.curve θ = Ψ.H 1 (K.curve θ)) ∧
        HasRBGHandle K_push m (fun p => Ψ.H 1 (τ p))
          (fun q => f₀ (Ψ.Hinv (Real.smoothTransition (2 * q.2 + 3)) q.1, q.2)) f₂ := by
    intro K m τ f₀ f₂ ⟨hTube, hTor, hf₀, hf₂, hOv, hQuot⟩
    have hFix_inv : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ rbgTorus3, Ψ.Hinv t x = x := by
      intro t ht x hx
      calc Ψ.Hinv t x = Ψ.Hinv t (Ψ.H t x) := by rw [hFix t ht x hx]
        _ = x := Ψ.inv_left t x
    have hH0 : ∀ x : R3, Ψ.H 0 x = x := fun x => congrFun Ψ.start x
    have hHinv0 : ∀ x : R3, Ψ.Hinv 0 x = x := fun x => by
      calc Ψ.Hinv 0 x = Ψ.Hinv 0 (Ψ.H 0 x) := by rw [hH0 x]
        _ = x := Ψ.inv_left 0 x
    have collar_slab_mem_rbgHalf4 :
        ∀ (x : R3) (s : ℝ), x ∉ rbgTorus3 → -2 < s → s < 0 → (x, s) ∈ rbgHalf4 := by
      intro x s hx hs_gt hs_lt
      refine ⟨hs_lt, fun u hu => ?_⟩
      by_contra h_le
      rw [not_lt] at h_le
      have hu_sq : u.1 ^ 2 + u.2 ^ 2 ≤ 1 := hu
      have hx2_sq : (x 2) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by
        nlinarith [sq_nonneg (x 0 - u.1), sq_nonneg (x 1 - u.2),
          sq_nonneg (s + 64 * (1 - u.1 ^ 2 - u.2 ^ 2))]
      have hx2_abs : |x 2| ≤ 1 / 16 := by
        rw [abs_le]
        constructor <;> nlinarith
      have h_vert : s + 64 * (1 - u.1 ^ 2 - u.2 ^ 2) ≤ 1 / 16 := by
        nlinarith [sq_nonneg (x 0 - u.1), sq_nonneg (x 1 - u.2), sq_nonneg (x 2),
          sq_nonneg (s + 64 * (1 - u.1 ^ 2 - u.2 ^ 2) - 1 / 16)]
      have hu_lo : (991 / 1024 : ℝ) ≤ u.1 ^ 2 + u.2 ^ 2 := by
        linarith
      have h_dxy : (x 0 - u.1) ^ 2 + (x 1 - u.2) ^ 2 ≤ 1 / 256 := by
        nlinarith [sq_nonneg (x 2), sq_nonneg (s + 64 * (1 - u.1 ^ 2 - u.2 ^ 2))]
      have hx_lo : (7 / 8 : ℝ) ^ 2 ≤ (x 0) ^ 2 + (x 1) ^ 2 := by
        nlinarith [sq_nonneg (u.1 + 8 * (x 0 - u.1)), sq_nonneg (u.2 + 8 * (x 1 - u.2))]
      have hx_hi : (x 0) ^ 2 + (x 1) ^ 2 ≤ (9 / 8 : ℝ) ^ 2 := by
        nlinarith [sq_nonneg (u.1 - 8 * (x 0 - u.1)), sq_nonneg (u.2 - 8 * (x 1 - u.2))]
      exact hx ⟨hx_lo, hx_hi, hx2_abs⟩
    let β : ℝ → ℝ := fun s => Real.smoothTransition (2 * s + 3)
    have hβ_smooth : ContDiff ℝ (⊤ : ℕ∞) β :=
      Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
    have hβ_mem : ∀ s : ℝ, β s ∈ Set.Icc (0 : ℝ) 1 := fun s =>
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    have hβ_zero : ∀ s : ℝ, s ≤ -3 / 2 → β s = 0 := fun s hs =>
      Real.smoothTransition.zero_of_nonpos (by linarith)
    have hβ_one : ∀ s : ℝ, -1 ≤ s → β s = 1 := fun s hs =>
      Real.smoothTransition.one_of_one_le (by linarith)
    let F_iso : R3 × ℝ → R3 × ℝ := fun q => (Ψ.Hinv (β q.2) q.1, q.2)
    let F_iso_inv : R3 × ℝ → R3 × ℝ := fun q => (Ψ.H (β q.2) q.1, q.2)
    have hF_smooth : ContDiff ℝ (⊤ : ℕ∞) F_iso :=
      (Ψ.smooth_inv.comp ((hβ_smooth.comp contDiff_snd).prodMk contDiff_fst)).prodMk contDiff_snd
    have hF_inv_smooth : ContDiff ℝ (⊤ : ℕ∞) F_iso_inv :=
      (Ψ.smooth.comp ((hβ_smooth.comp contDiff_snd).prodMk contDiff_fst)).prodMk contDiff_snd
    have hF_left : ∀ q : R3 × ℝ, F_iso_inv (F_iso q) = q := fun q =>
      Prod.ext (Ψ.inv_right (β q.2) q.1) rfl
    have hF_right : ∀ q : R3 × ℝ, F_iso (F_iso_inv q) = q := fun q =>
      Prod.ext (Ψ.inv_left (β q.2) q.1) rfl
    have hF_bij : ∀ q : R3 × ℝ, Function.Bijective (fderiv ℝ F_iso q) := by
      intro q
      let L₁ := fderiv ℝ F_iso q
      let L₂ := fderiv ℝ F_iso_inv (F_iso q)
      have hcomp1 : L₂.comp L₁ = ContinuousLinearMap.id ℝ (R3 × ℝ) := by
        have hc := (fderiv_comp q (hF_inv_smooth.differentiable (by simp) (F_iso q))
          (hF_smooth.differentiable (by simp) q)).symm
        have hid : F_iso_inv ∘ F_iso = id := funext hF_left
        rw [hid, fderiv_id] at hc
        exact hc
      have hcomp2 : L₁.comp L₂ = ContinuousLinearMap.id ℝ (R3 × ℝ) := by
        have hc := (fderiv_comp (F_iso q)
          (hF_smooth.differentiable (by simp) (F_iso_inv (F_iso q)))
          (hF_inv_smooth.differentiable (by simp) (F_iso q))).symm
        have hid : F_iso ∘ F_iso_inv = id := funext hF_right
        rw [hid, fderiv_id, hF_left q] at hc
        exact hc
      refine ⟨fun u v huv => ?_, fun w => ⟨L₂ w, ?_⟩⟩
      · calc u = (L₂.comp L₁) u := by rw [hcomp1]; rfl
          _ = L₂ (L₁ u) := rfl
          _ = L₂ (L₁ v) := by rw [huv]
          _ = (L₂.comp L₁) v := rfl
          _ = v := by rw [hcomp1]; rfl
      · calc L₁ (L₂ w) = (L₁.comp L₂) w := rfl
          _ = w := by rw [hcomp2]; rfl
    have hF_maps : ∀ q ∈ rbgHalf4, F_iso q ∈ rbgHalf4 := by
      intro q hq
      by_cases hs : q.2 ≤ -3 / 2
      · have hq_eq : F_iso q = q := by
          change (Ψ.Hinv (β q.2) q.1, q.2) = q
          rw [hβ_zero q.2 hs, hHinv0 q.1]
        rw [hq_eq]
        exact hq
      · have hs' : -3 / 2 < q.2 := lt_of_not_ge hs
        by_cases hx : q.1 ∈ rbgTorus3
        · have hq_eq : F_iso q = q := by
            change (Ψ.Hinv (β q.2) q.1, q.2) = q
            rw [hFix_inv (β q.2) (hβ_mem q.2) q.1 hx]
          rw [hq_eq]
          exact hq
        · have hy_not : Ψ.Hinv (β q.2) q.1 ∉ rbgTorus3 := by
            intro hy
            apply hx
            have hq1_eq : q.1 = Ψ.Hinv (β q.2) q.1 := by
              calc q.1 = Ψ.H (β q.2) (Ψ.Hinv (β q.2) q.1) := (Ψ.inv_right (β q.2) q.1).symm
                _ = Ψ.Hinv (β q.2) q.1 := hFix (β q.2) (hβ_mem q.2) _ hy
            rw [hq1_eq]
            exact hy
          exact collar_slab_mem_rbgHalf4 _ q.2 hy_not (by linarith) hq.1
    have hHt_smooth : ∀ t : ℝ, ContDiff ℝ (⊤ : ℕ∞) (Ψ.H t) := fun t =>
      Ψ.smooth.comp (contDiff_const.prodMk contDiff_id)
    have hHinvt_smooth : ∀ t : ℝ, ContDiff ℝ (⊤ : ℕ∞) (Ψ.Hinv t) := fun t =>
      Ψ.smooth_inv.comp (contDiff_const.prodMk contDiff_id)
    have hHt_left_fderiv : ∀ (t : ℝ) (x : R3),
        (fderiv ℝ (Ψ.Hinv t) (Ψ.H t x)).comp (fderiv ℝ (Ψ.H t) x) =
          ContinuousLinearMap.id ℝ R3 := by
      intro t x
      have hc := (fderiv_comp x ((hHinvt_smooth t).differentiable (by simp) (Ψ.H t x))
        ((hHt_smooth t).differentiable (by simp) x)).symm
      have hid : Ψ.Hinv t ∘ Ψ.H t = id := funext (Ψ.inv_left t)
      rw [hid, fderiv_id] at hc
      exact hc
    let e₀ : R3 := BraidClosure.mkR3 1 0 0
    let e₁ : R3 := BraidClosure.mkR3 0 1 0
    let e₂ : R3 := BraidClosure.mkR3 0 0 1
    have h_det_std : det3Vec e₀ e₁ e₂ = 1 := by
      norm_num [det3Vec, e₀, e₁, e₂, BraidClosure.mkR3]
    have hJ1_pos : ∀ x : R3,
        0 < det3Vec (fderiv ℝ (Ψ.H 1) x e₀) (fderiv ℝ (Ψ.H 1) x e₁) (fderiv ℝ (Ψ.H 1) x e₂) := by
      intro x
      let J : ℝ → ℝ := fun t =>
        det3Vec (fderiv ℝ (Ψ.H t) x e₀) (fderiv ℝ (Ψ.H t) x e₁) (fderiv ℝ (Ψ.H t) x e₂)
      have hJ_ne : ∀ t : ℝ, J t ≠ 0 := by
        intro t ht0
        let A := fderiv ℝ (Ψ.H t) x
        let B := fderiv ℝ (Ψ.Hinv t) (Ψ.H t x)
        have hBA := hHt_left_fderiv t x
        have h1 : det3Vec (B (A e₀)) (B (A e₁)) (B (A e₂)) = 1 := by
          change det3Vec ((B.comp A) e₀) ((B.comp A) e₁) ((B.comp A) e₂) = 1
          rw [hBA]
          exact h_det_std
        rw [h_det3_map B (A e₀) (A e₁) (A e₂)] at h1
        change det3Vec (B e₀) (B e₁) (B e₂) * J t = 1 at h1
        rw [ht0, mul_zero] at h1
        norm_num at h1
      have h_fderiv_eq : ∀ (t : ℝ) (v : R3),
          fderiv ℝ (Ψ.H t) x v = fderiv ℝ (Function.uncurry Ψ.H) (t, x) (0, v) := by
        intro t v
        have h_emb : HasFDerivAt (fun y : R3 => (t, y))
            ((0 : R3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ R3)) x :=
          (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
        have h_unc : HasFDerivAt (Function.uncurry Ψ.H)
            (fderiv ℝ (Function.uncurry Ψ.H) (t, x)) (t, x) :=
          (Ψ.smooth.differentiable (by simp) (t, x)).hasFDerivAt
        have h_comp := (h_unc.comp x h_emb).fderiv
        exact congrArg (fun L => L v) h_comp
      have h_col_cont : ∀ v : R3, Continuous (fun t : ℝ => fderiv ℝ (Ψ.H t) x v) := by
        intro v
        have hc : Continuous (fun t : ℝ => fderiv ℝ (Function.uncurry Ψ.H) (t, x) (0, v)) :=
          ((Ψ.smooth.continuous_fderiv (by simp)).comp
            (continuous_id.prodMk continuous_const)).clm_apply continuous_const
        simpa [h_fderiv_eq] using hc
      have hc3 : ∀ (g : ℝ → R3) (i : Fin 3), Continuous g → Continuous (fun t => g t i) :=
        fun g i hg => (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp hg
      have hJ_cont : Continuous J :=
        (((hc3 _ 0 (h_col_cont e₀)).mul (((hc3 _ 1 (h_col_cont e₁)).mul (hc3 _ 2 (h_col_cont e₂))).sub
            ((hc3 _ 2 (h_col_cont e₁)).mul (hc3 _ 1 (h_col_cont e₂))))).sub
          ((hc3 _ 1 (h_col_cont e₀)).mul (((hc3 _ 0 (h_col_cont e₁)).mul (hc3 _ 2 (h_col_cont e₂))).sub
            ((hc3 _ 2 (h_col_cont e₁)).mul (hc3 _ 0 (h_col_cont e₂)))))).add
          ((hc3 _ 2 (h_col_cont e₀)).mul (((hc3 _ 0 (h_col_cont e₁)).mul (hc3 _ 1 (h_col_cont e₂))).sub
            ((hc3 _ 1 (h_col_cont e₁)).mul (hc3 _ 0 (h_col_cont e₂)))))
      have hJ0 : J 0 = 1 := by
        dsimp only [J]
        rw [Ψ.start, fderiv_id]
        exact h_det_std
      by_contra h_le
      rw [not_lt] at h_le
      have hJ1_lt : J 1 < 0 := lt_of_le_of_ne h_le (hJ_ne 1)
      have h0_mem : (0 : ℝ) ∈ Set.Icc (J 1) (J 0) := ⟨le_of_lt hJ1_lt, by linarith⟩
      obtain ⟨t₀, _, ht₀⟩ :=
        intermediate_value_Icc' (show (0 : ℝ) ≤ 1 by norm_num) hJ_cont.continuousOn h0_mem
      exact hJ_ne t₀ ht₀
    rcases hTube with ⟨hτ_smooth, hτ_per, hτ_core, hτ_inj, hτ_det, hτ_lk⟩
    let K_push : Knot := {
      curve := fun θ => Ψ.H 1 (K.curve θ)
      smooth := (hHt_smooth 1).comp K.smooth
      periodic := fun t => congrArg (Ψ.H 1) (K.periodic t)
      injOn := by
        intro t₁ ht₁ t₂ ht₂ heq
        dsimp only at heq
        apply K.injOn ht₁ ht₂
        calc K.curve t₁ = Ψ.Hinv 1 (Ψ.H 1 (K.curve t₁)) := (Ψ.inv_left 1 _).symm
          _ = Ψ.Hinv 1 (Ψ.H 1 (K.curve t₂)) := by rw [heq]
          _ = K.curve t₂ := Ψ.inv_left 1 _
      immersion := by
        intro t ht0
        have hd : deriv (Ψ.H 1 ∘ K.curve) t =
            fderiv ℝ (Ψ.H 1) (K.curve t) (deriv K.curve t) :=
          (((hHt_smooth 1).differentiable (by simp) (K.curve t)).hasFDerivAt.comp_hasDerivAt
            t (K.smooth.differentiable (by simp) t).hasDerivAt).deriv
        change deriv (Ψ.H 1 ∘ K.curve) t = 0 at ht0
        rw [hd] at ht0
        have h_zero : deriv K.curve t = 0 := by
          calc deriv K.curve t =
              (fderiv ℝ (Ψ.Hinv 1) (Ψ.H 1 (K.curve t))).comp
                (fderiv ℝ (Ψ.H 1) (K.curve t)) (deriv K.curve t) := by
                rw [hHt_left_fderiv 1 (K.curve t)]; rfl
            _ = fderiv ℝ (Ψ.Hinv 1) (Ψ.H 1 (K.curve t))
                (fderiv ℝ (Ψ.H 1) (K.curve t) (deriv K.curve t)) := rfl
            _ = 0 := by rw [ht0, map_zero]
        exact K.immersion t h_zero
    }
    refine ⟨K_push, fun _ => rfl, ?_⟩
    refine ⟨?_, ?_, ?_, hf₂, ?_, ?_⟩
    · refine ⟨(hHt_smooth 1).comp hτ_smooth,
        fun θ w => congrArg (Ψ.H 1) (hτ_per θ w),
        fun θ => congrArg (Ψ.H 1) (hτ_core θ), ?_, ?_, ?_⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        dsimp only at heq
        apply hτ_inj hp₁ hp₂
        calc τ p₁ = Ψ.Hinv 1 (Ψ.H 1 (τ p₁)) := (Ψ.inv_left 1 _).symm
          _ = Ψ.Hinv 1 (Ψ.H 1 (τ p₂)) := by rw [heq]
          _ = τ p₂ := Ψ.inv_left 1 _
      · intro θ w hw
        have hc : fderiv ℝ (fun p => Ψ.H 1 (τ p)) (θ, w) =
            (fderiv ℝ (Ψ.H 1) (τ (θ, w))).comp (fderiv ℝ τ (θ, w)) :=
          fderiv_comp (θ, w) ((hHt_smooth 1).differentiable (by simp) (τ (θ, w)))
            (hτ_smooth.differentiable (by simp) (θ, w))
        dsimp only
        rw [hc]
        simp only [ContinuousLinearMap.comp_apply]
        rw [h_det3_map (fderiv ℝ (Ψ.H 1) (τ (θ, w)))]
        exact mul_pos (hJ1_pos (τ (θ, w))) (hτ_det θ w hw)
      · let γ₁ : ℝ × ℝ → R3 := fun p => Ψ.H p.1 (K.curve p.2)
        let γ₂ : ℝ × ℝ → R3 := fun p => Ψ.H p.1 (τ (p.2, (1 / 2, 0)))
        have hγ₁_sm : ContDiff ℝ (⊤ : ℕ∞) γ₁ :=
          Ψ.smooth.comp (contDiff_fst.prodMk (K.smooth.comp contDiff_snd))
        have hγ₂_sm : ContDiff ℝ (⊤ : ℕ∞) γ₂ :=
          Ψ.smooth.comp (contDiff_fst.prodMk
            (hτ_smooth.comp (contDiff_snd.prodMk contDiff_const)))
        have h_hom := hGauss γ₁ γ₂ hγ₁_sm
          (fun u s => congrArg (Ψ.H u) (K.periodic s))
          hγ₂_sm
          (fun u t => congrArg (Ψ.H u) (hτ_per t (1 / 2, 0)))
          (by
            intro u _ s t heq
            have h_eq0 : K.curve s = τ (t, (1 / 2, 0)) := by
              calc K.curve s = Ψ.Hinv u (Ψ.H u (K.curve s)) := (Ψ.inv_left u _).symm
                _ = Ψ.Hinv u (Ψ.H u (τ (t, (1 / 2, 0)))) := congrArg (Ψ.Hinv u) heq
                _ = τ (t, (1 / 2, 0)) := Ψ.inv_left u _
            exact h_tube_ne ⟨hτ_smooth, hτ_per, hτ_core, hτ_inj, hτ_det, hτ_lk⟩ s t h_eq0)
        have hγ₁_0 : (fun s => γ₁ (0, s)) = K.curve := funext fun s => hH0 (K.curve s)
        have hγ₂_0 : (fun t => γ₂ (0, t)) = fun t => τ (t, (1 / 2, 0)) :=
          funext fun t => hH0 (τ (t, (1 / 2, 0)))
        rw [hγ₁_0, hγ₂_0] at h_hom
        exact h_hom.trans hτ_lk
    · rw [Set.disjoint_left]
      rintro _ ⟨p, hp, rfl⟩ hx_tor
      have hτp_tor : τ p ∈ rbgTorus3 := by
        have h_eq : τ p = Ψ.H 1 (τ p) := by
          calc τ p = Ψ.Hinv 1 (Ψ.H 1 (τ p)) := (Ψ.inv_left 1 _).symm
            _ = Ψ.H 1 (τ p) := hFix_inv 1 ⟨by norm_num, by norm_num⟩ _ hx_tor
        rw [h_eq]
        exact hx_tor
      exact Set.disjoint_left.mp hTor ⟨p, hp, rfl⟩ hτp_tor
    · refine ⟨hf₀.1.comp hF_smooth.contDiffOn hF_maps, ?_, ?_⟩
      · intro q₁ hq₁ q₂ hq₂ heq
        have hF_eq := hf₀.2.1 (hF_maps q₁ hq₁) (hF_maps q₂ hq₂) heq
        calc q₁ = F_iso_inv (F_iso q₁) := (hF_left q₁).symm
          _ = F_iso_inv (F_iso q₂) := congrArg F_iso_inv hF_eq
          _ = q₂ := hF_left q₂
      · intro q hq
        obtain ⟨hd₀, hbij₀⟩ := hf₀.2.2 (F_iso q) (hF_maps q hq)
        have hdF : DifferentiableAt ℝ F_iso q := hF_smooth.differentiable (by simp) q
        refine ⟨hd₀.comp q hdF, ?_⟩
        change Function.Bijective (fderiv ℝ (f₀ ∘ F_iso) q)
        rw [fderiv_comp q hd₀ hdF]
        exact hbij₀.comp (hF_bij q)
    · intro θ r ⟨hr1, hr2⟩ w hw
      have hβ1 : β (1 - r) = 1 := hβ_one (1 - r) (by linarith)
      change f₂ ((r * Real.cos θ, r * Real.sin θ), w) =
        f₀ (Ψ.Hinv (β (1 - r)) (Ψ.H 1 (τ (θ, w))), 1 - r)
      rw [hβ1, Ψ.inv_left 1]
      exact hOv θ r ⟨hr1, hr2⟩ w hw
    · intro q hq p hp hfp
      exact hQuot (F_iso q) (hF_maps q hq) p hp hfp
  have h_reparam_lift : ∀ J K : Knot, Set.range J.curve = Set.range K.curve →
      ∃ σ : ℝ → ℝ, ∃ sgn : ℝ,
        (sgn = 1 ∨ sgn = -1) ∧
        ContDiff ℝ (⊤ : ℕ∞) σ ∧
        (∀ θ : ℝ, J.curve (σ θ) = K.curve θ) ∧
        (∀ θ : ℝ, σ (θ + 2 * Real.pi) = σ θ + sgn * (2 * Real.pi)) ∧
        (∀ θ : ℝ, 0 < sgn * deriv σ θ) := by
    intro J K h_range
    let P := 2 * Real.pi
    have hJ_per : Function.Periodic J.curve P := J.periodic
    have hK_per : Function.Periodic K.curve P := K.periodic
    have hJ_eq_iff : ∀ s₁ s₂ : ℝ,
        J.curve s₁ = J.curve s₂ ↔ ∃ k : ℤ, s₁ - s₂ = (k : ℝ) * P := by
      intro s₁ s₂
      constructor
      · intro heq
        let k₁ := Int.floor (s₁ / P)
        let k₂ := Int.floor (s₂ / P)
        have hm₁ : s₁ - (k₁ : ℝ) * P ∈ Set.Ico 0 P := h_modP s₁
        have hm₂ : s₂ - (k₂ : ℝ) * P ∈ Set.Ico 0 P := h_modP s₂
        have hc₁ : J.curve (s₁ - (k₁ : ℝ) * P) = J.curve s₁ := hJ_per.sub_int_mul_eq k₁
        have hc₂ : J.curve (s₂ - (k₂ : ℝ) * P) = J.curve s₂ := hJ_per.sub_int_mul_eq k₂
        have h_mod_eq := J.injOn hm₁ hm₂ (hc₁.trans (heq.trans hc₂.symm))
        refine ⟨k₁ - k₂, ?_⟩
        push_cast
        linarith
      · rintro ⟨k, hk⟩
        have hs₁ : s₁ = s₂ + (k : ℝ) * P := by linarith
        rw [hs₁]
        exact hJ_per.int_mul k s₂
    have h_ex : ∀ θ : ℝ, ∃ s : ℝ, J.curve s = K.curve θ := by
      intro θ
      have hmem : K.curve θ ∈ Set.range J.curve := by
        rw [h_range]
        exact ⟨θ, rfl⟩
      exact hmem
    let s_raw : ℝ → ℝ := fun θ => Classical.choose (h_ex θ)
    have hs_raw : ∀ θ : ℝ, J.curve (s_raw θ) = K.curve θ :=
      fun θ => Classical.choose_spec (h_ex θ)
    let s₀ : ℝ → ℝ := fun θ => s_raw θ - (Int.floor (s_raw θ / P) : ℝ) * P
    have hs₀_mem : ∀ θ : ℝ, s₀ θ ∈ Set.Ico 0 P := fun θ => h_modP (s_raw θ)
    have hs₀_eq : ∀ θ : ℝ, J.curve (s₀ θ) = K.curve θ := fun θ =>
      (hJ_per.sub_int_mul_eq _).trans (hs_raw θ)
    have hs₀_per : ∀ θ : ℝ, s₀ (θ + P) = s₀ θ := by
      intro θ
      apply J.injOn (hs₀_mem (θ + P)) (hs₀_mem θ)
      rw [hs₀_eq, hs₀_eq, hK_per θ]
    have h_loc_lift : ∀ θ₀ : ℝ, ∃ ε₀ > 0, ∃ s_loc : ℝ → ℝ,
        (∀ θ ∈ Set.Ioo (θ₀ - ε₀) (θ₀ + ε₀), ContDiffAt ℝ (⊤ : ℕ∞) s_loc θ) ∧
        (∀ θ ∈ Set.Ioo (θ₀ - ε₀) (θ₀ + ε₀), J.curve (s_loc θ) = K.curve θ) ∧
        (∀ θ ∈ Set.Ioo (θ₀ - ε₀) (θ₀ + ε₀), ∃ k : ℤ, s_loc θ - s₀ θ = (k : ℝ) * P) := by
      intro θ₀
      let s_star := s₀ θ₀
      have h_imm_star : ∃ i : Fin 3, deriv J.curve s_star i ≠ 0 := by
        by_contra h_all
        have h_zero_vec : deriv J.curve s_star = 0 := by
          ext i
          by_contra hi
          exact h_all ⟨i, hi⟩
        exact J.immersion s_star h_zero_vec
      obtain ⟨i, hi_ne⟩ := h_imm_star
      let π_i : R3 →L[ℝ] ℝ := inscribedProjR3 i
      have hπ_apply : ∀ x : R3, π_i x = x i := fun _ => rfl
      let g : ℝ → ℝ := fun s => π_i (J.curve s)
      have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g := π_i.contDiff.comp J.smooth
      have hg_deriv : ∀ s : ℝ, HasDerivAt g (π_i (deriv J.curve s)) s := fun s =>
        π_i.hasFDerivAt.comp_hasDerivAt s (J.smooth.differentiable (by simp) s).hasDerivAt
      let e_star : ℝ ≃L[ℝ] ℝ :=
        ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv J.curve s_star i) hi_ne)
      have hf'_star : HasFDerivAt g (e_star : ℝ →L[ℝ] ℝ) s_star := by
        convert (hg_deriv s_star).hasFDerivAt using 1
        ext
        simp [e_star, ContinuousLinearEquiv.unitsEquivAut_apply, hπ_apply]
      let φ : OpenPartialHomeomorph ℝ ℝ :=
        hg_smooth.contDiffAt.toOpenPartialHomeomorph g hf'_star (by simp)
      have hφ_coe : (φ : ℝ → ℝ) = g :=
        hg_smooth.contDiffAt.toOpenPartialHomeomorph_coe hf'_star (by simp)
      have hs_in_src : s_star ∈ φ.source :=
        hg_smooth.contDiffAt.mem_toOpenPartialHomeomorph_source hf'_star (by simp)
      have h_open_s : IsOpen (φ.source ∩ {s : ℝ | deriv J.curve s i ≠ 0}) :=
        φ.open_source.inter (isOpen_ne.preimage
          ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp
            (h_smooth_deriv J.curve J.smooth).continuous))
      obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ :=
        Metric.isOpen_iff.mp h_open_s s_star ⟨hs_in_src, hi_ne⟩
      let δ₀ : ℝ := min (r₁ / 2) (Real.pi / 4)
      have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hr₁_pos) (by positivity)
      have hδ₀_le : δ₀ ≤ Real.pi / 4 := min_le_right _ _
      let U_s : Set ℝ := Set.Ioo (s_star - δ₀) (s_star + δ₀)
      have hU_sub : U_s ⊆ φ.source ∩ {s : ℝ | deriv J.curve s i ≠ 0} := by
        intro s hs
        apply hr₁_sub
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have h_lt : δ₀ < r₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₁_pos)
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      let C_far : Set ℝ := Set.Icc (s_star + δ₀) (s_star + P - δ₀)
      have hC_ne : C_far.Nonempty := Set.nonempty_Icc.mpr (by dsimp [P]; linarith)
      have h_dist_cont : Continuous (fun s : ℝ => ‖J.curve s - K.curve θ₀‖) :=
        (J.smooth.continuous.sub continuous_const).norm
      obtain ⟨s_min, hs_min_in, hs_min_le⟩ :=
        isCompact_Icc.exists_isMinOn hC_ne h_dist_cont.continuousOn
      let η₀ : ℝ := ‖J.curve s_min - K.curve θ₀‖
      have hη₀_pos : 0 < η₀ := by
        rw [norm_pos_iff, sub_ne_zero]
        intro heq
        have heq' : J.curve s_min = J.curve s_star := heq.trans (hs₀_eq θ₀).symm
        obtain ⟨k, hk⟩ := (hJ_eq_iff s_min s_star).mp heq'
        rcases le_or_gt k 0 with hk0 | hk1
        · have h_nonpos : (k : ℝ) * P ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hk0) (le_of_lt hP_pos)
          linarith [hs_min_in.1]
        · have hk1' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          have h_ge : P ≤ (k : ℝ) * P := by nlinarith
          linarith [hs_min_in.2]
      let W_y : Set ℝ := φ.target ∩ φ.symm ⁻¹' U_s
      have hW_open : IsOpen W_y :=
        φ.continuousOn_symm.isOpen_inter_preimage φ.open_target isOpen_Ioo
      have hy_star_in : K.curve θ₀ i ∈ W_y := by
        have h_eq_y : K.curve θ₀ i = φ s_star := by
          rw [hφ_coe]
          change K.curve θ₀ i = J.curve s_star i
          rw [hs₀_eq θ₀]
        rw [h_eq_y]
        exact ⟨φ.map_source hs_in_src, by
          rw [Set.mem_preimage, φ.left_inv hs_in_src]
          exact ⟨by linarith, by linarith⟩⟩
      have h_pre_open : IsOpen
          ({θ : ℝ | K.curve θ i ∈ W_y} ∩ {θ : ℝ | ‖K.curve θ - K.curve θ₀‖ < η₀}) :=
        (hW_open.preimage ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp K.smooth.continuous)).inter
          (isOpen_lt (K.smooth.continuous.sub continuous_const).norm continuous_const)
      obtain ⟨ε₀, hε₀_pos, hε₀_sub⟩ :=
        Metric.isOpen_iff.mp h_pre_open θ₀ ⟨hy_star_in, by simp [hη₀_pos]⟩
      have h_loc_eq : ∀ θ ∈ Set.Ioo (θ₀ - ε₀) (θ₀ + ε₀),
          J.curve (φ.symm (K.curve θ i)) = K.curve θ := by
        intro θ hθ
        have hθ_ball : θ ∈ Metric.ball θ₀ ε₀ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
        obtain ⟨_, h_close⟩ := hε₀_sub hθ_ball
        have h_close' : ‖K.curve θ - K.curve θ₀‖ < η₀ := h_close
        let k_d := Int.floor ((s₀ θ - s_star) / P)
        let d := s₀ θ - s_star - (k_d : ℝ) * P
        have hd_mem : d ∈ Set.Ico 0 P := h_modP (s₀ θ - s_star)
        have hJ_sd : J.curve (s_star + d) = K.curve θ := by
          have h_arg : s_star + d = s₀ θ - (k_d : ℝ) * P := by dsimp [d]; ring
          rw [h_arg, hJ_per.sub_int_mul_eq, hs₀_eq θ]
        have hd_not_far : s_star + d ∉ C_far := by
          intro h_in_far
          have h_ge : η₀ ≤ ‖J.curve (s_star + d) - K.curve θ₀‖ := hs_min_le h_in_far
          rw [hJ_sd] at h_ge
          linarith
        have h_near : ∃ s_near ∈ U_s, J.curve s_near = K.curve θ := by
          by_cases hd_lo : d < δ₀
          · exact ⟨s_star + d, ⟨by linarith [hd_mem.1], by linarith⟩, hJ_sd⟩
          · have hd_hi : P - δ₀ < d := by
              by_contra h_le
              exact hd_not_far ⟨by linarith, by linarith⟩
            refine ⟨s_star + d - P, ⟨by linarith, by linarith [hd_mem.2]⟩, ?_⟩
            have h_subP : J.curve (s_star + d - P) = J.curve (s_star + d) := by
              have := hJ_per.sub_int_mul_eq (x := s_star + d) 1
              simpa using this
            exact h_subP.trans hJ_sd
        obtain ⟨s_near, hs_near_U, hs_near_eq⟩ := h_near
        have hφ_near : φ s_near = K.curve θ i := by
          rw [hφ_coe]
          change J.curve s_near i = K.curve θ i
          rw [hs_near_eq]
        have h_symm_eq : φ.symm (K.curve θ i) = s_near := by
          rw [← hφ_near]
          exact φ.left_inv (hU_sub hs_near_U).1
        rw [h_symm_eq]
        exact hs_near_eq
      refine ⟨ε₀, hε₀_pos, fun θ => φ.symm (K.curve θ i), ?_, h_loc_eq, ?_⟩
      · intro θ hθ
        have hθ_ball : θ ∈ Metric.ball θ₀ ε₀ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
        obtain ⟨hy_in_W, _⟩ := hε₀_sub hθ_ball
        have hs_in_U : φ.symm (K.curve θ i) ∈ U_s := hy_in_W.2
        have hs_prop := hU_sub hs_in_U
        have h_symm_sm : ContDiffAt ℝ (⊤ : ℕ∞) φ.symm (K.curve θ i) :=
          φ.contDiffAt_symm_deriv hs_prop.2 hy_in_W.1
            (by rw [hφ_coe]; exact hg_deriv _)
            (by rw [hφ_coe]; exact hg_smooth.contDiffAt)
        exact h_symm_sm.comp θ ((π_i.contDiff.comp K.smooth).contDiffAt)
      · intro θ hθ
        exact (hJ_eq_iff (φ.symm (K.curve θ i)) (s₀ θ)).mp
          ((h_loc_eq θ hθ).trans (hs₀_eq θ).symm)
    let V : ℝ → R3 := fun θ => deriv J.curve (s₀ θ)
    have hJ'_smooth : ContDiff ℝ (⊤ : ℕ∞) (deriv J.curve) := h_smooth_deriv J.curve J.smooth
    have hK'_smooth : ContDiff ℝ (⊤ : ℕ∞) (deriv K.curve) := h_smooth_deriv K.curve K.smooth
    have hJ'_per : Function.Periodic (deriv J.curve) P := h_per_deriv J.curve J.periodic
    have hK'_per : Function.Periodic (deriv K.curve) P := h_per_deriv K.curve K.periodic
    have hV_smooth : ContDiff ℝ (⊤ : ℕ∞) V := by
      rw [contDiff_iff_contDiffAt]
      intro θ₀
      obtain ⟨ε₀, hε₀_pos, s_loc, hs_sm, _, hs_diff⟩ := h_loc_lift θ₀
      have h_sm_loc : ContDiffAt ℝ (⊤ : ℕ∞) (fun θ => deriv J.curve (s_loc θ)) θ₀ :=
        hJ'_smooth.contDiffAt.comp θ₀ (hs_sm θ₀ ⟨by linarith, by linarith⟩)
      refine h_sm_loc.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds (show θ₀ - ε₀ < θ₀ by linarith)
        (show θ₀ < θ₀ + ε₀ by linarith)] with θ hθ
      obtain ⟨k, hk⟩ := hs_diff θ hθ
      have hs_eq : s_loc θ = s₀ θ + (k : ℝ) * P := by linarith
      dsimp [V]
      rw [hs_eq, hJ'_per.int_mul k (s₀ θ)]
    have hV_per : ∀ θ : ℝ, V (θ + P) = V θ := fun θ => by
      dsimp [V]
      rw [hs₀_per θ]
    have hV_norm_pos : ∀ θ : ℝ, 0 < inner ℝ (V θ) (V θ) := by
      intro θ
      rw [real_inner_self_eq_norm_sq]
      exact pow_pos (norm_pos_iff.mpr (J.immersion (s₀ θ))) 2
    let ω : ℝ → ℝ := fun θ => inner ℝ (deriv K.curve θ) (V θ) / inner ℝ (V θ) (V θ)
    have hω_smooth : ContDiff ℝ (⊤ : ℕ∞) ω :=
      (ContDiff.inner ℝ hK'_smooth hV_smooth).div
        (ContDiff.inner ℝ hV_smooth hV_smooth)
        (fun θ => ne_of_gt (hV_norm_pos θ))
    have hω_per : ∀ θ : ℝ, ω (θ + P) = ω θ := by
      intro θ
      dsimp [ω]
      rw [hK'_per θ, hV_per θ]
    have h_loc_deriv : ∀ (θ₀ : ℝ) (ε₀ : ℝ) (s_loc : ℝ → ℝ),
        (∀ θ ∈ Set.Ioo (θ₀ - ε₀) (θ₀ + ε₀), ContDiffAt ℝ (⊤ : ℕ∞) s_loc θ) →
        (∀ θ ∈ Set.Ioo (θ₀ - ε₀) (θ₀ + ε₀), J.curve (s_loc θ) = K.curve θ) →
        (∀ θ ∈ Set.Ioo (θ₀ - ε₀) (θ₀ + ε₀), ∃ k : ℤ, s_loc θ - s₀ θ = (k : ℝ) * P) →
        ∀ θ ∈ Set.Ioo (θ₀ - ε₀) (θ₀ + ε₀), HasDerivAt s_loc (ω θ) θ ∧ ω θ ≠ 0 := by
      intro θ₀ ε₀ s_loc hs_sm hs_eq hs_diff θ hθ
      have hs_hd : HasDerivAt s_loc (deriv s_loc θ) θ :=
        ((hs_sm θ hθ).differentiableAt (by simp)).hasDerivAt
      have hJ_hd : HasDerivAt J.curve (deriv J.curve (s_loc θ)) (s_loc θ) :=
        (J.smooth.differentiable (by simp) (s_loc θ)).hasDerivAt
      have h_comp_hd : HasDerivAt (fun u => J.curve (s_loc u))
          ((deriv s_loc θ) • deriv J.curve (s_loc θ)) θ :=
        hJ_hd.scomp θ hs_hd
      have h_ev : (fun u => J.curve (s_loc u)) =ᶠ[nhds θ] K.curve := by
        filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with u hu
        exact hs_eq u hu
      have hK_hd : HasDerivAt K.curve ((deriv s_loc θ) • deriv J.curve (s_loc θ)) θ :=
        (h_ev.hasDerivAt_iff).mp h_comp_hd
      have hK_eq_V : deriv K.curve θ = (deriv s_loc θ) • V θ := by
        have h1 := hK_hd.deriv.symm
        obtain ⟨k, hk⟩ := hs_diff θ hθ
        have hs_k : s_loc θ = s₀ θ + (k : ℝ) * P := by linarith
        rw [hs_k, hJ'_per.int_mul k (s₀ θ)] at h1
        exact h1.symm
      have hω_eq : ω θ = deriv s_loc θ := by
        dsimp [ω]
        rw [hK_eq_V, real_inner_smul_left, mul_div_assoc,
          div_self (ne_of_gt (hV_norm_pos θ)), mul_one]
      have hω_ne : ω θ ≠ 0 := by
        rw [hω_eq]
        intro h0
        rw [h0, zero_smul] at hK_eq_V
        exact K.immersion θ hK_eq_V
      rw [← hω_eq] at hs_hd
      exact ⟨hs_hd, hω_ne⟩
    have hω_ne_zero : ∀ θ : ℝ, ω θ ≠ 0 := by
      intro θ
      obtain ⟨ε₀, hε₀_pos, s_loc, hs_sm, hs_eq, hs_diff⟩ := h_loc_lift θ
      exact (h_loc_deriv θ ε₀ s_loc hs_sm hs_eq hs_diff θ ⟨by linarith, by linarith⟩).2
    let σ : ℝ → ℝ := fun θ => s₀ 0 + ∫ u in (0 : ℝ)..θ, ω u
    have hσ_hd : ∀ θ : ℝ, HasDerivAt σ (ω θ) θ := fun θ =>
      (intervalIntegral.integral_hasDerivAt_right
        (hω_smooth.continuous.intervalIntegrable 0 θ)
        (hω_smooth.continuous.stronglyMeasurableAtFilter _ _)
        hω_smooth.continuous.continuousAt).const_add (s₀ 0)
    have hσ_deriv_eq : ∀ θ : ℝ, deriv σ θ = ω θ := fun θ => (hσ_hd θ).deriv
    have hσ_smooth : ContDiff ℝ (⊤ : ℕ∞) σ := by
      have h_top : ((⊤ : ℕ∞) : WithTop ℕ∞) = (⊤ : ℕ∞) + 1 := by simp
      rw [h_top, contDiff_succ_iff_deriv]
      refine ⟨fun θ => (hσ_hd θ).differentiableAt, by simp, ?_⟩
      simpa [funext hσ_deriv_eq] using hω_smooth
    have hσ_curve : ∀ θ : ℝ, J.curve (σ θ) = K.curve θ := by
      let E : Set ℝ := {θ : ℝ | J.curve (σ θ) = K.curve θ}
      have h0_mem : (0 : ℝ) ∈ E := by
        change J.curve (s₀ 0 + ∫ u in (0 : ℝ)..0, ω u) = K.curve 0
        rw [intervalIntegral.integral_same, add_zero]
        exact hs₀_eq 0
      have hE_closed : IsClosed E :=
        isClosed_eq (J.smooth.continuous.comp hσ_smooth.continuous) K.smooth.continuous
      have hE_open : IsOpen E := by
        rw [isOpen_iff_mem_nhds]
        intro θ₀ hθ₀
        obtain ⟨ε₀, hε₀_pos, s_loc, hs_sm, hs_eq, hs_diff⟩ := h_loc_lift θ₀
        let I₀ := Set.Ioo (θ₀ - ε₀) (θ₀ + ε₀)
        have hθ₀_in : θ₀ ∈ I₀ := ⟨by linarith, by linarith⟩
        have h_const : ∀ θ ∈ I₀, σ θ - s_loc θ = σ θ₀ - s_loc θ₀ := by
          intro θ hθ
          have h_diff_hd : ∀ u ∈ I₀, HasDerivAt (σ - s_loc) 0 u := by
            intro u hu
            have hd_loc := (h_loc_deriv θ₀ ε₀ s_loc hs_sm hs_eq hs_diff u hu).1
            have hd := (hσ_hd u).sub hd_loc
            rwa [sub_self] at hd
          exact IsOpen.is_const_of_deriv_eq_zero isOpen_Ioo isPreconnected_Ioo
            (fun u hu => (h_diff_hd u hu).differentiableAt.differentiableWithinAt)
            (fun u hu => (h_diff_hd u hu).deriv)
            hθ hθ₀_in
        obtain ⟨k₀, hk₀⟩ := (hJ_eq_iff (σ θ₀) (s_loc θ₀)).mp
          (hθ₀.trans (hs_eq θ₀ hθ₀_in).symm)
        filter_upwards [Ioo_mem_nhds hθ₀_in.1 hθ₀_in.2] with θ hθ
        have h_rel := h_const θ hθ
        have hσ_eq : σ θ = s_loc θ + (k₀ : ℝ) * P := by linarith
        show J.curve (σ θ) = K.curve θ
        rw [hσ_eq, hJ_per.int_mul k₀ (s_loc θ), hs_eq θ hθ]
      have hE_univ : E = Set.univ := IsClopen.eq_univ ⟨hE_closed, hE_open⟩ ⟨0, h0_mem⟩
      intro θ
      exact Set.eq_univ_iff_forall.mp hE_univ θ
    have hσ_shift_const : ∀ θ : ℝ, σ (θ + P) - σ θ = σ P - σ 0 := by
      intro θ
      have h_hd : ∀ x : ℝ, HasDerivAt ((fun u => σ (u + P)) - σ) 0 x := by
        intro x
        have h1 : HasDerivAt (fun u => σ (u + P)) (ω (x + P)) x :=
          (hσ_hd (x + P)).comp_add_const x P
        rw [hω_per x] at h1
        have hd := h1.sub (hσ_hd x)
        rwa [sub_self] at hd
      exact is_const_of_deriv_eq_zero (fun x => (h_hd x).differentiableAt)
        (fun x => (h_hd x).deriv) θ 0 |>.trans (by simp)
    obtain ⟨m_per, hm_per⟩ := (hJ_eq_iff (σ P) (σ 0)).mp
      ((hσ_curve P).trans (by rw [← zero_add P, hK_per 0, ← hσ_curve 0]))
    rcases lt_or_gt_of_ne (hω_ne_zero 0) with hω_neg0 | hω_pos0
    · have hω_neg : ∀ θ : ℝ, ω θ < 0 := by
        intro θ
        by_contra h_ge
        rw [not_lt] at h_ge
        have h_pos : 0 < ω θ := lt_of_le_of_ne h_ge (hω_ne_zero θ).symm
        rcases le_total 0 θ with h0θ | hθ0
        · obtain ⟨c, _, hc⟩ := intermediate_value_Icc h0θ hω_smooth.continuous.continuousOn
            ⟨le_of_lt hω_neg0, le_of_lt h_pos⟩
          exact hω_ne_zero c hc
        · obtain ⟨c, _, hc⟩ := intermediate_value_Icc' hθ0 hω_smooth.continuous.continuousOn
            ⟨le_of_lt hω_neg0, le_of_lt h_pos⟩
          exact hω_ne_zero c hc
      have h_anti : StrictAnti σ := strictAnti_of_deriv_neg
        (fun θ => by rw [hσ_deriv_eq]; exact hω_neg θ)
      have hm_lt0 : m_per < 0 := by
        have h_lt : σ P - σ 0 < 0 := sub_neg.mpr (h_anti hP_pos)
        rw [hm_per] at h_lt
        have h_cast : (m_per : ℝ) < 0 := by nlinarith
        exact_mod_cast h_cast
      have hm_eq : m_per = -1 := by
        by_contra h_ne
        have hm_le : m_per ≤ -2 := by omega
        have hm_le_r : (m_per : ℝ) ≤ -2 := by exact_mod_cast hm_le
        have h_mid : σ 0 - P ∈ Set.Icc (σ P) (σ 0) :=
          ⟨by nlinarith [hm_per, hP_pos], by linarith⟩
        obtain ⟨θ₁, hθ₁_mem, hθ₁_eq⟩ :=
          intermediate_value_Icc' (le_of_lt hP_pos) hσ_smooth.continuous.continuousOn h_mid
        have hθ₁_ne0 : θ₁ ≠ 0 := by
          intro rfl
          linarith
        have hθ₁_neP : θ₁ ≠ P := by
          intro rfl
          nlinarith [hm_per, hP_pos]
        have hθ₁_ico : θ₁ ∈ Set.Ico 0 P :=
          ⟨hθ₁_mem.1, lt_of_le_of_ne hθ₁_mem.2 hθ₁_neP⟩
        have hK_eq : K.curve θ₁ = K.curve 0 := by
          rw [← hσ_curve θ₁, hθ₁_eq, ← hσ_curve 0]
          have := hJ_per.sub_int_mul_eq (x := σ 0) 1
          simpa using this
        exact hθ₁_ne0 (K.injOn hθ₁_ico ⟨le_rfl, hP_pos⟩ hK_eq)
      refine ⟨σ, -1, Or.inr rfl, hσ_smooth, hσ_curve, ?_, ?_⟩
      · intro θ
        have h_sh := hσ_shift_const θ
        rw [hm_per, hm_eq] at h_sh
        push_cast at h_sh
        dsimp [P] at h_sh
        linarith
      · intro θ
        rw [hσ_deriv_eq]
        linarith [hω_neg θ]
    · have hω_pos : ∀ θ : ℝ, 0 < ω θ := by
        intro θ
        by_contra h_le
        rw [not_lt] at h_le
        have h_neg : ω θ < 0 := lt_of_le_of_ne h_le (hω_ne_zero θ)
        rcases le_total 0 θ with h0θ | hθ0
        · obtain ⟨c, _, hc⟩ := intermediate_value_Icc' h0θ hω_smooth.continuous.continuousOn
            ⟨le_of_lt h_neg, le_of_lt hω_pos0⟩
          exact hω_ne_zero c hc
        · obtain ⟨c, _, hc⟩ := intermediate_value_Icc hθ0 hω_smooth.continuous.continuousOn
            ⟨le_of_lt h_neg, le_of_lt hω_pos0⟩
          exact hω_ne_zero c hc
      have h_mono : StrictMono σ := strictMono_of_deriv_pos
        (fun θ => by rw [hσ_deriv_eq]; exact hω_pos θ)
      have hm_gt0 : 0 < m_per := by
        have h_gt : 0 < σ P - σ 0 := sub_pos.mpr (h_mono hP_pos)
        rw [hm_per] at h_gt
        have h_cast : (0 : ℝ) < (m_per : ℝ) := by nlinarith
        exact_mod_cast h_cast
      have hm_eq : m_per = 1 := by
        by_contra h_ne
        have hm_ge : 2 ≤ m_per := by omega
        have hm_ge_r : (2 : ℝ) ≤ (m_per : ℝ) := by exact_mod_cast hm_ge
        have h_mid : σ 0 + P ∈ Set.Icc (σ 0) (σ P) :=
          ⟨by linarith, by nlinarith [hm_per, hP_pos]⟩
        obtain ⟨θ₁, hθ₁_mem, hθ₁_eq⟩ :=
          intermediate_value_Icc (le_of_lt hP_pos) hσ_smooth.continuous.continuousOn h_mid
        have hθ₁_ne0 : θ₁ ≠ 0 := by
          intro rfl
          linarith
        have hθ₁_neP : θ₁ ≠ P := by
          intro rfl
          nlinarith [hm_per, hP_pos]
        have hθ₁_ico : θ₁ ∈ Set.Ico 0 P :=
          ⟨hθ₁_mem.1, lt_of_le_of_ne hθ₁_mem.2 hθ₁_neP⟩
        have hK_eq : K.curve θ₁ = K.curve 0 := by
          rw [← hσ_curve θ₁, hθ₁_eq, ← hσ_curve 0, hJ_per (σ 0)]
        exact hθ₁_ne0 (K.injOn hθ₁_ico ⟨le_rfl, hP_pos⟩ hK_eq)
      refine ⟨σ, 1, Or.inl rfl, hσ_smooth, hσ_curve, ?_, ?_⟩
      · intro θ
        have h_sh := hσ_shift_const θ
        rw [hm_per, hm_eq] at h_sh
        push_cast at h_sh
        dsimp [P] at h_sh
        linarith
      · intro θ
        rw [hσ_deriv_eq, one_mul]
        exact hω_pos θ
  have h_rev : ∀ (J : Knot) (m : ℤ) (τ : ℝ × (ℝ × ℝ) → R3)
      (f₀ : R3 × ℝ → R3 × ℝ) (f₂ : (ℝ × ℝ) × (ℝ × ℝ) → R3 × ℝ),
      HasRBGHandle J m τ f₀ f₂ →
      ∃ (J_rev : Knot) (τ_rev : ℝ × (ℝ × ℝ) → R3) (f₂_rev : (ℝ × ℝ) × (ℝ × ℝ) → R3 × ℝ),
        (∀ θ : ℝ, J_rev.curve θ = J.curve (-θ)) ∧
        HasRBGHandle J_rev m τ_rev f₀ f₂_rev ∧
        τ_rev '' Set.prod Set.univ (openDisk2 1) ⊆ τ '' Set.prod Set.univ (openDisk2 1) ∧
        f₂_rev '' handle2 ⊆ f₂ '' handle2 := by
    intro J m τ f₀ f₂ ⟨⟨hτ_sm, hτ_per, hτ_core, hτ_inj, hτ_det, hτ_lk⟩, hTor, hf₀, hf₂, hOv, hQuot⟩
    let P := 2 * Real.pi
    let ρ : ℝ → ℝ := fun t => if t = 0 then 0 else P - t
    have hρ_mem : ∀ t ∈ Set.Ico (0 : ℝ) P, ρ t ∈ Set.Ico (0 : ℝ) P := by
      intro t ⟨ht0, htP⟩
      dsimp [ρ]
      split_ifs with h0
      · exact ⟨le_rfl, hP_pos⟩
      · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h0)
        exact ⟨by linarith, by linarith⟩
    have hρ_inv : ∀ t ∈ Set.Ico (0 : ℝ) P, ρ (ρ t) = t := by
      intro t ⟨ht0, htP⟩
      dsimp [ρ]
      split_ifs with h0 h1
      · exact h0.symm
      · exfalso; exact h1 rfl
      · exfalso; linarith
      · ring
    have hρ_curve : ∀ (g : ℝ → R3), (∀ x, g (x + P) = g x) → ∀ t : ℝ, g (ρ t) = g (-t) := by
      intro g hg_per t
      dsimp [ρ]
      split_ifs with h0
      · rw [h0, neg_zero]
      · have h_arg : P - t = -t + P := by ring
        rw [h_arg, hg_per (-t)]
    have h_neg_deriv : ∀ (g : ℝ → R3), ContDiff ℝ (⊤ : ℕ∞) g →
        ∀ t : ℝ, deriv (fun θ => g (-θ)) t = -deriv g (-t) := by
      intro g hg t
      have hd : HasDerivAt (fun θ => g (-θ)) ((-1 : ℝ) • deriv g (-t)) t :=
        ((hg.differentiable (by simp) (-t)).hasDerivAt.scomp t (hasDerivAt_neg t))
      simpa [neg_one_smul] using hd.deriv
    let J_rev : Knot := {
      curve := fun θ => J.curve (-θ)
      smooth := J.smooth.comp contDiff_neg
      periodic := fun t => by
        have hper : Function.Periodic J.curve (2 * Real.pi) := J.periodic
        calc J.curve (-(t + 2 * Real.pi))
            = J.curve (-t - (1 : ℤ) * (2 * Real.pi)) := by push_cast; ring_nf
          _ = J.curve (-t) := hper.sub_int_mul_eq 1
      injOn := by
        intro t₁ ht₁ t₂ ht₂ heq
        have h_eq' : J.curve (ρ t₁) = J.curve (ρ t₂) := by
          rw [hρ_curve J.curve J.periodic, hρ_curve J.curve J.periodic]
          exact heq
        have hρ_eq := J.injOn (hρ_mem t₁ ht₁) (hρ_mem t₂ ht₂) h_eq'
        calc t₁ = ρ (ρ t₁) := (hρ_inv t₁ ht₁).symm
          _ = ρ (ρ t₂) := congrArg ρ hρ_eq
          _ = t₂ := hρ_inv t₂ ht₂
      immersion := by
        intro t
        rw [h_neg_deriv J.curve J.smooth t]
        exact neg_ne_zero.mpr (J.immersion (-t))
    }
    let p₁ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
    let p₂₁ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
    let p₂₂ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
    let R_τ : ℝ × (ℝ × ℝ) →L[ℝ] ℝ × (ℝ × ℝ) := (-p₁).prod (p₂₁.prod (-p₂₂))
    let c₁ := ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)
    let c₂ := ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)
    let f₂_fst := ContinuousLinearMap.fst ℝ ℝ ℝ
    let f₂_snd := ContinuousLinearMap.snd ℝ ℝ ℝ
    let R_two : (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) × (ℝ × ℝ) :=
      ((f₂_fst.comp c₁).prod (-(f₂_snd.comp c₁))).prod
        ((f₂_fst.comp c₂).prod (-(f₂_snd.comp c₂)))
    have hR_two_inv : ∀ p, R_two (R_two p) = p := by
      intro ⟨⟨z₁, z₂⟩, ⟨w₁, w₂⟩⟩
      simp [R_two, c₁, c₂, f₂_fst, f₂_snd]
    have hR_two_bij : Function.Bijective R_two :=
      ⟨fun p₁ p₂ h => by rw [← hR_two_inv p₁, h, hR_two_inv p₂],
       fun p => ⟨R_two p, hR_two_inv p⟩⟩
    let τ_rev : ℝ × (ℝ × ℝ) → R3 := fun p => τ (R_τ p)
    let f₂_rev : (ℝ × ℝ) × (ℝ × ℝ) → R3 × ℝ := fun p => f₂ (R_two p)
    have hτ_sub : τ_rev '' Set.prod Set.univ (openDisk2 1) ⊆
        τ '' Set.prod Set.univ (openDisk2 1) := by
      rintro _ ⟨⟨θ, w₁, w₂⟩, ⟨_, hw⟩, rfl⟩
      have hw' : w₁ ^ 2 + w₂ ^ 2 < 1 ^ 2 := hw
      exact ⟨R_τ (θ, (w₁, w₂)),
        ⟨trivial, show w₁ ^ 2 + (-w₂) ^ 2 < 1 ^ 2 by linarith⟩, rfl⟩
    have hf₂_sub : f₂_rev '' handle2 ⊆ f₂ '' handle2 := by
      rintro _ ⟨⟨⟨z₁, z₂⟩, ⟨w₁, w₂⟩⟩, ⟨hz, hw⟩, rfl⟩
      have hz' : z₁ ^ 2 + z₂ ^ 2 < 2 ^ 2 := hz
      have hw' : w₁ ^ 2 + w₂ ^ 2 < (1 / 2 : ℝ) ^ 2 := hw
      exact ⟨R_two ((z₁, z₂), (w₁, w₂)),
        ⟨show z₁ ^ 2 + (-z₂) ^ 2 < 2 ^ 2 by linarith,
         show w₁ ^ 2 + (-w₂) ^ 2 < (1 / 2 : ℝ) ^ 2 by linarith⟩, rfl⟩
    have hR_two_maps : ∀ p ∈ handle2, R_two p ∈ handle2 := by
      rintro ⟨⟨z₁, z₂⟩, ⟨w₁, w₂⟩⟩ ⟨hz, hw⟩
      have hz' : z₁ ^ 2 + z₂ ^ 2 < 2 ^ 2 := hz
      have hw' : w₁ ^ 2 + w₂ ^ 2 < (1 / 2 : ℝ) ^ 2 := hw
      exact ⟨show z₁ ^ 2 + (-z₂) ^ 2 < 2 ^ 2 by linarith,
             show w₁ ^ 2 + (-w₂) ^ 2 < (1 / 2 : ℝ) ^ 2 by linarith⟩
    refine ⟨J_rev, τ_rev, f₂_rev, fun _ => rfl, ?_, hτ_sub, hf₂_sub⟩
    refine ⟨?_, Disjoint.mono_left hτ_sub hTor, hf₀, ?_, ?_, ?_⟩
    · refine ⟨hτ_sm.comp R_τ.contDiff, ?_, ?_, ?_, ?_, ?_⟩
      · intro θ w
        change τ (-(θ + 2 * Real.pi), (w.1, -w.2)) = τ (-θ, (w.1, -w.2))
        have hper_w : Function.Periodic (fun x => τ (x, (w.1, -w.2))) (2 * Real.pi) :=
          fun x => hτ_per x (w.1, -w.2)
        calc τ (-(θ + 2 * Real.pi), (w.1, -w.2))
            = τ (-θ - (1 : ℤ) * (2 * Real.pi), (w.1, -w.2)) := by push_cast; ring_nf
          _ = τ (-θ, (w.1, -w.2)) := hper_w.sub_int_mul_eq 1
      · intro θ
        change τ (-θ, (0, -0)) = J.curve (-θ)
        rw [neg_zero, hτ_core]
      · rintro ⟨θ₁, w₁₁, w₁₂⟩ ⟨hθ₁, hw₁⟩ ⟨θ₂, w₂₁, w₂₂⟩ ⟨hθ₂, hw₂⟩ heq
        have hw₁' : w₁₁ ^ 2 + (-w₁₂) ^ 2 < 1 ^ 2 := by
          have : w₁₁ ^ 2 + w₁₂ ^ 2 < 1 ^ 2 := hw₁; linarith
        have hw₂' : w₂₁ ^ 2 + (-w₂₂) ^ 2 < 1 ^ 2 := by
          have : w₂₁ ^ 2 + w₂₂ ^ 2 < 1 ^ 2 := hw₂; linarith
        have heq_ρ : τ (ρ θ₁, (w₁₁, -w₁₂)) = τ (ρ θ₂, (w₂₁, -w₂₂)) := by
          rw [hρ_curve (fun x => τ (x, (w₁₁, -w₁₂))) (fun x => hτ_per x _),
              hρ_curve (fun x => τ (x, (w₂₁, -w₂₂))) (fun x => hτ_per x _)]
          exact heq
        have hinj := @hτ_inj (ρ θ₁, (w₁₁, -w₁₂)) ⟨hρ_mem θ₁ hθ₁, hw₁'⟩
          (ρ θ₂, (w₂₁, -w₂₂)) ⟨hρ_mem θ₂ hθ₂, hw₂'⟩ heq_ρ
        have hθ_eq : θ₁ = θ₂ := by
          have hρ_eq : ρ θ₁ = ρ θ₂ := congrArg Prod.fst hinj
          calc θ₁ = ρ (ρ θ₁) := (hρ_inv θ₁ hθ₁).symm
            _ = ρ (ρ θ₂) := congrArg ρ hρ_eq
            _ = θ₂ := hρ_inv θ₂ hθ₂
        have hw1_eq : w₁₁ = w₂₁ := congrArg (fun p => p.2.1) hinj
        have hw2_eq : w₁₂ = w₂₂ := neg_inj.mp (congrArg (fun p => p.2.2) hinj)
        subst hθ_eq hw1_eq hw2_eq
        rfl
      · intro θ w hw
        have hw_neg : (w.1, -w.2) ∈ openDisk2 1 := by
          have : w.1 ^ 2 + w.2 ^ 2 < 1 ^ 2 := hw
          show w.1 ^ 2 + (-w.2) ^ 2 < 1 ^ 2
          linarith
        have hc : fderiv ℝ τ_rev (θ, w) = (fderiv ℝ τ (R_τ (θ, w))).comp R_τ := by
          change fderiv ℝ (τ ∘ R_τ) (θ, w) = (fderiv ℝ τ (R_τ (θ, w))).comp R_τ
          rw [fderiv_comp (θ, w) (hτ_sm.differentiable (by simp) (R_τ (θ, w)))
            R_τ.differentiableAt, R_τ.fderiv]
        dsimp only
        rw [hc]
        let L' := fderiv ℝ τ (R_τ (θ, w))
        have hv1 : (L'.comp R_τ) (1, (0, 0)) = -L' (1, (0, 0)) := by
          change L' (-1, (0, -0)) = -L' (1, (0, 0))
          rw [neg_zero, show ((-1 : ℝ), ((0 : ℝ), (0 : ℝ))) = -(1, (0, 0)) by ext <;> simp,
            map_neg]
        have hv2 : (L'.comp R_τ) (0, (1, 0)) = L' (0, (1, 0)) := by
          change L' (-0, (1, -0)) = L' (0, (1, 0))
          rw [neg_zero]
        have hv3 : (L'.comp R_τ) (0, (0, 1)) = -L' (0, (0, 1)) := by
          change L' (-0, (0, -1)) = -L' (0, (0, 1))
          rw [neg_zero, show ((0 : ℝ), ((0 : ℝ), (-1 : ℝ))) = -(0, (0, 1)) by ext <;> simp,
            map_neg]
        change 0 < det3Vec ((L'.comp R_τ) (1, (0, 0)))
          ((L'.comp R_τ) (0, (1, 0))) ((L'.comp R_τ) (0, (0, 1)))
        rw [hv1, hv2, hv3]
        have h_det_neg : ∀ a b c : R3, det3Vec (-a) b (-c) = det3Vec a b c := by
          intro a b c
          simp only [det3Vec, PiLp.neg_apply]
          ring
        rw [h_det_neg]
        exact hτ_det (-θ) (w.1, -w.2) hw_neg
      · let β_J : ℝ → R3 := fun t => τ (t, (1 / 2, 0))
        have hβ_sm : ContDiff ℝ (⊤ : ℕ∞) β_J :=
          hτ_sm.comp (contDiff_id.prodMk contDiff_const)
        have hβ_per : Function.Periodic β_J P := fun t => hτ_per t (1 / 2, 0)
        have hJ_per : Function.Periodic J.curve P := J.periodic
        have hJ'_per : Function.Periodic (deriv J.curve) P := h_per_deriv J.curve J.periodic
        have hβ'_per : Function.Periodic (deriv β_J) P := h_per_deriv β_J hβ_per
        have h_push_eq : (fun θ => τ_rev (θ, (1 / 2, 0))) = fun θ => β_J (-θ) := by
          funext θ
          change τ (-θ, (1 / 2, -0)) = τ (-θ, (1 / 2, 0))
          rw [neg_zero]
        rw [h_push_eq, ← hτ_lk]
        unfold gaussLinking
        congr 1
        let ker : ℝ → ℝ → ℝ := fun s t =>
          det3Vec (deriv J.curve s) (deriv β_J t) (J.curve s - β_J t) / ‖J.curve s - β_J t‖ ^ 3
        have h_ig_eq : ∀ s t : ℝ,
            det3Vec (deriv J_rev.curve s) (deriv (fun θ => β_J (-θ)) t)
              (J_rev.curve s - β_J (-t)) / ‖J_rev.curve s - β_J (-t)‖ ^ 3 =
              ker (P - s) (P - t) := by
          intro s t
          change det3Vec (deriv (fun θ => J.curve (-θ)) s) (deriv (fun θ => β_J (-θ)) t)
            (J.curve (-s) - β_J (-t)) / ‖J.curve (-s) - β_J (-t)‖ ^ 3 = ker (P - s) (P - t)
          rw [h_neg_deriv J.curve J.smooth s, h_neg_deriv β_J hβ_sm t]
          have h_det_nn : ∀ a b c : R3, det3Vec (-a) (-b) c = det3Vec a b c := by
            intro a b c
            simp only [det3Vec, PiLp.neg_apply]
            ring
          rw [h_det_nn]
          have hs_arg : -s = (P - s) - (1 : ℤ) * P := by push_cast; ring
          have ht_arg : -t = (P - t) - (1 : ℤ) * P := by push_cast; ring
          dsimp [ker]
          rw [hs_arg, ht_arg, hJ'_per.sub_int_mul_eq, hβ'_per.sub_int_mul_eq,
              hJ_per.sub_int_mul_eq, hβ_per.sub_int_mul_eq]
        have h_in : ∀ s : ℝ,
            intervalIntegral
              (fun t => det3Vec (deriv J_rev.curve s) (deriv (fun θ => β_J (-θ)) t)
                (J_rev.curve s - β_J (-t)) / ‖J_rev.curve s - β_J (-t)‖ ^ 3)
              0 (2 * Real.pi) MeasureTheory.volume =
            intervalIntegral (fun t => ker (P - s) t) 0 P MeasureTheory.volume := by
          intro s
          change (∫ t in (0 : ℝ)..P, _) = ∫ t in (0 : ℝ)..P, ker (P - s) t
          simp_rw [h_ig_eq s]
          rw [intervalIntegral.integral_comp_sub_left (fun t => ker (P - s) t) P,
              sub_self, sub_zero]
        simp_rw [h_in]
        change (∫ s in (0 : ℝ)..P, ∫ t in (0 : ℝ)..P, ker (P - s) t) =
          ∫ s in (0 : ℝ)..P, ∫ t in (0 : ℝ)..P, ker s t
        rw [intervalIntegral.integral_comp_sub_left
            (fun s => ∫ t in (0 : ℝ)..P, ker s t) P, sub_self, sub_zero]
    · refine ⟨hf₂.1.comp R_two.contDiff.contDiffOn hR_two_maps, ?_, ?_⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        have h_eq := hf₂.2.1 (hR_two_maps p₁ hp₁) (hR_two_maps p₂ hp₂) heq
        rw [← hR_two_inv p₁, h_eq, hR_two_inv p₂]
      · intro p hp
        obtain ⟨hd₂, hbij₂⟩ := hf₂.2.2 (R_two p) (hR_two_maps p hp)
        refine ⟨hd₂.comp p R_two.differentiableAt, ?_⟩
        change Function.Bijective (fderiv ℝ (f₂ ∘ R_two) p)
        rw [fderiv_comp p hd₂ R_two.differentiableAt, R_two.fderiv]
        exact hbij₂.comp hR_two_bij
    · intro θ r hr w hw
      have hw' : (w.1, -w.2) ∈ openDisk2 (1 / 2) := by
        have : w.1 ^ 2 + w.2 ^ 2 < (1 / 2 : ℝ) ^ 2 := hw
        show w.1 ^ 2 + (-w.2) ^ 2 < (1 / 2 : ℝ) ^ 2
        linarith
      change f₂ ((r * Real.cos θ, -(r * Real.sin θ)), (w.1, -w.2)) =
        f₀ (τ (-θ, (w.1, -w.2)), 1 - r)
      have h_cs : (r * Real.cos θ, -(r * Real.sin θ)) =
          (r * Real.cos (-θ), r * Real.sin (-θ)) := by
        rw [Real.cos_neg, Real.sin_neg, mul_neg]
      rw [h_cs]
      exact hOv (-θ) r hr (w.1, -w.2) hw'
    · intro q hq p hp hfp
      have h_gt := hQuot q hq (R_two p) (hR_two_maps p hp) hfp
      change 1 < p.1.1 ^ 2 + (-p.1.2) ^ 2 at h_gt
      linarith
  have h_pos_reparam : ∀ (J K : Knot) (m : ℤ) (τ : ℝ × (ℝ × ℝ) → R3)
      (f₀ : R3 × ℝ → R3 × ℝ) (f₂ : (ℝ × ℝ) × (ℝ × ℝ) → R3 × ℝ) (σ₀ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) σ₀ →
      (∀ θ : ℝ, J.curve (σ₀ θ) = K.curve θ) →
      (∀ θ : ℝ, σ₀ (θ + 2 * Real.pi) = σ₀ θ + 2 * Real.pi) →
      (∀ θ : ℝ, 0 < deriv σ₀ θ) →
      HasRBGHandle J m τ f₀ f₂ →
      ∃ (τ' : ℝ × (ℝ × ℝ) → R3) (f₂' : (ℝ × ℝ) × (ℝ × ℝ) → R3 × ℝ),
        HasRBGHandle K m τ' f₀ f₂' ∧
        τ' '' Set.prod Set.univ (openDisk2 1) ⊆ τ '' Set.prod Set.univ (openDisk2 1) ∧
        f₂' '' handle2 ⊆ f₂ '' handle2 := by
    intro J K m τ f₀ f₂ σ₀ hσ₀_sm hσ₀_curve hσ₀_per hσ₀_deriv
      ⟨⟨hτ_sm, hτ_per, hτ_core, hτ_inj, hτ_det, hτ_lk⟩, hTor, hf₀, hf₂, hOv, hQuot⟩
    let P := 2 * Real.pi
    have h_pos_arctan : ∀ (a b : ℝ), 0 < a →
        Real.sqrt (a ^ 2 + b ^ 2) * Real.cos (Real.arctan (b / a)) = a ∧
        Real.sqrt (a ^ 2 + b ^ 2) * Real.sin (Real.arctan (b / a)) = b := by
      intro a b ha
      have ha_ne : a ≠ 0 := ne_of_gt ha
      have h1 : 1 + (b / a) ^ 2 = (a ^ 2 + b ^ 2) / a ^ 2 := by field_simp
      have h2 : Real.sqrt (1 + (b / a) ^ 2) = Real.sqrt (a ^ 2 + b ^ 2) / a := by
        rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq ha.le]
      have h_rad_ne : Real.sqrt (a ^ 2 + b ^ 2) ≠ 0 :=
        ne_of_gt (Real.sqrt_pos.mpr (by positivity))
      constructor
      · rw [Real.cos_arctan, h2]; field_simp
      · rw [Real.sin_arctan, h2]; field_simp
    have h_polar_rec : ∀ z : ℝ × ℝ,
        (polarRadius z * Real.cos (polarAngle z),
         polarRadius z * Real.sin (polarAngle z)) = z := by
      rintro ⟨x, y⟩
      dsimp [polarRadius, polarAngle]
      split_ifs with hx_pos hy_pos hx_neg
      · obtain ⟨hc, hs⟩ := h_pos_arctan x y hx_pos
        exact Prod.ext hc hs
      · obtain ⟨hc, hs⟩ := h_pos_arctan y x hy_pos
        rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub,
            show x ^ 2 + y ^ 2 = y ^ 2 + x ^ 2 by ring]
        exact Prod.ext hs hc
      · obtain ⟨hc, hs⟩ := h_pos_arctan (-x) (-y) (by linarith)
        have h_div : (-y) / (-x) = y / x := neg_div_neg_eq y x
        have h_sq : (-x) ^ 2 + (-y) ^ 2 = x ^ 2 + y ^ 2 := by ring
        rw [h_div, h_sq] at hc hs
        rw [show Real.pi + Real.arctan (y / x) = Real.arctan (y / x) + Real.pi by ring,
            Real.cos_add_pi, Real.sin_add_pi]
        exact Prod.ext (by linarith) (by linarith)
      · have hx0 : x = 0 := by linarith
        have hy_le : y ≤ 0 := by linarith
        subst hx0
        simp [Real.cos_neg, Real.sin_neg, Real.sqrt_sq_eq_abs, abs_of_nonpos hy_le]
    let α : ℝ → ℝ := fun θ => σ₀ θ - θ
    have hα_sm : ContDiff ℝ (⊤ : ℕ∞) α := hσ₀_sm.sub contDiff_id
    have hα_per : Function.Periodic α P := fun θ => by
      dsimp [α, P]
      rw [hσ₀_per θ]
      ring
    let β_rad : ℝ → ℝ := fun u => Real.smoothTransition (4 * u - 1)
    have hβ_rad_sm : ContDiff ℝ (⊤ : ℕ∞) β_rad :=
      Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
    have hβ_rad_mem : ∀ u : ℝ, β_rad u ∈ Set.Icc (0 : ℝ) 1 := fun u =>
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    have hβ_rad_zero : ∀ u : ℝ, u ≤ 1 / 4 → β_rad u = 0 := fun u hu =>
      Real.smoothTransition.zero_of_nonpos (by linarith)
    have hβ_rad_one : ∀ u : ℝ, 1 / 2 ≤ u → β_rad u = 1 := fun u hu =>
      Real.smoothTransition.one_of_one_le (by linarith)
    let F_shear : ℝ × ℝ → ℝ × ℝ := fun p =>
      (p.1 * Real.cos (p.2 + β_rad (p.1 ^ 2) * α p.2),
       p.1 * Real.sin (p.2 + β_rad (p.1 ^ 2) * α p.2))
    have h_ang_sm : ContDiff ℝ (⊤ : ℕ∞)
        (fun p : ℝ × ℝ => p.2 + β_rad (p.1 ^ 2) * α p.2) :=
      contDiff_snd.add ((hβ_rad_sm.comp (contDiff_fst.pow 2)).mul (hα_sm.comp contDiff_snd))
    have hF_shear_sm : ContDiff ℝ (⊤ : ℕ∞) F_shear :=
      (contDiff_fst.mul (Real.contDiff_cos.comp h_ang_sm)).prodMk
        (contDiff_fst.mul (Real.contDiff_sin.comp h_ang_sm))
    have hF_shear_per : ∀ r θ : ℝ, F_shear (r, θ + P) = F_shear (r, θ) := by
      intro r θ
      dsimp [F_shear]
      rw [hα_per θ]
      have h_arg : θ + P + β_rad (r ^ 2) * α θ = (θ + β_rad (r ^ 2) * α θ) + 2 * Real.pi := by
        dsimp [P]; ring
      rw [h_arg, Real.cos_add_two_pi, Real.sin_add_two_pi]
    let S_pol : ℝ × ℝ → ℝ × ℝ := fun z => F_shear (polarRadius z, polarAngle z)
    have hS_pol_id_near : ∀ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 < 1 / 4 → S_pol z = z := by
      intro z hz
      have hr2 : (polarRadius z) ^ 2 = z.1 ^ 2 + z.2 ^ 2 :=
        Real.sq_sqrt (by positivity)
      dsimp [S_pol, F_shear]
      rw [hr2, hβ_rad_zero _ (le_of_lt hz), zero_mul, add_zero]
      exact h_polar_rec z
    have hS_pol_sm : ContDiff ℝ (⊤ : ℕ∞) S_pol := by
      rw [contDiff_iff_contDiffAt]
      intro z₀
      by_cases hz_lt : z₀.1 ^ 2 + z₀.2 ^ 2 < 1 / 4
      · have h_open : IsOpen {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 < 1 / 4} :=
          isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
        refine contDiffAt_id.congr_of_eventuallyEq ?_
        filter_upwards [h_open.mem_nhds hz_lt] with z hz
        exact hS_pol_id_near z hz
      · have hz_nz : z₀.1 ^ 2 + z₀.2 ^ 2 ≠ 0 := by linarith
        have h_rad_sm : ContDiffAt ℝ (⊤ : ℕ∞) polarRadius z₀ :=
          ((contDiffAt_fst.pow 2).add (contDiffAt_snd.pow 2)).sqrt hz_nz
        by_cases hx_pos : 0 < z₀.1
        · have h_ang_loc : ContDiffAt ℝ (⊤ : ℕ∞)
              (fun z : ℝ × ℝ => Real.arctan (z.2 / z.1)) z₀ :=
            Real.contDiff_arctan.contDiffAt.comp z₀
              (contDiffAt_snd.div contDiffAt_fst (ne_of_gt hx_pos))
          refine (hF_shear_sm.contDiffAt.comp z₀ (h_rad_sm.prodMk h_ang_loc)).congr_of_eventuallyEq ?_
          filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hx_pos] with z hz
          have hz' : 0 < z.1 := hz
          dsimp [S_pol, polarAngle]
          rw [ite_cond_eq_true _ _ (eq_true hz')]
        · by_cases hy_pos : 0 < z₀.2
          · have h_ang_loc : ContDiffAt ℝ (⊤ : ℕ∞)
                (fun z : ℝ × ℝ => Real.pi / 2 - Real.arctan (z.1 / z.2)) z₀ :=
              contDiffAt_const.sub (Real.contDiff_arctan.contDiffAt.comp z₀
                (contDiffAt_fst.div contDiffAt_snd (ne_of_gt hy_pos)))
            refine (hF_shear_sm.contDiffAt.comp z₀ (h_rad_sm.prodMk h_ang_loc)).congr_of_eventuallyEq ?_
            filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hy_pos] with z hz
            have hz' : 0 < z.2 := hz
            dsimp [S_pol, polarAngle]
            split_ifs with hx
            · have h_inv := Real.arctan_inv_of_pos (div_pos hx hz')
              rw [inv_div] at h_inv
              rw [h_inv]
            · rfl
          · by_cases hx_neg : z₀.1 < 0
            · have h_ang_loc : ContDiffAt ℝ (⊤ : ℕ∞)
                  (fun z : ℝ × ℝ => Real.pi + Real.arctan (z.2 / z.1)) z₀ :=
                contDiffAt_const.add (Real.contDiff_arctan.contDiffAt.comp z₀
                  (contDiffAt_snd.div contDiffAt_fst (ne_of_lt hx_neg)))
              refine (hF_shear_sm.contDiffAt.comp z₀ (h_rad_sm.prodMk h_ang_loc)).congr_of_eventuallyEq ?_
              filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hx_neg] with z hz
              have hz' : z.1 < 0 := hz
              have h_not_pos : ¬ (0 < z.1) := by linarith
              dsimp [S_pol, polarAngle]
              rw [ite_cond_eq_false _ _ (eq_false h_not_pos)]
              split_ifs with hy
              · have h_inv := Real.arctan_inv_of_neg (div_neg_of_neg_of_pos hz' hy)
                rw [inv_div] at h_inv
                have h_eq_ang : Real.pi / 2 - Real.arctan (z.1 / z.2) =
                    Real.pi + Real.arctan (z.2 / z.1) := by linarith
                rw [h_eq_ang]
              · rfl
            · have hy_neg : z₀.2 < 0 := by
                have hx0 : z₀.1 = 0 := by linarith
                have hy_le : z₀.2 ≤ 0 := by linarith
                rcases lt_or_eq_of_le hy_le with hlt | hy0
                · exact hlt
                · exfalso; apply hz_nz; rw [hx0, hy0]; norm_num
              have h_ang_loc : ContDiffAt ℝ (⊤ : ℕ∞)
                  (fun z : ℝ × ℝ => -(Real.pi / 2) - Real.arctan (z.1 / z.2)) z₀ :=
                contDiffAt_const.sub (Real.contDiff_arctan.contDiffAt.comp z₀
                  (contDiffAt_fst.div contDiffAt_snd (ne_of_lt hy_neg)))
              refine (hF_shear_sm.contDiffAt.comp z₀ (h_rad_sm.prodMk h_ang_loc)).congr_of_eventuallyEq ?_
              filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hy_neg] with z hz
              have hz' : z.2 < 0 := hz
              have h_not_ypos : ¬ (0 < z.2) := by linarith
              dsimp [S_pol, polarAngle]
              split_ifs with hx1 hx2
              · have h_inv := Real.arctan_inv_of_neg (div_neg_of_pos_of_neg hx1 hz')
                rw [inv_div] at h_inv
                rw [h_inv]
              · have h_inv := Real.arctan_inv_of_pos (div_pos_of_neg_of_neg hx2 hz')
                rw [inv_div] at h_inv
                have h_jump : Real.pi + Real.arctan (z.2 / z.1) =
                    (-(Real.pi / 2) - Real.arctan (z.1 / z.2)) + P := by
                  dsimp [P]; linarith
                rw [h_jump]
                exact hF_shear_per (polarRadius z) _
              · rfl
    have hS_pol_norm : ∀ z : ℝ × ℝ, (S_pol z).1 ^ 2 + (S_pol z).2 ^ 2 = z.1 ^ 2 + z.2 ^ 2 := by
      intro z
      dsimp [S_pol, F_shear]
      have h_cs := Real.cos_sq_add_sin_sq
        (polarAngle z + β_rad ((polarRadius z) ^ 2) * α (polarAngle z))
      calc (polarRadius z * Real.cos _) ^ 2 + (polarRadius z * Real.sin _) ^ 2
          = (polarRadius z) ^ 2 * (Real.cos _ ^ 2 + Real.sin _ ^ 2) := by ring
        _ = (polarRadius z) ^ 2 * 1 := by rw [h_cs]
        _ = z.1 ^ 2 + z.2 ^ 2 := by rw [mul_one]; exact Real.sq_sqrt (by positivity)
    have h_cs_eq_iff : ∀ θ₁ θ₂ : ℝ,
        Real.cos θ₁ = Real.cos θ₂ → Real.sin θ₁ = Real.sin θ₂ →
        ∃ k : ℤ, θ₁ - θ₂ = (k : ℝ) * P := by
      intro θ₁ θ₂ hc hs
      have hexp : Complex.exp ((θ₁ : ℂ) * Complex.I) = Complex.exp ((θ₂ : ℂ) * Complex.I) := by
        rw [Complex.exp_mul_I, Complex.exp_mul_I,
            ← Complex.ofReal_cos, ← Complex.ofReal_sin,
            ← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hs]
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
      have hk' : ((θ₁ : ℂ) - (θ₂ : ℂ) - (k : ℂ) * (2 * ↑Real.pi)) * Complex.I = 0 := by
        linear_combination hk
      have hk'' : (θ₁ : ℂ) - (θ₂ : ℂ) - (k : ℂ) * (2 * ↑Real.pi) = 0 :=
        (mul_eq_zero.mp hk').resolve_right Complex.I_ne_zero
      refine ⟨k, ?_⟩
      have h_re := congrArg Complex.re hk''
      simp at h_re
      dsimp [P]
      linarith
    have hS_pol_polar : ∀ (r θ : ℝ), 0 < r → S_pol (r * Real.cos θ, r * Real.sin θ) = F_shear (r, θ) := by
      intro r θ hr
      let z := (r * Real.cos θ, r * Real.sin θ)
      have h_rad : polarRadius z = r := by
        dsimp [polarRadius, z]
        have h_sq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
          calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
              = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
            _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
        rw [h_sq, Real.sqrt_sq hr.le]
      have h_rec := h_polar_rec z
      rw [h_rad] at h_rec
      have hc : Real.cos (polarAngle z) = Real.cos θ :=
        mul_left_cancel₀ (ne_of_gt hr) (congrArg Prod.fst h_rec)
      have hs : Real.sin (polarAngle z) = Real.sin θ :=
        mul_left_cancel₀ (ne_of_gt hr) (congrArg Prod.snd h_rec)
      obtain ⟨k, hk⟩ := h_cs_eq_iff (polarAngle z) θ hc hs
      have h_ang : polarAngle z = θ + (k : ℝ) * P := by linarith
      dsimp [S_pol]
      rw [h_rad, h_ang]
      have hper_r : Function.Periodic (fun x => F_shear (r, x)) P := fun x => hF_shear_per r x
      exact hper_r.int_mul k θ
    have h_psi_mono : ∀ r : ℝ,
        StrictMono (fun θ => θ + β_rad (r ^ 2) * α θ) ∧
        ∀ θ : ℝ, 0 < (1 - β_rad (r ^ 2)) + β_rad (r ^ 2) * deriv σ₀ θ := by
      intro r
      let b := β_rad (r ^ 2)
      have hb : b ∈ Set.Icc (0 : ℝ) 1 := hβ_rad_mem (r ^ 2)
      have h_pos : ∀ θ : ℝ, 0 < (1 - b) + b * deriv σ₀ θ := by
        intro θ
        have hd := hσ₀_deriv θ
        rcases eq_or_lt_of_le hb.2 with hb1 | hb_lt
        · rw [hb1]; linarith
        · have : 0 ≤ b * deriv σ₀ θ := mul_nonneg hb.1 (le_of_lt hd)
          linarith
      refine ⟨strictMono_of_deriv_pos ?_, h_pos⟩
      intro θ
      have hd_α : HasDerivAt α (deriv σ₀ θ - 1) θ :=
        ((hσ₀_sm.differentiable (by simp) θ).hasDerivAt).sub (hasDerivAt_id θ)
      have hd_psi : HasDerivAt (fun u => u + b * α u) (1 + b * (deriv σ₀ θ - 1)) θ :=
        (hasDerivAt_id θ).add (hd_α.const_mul b)
      rw [hd_psi.deriv]
      linarith [h_pos θ]
    have hS_pol_inj : Function.Injective S_pol := by
      intro z₁ z₂ heq
      have h_nsq : z₁.1 ^ 2 + z₁.2 ^ 2 = z₂.1 ^ 2 + z₂.2 ^ 2 := by
        rw [← hS_pol_norm z₁, heq, hS_pol_norm z₂]
      by_cases hr0 : z₁.1 ^ 2 + z₁.2 ^ 2 = 0
      · have hr0' : z₂.1 ^ 2 + z₂.2 ^ 2 = 0 := h_nsq.symm.trans hr0
        have hx₁ : z₁.1 = 0 := by nlinarith [sq_nonneg z₁.1, sq_nonneg z₁.2]
        have hy₁ : z₁.2 = 0 := by nlinarith [sq_nonneg z₁.1, sq_nonneg z₁.2]
        have hx₂ : z₂.1 = 0 := by nlinarith [sq_nonneg z₂.1, sq_nonneg z₂.2]
        have hy₂ : z₂.2 = 0 := by nlinarith [sq_nonneg z₂.1, sq_nonneg z₂.2]
        exact Prod.ext (hx₁.trans hx₂.symm) (hy₁.trans hy₂.symm)
      · have hr_pos : 0 < polarRadius z₁ :=
          Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hr0))
        have hr_eq : polarRadius z₂ = polarRadius z₁ := by
          dsimp [polarRadius]; rw [h_nsq]
        let r := polarRadius z₁
        let θ₁ := polarAngle z₁
        let θ₂ := polarAngle z₂
        have hz₁_eq : z₁ = (r * Real.cos θ₁, r * Real.sin θ₁) := (h_polar_rec z₁).symm
        have hz₂_eq : z₂ = (r * Real.cos θ₂, r * Real.sin θ₂) := by
          have := (h_polar_rec z₂).symm
          rwa [hr_eq] at this
        have hF_eq : F_shear (r, θ₁) = F_shear (r, θ₂) := by
          calc F_shear (r, θ₁) = S_pol z₁ := rfl
            _ = S_pol z₂ := heq
            _ = F_shear (r, θ₂) := by dsimp [S_pol]; rw [hr_eq]
        let ψ := fun θ => θ + β_rad (r ^ 2) * α θ
        have hc : Real.cos (ψ θ₁) = Real.cos (ψ θ₂) :=
          mul_left_cancel₀ (ne_of_gt hr_pos) (congrArg Prod.fst hF_eq)
        have hs : Real.sin (ψ θ₁) = Real.sin (ψ θ₂) :=
          mul_left_cancel₀ (ne_of_gt hr_pos) (congrArg Prod.snd hF_eq)
        obtain ⟨k, hk⟩ := h_cs_eq_iff (ψ θ₁) (ψ θ₂) hc hs
        have hψ_shift : ψ (θ₂ + (k : ℝ) * P) = ψ θ₁ := by
          dsimp [ψ]
          rw [hα_per.int_mul k θ₂]
          linarith
        have hθ_eq : θ₂ + (k : ℝ) * P = θ₁ := (h_psi_mono r).1.injective hψ_shift
        have h_per_cos : Function.Periodic Real.cos P := Real.cos_periodic
        have h_per_sin : Function.Periodic Real.sin P := Real.sin_periodic
        rw [hz₁_eq, hz₂_eq, ← hθ_eq, h_per_cos.int_mul k θ₂, h_per_sin.int_mul k θ₂]
    have hS_pol_bij_fderiv : ∀ z : ℝ × ℝ, Function.Bijective (fderiv ℝ S_pol z) := by
      let Φ_pol : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 * Real.cos p.2, p.1 * Real.sin p.2)
      have hΦ_pol_sm : ContDiff ℝ (⊤ : ℕ∞) Φ_pol :=
        (contDiff_fst.mul (Real.contDiff_cos.comp contDiff_snd)).prodMk
          (contDiff_fst.mul (Real.contDiff_sin.comp contDiff_snd))
      have hΦ_pol_bij : ∀ (r θ : ℝ), 0 < r → Function.Bijective (fderiv ℝ Φ_pol (r, θ)) := by
        intro r θ hr
        let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
          ((Real.cos θ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (r * (-Real.sin θ)) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
          ((Real.sin θ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (r * Real.cos θ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
        have hd1 : HasFDerivAt (fun p : ℝ × ℝ => p.1 * Real.cos p.2)
            ((Real.cos θ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
             (r * (-Real.sin θ)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (r, θ) := by
          have hc := (Real.hasDerivAt_cos θ).hasFDerivAt.comp (r, θ)
            (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
          have hm := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.mul hc
          exact hm.congr_fderiv (ContinuousLinearMap.ext fun ⟨u, v⟩ => by simp; ring)
        have hd2 : HasFDerivAt (fun p : ℝ × ℝ => p.1 * Real.sin p.2)
            ((Real.sin θ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
             (r * Real.cos θ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (r, θ) := by
          have hs := (Real.hasDerivAt_sin θ).hasFDerivAt.comp (r, θ)
            (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
          have hm := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.mul hs
          exact hm.congr_fderiv (ContinuousLinearMap.ext fun ⟨u, v⟩ => by simp; ring)
        have hd_pol : HasFDerivAt Φ_pol L (r, θ) := hd1.prodMk hd2
        rw [hd_pol.fderiv]
        let Linv : ℝ × ℝ → ℝ × ℝ := fun w =>
          (w.1 * Real.cos θ + w.2 * Real.sin θ,
           (-w.1 * Real.sin θ + w.2 * Real.cos θ) / r)
        have hr_ne : r ≠ 0 := ne_of_gt hr
        have h_cs := Real.cos_sq_add_sin_sq θ
        have hL_eval : ∀ u v : ℝ, L (u, v) =
            (Real.cos θ * u - r * Real.sin θ * v, Real.sin θ * u + r * Real.cos θ * v) := by
          intro u v
          ext
          · simp [L]; ring
          · simp [L]
        have hL_left : ∀ p : ℝ × ℝ, Linv (L p) = p := by
          rintro ⟨u, v⟩
          rw [hL_eval u v]
          dsimp [Linv]
          ext
          · linear_combination u * h_cs
          · field_simp; linear_combination v * r * h_cs
        have hL_right : ∀ w : ℝ × ℝ, L (Linv w) = w := by
          rintro ⟨x, y⟩
          dsimp [Linv]
          rw [hL_eval]
          ext
          · field_simp; linear_combination x * h_cs
          · field_simp; linear_combination y * h_cs
        exact ⟨fun p₁ p₂ h => by rw [← hL_left p₁, h, hL_left p₂],
               fun w => ⟨Linv w, hL_right w⟩⟩
      let G_pol : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, p.2 + β_rad (p.1 ^ 2) * α p.2)
      have hG_pol_bij : ∀ p : ℝ × ℝ, Function.Bijective (fderiv ℝ G_pol p) := by
        rintro ⟨r, θ⟩
        let g_r : ℝ → ℝ := fun u => β_rad (u ^ 2)
        have hg_r_sm : ContDiff ℝ (⊤ : ℕ∞) g_r := hβ_rad_sm.comp (contDiff_id.pow 2)
        have hd_gr := (hg_r_sm.differentiable (by simp) r).hasDerivAt.hasFDerivAt.comp (r, θ)
          (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
        have h1_α : HasDerivAt α (deriv σ₀ θ - 1) θ :=
          ((hσ₀_sm.differentiable (by simp) θ).hasDerivAt).sub (hasDerivAt_id θ)
        have hd_α := h1_α.hasFDerivAt.comp (r, θ) (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
        let c_r := deriv g_r r * α θ
        let c_θ := (1 - β_rad (r ^ 2)) + β_rad (r ^ 2) * deriv σ₀ θ
        have hc_θ_pos : 0 < c_θ := (h_psi_mono r).2 θ
        have hc_θ_ne : c_θ ≠ 0 := ne_of_gt hc_θ_pos
        let LG : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (c_r • ContinuousLinearMap.fst ℝ ℝ ℝ + c_θ • ContinuousLinearMap.snd ℝ ℝ ℝ)
        have hd_snd : HasFDerivAt (fun p : ℝ × ℝ => p.2 + β_rad (p.1 ^ 2) * α p.2)
            (c_r • ContinuousLinearMap.fst ℝ ℝ ℝ + c_θ • ContinuousLinearMap.snd ℝ ℝ ℝ) (r, θ) := by
          have hm := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.add (hd_gr.mul hd_α)
          exact hm.congr_fderiv (ContinuousLinearMap.ext fun ⟨u, v⟩ => by simp [g_r, c_r, c_θ]; ring)
        have hd_G : HasFDerivAt G_pol LG (r, θ) :=
          (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.prodMk hd_snd
        rw [hd_G.fderiv]
        let LG_inv : ℝ × ℝ → ℝ × ℝ := fun w => (w.1, (w.2 - c_r * w.1) / c_θ)
        have hLG_eval : ∀ u v : ℝ, LG (u, v) = (u, c_r * u + c_θ * v) := by
          intro u v
          ext <;> simp [LG]
        have hLG_left : ∀ q : ℝ × ℝ, LG_inv (LG q) = q := by
          rintro ⟨u, v⟩
          rw [hLG_eval]
          dsimp [LG_inv]
          ext
          · rfl
          · field_simp; ring
        have hLG_right : ∀ w : ℝ × ℝ, LG (LG_inv w) = w := by
          rintro ⟨x, y⟩
          dsimp [LG_inv]
          rw [hLG_eval]
          ext
          · rfl
          · field_simp; ring
        exact ⟨fun q₁ q₂ h => by rw [← hLG_left q₁, h, hLG_left q₂],
               fun w => ⟨LG_inv w, hLG_right w⟩⟩
      intro z
      by_cases hz_lt : z.1 ^ 2 + z.2 ^ 2 < 1 / 4
      · have h_open : IsOpen {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 < 1 / 4} :=
          isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
        have h_ev : S_pol =ᶠ[nhds z] id := by
          filter_upwards [h_open.mem_nhds hz_lt] with w hw
          exact hS_pol_id_near w hw
        rw [h_ev.fderiv_eq, fderiv_id]
        exact Function.bijective_id
      · have hr₀_pos : 0 < polarRadius z :=
          Real.sqrt_pos.mpr (by linarith)
        let r₀ := polarRadius z
        let θ₀ := polarAngle z
        have hz_pol : Φ_pol (r₀, θ₀) = z := h_polar_rec z
        have h_ev : (S_pol ∘ Φ_pol) =ᶠ[nhds (r₀, θ₀)] (Φ_pol ∘ G_pol) := by
          filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hr₀_pos] with p hp
          exact hS_pol_polar p.1 p.2 hp
        have hG_sm : ContDiff ℝ (⊤ : ℕ∞) G_pol := contDiff_fst.prodMk h_ang_sm
        have hc_lhs : fderiv ℝ (S_pol ∘ Φ_pol) (r₀, θ₀) =
            (fderiv ℝ S_pol z).comp (fderiv ℝ Φ_pol (r₀, θ₀)) := by
          rw [← hz_pol]
          exact fderiv_comp (r₀, θ₀) (hS_pol_sm.differentiable (by simp) _)
            (hΦ_pol_sm.differentiable (by simp) _)
        have hc_rhs : fderiv ℝ (Φ_pol ∘ G_pol) (r₀, θ₀) =
            (fderiv ℝ Φ_pol (G_pol (r₀, θ₀))).comp (fderiv ℝ G_pol (r₀, θ₀)) :=
          fderiv_comp (r₀, θ₀) (hΦ_pol_sm.differentiable (by simp) _)
            (hG_sm.differentiable (by simp) _)
        have h_eq_clm : (fderiv ℝ S_pol z).comp (fderiv ℝ Φ_pol (r₀, θ₀)) =
            (fderiv ℝ Φ_pol (G_pol (r₀, θ₀))).comp (fderiv ℝ G_pol (r₀, θ₀)) :=
          hc_lhs.symm.trans (h_ev.fderiv_eq.trans hc_rhs)
        have hb₂ := hΦ_pol_bij r₀ θ₀ hr₀_pos
        have hb₃ := hΦ_pol_bij r₀ (G_pol (r₀, θ₀)).2 hr₀_pos
        have hb₄ := hG_pol_bij (r₀, θ₀)
        have hb_rhs : Function.Bijective
            ((fderiv ℝ Φ_pol (G_pol (r₀, θ₀))).comp (fderiv ℝ G_pol (r₀, θ₀))) :=
          hb₃.comp hb₄
        refine ⟨fun u₁ u₂ hu => ?_, fun w => ?_⟩
        · obtain ⟨x₁, rfl⟩ := hb₂.2 u₁
          obtain ⟨x₂, rfl⟩ := hb₂.2 u₂
          have h_app : (fderiv ℝ S_pol z).comp (fderiv ℝ Φ_pol (r₀, θ₀)) x₁ =
              (fderiv ℝ S_pol z).comp (fderiv ℝ Φ_pol (r₀, θ₀)) x₂ := hu
          rw [h_eq_clm] at h_app
          rw [hb_rhs.1 h_app]
        · obtain ⟨x, hx⟩ := hb_rhs.2 w
          refine ⟨fderiv ℝ Φ_pol (r₀, θ₀) x, ?_⟩
          change (fderiv ℝ S_pol z).comp (fderiv ℝ Φ_pol (r₀, θ₀)) x = w
          rw [h_eq_clm]
          exact hx
    let τ' : ℝ × (ℝ × ℝ) → R3 := fun p => τ (σ₀ p.1, p.2)
    let S_hdl : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) := fun p => (S_pol p.1, p.2)
    let f₂' : (ℝ × ℝ) × (ℝ × ℝ) → R3 × ℝ := fun p => f₂ (S_hdl p)
    have hS_sm : ContDiff ℝ (⊤ : ℕ∞) S_hdl :=
      (hS_pol_sm.comp contDiff_fst).prodMk contDiff_snd
    have hS_maps : ∀ p ∈ handle2, S_hdl p ∈ handle2 := by
      rintro ⟨z, w⟩ ⟨hz, hw⟩
      have hz' : z.1 ^ 2 + z.2 ^ 2 < 2 ^ 2 := hz
      refine ⟨?_, hw⟩
      show (S_pol z).1 ^ 2 + (S_pol z).2 ^ 2 < 2 ^ 2
      rw [hS_pol_norm z]
      exact hz'
    have hτ'_sub : τ' '' Set.prod Set.univ (openDisk2 1) ⊆
        τ '' Set.prod Set.univ (openDisk2 1) := by
      rintro _ ⟨⟨θ, w⟩, ⟨_, hw⟩, rfl⟩
      exact ⟨(σ₀ θ, w), ⟨trivial, hw⟩, rfl⟩
    have hf₂'_sub : f₂' '' handle2 ⊆ f₂ '' handle2 := by
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨S_hdl p, hS_maps p hp, rfl⟩
    refine ⟨τ', f₂', ?_, hτ'_sub, hf₂'_sub⟩
    refine ⟨?_, Disjoint.mono_left hτ'_sub hTor, hf₀, ?_, ?_, ?_⟩
    · have hσ₀_mono : StrictMono σ₀ := strictMono_of_deriv_pos hσ₀_deriv
      refine ⟨hτ_sm.comp ((hσ₀_sm.comp contDiff_fst).prodMk contDiff_snd), ?_, ?_, ?_, ?_, ?_⟩
      · intro θ w
        dsimp [τ']
        rw [hσ₀_per θ, hτ_per]
      · intro θ
        dsimp [τ']
        rw [hτ_core, hσ₀_curve]
      · rintro ⟨θ₁, w₁⟩ ⟨hθ₁, hw₁⟩ ⟨θ₂, w₂⟩ ⟨hθ₂, hw₂⟩ heq
        let k₁ := Int.floor (σ₀ θ₁ / P)
        let k₂ := Int.floor (σ₀ θ₂ / P)
        have hper_w1 : Function.Periodic (fun x => τ (x, w₁)) P := fun x => hτ_per x w₁
        have hper_w2 : Function.Periodic (fun x => τ (x, w₂)) P := fun x => hτ_per x w₂
        have heq_mod : τ (σ₀ θ₁ - (k₁ : ℝ) * P, w₁) = τ (σ₀ θ₂ - (k₂ : ℝ) * P, w₂) := by
          rw [hper_w1.sub_int_mul_eq, hper_w2.sub_int_mul_eq]
          exact heq
        have hinj := @hτ_inj (σ₀ θ₁ - (k₁ : ℝ) * P, w₁) ⟨h_modP (σ₀ θ₁), hw₁⟩
          (σ₀ θ₂ - (k₂ : ℝ) * P, w₂) ⟨h_modP (σ₀ θ₂), hw₂⟩ heq_mod
        have hw_eq : w₁ = w₂ := congrArg Prod.snd hinj
        have h_diff_σ : σ₀ θ₁ - σ₀ θ₂ = ((k₁ - k₂ : ℤ) : ℝ) * P := by
          have h1 := congrArg Prod.fst hinj
          push_cast
          linarith
        have h_lt_hi : σ₀ θ₁ - σ₀ θ₂ < P := by
          have h1 : σ₀ θ₁ < σ₀ P := hσ₀_mono hθ₁.2
          have h2 : σ₀ 0 ≤ σ₀ θ₂ := hσ₀_mono.monotone hθ₂.1
          have hP_eq : σ₀ P = σ₀ 0 + P := by simpa [P] using hσ₀_per 0
          linarith
        have h_gt_lo : -P < σ₀ θ₁ - σ₀ θ₂ := by
          have h1 : σ₀ 0 ≤ σ₀ θ₁ := hσ₀_mono.monotone hθ₁.1
          have h2 : σ₀ θ₂ < σ₀ P := hσ₀_mono hθ₂.2
          have hP_eq : σ₀ P = σ₀ 0 + P := by simpa [P] using hσ₀_per 0
          linarith
        have hk_zero : k₁ - k₂ = 0 := by
          by_contra h_nz
          rcases lt_or_gt_of_ne h_nz with h_neg | h_pos
          · have h_le : ((k₁ - k₂ : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (show k₁ - k₂ ≤ -1 by omega)
            nlinarith
          · have h_ge : (1 : ℝ) ≤ ((k₁ - k₂ : ℤ) : ℝ) := by exact_mod_cast (show 1 ≤ k₁ - k₂ by omega)
            nlinarith
        have hσ_eq : σ₀ θ₁ = σ₀ θ₂ := by
          rw [hk_zero, Int.cast_zero, zero_mul] at h_diff_σ
          linarith
        exact Prod.ext (hσ₀_mono.injective hσ_eq) hw_eq
      · intro θ w hw
        let L_in : ℝ × (ℝ × ℝ) →L[ℝ] ℝ × (ℝ × ℝ) :=
          ((deriv σ₀ θ) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
        have hd_inner : HasFDerivAt (fun p : ℝ × (ℝ × ℝ) => (σ₀ p.1, p.2)) L_in (θ, w) := by
          have h1 := (hσ₀_sm.differentiable (by simp) θ).hasDerivAt.hasFDerivAt.comp (θ, w)
            (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt
          have h1' : HasFDerivAt (fun p : ℝ × (ℝ × ℝ) => σ₀ p.1)
              ((deriv σ₀ θ) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) (θ, w) :=
            h1.congr_fderiv (ContinuousLinearMap.ext fun ⟨u, v⟩ => by simp [mul_comm])
          exact h1'.prodMk (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt
        have hc_τ' : HasFDerivAt τ' ((fderiv ℝ τ (σ₀ θ, w)).comp L_in) (θ, w) :=
          (hτ_sm.differentiable (by simp) (σ₀ θ, w)).hasFDerivAt.comp (θ, w) hd_inner
        dsimp only
        change 0 < det3Vec (fderiv ℝ τ' (θ, w) (1, (0, 0)))
          (fderiv ℝ τ' (θ, w) (0, (1, 0))) (fderiv ℝ τ' (θ, w) (0, (0, 1)))
        rw [hc_τ'.fderiv]
        let L' := fderiv ℝ τ (σ₀ θ, w)
        have hv1 : (L'.comp L_in) (1, (0, 0)) = (deriv σ₀ θ) • L' (1, (0, 0)) := by
          change L' (deriv σ₀ θ * 1, (0, 0)) = (deriv σ₀ θ) • L' (1, (0, 0))
          rw [mul_one, show (deriv σ₀ θ, ((0 : ℝ), (0 : ℝ))) = (deriv σ₀ θ) • (1, (0, 0)) by
            ext <;> simp, map_smul]
        have hv2 : (L'.comp L_in) (0, (1, 0)) = L' (0, (1, 0)) := by
          change L' (deriv σ₀ θ * 0, (1, 0)) = L' (0, (1, 0))
          rw [mul_zero]
        have hv3 : (L'.comp L_in) (0, (0, 1)) = L' (0, (0, 1)) := by
          change L' (deriv σ₀ θ * 0, (0, 1)) = L' (0, (0, 1))
          rw [mul_zero]
        rw [hv1, hv2, hv3]
        have h_scale : ∀ (c : ℝ) (a b d : R3), det3Vec (c • a) b d = c * det3Vec a b d := by
          intro c a b d
          simp only [det3Vec, PiLp.smul_apply, smul_eq_mul]
          ring
        rw [h_scale]
        exact mul_pos (hσ₀_deriv θ) (hτ_det (σ₀ θ) w hw)
      · let β_J : ℝ → R3 := fun t => τ (t, (1 / 2, 0))
        have hβ_sm : ContDiff ℝ (⊤ : ℕ∞) β_J :=
          hτ_sm.comp (contDiff_id.prodMk contDiff_const)
        have hβ_per : Function.Periodic β_J P := fun t => hτ_per t (1 / 2, 0)
        have hJ_per : Function.Periodic J.curve P := J.periodic
        have hJ'_sm : ContDiff ℝ (⊤ : ℕ∞) (deriv J.curve) := h_smooth_deriv J.curve J.smooth
        have hβ'_sm : ContDiff ℝ (⊤ : ℕ∞) (deriv β_J) := h_smooth_deriv β_J hβ_sm
        have hJ'_per : Function.Periodic (deriv J.curve) P := h_per_deriv J.curve J.periodic
        have hβ'_per : Function.Periodic (deriv β_J) P := h_per_deriv β_J hβ_per
        have h_ne_all : ∀ s t : ℝ, J.curve s ≠ β_J t :=
          h_tube_ne ⟨hτ_sm, hτ_per, hτ_core, hτ_inj, hτ_det, hτ_lk⟩
        have h_ker_pkg : ∃ ker : ℝ → ℝ → ℝ,
            (∀ s t : ℝ, ker s t =
              det3Vec (deriv J.curve s) (deriv β_J t) (J.curve s - β_J t) /
                ‖J.curve s - β_J t‖ ^ 3) ∧
            Continuous (Function.uncurry ker) ∧
            (∀ s t : ℝ, ker (s + P) t = ker s t) ∧
            (∀ s t : ℝ, ker s (t + P) = ker s t) := by
          refine ⟨fun s t =>
            det3Vec (deriv J.curve s) (deriv β_J t) (J.curve s - β_J t) /
              ‖J.curve s - β_J t‖ ^ 3,
            fun _ _ => rfl, ?_, ?_, ?_⟩
          · have hc3 : ∀ (f : ℝ × ℝ → R3) (i : Fin 3),
                Continuous f → Continuous (fun p => f p i) :=
              fun f i hf => (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp hf
            have h1 : Continuous (fun p : ℝ × ℝ => deriv J.curve p.1) :=
              hJ'_sm.continuous.comp continuous_fst
            have h2 : Continuous (fun p : ℝ × ℝ => deriv β_J p.2) :=
              hβ'_sm.continuous.comp continuous_snd
            have h3 : Continuous (fun p : ℝ × ℝ => J.curve p.1 - β_J p.2) :=
              (J.smooth.continuous.comp continuous_fst).sub (hβ_sm.continuous.comp continuous_snd)
            have h_num : Continuous (fun p : ℝ × ℝ =>
                det3Vec (deriv J.curve p.1) (deriv β_J p.2) (J.curve p.1 - β_J p.2)) :=
              (((hc3 _ 0 h1).mul (((hc3 _ 1 h2).mul (hc3 _ 2 h3)).sub
                  ((hc3 _ 2 h2).mul (hc3 _ 1 h3)))).sub
                ((hc3 _ 1 h1).mul (((hc3 _ 0 h2).mul (hc3 _ 2 h3)).sub
                  ((hc3 _ 2 h2).mul (hc3 _ 0 h3))))).add
                ((hc3 _ 2 h1).mul (((hc3 _ 0 h2).mul (hc3 _ 1 h3)).sub
                  ((hc3 _ 1 h2).mul (hc3 _ 0 h3))))
            have h_den : Continuous (fun p : ℝ × ℝ => ‖J.curve p.1 - β_J p.2‖ ^ 3) :=
              h3.norm.pow 3
            exact h_num.div h_den (fun p => pow_ne_zero 3 (norm_ne_zero_iff.mpr
              (sub_ne_zero.mpr (h_ne_all p.1 p.2))))
          · intro s t
            dsimp only
            rw [hJ'_per s, hJ_per s]
          · intro s t
            dsimp only
            rw [hβ'_per t, hβ_per t]
        obtain ⟨ker, hker_def, hker_cont, hker_per1, hker_per2⟩ := h_ker_pkg
        have hK_deriv_eq : ∀ s : ℝ, deriv K.curve s = (deriv σ₀ s) • deriv J.curve (σ₀ s) := by
          intro s
          have h_eq_fn : K.curve = fun u => J.curve (σ₀ u) := funext fun u => (hσ₀_curve u).symm
          rw [h_eq_fn]
          exact (((J.smooth.differentiable (by simp) (σ₀ s)).hasDerivAt).scomp s
            ((hσ₀_sm.differentiable (by simp) s).hasDerivAt)).deriv
        have hβK_deriv_eq : ∀ t : ℝ,
            deriv (fun θ => τ' (θ, (1 / 2, 0))) t = (deriv σ₀ t) • deriv β_J (σ₀ t) := by
          intro t
          exact (((hβ_sm.differentiable (by simp) (σ₀ t)).hasDerivAt).scomp t
            ((hσ₀_sm.differentiable (by simp) t).hasDerivAt)).deriv
        have hσ₀_hd : ∀ x : ℝ, HasDerivAt σ₀ (deriv σ₀ x) x :=
          fun x => (hσ₀_sm.differentiable (by simp) x).hasDerivAt
        have hσ₀'_cont : Continuous (deriv σ₀) := (h_smooth_deriv σ₀ hσ₀_sm).continuous
        have hσ₀_P : σ₀ P = σ₀ 0 + P := by simpa [P] using hσ₀_per 0
        have h_ig : ∀ s t : ℝ,
            det3Vec (deriv K.curve s) (deriv (fun θ => τ' (θ, (1 / 2, 0))) t)
              (K.curve s - τ' (t, (1 / 2, 0))) / ‖K.curve s - τ' (t, (1 / 2, 0))‖ ^ 3 =
            deriv σ₀ s * (ker (σ₀ s) (σ₀ t) * deriv σ₀ t) := by
          intro s t
          rw [hK_deriv_eq s, hβK_deriv_eq t, ← hσ₀_curve s]
          change det3Vec ((deriv σ₀ s) • deriv J.curve (σ₀ s))
            ((deriv σ₀ t) • deriv β_J (σ₀ t)) (J.curve (σ₀ s) - β_J (σ₀ t)) /
              ‖J.curve (σ₀ s) - β_J (σ₀ t)‖ ^ 3 = _
          rw [hker_def]
          have h_smul2 : ∀ (a b : ℝ) (u v w : R3),
              det3Vec (a • u) (b • v) w = a * b * det3Vec u v w := by
            intro a b u v w
            simp only [det3Vec, PiLp.smul_apply, smul_eq_mul]
            ring
          rw [h_smul2]
          ring
        let I₁ : ℝ → ℝ := fun x => ∫ y in (0 : ℝ)..P, ker x y
        have hI₁_cont : Continuous I₁ :=
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hker_cont 0 P
        have hI₁_per : Function.Periodic I₁ P := by
          intro x
          dsimp [I₁]
          simp_rw [hker_per1 x]
        have h_inner_eq : ∀ s : ℝ,
            intervalIntegral
              (fun t => det3Vec (deriv K.curve s) (deriv (fun θ => τ' (θ, (1 / 2, 0))) t)
                (K.curve s - τ' (t, (1 / 2, 0))) / ‖K.curve s - τ' (t, (1 / 2, 0))‖ ^ 3)
              0 (2 * Real.pi) MeasureTheory.volume =
            I₁ (σ₀ s) * deriv σ₀ s := by
          intro s
          change (∫ t in (0 : ℝ)..P, _) = I₁ (σ₀ s) * deriv σ₀ s
          simp_rw [h_ig s]
          rw [intervalIntegral.integral_const_mul]
          have h_sub := intervalIntegral.integral_comp_mul_deriv
            (a := 0) (b := P) (f := σ₀) (f' := deriv σ₀) (g := fun y => ker (σ₀ s) y)
            (fun t _ => hσ₀_hd t) hσ₀'_cont.continuousOn
            (hker_cont.comp (continuous_const.prodMk continuous_id))
          dsimp [Function.comp] at h_sub
          rw [h_sub, hσ₀_P]
          have h_per_y : Function.Periodic (fun y => ker (σ₀ s) y) P := hker_per2 (σ₀ s)
          rw [h_per_y.intervalIntegral_add_eq (σ₀ 0) 0, zero_add]
          exact mul_comm _ _
        rw [← hτ_lk]
        unfold gaussLinking
        congr 1
        simp_rw [h_inner_eq]
        change (∫ s in (0 : ℝ)..P, I₁ (σ₀ s) * deriv σ₀ s) =
          ∫ s in (0 : ℝ)..P, ∫ t in (0 : ℝ)..P, _
        have h_outer := intervalIntegral.integral_comp_mul_deriv
          (a := 0) (b := P) (f := σ₀) (f' := deriv σ₀) (g := I₁)
          (fun s _ => hσ₀_hd s) hσ₀'_cont.continuousOn hI₁_cont
        dsimp [Function.comp] at h_outer
        rw [h_outer, hσ₀_P, hI₁_per.intervalIntegral_add_eq (σ₀ 0) 0, zero_add]
        congr 1
        funext x
        dsimp [I₁]
        congr 1
        funext y
        exact hker_def x y
    · refine ⟨hf₂.1.comp hS_sm.contDiffOn hS_maps, ?_, ?_⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        have hS_eq : (S_pol p₁.1, p₁.2) = (S_pol p₂.1, p₂.2) :=
          hf₂.2.1 (hS_maps p₁ hp₁) (hS_maps p₂ hp₂) heq
        exact Prod.ext (hS_pol_inj (Prod.ext_iff.mp hS_eq).1) (Prod.ext_iff.mp hS_eq).2
      · intro p hp
        obtain ⟨hd₂, hbij₂⟩ := hf₂.2.2 (S_hdl p) (hS_maps p hp)
        have hdS : HasFDerivAt S_hdl
            (((fderiv ℝ S_pol p.1).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))).prod
              (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))) p :=
          (((hS_pol_sm.differentiable (by simp) p.1).hasFDerivAt.comp p
            (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)).hasFDerivAt).prodMk
            (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)).hasFDerivAt)
        refine ⟨hd₂.comp p hdS.differentiableAt, ?_⟩
        change Function.Bijective (fderiv ℝ (f₂ ∘ S_hdl) p)
        rw [fderiv_comp p hd₂ hdS.differentiableAt, hdS.fderiv]
        refine hbij₂.comp ⟨?_, ?_⟩
        · rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ heq
          have heq' : (fderiv ℝ S_pol p.1 u₁, v₁) = (fderiv ℝ S_pol p.1 u₂, v₂) := heq
          exact Prod.ext ((hS_pol_bij_fderiv p.1).1 (Prod.ext_iff.mp heq').1)
            (Prod.ext_iff.mp heq').2
        · rintro ⟨w₁, w₂⟩
          obtain ⟨u, hu⟩ := (hS_pol_bij_fderiv p.1).2 w₁
          exact ⟨(u, w₂), Prod.ext hu rfl⟩
    · intro θ r ⟨hr1, hr2⟩ w hw
      have hr_pos : 0 < r := by linarith
      have hr2_ge : 1 / 2 ≤ r ^ 2 := by nlinarith
      change f₂ ((S_pol (r * Real.cos θ, r * Real.sin θ)), w) = f₀ (τ (σ₀ θ, w), 1 - r)
      rw [hS_pol_polar r θ hr_pos]
      dsimp [F_shear, α]
      rw [hβ_rad_one (r ^ 2) hr2_ge]
      have h_ang : θ + 1 * (σ₀ θ - θ) = σ₀ θ := by ring
      rw [h_ang]
      exact hOv (σ₀ θ) r ⟨hr1, hr2⟩ w hw
    · intro q hq p hp hfp
      have h_gt := hQuot q hq (S_hdl p) (hS_maps p hp) hfp
      change 1 < (S_pol p.1).1 ^ 2 + (S_pol p.1).2 ^ 2 at h_gt
      rwa [hS_pol_norm p.1] at h_gt
  have h_any_reparam : ∀ (J K : Knot) (m : ℤ) (τ : ℝ × (ℝ × ℝ) → R3)
      (f₀' : R3 × ℝ → R3 × ℝ) (f₂ : (ℝ × ℝ) × (ℝ × ℝ) → R3 × ℝ),
      Set.range J.curve = Set.range K.curve →
      HasRBGHandle J m τ f₀' f₂ →
      ∃ (τ' : ℝ × (ℝ × ℝ) → R3) (f₂' : (ℝ × ℝ) × (ℝ × ℝ) → R3 × ℝ),
        HasRBGHandle K m τ' f₀' f₂' ∧
        τ' '' Set.prod Set.univ (openDisk2 1) ⊆ τ '' Set.prod Set.univ (openDisk2 1) ∧
        f₂' '' handle2 ⊆ f₂ '' handle2 := by
    intro J K m τ f₀' f₂ h_rng hHdl
    obtain ⟨σ, sgn, hsgn, hσ_sm, hσ_curve, hσ_per, hσ_deriv⟩ := h_reparam_lift J K h_rng
    rcases hsgn with rfl | rfl
    · exact h_pos_reparam J K m τ f₀' f₂ σ hσ_sm hσ_curve
        (fun θ => by simpa using hσ_per θ)
        (fun θ => by simpa using hσ_deriv θ) hHdl
    · obtain ⟨J_rev, τ_rev, f₂_rev, hJ_rev_c, hHdl_rev, hτ_rev_sub, hf₂_rev_sub⟩ :=
        h_rev J m τ f₀' f₂ hHdl
      let σ_neg : ℝ → ℝ := fun θ => -σ θ
      have hσ_neg_deriv : ∀ θ : ℝ, 0 < deriv σ_neg θ := by
        intro θ
        have hd : HasDerivAt σ_neg (-deriv σ θ) θ :=
          ((hσ_sm.differentiable (by simp) θ).hasDerivAt).neg
        rw [hd.deriv]
        linarith [hσ_deriv θ]
      obtain ⟨τ', f₂', hHdl', hτ'_sub, hf₂'_sub⟩ :=
        h_pos_reparam J_rev K m τ_rev f₀' f₂_rev σ_neg hσ_sm.neg
          (fun θ => by rw [hJ_rev_c, neg_neg]; exact hσ_curve θ)
          (fun θ => by dsimp [σ_neg]; linarith [hσ_per θ])
          hσ_neg_deriv hHdl_rev
      exact ⟨τ', f₂', hHdl', hτ'_sub.trans hτ_rev_sub, hf₂'_sub.trans hf₂_rev_sub⟩
  rintro ⟨τ_B, τ_G, f₀, f_B, f_G, hTB, hTG, hDB_tor, hDG_tor, hDBG_tube,
    hf₀, hfB, hfG, hOv, hQB, hQG, hDBG_hdl⟩
  have hB₁_hdl : HasRBGHandle B₁ b₁ τ_B f₀ f_B :=
    ⟨hTB, hDB_tor, hf₀, hfB, fun θ r hr w hw => (hOv θ r hr w hw).1, hQB⟩
  have hG₁_hdl : HasRBGHandle G₁ g₁ τ_G f₀ f_G :=
    ⟨hTG, hDG_tor, hf₀, hfG, fun θ r hr w hw => (hOv θ r hr w hw).2, hQG⟩
  obtain ⟨B_push, hB_push_c, hB_push_hdl⟩ := h_push B₁ b₁ τ_B f₀ f_B hB₁_hdl
  obtain ⟨G_push, hG_push_c, hG_push_hdl⟩ := h_push G₁ g₁ τ_G f₀ f_G hG₁_hdl
  have hB_rng : Set.range B_push.curve = Set.range B₂.curve := by
    rw [show B_push.curve = Ψ.H 1 ∘ B₁.curve from funext hB_push_c, Set.range_comp, hB]
  have hG_rng : Set.range G_push.curve = Set.range G₂.curve := by
    rw [show G_push.curve = Ψ.H 1 ∘ G₁.curve from funext hG_push_c, Set.range_comp, hG]
  have hDBG_tube_push :
      Disjoint ((fun p => Ψ.H 1 (τ_B p)) '' Set.prod Set.univ (openDisk2 1))
        ((fun p => Ψ.H 1 (τ_G p)) '' Set.prod Set.univ (openDisk2 1)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p₁, hp₁, rfl⟩ ⟨p₂, hp₂, heq⟩
    have h_eq : τ_B p₁ = τ_G p₂ := by
      calc τ_B p₁ = Ψ.Hinv 1 (Ψ.H 1 (τ_B p₁)) := (Ψ.inv_left 1 _).symm
        _ = Ψ.Hinv 1 (Ψ.H 1 (τ_G p₂)) := congrArg (Ψ.Hinv 1) heq.symm
        _ = τ_G p₂ := Ψ.inv_left 1 _
    exact Set.disjoint_left.mp hDBG_tube ⟨p₁, hp₁, rfl⟩ ⟨p₂, hp₂, h_eq.symm⟩
  obtain ⟨τ_B₂, f_B₂, ⟨hTB₂, hDB₂_tor, hf₀_push, hfB₂, hOvB₂, hQB₂⟩, hτB₂_sub, hfB₂_sub⟩ :=
    h_any_reparam B_push B₂ b₁ _ _ f_B hB_rng hB_push_hdl
  obtain ⟨τ_G₂, f_G₂, ⟨hTG₂, hDG₂_tor, _, hfG₂, hOvG₂, hQG₂⟩, hτG₂_sub, hfG₂_sub⟩ :=
    h_any_reparam G_push G₂ g₁ _ _ f_G hG_rng hG_push_hdl
  exact ⟨τ_B₂, τ_G₂, _, f_B₂, f_G₂, hTB₂, hTG₂, hDB₂_tor, hDG₂_tor,
    Disjoint.mono hτB₂_sub hτG₂_sub hDBG_tube_push,
    hf₀_push, hfB₂, hfG₂,
    fun θ r hr w hw => ⟨hOvB₂ θ r hr w hw, hOvG₂ θ r hr w hw⟩,
    hQB₂, hQG₂, Disjoint.mono hfB₂_sub hfG₂_sub hDBG_hdl⟩

