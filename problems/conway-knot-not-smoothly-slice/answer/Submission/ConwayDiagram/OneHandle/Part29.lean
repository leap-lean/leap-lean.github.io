import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part07
import Submission.ConwayDiagram.SharedPL.Part91

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem unit_sq_cyl_oriented_tri_surf : ∃ S_unit : List AnnTri3,
      IsOrientedTriSurf2 S_unit ∧
      annSurfCarrier S_unit = {z : R3 | |z 0| ≤ 1 ∧ max (|z 1|) (|z 2|) = 1} ∧
      (∀ t ∈ S_unit,
        (∀ z ∈ annTriSet t, z 1 = 1) ∨
        (∀ z ∈ annTriSet t, z 2 = 1) ∨
        (∀ z ∈ annTriSet t, z 1 = -1) ∨
        (∀ z ∈ annTriSet t, z 2 = -1)) :=
by
  have hExtR3 : ∀ {u v : R3}, u 0 = v 0 → u 1 = v 1 → u 2 = v 2 → u = v := by
    intro u v h0 h1 h2
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

  have hMemSurfVerts : ∀ (K : List AnnTri3) (v : R3),
      v ∈ annSurfVerts K ↔ ∃ t ∈ K, v ∈ ([t.1, t.2.1, t.2.2] : List R3) := by
    intro K v
    unfold annSurfVerts
    rw [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap]

  have hBary3_iff : ∀ (p₀ p₁ p₂ y : R3),
      y ∈ annTriSet (p₀, p₁, p₂) ↔
        ∃ a₀ a₁ a₂ : ℝ, 0 ≤ a₀ ∧ 0 ≤ a₁ ∧ 0 ≤ a₂ ∧ a₀ + a₁ + a₂ = 1 ∧
          y = a₀ • p₀ + a₁ • p₁ + a₂ • p₂ := by
    intro p₀ p₁ p₂ y
    constructor
    · intro hy
      let B : Set R3 := {z : R3 | ∃ a₀ a₁ a₂ : ℝ,
        0 ≤ a₀ ∧ 0 ≤ a₁ ∧ 0 ≤ a₂ ∧ a₀ + a₁ + a₂ = 1 ∧
        z = a₀ • p₀ + a₁ • p₁ + a₂ • p₂}
      have hSub : ({p₀, p₁, p₂} : Set R3) ⊆ B := by
        intro z hz
        rcases hz with rfl | rfl | hz2
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · have hz2' : z = p₂ := hz2
          rw [hz2']
          exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      have hConv : Convex ℝ B := by
        rintro x ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, hsum_a, rfl⟩
          z ⟨b₀, b₁, b₂, hb₀, hb₁, hb₂, hsum_b, rfl⟩ α β hα hβ hαβ
        refine ⟨α * a₀ + β * b₀, α * a₁ + β * b₁, α * a₂ + β * b₂,
          by nlinarith, by nlinarith, by nlinarith, by nlinarith, ?_⟩
        ext i
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      exact convexHull_min hSub hConv hy
    · rintro ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, hsum, rfl⟩
      unfold annTriSet
      dsimp only
      have hp₀ : p₀ ∈ convexHull ℝ ({p₀, p₁, p₂} : Set R3) :=
        subset_convexHull ℝ _ (by simp)
      have hp₁ : p₁ ∈ convexHull ℝ ({p₀, p₁, p₂} : Set R3) :=
        subset_convexHull ℝ _ (by simp)
      have hp₂ : p₂ ∈ convexHull ℝ ({p₀, p₁, p₂} : Set R3) :=
        subset_convexHull ℝ _ (by simp)
      have hConv : Convex ℝ (convexHull ℝ ({p₀, p₁, p₂} : Set R3)) :=
        convex_convexHull ℝ _
      by_cases hs : a₁ + a₂ = 0
      · have ha₁0 : a₁ = 0 := by linarith
        have ha₂0 : a₂ = 0 := by linarith
        have ha₀1 : a₀ = 1 := by linarith
        rw [ha₀1, ha₁0, ha₂0]
        simpa using hp₀
      · have hs_pos : 0 < a₁ + a₂ :=
          lt_of_le_of_ne (by linarith) (Ne.symm hs)
        have hq : (a₁ / (a₁ + a₂)) • p₁ + (a₂ / (a₁ + a₂)) • p₂ ∈
            convexHull ℝ ({p₀, p₁, p₂} : Set R3) := by
          refine hConv hp₁ hp₂ (div_nonneg ha₁ (le_of_lt hs_pos))
            (div_nonneg ha₂ (le_of_lt hs_pos)) ?_
          field_simp [hs]
        have hcomb : a₀ • p₀ + (a₁ + a₂) • ((a₁ / (a₁ + a₂)) • p₁ + (a₂ / (a₁ + a₂)) • p₂) ∈
            convexHull ℝ ({p₀, p₁, p₂} : Set R3) :=
          hConv hp₀ hq ha₀ (le_of_lt hs_pos) (by linarith)
        have heq : a₀ • p₀ + (a₁ + a₂) • ((a₁ / (a₁ + a₂)) • p₁ + (a₂ / (a₁ + a₂)) • p₂) =
            a₀ • p₀ + a₁ • p₁ + a₂ • p₂ := by
          ext i
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          field_simp [hs]
          ring
        rwa [heq] at hcomb

  have hBary3_support : ∀ (S : Set R3) (p₀ p₁ p₂ y : R3) (a₀ a₁ a₂ : ℝ),
      0 ≤ a₀ → 0 ≤ a₁ → 0 ≤ a₂ → a₀ + a₁ + a₂ = 1 →
      y = a₀ • p₀ + a₁ • p₁ + a₂ • p₂ →
      (a₀ ≠ 0 → p₀ ∈ S) → (a₁ ≠ 0 → p₁ ∈ S) → (a₂ ≠ 0 → p₂ ∈ S) →
      y ∈ convexHull ℝ S := by
    intro S p₀ p₁ p₂ y a₀ a₁ a₂ ha₀ ha₁ ha₂ hsum hy hp₀ hp₁ hp₂
    have hSne : S.Nonempty := by
      by_cases h0 : a₀ = 0
      · by_cases h1 : a₁ = 0
        · have h2 : a₂ ≠ 0 := by linarith
          exact ⟨p₂, hp₂ h2⟩
        · exact ⟨p₁, hp₁ h1⟩
      · exact ⟨p₀, hp₀ h0⟩
    rcases hSne with ⟨q, hq⟩
    let p₀' : R3 := if a₀ = 0 then q else p₀
    let p₁' : R3 := if a₁ = 0 then q else p₁
    let p₂' : R3 := if a₂ = 0 then q else p₂
    have heq₀ : a₀ • p₀' = a₀ • p₀ := by
      dsimp only [p₀']; split_ifs with h0 <;> simp [h0]
    have heq₁ : a₁ • p₁' = a₁ • p₁ := by
      dsimp only [p₁']; split_ifs with h1 <;> simp [h1]
    have heq₂ : a₂ • p₂' = a₂ • p₂ := by
      dsimp only [p₂']; split_ifs with h2 <;> simp [h2]
    have hy' : y ∈ annTriSet (p₀', p₁', p₂') := by
      rw [hBary3_iff]
      refine ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, hsum, ?_⟩
      rw [heq₀, heq₁, heq₂, ← hy]
    refine convexHull_mono ?_ hy'
    intro z hz
    rcases hz with rfl | rfl | hz2
    · dsimp only [p₀']; split_ifs with h0; exact hq; exact hp₀ h0
    · dsimp only [p₁']; split_ifs with h1; exact hq; exact hp₁ h1
    · have hz2' : z = p₂' := hz2
      rw [hz2']
      dsimp only [p₂']; split_ifs with h2; exact hq; exact hp₂ h2

  let dotZ : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℤ := fun w p =>
    w.1 * p.1 + w.2.1 * p.2.1 + w.2.2 * p.2.2
  let subZ : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) := fun a b =>
    (a.1 - b.1, a.2.1 - b.2.1, a.2.2 - b.2.2)
  let crossZ : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) := fun u v =>
    (u.2.1 * v.2.2 - u.2.2 * v.2.1,
     u.2.2 * v.1 - u.1 * v.2.2,
     u.1 * v.2.1 - u.2.1 * v.1)

  let unitSqCylTrisZ : List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) :=
    [((-1, 1, -1), (-1, 1, 1), (1, 1, 1)),
     ((-1, 1, -1), (1, 1, 1), (1, 1, -1)),
     ((-1, 1, 1), (-1, -1, 1), (1, -1, 1)),
     ((-1, 1, 1), (1, -1, 1), (1, 1, 1)),
     ((-1, -1, 1), (-1, -1, -1), (1, -1, -1)),
     ((-1, -1, 1), (1, -1, -1), (1, -1, 1)),
     ((-1, -1, -1), (-1, 1, -1), (1, 1, -1)),
     ((-1, -1, -1), (1, 1, -1), (1, -1, -1))]

  let dirEdgesZ : List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) →
      List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) := fun K =>
    K.flatMap fun t => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]

  let sepPt1 : List (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℤ → (ℤ × ℤ × ℤ) → Bool :=
    fun V₂ w β p =>
      if p ∈ V₂ then decide (dotZ w p = β) else decide (dotZ w p < β)
  let sepPt2 : (ℤ × ℤ × ℤ) → ℤ → (ℤ × ℤ × ℤ) → Bool :=
    fun w β q => decide (β ≤ dotZ w q)
  let validSepZ : ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) →
      ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) →
      ((ℤ × ℤ × ℤ) × ℤ) → Bool := fun t₁ t₂ wb =>
    let V₂ := [t₂.1, t₂.2.1, t₂.2.2]
    sepPt1 V₂ wb.1 wb.2 t₁.1 &&
    sepPt1 V₂ wb.1 wb.2 t₁.2.1 &&
    sepPt1 V₂ wb.1 wb.2 t₁.2.2 &&
    sepPt2 wb.1 wb.2 t₂.1 &&
    sepPt2 wb.1 wb.2 t₂.2.1 &&
    sepPt2 wb.1 wb.2 t₂.2.2

  let baseSepZ : List ((ℤ × ℤ × ℤ) × ℤ) :=
    [((1, 0, -1), 0), ((0, -1, 0), 0), ((0, -1, 1), 0),
     ((-1, -2, 2), 1), ((-1, -1, 2), 0), ((-1, -1, 2), 1)]
  let rotSepZ : List ((ℤ × ℤ × ℤ) × ℤ) :=
    baseSepZ.flatMap fun wb =>
      let w := wb.1
      let b := wb.2
      [(w, b),
       ((w.1, -w.2.2, w.2.1), b),
       ((w.1, -w.2.1, -w.2.2), b),
       ((w.1, w.2.2, -w.2.1), b)]
  let sepBankZ : List ((ℤ × ℤ × ℤ) × ℤ) :=
    rotSepZ ++ rotSepZ.map fun wb => ((-wb.1.1, -wb.1.2.1, -wb.1.2.2), -wb.2)

  let vertsZ : List (ℤ × ℤ × ℤ) :=
    [(-1, 1, -1), (-1, 1, 1), (-1, -1, 1), (-1, -1, -1),
     (1, 1, -1), (1, 1, 1), (1, -1, 1), (1, -1, -1)]
  let adjPairs4 : List (ℤ × ℤ × ℤ) → List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) := fun L =>
    match L with
    | [a, b, c, d] => [(a, b), (b, c), (c, d)]
    | _ => []
  let linkArrowsZ : List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) →
      (ℤ × ℤ × ℤ) → List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) := fun K v =>
    K.filterMap fun t =>
      if v = t.1 then some (t.2.1, t.2.2)
      else if v = t.2.1 then some (t.2.2, t.1)
      else if v = t.2.2 then some (t.1, t.2.1)
      else none
  let fanChainZ : (ℤ × ℤ × ℤ) → List (ℤ × ℤ × ℤ) := fun q =>
    if q == (-1, 1, -1) then [(-1, 1, 1), (1, 1, 1), (1, 1, -1), (-1, -1, -1)]
    else if q == (-1, 1, 1) then [(-1, -1, 1), (1, -1, 1), (1, 1, 1), (-1, 1, -1)]
    else if q == (-1, -1, 1) then [(-1, -1, -1), (1, -1, -1), (1, -1, 1), (-1, 1, 1)]
    else if q == (-1, -1, -1) then [(-1, 1, -1), (1, 1, -1), (1, -1, -1), (-1, -1, 1)]
    else if q == (1, 1, -1) then [(1, -1, -1), (-1, -1, -1), (-1, 1, -1), (1, 1, 1)]
    else if q == (1, 1, 1) then [(1, 1, -1), (-1, 1, -1), (-1, 1, 1), (1, -1, 1)]
    else if q == (1, -1, 1) then [(1, 1, 1), (-1, 1, 1), (-1, -1, 1), (1, -1, -1)]
    else [(1, -1, 1), (-1, -1, 1), (-1, -1, -1), (1, 1, -1)]

  have hZ_nodup : unitSqCylTrisZ.Nodup := by decide
  have hZ_edges_nodup : (dirEdgesZ unitSqCylTrisZ).Nodup := by decide
  have hZ_cross : ∀ t ∈ unitSqCylTrisZ, crossZ (subZ t.2.1 t.1) (subZ t.2.2 t.1) ≠ (0, 0, 0) := by
    decide
  have hZ_in_verts : ∀ t ∈ unitSqCylTrisZ, t.1 ∈ vertsZ ∧ t.2.1 ∈ vertsZ ∧ t.2.2 ∈ vertsZ := by
    decide
  have hZ_coords : ∀ q ∈ vertsZ,
      (q.1 = -1 ∨ q.1 = 1) ∧ (q.2.1 = -1 ∨ q.2.1 = 1) ∧ (q.2.2 = -1 ∨ q.2.2 = 1) := by
    decide
  have hZ_walls : ∀ t ∈ unitSqCylTrisZ,
      (t.1.2.1 = 1 ∧ t.2.1.2.1 = 1 ∧ t.2.2.2.1 = 1) ∨
      (t.1.2.2 = 1 ∧ t.2.1.2.2 = 1 ∧ t.2.2.2.2 = 1) ∨
      (t.1.2.1 = -1 ∧ t.2.1.2.1 = -1 ∧ t.2.2.2.1 = -1) ∨
      (t.1.2.2 = -1 ∧ t.2.1.2.2 = -1 ∧ t.2.2.2.2 = -1) := by
    decide
  have hZ_sep_b :
      (unitSqCylTrisZ.all fun t₁ =>
        unitSqCylTrisZ.all fun t₂ =>
          decide (t₁ = t₂) || sepBankZ.any fun wb => validSepZ t₁ t₂ wb) = true := by
    decide
  have hZ_sep : ∀ t₁ ∈ unitSqCylTrisZ, ∀ t₂ ∈ unitSqCylTrisZ,
      t₁ = t₂ ∨ ∃ wb ∈ sepBankZ, validSepZ t₁ t₂ wb = true := by
    intro t₁ ht₁ t₂ ht₂
    have h1 := (List.all_eq_true.mp hZ_sep_b) t₁ ht₁
    have h2 := (List.all_eq_true.mp h1) t₂ ht₂
    rw [Bool.or_eq_true] at h2
    rcases h2 with heq | hsep
    · exact Or.inl (of_decide_eq_true heq)
    · exact Or.inr (List.any_eq_true.mp hsep)
  have hZ_fc_nd : ∀ q ∈ vertsZ, (fanChainZ q).Nodup := by decide
  have hZ_fc_nmem : ∀ q ∈ vertsZ, q ∉ fanChainZ q := by decide
  have hZ_fc_len : ∀ q ∈ vertsZ, (fanChainZ q).length = 4 := by decide
  have hZ_lk_nd : ∀ q ∈ vertsZ, (linkArrowsZ unitSqCylTrisZ q).Nodup := by decide
  have hZ_adj_nd : ∀ q ∈ vertsZ, (adjPairs4 (fanChainZ q)).Nodup := by decide
  have hZ_lk_sub1 : ∀ q ∈ vertsZ,
      ∀ e ∈ linkArrowsZ unitSqCylTrisZ q, e ∈ adjPairs4 (fanChainZ q) := by decide
  have hZ_lk_sub2 : ∀ q ∈ vertsZ,
      ∀ e ∈ adjPairs4 (fanChainZ q), e ∈ linkArrowsZ unitSqCylTrisZ q := by decide

  let ιZ : (ℤ × ℤ × ℤ) → R3 := z3ToR3
  let ιTri : ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) → AnnTri3 :=
    fun t => (ιZ t.1, ιZ t.2.1, ιZ t.2.2)
  let ιEdge : ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) → R3 × R3 :=
    fun e => (ιZ e.1, ιZ e.2)

  have hιZ0 : ∀ q : ℤ × ℤ × ℤ, (ιZ q) 0 = (q.1 : ℝ) := fun _ => rfl
  have hιZ1 : ∀ q : ℤ × ℤ × ℤ, (ιZ q) 1 = (q.2.1 : ℝ) := fun _ => rfl
  have hιZ2 : ∀ q : ℤ × ℤ × ℤ, (ιZ q) 2 = (q.2.2 : ℝ) := fun _ => rfl

  have hInj_ιZ : Function.Injective ιZ := by
    intro a b h
    have h0 : a.1 = b.1 := by simpa [hιZ0] using congrArg (fun x : R3 => x 0) h
    have h1 : a.2.1 = b.2.1 := by simpa [hιZ1] using congrArg (fun x : R3 => x 1) h
    have h2 : a.2.2 = b.2.2 := by simpa [hιZ2] using congrArg (fun x : R3 => x 2) h
    rcases a with ⟨a0, a1, a2⟩
    rcases b with ⟨b0, b1, b2⟩
    dsimp only at h0 h1 h2
    rw [h0, h1, h2]

  have hInj_ιTri : Function.Injective ιTri := by
    intro a b h
    rcases a with ⟨a1, a2, a3⟩
    rcases b with ⟨b1, b2, b3⟩
    dsimp only [ιTri] at h
    injection h with h1 h23
    injection h23 with h2 h3
    rw [hInj_ιZ h1, hInj_ιZ h2, hInj_ιZ h3]

  have hInj_ιEdge : Function.Injective ιEdge := by
    intro a b h
    rcases a with ⟨a1, a2⟩
    rcases b with ⟨b1, b2⟩
    dsimp only [ιEdge] at h
    injection h with h1 h2
    rw [hInj_ιZ h1, hInj_ιZ h2]

  let S_unit : List AnnTri3 := unitSqCylTrisZ.map ιTri

  have hS_nodup : S_unit.Nodup := hZ_nodup.map hInj_ιTri

  have hEdges_eq : annDirEdges S_unit = (dirEdgesZ unitSqCylTrisZ).map ιEdge := by
    unfold annDirEdges
    dsimp only [S_unit, dirEdgesZ, ιTri, ιEdge]
    rw [List.flatMap_map, List.map_flatMap]
    rfl

  have hEdges_nodup : (annDirEdges S_unit).Nodup := by
    rw [hEdges_eq]
    exact hZ_edges_nodup.map hInj_ιEdge

  have hS_noncol : ∀ t ∈ S_unit, ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) := by
    intro t ht hCol
    rcases List.mem_map.mp ht with ⟨tz, htz, rfl⟩
    dsimp only [ιTri] at hCol
    rw [collinear_iff_of_mem (Set.mem_insert (ιZ tz.1) _)] at hCol
    rcases hCol with ⟨v, hv⟩
    rcases hv (ιZ tz.2.1) (by simp) with ⟨r₁, hr₁⟩
    rcases hv (ιZ tz.2.2) (by simp) with ⟨r₂, hr₂⟩
    have hu0 : (tz.2.1.1 : ℝ) - (tz.1.1 : ℝ) = r₁ * v 0 := by
      have h := congrArg (fun x : R3 => x 0) hr₁
      simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hιZ0] at h
      linarith
    have hu1 : (tz.2.1.2.1 : ℝ) - (tz.1.2.1 : ℝ) = r₁ * v 1 := by
      have h := congrArg (fun x : R3 => x 1) hr₁
      simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hιZ1] at h
      linarith
    have hu2 : (tz.2.1.2.2 : ℝ) - (tz.1.2.2 : ℝ) = r₁ * v 2 := by
      have h := congrArg (fun x : R3 => x 2) hr₁
      simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hιZ2] at h
      linarith
    have hw0 : (tz.2.2.1 : ℝ) - (tz.1.1 : ℝ) = r₂ * v 0 := by
      have h := congrArg (fun x : R3 => x 0) hr₂
      simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hιZ0] at h
      linarith
    have hw1 : (tz.2.2.2.1 : ℝ) - (tz.1.2.1 : ℝ) = r₂ * v 1 := by
      have h := congrArg (fun x : R3 => x 1) hr₂
      simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hιZ1] at h
      linarith
    have hw2 : (tz.2.2.2.2 : ℝ) - (tz.1.2.2 : ℝ) = r₂ * v 2 := by
      have h := congrArg (fun x : R3 => x 2) hr₂
      simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hιZ2] at h
      linarith
    let cr := crossZ (subZ tz.2.1 tz.1) (subZ tz.2.2 tz.1)
    have hcr0_r : (cr.1 : ℝ) = 0 := by
      dsimp only [cr, crossZ, subZ]
      push_cast
      rw [hu1, hw2, hu2, hw1]
      ring
    have hcr1_r : (cr.2.1 : ℝ) = 0 := by
      dsimp only [cr, crossZ, subZ]
      push_cast
      rw [hu2, hw0, hu0, hw2]
      ring
    have hcr2_r : (cr.2.2 : ℝ) = 0 := by
      dsimp only [cr, crossZ, subZ]
      push_cast
      rw [hu0, hw1, hu1, hw0]
      ring
    have hcr0 : cr.1 = 0 := by exact_mod_cast hcr0_r
    have hcr1 : cr.2.1 = 0 := by exact_mod_cast hcr1_r
    have hcr2 : cr.2.2 = 0 := by exact_mod_cast hcr2_r
    have hcr_eq : cr = (0, 0, 0) := by
      rcases cr with ⟨c0, c1, c2⟩
      dsimp only at hcr0 hcr1 hcr2
      rw [hcr0, hcr1, hcr2]
    exact hZ_cross tz htz hcr_eq

  have hSepPt1 : ∀ (V₂ : List (ℤ × ℤ × ℤ)) (w : ℤ × ℤ × ℤ) (β : ℤ) (p : ℤ × ℤ × ℤ),
      sepPt1 V₂ w β p = true →
        dotZ w p ≤ β ∧ (dotZ w p = β → p ∈ V₂) := by
    intro V₂ w β p h
    dsimp only [sepPt1] at h
    split_ifs at h with hp
    · have heq : dotZ w p = β := of_decide_eq_true h
      exact ⟨le_of_eq heq, fun _ => hp⟩
    · have hlt : dotZ w p < β := of_decide_eq_true h
      exact ⟨le_of_lt hlt, fun heq => False.elim (by omega)⟩

  have hMemV3 : ∀ (t : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) (p : ℤ × ℤ × ℤ),
      p ∈ ([t.1, t.2.1, t.2.2] : List (ℤ × ℤ × ℤ)) →
        ιZ p ∈ ({ιZ t.1, ιZ t.2.1, ιZ t.2.2} : Set R3) := by
    intro t p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> simp

  have hS_conform : ∀ t₁ ∈ S_unit, ∀ t₂ ∈ S_unit,
      annTriSet t₁ ∩ annTriSet t₂ =
        convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3)) := by
    intro t₁ ht₁ t₂ ht₂
    apply Set.Subset.antisymm
    · rcases List.mem_map.mp ht₁ with ⟨tz₁, htz₁, rfl⟩
      rcases List.mem_map.mp ht₂ with ⟨tz₂, htz₂, rfl⟩
      rcases hZ_sep tz₁ htz₁ tz₂ htz₂ with rfl | ⟨⟨w, β⟩, _, hvalid⟩
      · intro y hy
        rw [Set.inter_self]
        exact hy.1
      · intro y ⟨hy₁, hy₂⟩
        dsimp only [validSepZ] at hvalid
        simp only [Bool.and_eq_true] at hvalid
        rcases hvalid with ⟨⟨⟨⟨⟨hs1, hs2⟩, hs3⟩, hq1⟩, hq2⟩, hq3⟩
        have hp1 := hSepPt1 [tz₂.1, tz₂.2.1, tz₂.2.2] w β tz₁.1 hs1
        have hp2 := hSepPt1 [tz₂.1, tz₂.2.1, tz₂.2.2] w β tz₁.2.1 hs2
        have hp3 := hSepPt1 [tz₂.1, tz₂.2.1, tz₂.2.2] w β tz₁.2.2 hs3
        have hq1' : (β : ℝ) ≤ (dotZ w tz₂.1 : ℝ) := by exact_mod_cast of_decide_eq_true hq1
        have hq2' : (β : ℝ) ≤ (dotZ w tz₂.2.1 : ℝ) := by exact_mod_cast of_decide_eq_true hq2
        have hq3' : (β : ℝ) ≤ (dotZ w tz₂.2.2 : ℝ) := by exact_mod_cast of_decide_eq_true hq3
        have hp1_le : (dotZ w tz₁.1 : ℝ) ≤ (β : ℝ) := by exact_mod_cast hp1.1
        have hp2_le : (dotZ w tz₁.2.1 : ℝ) ≤ (β : ℝ) := by exact_mod_cast hp2.1
        have hp3_le : (dotZ w tz₁.2.2 : ℝ) ≤ (β : ℝ) := by exact_mod_cast hp3.1
        let ℓ : R3 → ℝ := fun x => (w.1 : ℝ) * x 0 + (w.2.1 : ℝ) * x 1 + (w.2.2 : ℝ) * x 2
        have hℓ_ιZ : ∀ q : ℤ × ℤ × ℤ, ℓ (ιZ q) = (dotZ w q : ℝ) := by
          intro q
          dsimp only [ℓ, dotZ]
          rw [hιZ0, hιZ1, hιZ2]
          push_cast
          ring
        have hℓ_comb : ∀ (c₀ c₁ c₂ : ℝ) (x₀ x₁ x₂ : R3),
            ℓ (c₀ • x₀ + c₁ • x₁ + c₂ • x₂) = c₀ * ℓ x₀ + c₁ * ℓ x₁ + c₂ * ℓ x₂ := by
          intro c₀ c₁ c₂ x₀ x₁ x₂
          dsimp only [ℓ]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        dsimp only [ιTri] at hy₁ hy₂ ⊢
        rw [hBary3_iff] at hy₁ hy₂
        rcases hy₁ with ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, hsum_a, hya⟩
        rcases hy₂ with ⟨b₀, b₁, b₂, hb₀, hb₁, hb₂, hsum_b, hyb⟩
        have hℓ_ge : (β : ℝ) ≤ ℓ y := by
          rw [hyb, hℓ_comb, hℓ_ιZ, hℓ_ιZ, hℓ_ιZ]
          have hb0_ge : b₀ * (β : ℝ) ≤ b₀ * (dotZ w tz₂.1 : ℝ) :=
            mul_le_mul_of_nonneg_left hq1' hb₀
          have hb1_ge : b₁ * (β : ℝ) ≤ b₁ * (dotZ w tz₂.2.1 : ℝ) :=
            mul_le_mul_of_nonneg_left hq2' hb₁
          have hb2_ge : b₂ * (β : ℝ) ≤ b₂ * (dotZ w tz₂.2.2 : ℝ) :=
            mul_le_mul_of_nonneg_left hq3' hb₂
          have hsum_bβ : b₀ * (β : ℝ) + b₁ * (β : ℝ) + b₂ * (β : ℝ) = (β : ℝ) := by
            calc b₀ * (β : ℝ) + b₁ * (β : ℝ) + b₂ * (β : ℝ)
                = (b₀ + b₁ + b₂) * (β : ℝ) := by ring
              _ = 1 * (β : ℝ) := by rw [hsum_b]
              _ = (β : ℝ) := one_mul _
          linarith
        have hℓ_a : a₀ * (dotZ w tz₁.1 : ℝ) + a₁ * (dotZ w tz₁.2.1 : ℝ) +
            a₂ * (dotZ w tz₁.2.2 : ℝ) = ℓ y := by
          rw [hya, hℓ_comb, hℓ_ιZ, hℓ_ιZ, hℓ_ιZ]
        have ha0_le : a₀ * (dotZ w tz₁.1 : ℝ) ≤ a₀ * (β : ℝ) :=
          mul_le_mul_of_nonneg_left hp1_le ha₀
        have ha1_le : a₁ * (dotZ w tz₁.2.1 : ℝ) ≤ a₁ * (β : ℝ) :=
          mul_le_mul_of_nonneg_left hp2_le ha₁
        have ha2_le : a₂ * (dotZ w tz₁.2.2 : ℝ) ≤ a₂ * (β : ℝ) :=
          mul_le_mul_of_nonneg_left hp3_le ha₂
        have hsum_aβ : a₀ * (β : ℝ) + a₁ * (β : ℝ) + a₂ * (β : ℝ) = (β : ℝ) := by
          calc a₀ * (β : ℝ) + a₁ * (β : ℝ) + a₂ * (β : ℝ)
              = (a₀ + a₁ + a₂) * (β : ℝ) := by ring
            _ = 1 * (β : ℝ) := by rw [hsum_a]
            _ = (β : ℝ) := one_mul _
        refine hBary3_support _ (ιZ tz₁.1) (ιZ tz₁.2.1) (ιZ tz₁.2.2) y a₀ a₁ a₂
          ha₀ ha₁ ha₂ hsum_a hya ?_ ?_ ?_
        · intro ha₀_ne
          have ha₀_pos : 0 < a₀ := lt_of_le_of_ne ha₀ (Ne.symm ha₀_ne)
          have hd_eq_r : (dotZ w tz₁.1 : ℝ) = (β : ℝ) := by
            by_contra hne
            have hlt : (dotZ w tz₁.1 : ℝ) < (β : ℝ) := lt_of_le_of_ne hp1_le hne
            have hst : a₀ * (dotZ w tz₁.1 : ℝ) < a₀ * (β : ℝ) :=
              mul_lt_mul_of_pos_left hlt ha₀_pos
            linarith
          have hd_eq : dotZ w tz₁.1 = β := by exact_mod_cast hd_eq_r
          exact ⟨by simp, hMemV3 tz₂ tz₁.1 (hp1.2 hd_eq)⟩
        · intro ha₁_ne
          have ha₁_pos : 0 < a₁ := lt_of_le_of_ne ha₁ (Ne.symm ha₁_ne)
          have hd_eq_r : (dotZ w tz₁.2.1 : ℝ) = (β : ℝ) := by
            by_contra hne
            have hlt : (dotZ w tz₁.2.1 : ℝ) < (β : ℝ) := lt_of_le_of_ne hp2_le hne
            have hst : a₁ * (dotZ w tz₁.2.1 : ℝ) < a₁ * (β : ℝ) :=
              mul_lt_mul_of_pos_left hlt ha₁_pos
            linarith
          have hd_eq : dotZ w tz₁.2.1 = β := by exact_mod_cast hd_eq_r
          exact ⟨by simp, hMemV3 tz₂ tz₁.2.1 (hp2.2 hd_eq)⟩
        · intro ha₂_ne
          have ha₂_pos : 0 < a₂ := lt_of_le_of_ne ha₂ (Ne.symm ha₂_ne)
          have hd_eq_r : (dotZ w tz₁.2.2 : ℝ) = (β : ℝ) := by
            by_contra hne
            have hlt : (dotZ w tz₁.2.2 : ℝ) < (β : ℝ) := lt_of_le_of_ne hp3_le hne
            have hst : a₂ * (dotZ w tz₁.2.2 : ℝ) < a₂ * (β : ℝ) :=
              mul_lt_mul_of_pos_left hlt ha₂_pos
            linarith
          have hd_eq : dotZ w tz₁.2.2 = β := by exact_mod_cast hd_eq_r
          exact ⟨by simp, hMemV3 tz₂ tz₁.2.2 (hp3.2 hd_eq)⟩
    · exact Set.subset_inter
        (convexHull_mono Set.inter_subset_left)
        (convexHull_mono Set.inter_subset_right)

  have hLink_eq : ∀ q : ℤ × ℤ × ℤ,
      annLinkArrows S_unit (ιZ q) = (linkArrowsZ unitSqCylTrisZ q).map ιEdge := by
    intro q
    unfold annLinkArrows
    dsimp only [S_unit, linkArrowsZ]
    rw [List.filterMap_map, List.map_filterMap]
    refine List.filterMap_congr fun tz _ => ?_
    dsimp only [ιTri, ιEdge, Function.comp_apply]
    by_cases h1 : q = tz.1
    · have hd1 : @decide (ιZ q = ιZ tz.1) (Classical.propDecidable _) = true :=
        @decide_eq_true _ (Classical.propDecidable _) (congrArg ιZ h1)
      rw [hd1, ite_eq_left h1]
      rfl
    · have hd1 : @decide (ιZ q = ιZ tz.1) (Classical.propDecidable _) = false :=
        @decide_eq_false _ (Classical.propDecidable _) (fun heq => h1 (hInj_ιZ heq))
      by_cases h2 : q = tz.2.1
      · have hd2 : @decide (ιZ q = ιZ tz.2.1) (Classical.propDecidable _) = true :=
          @decide_eq_true _ (Classical.propDecidable _) (congrArg ιZ h2)
        rw [hd1, hd2, ite_eq_right h1, ite_eq_left h2]
        rfl
      · have hd2 : @decide (ιZ q = ιZ tz.2.1) (Classical.propDecidable _) = false :=
          @decide_eq_false _ (Classical.propDecidable _) (fun heq => h2 (hInj_ιZ heq))
        by_cases h3 : q = tz.2.2
        · have hd3 : @decide (ιZ q = ιZ tz.2.2) (Classical.propDecidable _) = true :=
            @decide_eq_true _ (Classical.propDecidable _) (congrArg ιZ h3)
          rw [hd1, hd2, hd3, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
          rfl
        · have hd3 : @decide (ιZ q = ιZ tz.2.2) (Classical.propDecidable _) = false :=
            @decide_eq_false _ (Classical.propDecidable _) (fun heq => h3 (hInj_ιZ heq))
          rw [hd1, hd2, hd3, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
          rfl

  have hS_fans : ∀ v ∈ annSurfVerts S_unit, IsValidVertexFan (annLinkArrows S_unit v) v := by
    intro v hv
    rw [hMemSurfVerts] at hv
    rcases hv with ⟨t, ht, hv_t⟩
    rcases List.mem_map.mp ht with ⟨tz, htz, rfl⟩
    have hv_in : ∃ q ∈ vertsZ, v = ιZ q := by
      have hz_v := hZ_in_verts tz htz
      simp only [ιTri, List.mem_cons, List.not_mem_nil, or_false] at hv_t
      rcases hv_t with rfl | rfl | rfl
      · exact ⟨tz.1, hz_v.1, rfl⟩
      · exact ⟨tz.2.1, hz_v.2.1, rfl⟩
      · exact ⟨tz.2.2, hz_v.2.2, rfl⟩
    rcases hv_in with ⟨q, hq, rfl⟩
    have hfc_nd := hZ_fc_nd q hq
    have hq_nmem := hZ_fc_nmem q hq
    have hfc_len := hZ_fc_len q hq
    have hlk_nd := hZ_lk_nd q hq
    have hadj_nd := hZ_adj_nd q hq
    have hsub1 := hZ_lk_sub1 q hq
    have hsub2 := hZ_lk_sub2 q hq
    have hPermZ : (linkArrowsZ unitSqCylTrisZ q).Perm (adjPairs4 (fanChainZ q)) := by
      rw [List.perm_ext_iff_of_nodup hlk_nd hadj_nd]
      exact fun e => ⟨hsub1 e, hsub2 e⟩
    have hPermR : (annLinkArrows S_unit (ιZ q)).Perm ((adjPairs4 (fanChainZ q)).map ιEdge) := by
      rw [hLink_eq q]
      exact hPermZ.map ιEdge
    rcases hfc_eq : fanChainZ q with _ | ⟨u₀, _ | ⟨u₁, _ | ⟨u₂, _ | ⟨u₃, _ | _⟩⟩⟩⟩
    · simp [hfc_eq] at hfc_len
    · simp [hfc_eq] at hfc_len
    · simp [hfc_eq] at hfc_len
    · simp [hfc_eq] at hfc_len
    · rw [hfc_eq] at hfc_nd hq_nmem hPermR
      let us : List R3 := [ιZ u₀, ιZ u₁, ιZ u₂, ιZ u₃]
      have hus_eq : us = ([u₀, u₁, u₂, u₃] : List (ℤ × ℤ × ℤ)).map ιZ := rfl
      refine ⟨us, ?_, ?_, Or.inr ⟨show 2 ≤ 4 by norm_num, ?_⟩⟩
      · rw [hus_eq]
        exact hfc_nd.map hInj_ιZ
      · rw [hus_eq]
        intro hmem
        rcases List.mem_map.mp hmem with ⟨u, hu, heq⟩
        exact hq_nmem (hInj_ιZ heq ▸ hu)
      · exact hPermR
    · simp [hfc_eq] at hfc_len

  have hUnit_ori : IsOrientedTriSurf2 S_unit :=
    ⟨hS_nodup, hEdges_nodup, hS_noncol, hS_conform, hS_fans⟩

  have hWalls_unit : ∀ t ∈ S_unit,
      (∀ z ∈ annTriSet t, z 1 = 1) ∨
      (∀ z ∈ annTriSet t, z 2 = 1) ∨
      (∀ z ∈ annTriSet t, z 1 = -1) ∨
      (∀ z ∈ annTriSet t, z 2 = -1) := by
    intro t ht
    rcases List.mem_map.mp ht with ⟨tz, htz, rfl⟩
    rcases hZ_walls tz htz with ⟨hw1, hw2, hw3⟩ | ⟨hw1, hw2, hw3⟩ | ⟨hw1, hw2, hw3⟩ | ⟨hw1, hw2, hw3⟩
    · refine Or.inl fun z hz => ?_
      dsimp only [ιTri] at hz
      rw [hBary3_iff] at hz
      rcases hz with ⟨a₀, a₁, a₂, _, _, _, hsum, rfl⟩
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hιZ1, hw1, hw2, hw3]
      push_cast
      linarith
    · refine Or.inr (Or.inl fun z hz => ?_)
      dsimp only [ιTri] at hz
      rw [hBary3_iff] at hz
      rcases hz with ⟨a₀, a₁, a₂, _, _, _, hsum, rfl⟩
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hιZ2, hw1, hw2, hw3]
      push_cast
      linarith
    · refine Or.inr (Or.inr (Or.inl fun z hz => ?_))
      dsimp only [ιTri] at hz
      rw [hBary3_iff] at hz
      rcases hz with ⟨a₀, a₁, a₂, _, _, _, hsum, rfl⟩
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hιZ1, hw1, hw2, hw3]
      push_cast
      linarith
    · refine Or.inr (Or.inr (Or.inr fun z hz => ?_))
      dsimp only [ιTri] at hz
      rw [hBary3_iff] at hz
      rcases hz with ⟨a₀, a₁, a₂, _, _, _, hsum, rfl⟩
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hιZ2, hw1, hw2, hw3]
      push_cast
      linarith

  have hVertBounds : ∀ q ∈ vertsZ, ∀ j : Fin 3, -1 ≤ (ιZ q) j ∧ (ιZ q) j ≤ 1 := by
    intro q hq j
    rcases hZ_coords q hq with ⟨hc0, hc1, hc2⟩
    fin_cases j
    · change -1 ≤ (ιZ q) 0 ∧ (ιZ q) 0 ≤ 1
      rw [hιZ0]
      rcases hc0 with h | h <;> rw [h] <;> norm_num
    · change -1 ≤ (ιZ q) 1 ∧ (ιZ q) 1 ≤ 1
      rw [hιZ1]
      rcases hc1 with h | h <;> rw [h] <;> norm_num
    · change -1 ≤ (ιZ q) 2 ∧ (ιZ q) 2 ≤ 1
      rw [hιZ2]
      rcases hc2 with h | h <;> rw [h] <;> norm_num

  have hUnit_car : annSurfCarrier S_unit = {z : R3 | |z 0| ≤ 1 ∧ max (|z 1|) (|z 2|) = 1} := by
    ext z
    constructor
    · rintro ⟨t, ht, hz⟩
      rcases List.mem_map.mp ht with ⟨tz, htz, htz_eq⟩
      have hzv := hZ_in_verts tz htz
      have hb_all : ∀ j : Fin 3, |z j| ≤ 1 := by
        intro j
        rw [← htz_eq] at hz
        dsimp only [ιTri] at hz
        rw [hBary3_iff] at hz
        rcases hz with ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, hsum, rfl⟩
        have hb1 := hVertBounds tz.1 hzv.1 j
        have hb2 := hVertBounds tz.2.1 hzv.2.1 j
        have hb3 := hVertBounds tz.2.2 hzv.2.2 j
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
      have hmax_le : max (|z 1|) (|z 2|) ≤ 1 := max_le (hb_all 1) (hb_all 2)
      have hmax_ge : 1 ≤ max (|z 1|) (|z 2|) := by
        rcases hWalls_unit t ht with hw | hw | hw | hw
        · have h1 : |z 1| = 1 := by rw [hw z hz]; norm_num
          linarith [le_max_left (|z 1|) (|z 2|)]
        · have h2 : |z 2| = 1 := by rw [hw z hz]; norm_num
          linarith [le_max_right (|z 1|) (|z 2|)]
        · have h1 : |z 1| = 1 := by rw [hw z hz]; norm_num
          linarith [le_max_left (|z 1|) (|z 2|)]
        · have h2 : |z 2| = 1 := by rw [hw z hz]; norm_num
          linarith [le_max_right (|z 1|) (|z 2|)]
      exact ⟨hb_all 0, le_antisymm hmax_le hmax_ge⟩
    · rintro ⟨hz0_abs, hzmax⟩
      have hz1_abs : |z 1| ≤ 1 := by linarith [le_max_left (|z 1|) (|z 2|)]
      have hz2_abs : |z 2| ≤ 1 := by linarith [le_max_right (|z 1|) (|z 2|)]
      rcases abs_le.mp hz0_abs with ⟨hz0_lo, hz0_hi⟩
      rcases abs_le.mp hz1_abs with ⟨hz1_lo, hz1_hi⟩
      rcases abs_le.mp hz2_abs with ⟨hz2_lo, hz2_hi⟩
      have hMemTri : ∀ tz ∈ unitSqCylTrisZ, ∀ a₀ a₁ a₂ : ℝ,
          0 ≤ a₀ → 0 ≤ a₁ → 0 ≤ a₂ → a₀ + a₁ + a₂ = 1 →
          z 0 = a₀ * (tz.1.1 : ℝ) + a₁ * (tz.2.1.1 : ℝ) + a₂ * (tz.2.2.1 : ℝ) →
          z 1 = a₀ * (tz.1.2.1 : ℝ) + a₁ * (tz.2.1.2.1 : ℝ) + a₂ * (tz.2.2.2.1 : ℝ) →
          z 2 = a₀ * (tz.1.2.2 : ℝ) + a₁ * (tz.2.1.2.2 : ℝ) + a₂ * (tz.2.2.2.2 : ℝ) →
          z ∈ annSurfCarrier S_unit := by
        intro tz htz a₀ a₁ a₂ ha₀ ha₁ ha₂ hsum he0 he1 he2
        refine ⟨ιTri tz, List.mem_map.mpr ⟨tz, htz, rfl⟩, ?_⟩
        dsimp only [ιTri]
        rw [hBary3_iff]
        refine ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, hsum, ?_⟩
        apply hExtR3
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hιZ0]; exact he0
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hιZ1]; exact he1
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hιZ2]; exact he2
      rcases max_choice (|z 1|) (|z 2|) with hm1 | hm2
      · rw [hm1] at hzmax
        rcases eq_or_eq_neg_of_abs_eq hzmax with hz1 | hz1
        · by_cases hle : z 0 ≤ z 2
          · refine hMemTri ((-1, 1, -1), (-1, 1, 1), (1, 1, 1)) (by simp [unitSqCylTrisZ])
              ((1 - z 2) / 2) ((z 2 - z 0) / 2) ((1 + z 0) / 2)
              (by linarith) (by linarith) (by linarith) (by ring) ?_ ?_ ?_ <;>
              push_cast <;> linarith
          · refine hMemTri ((-1, 1, -1), (1, 1, 1), (1, 1, -1)) (by simp [unitSqCylTrisZ])
              ((1 - z 0) / 2) ((1 + z 2) / 2) ((z 0 - z 2) / 2)
              (by linarith) (by linarith) (by linarith) (by ring) ?_ ?_ ?_ <;>
              push_cast <;> linarith
        · by_cases hle : z 0 ≤ -z 2
          · refine hMemTri ((-1, -1, 1), (-1, -1, -1), (1, -1, -1)) (by simp [unitSqCylTrisZ])
              ((1 + z 2) / 2) ((-z 2 - z 0) / 2) ((1 + z 0) / 2)
              (by linarith) (by linarith) (by linarith) (by ring) ?_ ?_ ?_ <;>
              push_cast <;> linarith
          · refine hMemTri ((-1, -1, 1), (1, -1, -1), (1, -1, 1)) (by simp [unitSqCylTrisZ])
              ((1 - z 0) / 2) ((1 - z 2) / 2) ((z 0 + z 2) / 2)
              (by linarith) (by linarith) (by linarith) (by ring) ?_ ?_ ?_ <;>
              push_cast <;> linarith
      · rw [hm2] at hzmax
        rcases eq_or_eq_neg_of_abs_eq hzmax with hz2 | hz2
        · by_cases hle : z 0 ≤ -z 1
          · refine hMemTri ((-1, 1, 1), (-1, -1, 1), (1, -1, 1)) (by simp [unitSqCylTrisZ])
              ((1 + z 1) / 2) ((-z 1 - z 0) / 2) ((1 + z 0) / 2)
              (by linarith) (by linarith) (by linarith) (by ring) ?_ ?_ ?_ <;>
              push_cast <;> linarith
          · refine hMemTri ((-1, 1, 1), (1, -1, 1), (1, 1, 1)) (by simp [unitSqCylTrisZ])
              ((1 - z 0) / 2) ((1 - z 1) / 2) ((z 0 + z 1) / 2)
              (by linarith) (by linarith) (by linarith) (by ring) ?_ ?_ ?_ <;>
              push_cast <;> linarith
        · by_cases hle : z 0 ≤ z 1
          · refine hMemTri ((-1, -1, -1), (-1, 1, -1), (1, 1, -1)) (by simp [unitSqCylTrisZ])
              ((1 - z 1) / 2) ((z 1 - z 0) / 2) ((1 + z 0) / 2)
              (by linarith) (by linarith) (by linarith) (by ring) ?_ ?_ ?_ <;>
              push_cast <;> linarith
          · refine hMemTri ((-1, -1, -1), (1, 1, -1), (1, -1, -1)) (by simp [unitSqCylTrisZ])
              ((1 - z 0) / 2) ((1 + z 1) / 2) ((z 0 - z 1) / 2)
              (by linarith) (by linarith) (by linarith) (by ring) ?_ ?_ ?_ <;>
              push_cast <;> linarith

  exact ⟨S_unit, hUnit_ori, hUnit_car, hWalls_unit⟩


theorem coplanar_and_sq_tube_tri_contain_of_caps : (∀ (d τ : AnnTri3) (j : Fin 3) (c_W : ℝ),
      ¬ Collinear ℝ ({d.1, d.2.1, d.2.2} : Set R3) →
      ¬ Collinear ℝ ({τ.1, τ.2.1, τ.2.2} : Set R3) →
      (∀ y ∈ annTriSet d, y j = c_W) →
      (∀ y ∈ annTriSet τ, y j = c_W) →
      triCentroid d ∈ annTriSet τ →
      (∀ hp ∈ caps_triPolyCell3 τ,
        (∀ y ∈ annTriSet d, inner ℝ hp.1 y ≤ hp.2) ∨
        (∀ y ∈ annTriSet d, hp.2 ≤ inner ℝ hp.1 y)) →
      annTriSet d ⊆ annTriSet τ) ∧
    (∀ (c₁ : ℝ) (p : ℝ × ℝ) (r₀ : ℝ) (d τ : AnnTri3),
      0 < r₀ →
      ¬ Collinear ℝ ({d.1, d.2.1, d.2.2} : Set R3) →
      ¬ Collinear ℝ ({τ.1, τ.2.1, τ.2.2} : Set R3) →
      annTriSet d ⊆ sqTubeDom c₁ p r₀ →
      annTriSet τ ⊆ sqTubeDom c₁ p r₀ →
      triCentroid d ∈ annTriSet τ →
      (∀ hp ∈ caps_triPolyCell3 τ,
        (∀ y ∈ annTriSet d, inner ℝ hp.1 y ≤ hp.2) ∨
        (∀ y ∈ annTriSet d, hp.2 ≤ inner ℝ hp.1 y)) →
      annTriSet d ⊆ annTriSet τ) :=
by
  have hCross0 : ∀ x y : R3, (crossR3 x y) 0 = x 1 * y 2 - x 2 * y 1 := fun _ _ => rfl
  have hCross1 : ∀ x y : R3, (crossR3 x y) 1 = x 2 * y 0 - x 0 * y 2 := fun _ _ => rfl
  have hCross2 : ∀ x y : R3, (crossR3 x y) 2 = x 0 * y 1 - x 1 * y 0 := fun _ _ => rfl

  have hInner3 : ∀ x y : R3, inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
    intro x y
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    change inner ℝ (x 0) (y 0) + inner ℝ (x 1) (y 1) + inner ℝ (x 2) (y 2) = _
    simp
    ring

  have hConv_poly : ∀ H : PolyCell3, Convex ℝ (polyCellSet H) := by
    intro H x hx y hy α β hα hβ hαβ hp hhp
    have hx_le : inner ℝ hp.1 x ≤ hp.2 := hx hp hhp
    have hy_le : inner ℝ hp.1 y ≤ hp.2 := hy hp hhp
    have hlin : inner ℝ hp.1 (α • x + β • y) = α * inner ℝ hp.1 x + β * inner ℝ hp.1 y := by
      simp only [hInner3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hlin]
    calc α * inner ℝ hp.1 x + β * inner ℝ hp.1 y
        ≤ α * hp.2 + β * hp.2 :=
          add_le_add (mul_le_mul_of_nonneg_left hx_le hα) (mul_le_mul_of_nonneg_left hy_le hβ)
      _ = (α + β) * hp.2 := by ring
      _ = hp.2 := by rw [hαβ, one_mul]

  have hConv3 : ∀ (a b c : R3) (lam₀ lam₁ lam₂ : ℝ),
      0 ≤ lam₀ → 0 ≤ lam₁ → 0 ≤ lam₂ → lam₀ + lam₁ + lam₂ = 1 →
      lam₀ • a + lam₁ • b + lam₂ • c ∈ convexHull ℝ ({a, b, c} : Set R3) := by
    intro a b c lam₀ lam₁ lam₂ h0 h1 h2 hsum
    have ha : a ∈ convexHull ℝ ({a, b, c} : Set R3) := subset_convexHull ℝ _ (by simp)
    have hb : b ∈ convexHull ℝ ({a, b, c} : Set R3) := subset_convexHull ℝ _ (by simp)
    have hc : c ∈ convexHull ℝ ({a, b, c} : Set R3) := subset_convexHull ℝ _ (by simp)
    have hconv : Convex ℝ (convexHull ℝ ({a, b, c} : Set R3)) := convex_convexHull ℝ _
    by_cases hs : lam₁ + lam₂ = 0
    · have h1_eq : lam₁ = 0 := by linarith
      have h2_eq : lam₂ = 0 := by linarith
      have h0_eq : lam₀ = 1 := by linarith
      simpa [h0_eq, h1_eq, h2_eq] using ha
    · have hs_pos : 0 < lam₁ + lam₂ := lt_of_le_of_ne (by linarith) (Ne.symm hs)
      let s₁₂ : ℝ := lam₁ + lam₂
      have hs_ne : s₁₂ ≠ 0 := hs
      let q : R3 := (lam₁ / s₁₂) • b + (lam₂ / s₁₂) • c
      have hq : q ∈ convexHull ℝ ({a, b, c} : Set R3) := by
        refine hconv hb hc (div_nonneg h1 (le_of_lt hs_pos)) (div_nonneg h2 (le_of_lt hs_pos)) ?_
        dsimp [s₁₂]
        field_simp [hs_ne]
      have haq : lam₀ • a + s₁₂ • q ∈ convexHull ℝ ({a, b, c} : Set R3) :=
        hconv ha hq h0 (le_of_lt hs_pos) (by dsimp [s₁₂]; linarith)
      have heq : lam₀ • a + s₁₂ • q = lam₀ • a + lam₁ • b + lam₂ • c := by
        dsimp [q]
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hs_ne, mul_div_cancel₀ _ hs_ne,
          add_assoc]
      rwa [heq] at haq

  have hCell_contain : ∀ (d : AnnTri3) (H : PolyCell3),
      triCentroid d ∈ polyCellSet H →
      (∀ hp ∈ H,
        (∀ y ∈ annTriSet d, inner ℝ hp.1 y ≤ hp.2) ∨
        (∀ y ∈ annTriSet d, hp.2 ≤ inner ℝ hp.1 y)) →
      annTriSet d ⊆ polyCellSet H := by
    intro d H hg hcaps
    refine convexHull_min ?_ (hConv_poly H)
    intro v hv
    have hd1 : d.1 ∈ annTriSet d := subset_convexHull ℝ _ (by simp)
    have hd2 : d.2.1 ∈ annTriSet d := subset_convexHull ℝ _ (by simp)
    have hd3 : d.2.2 ∈ annTriSet d := subset_convexHull ℝ _ (by simp)
    intro hp hhp
    have hg_hp : inner ℝ hp.1 (triCentroid d) ≤ hp.2 := hg hp hhp
    have hg_exp : inner ℝ hp.1 (triCentroid d) =
        (1 / 3 : ℝ) * (inner ℝ hp.1 d.1 + inner ℝ hp.1 d.2.1 + inner ℝ hp.1 d.2.2) := by
      unfold triCentroid
      simp only [hInner3, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
      ring
    rcases hcaps hp hhp with hle | hge
    · exact hle v (subset_convexHull ℝ _ hv)
    · have h1 : hp.2 ≤ inner ℝ hp.1 d.1 := hge d.1 hd1
      have h2 : hp.2 ≤ inner ℝ hp.1 d.2.1 := hge d.2.1 hd2
      have h3 : hp.2 ≤ inner ℝ hp.1 d.2.2 := hge d.2.2 hd3
      rcases hv with rfl | rfl | hv3
      · linarith
      · linarith
      · have hv3' : v = d.2.2 := hv3
        rw [hv3']
        linarith

  have hTriEqCell : ∀ τ : AnnTri3,
      ¬ Collinear ℝ ({τ.1, τ.2.1, τ.2.2} : Set R3) →
      annTriSet τ = polyCellSet (caps_triPolyCell3 τ) := by
    intro τ hτ
    let a : R3 := τ.1
    let b : R3 := τ.2.1
    let c : R3 := τ.2.2
    let u : R3 := b - a
    let v : R3 := c - a
    let n : R3 := crossR3 u v
    let w₁ : R3 := crossR3 n u
    let w₂ : R3 := crossR3 n (c - b)
    let w₃ : R3 := crossR3 n (a - c)
    let D : ℝ := n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2
    have hCaps_eq : caps_triPolyCell3 τ =
        [(n, inner ℝ n a), (-n, -inner ℝ n a),
         (-w₁, -inner ℝ w₁ a), (-w₂, -inner ℝ w₂ b), (-w₃, -inner ℝ w₃ c)] := rfl
    have hD_pos : 0 < D := by
      by_contra hnot
      have hD_le : D ≤ 0 := not_lt.mp hnot
      have hn0_sq : 0 ≤ n 0 ^ 2 := sq_nonneg (n 0)
      have hn1_sq : 0 ≤ n 1 ^ 2 := sq_nonneg (n 1)
      have hn2_sq : 0 ≤ n 2 ^ 2 := sq_nonneg (n 2)
      have hn0 : n 0 = 0 := by nlinarith [show D = n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 from rfl]
      have hn1 : n 1 = 0 := by nlinarith [show D = n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 from rfl]
      have hn2 : n 2 = 0 := by nlinarith [show D = n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 from rfl]
      have hcr0 : u 1 * v 2 - u 2 * v 1 = 0 := by simpa [n, hCross0] using hn0
      have hcr1 : u 2 * v 0 - u 0 * v 2 = 0 := by simpa [n, hCross1] using hn1
      have hcr2 : u 0 * v 1 - u 1 * v 0 = 0 := by simpa [n, hCross2] using hn2
      by_cases hba : b = a
      · apply hτ
        change Collinear ℝ ({a, b, c} : Set R3)
        rw [hba, Set.insert_eq_of_mem (Set.mem_insert a {c})]
        exact collinear_pair ℝ a c
      · let U : ℝ := u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2
        have hU_pos : 0 < U := by
          by_contra hU_not
          have hU_le : U ≤ 0 := not_lt.mp hU_not
          have hu0_sq : 0 ≤ u 0 ^ 2 := sq_nonneg (u 0)
          have hu1_sq : 0 ≤ u 1 ^ 2 := sq_nonneg (u 1)
          have hu2_sq : 0 ≤ u 2 ^ 2 := sq_nonneg (u 2)
          have hu0 : u 0 = 0 := by nlinarith [show U = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 from rfl]
          have hu1 : u 1 = 0 := by nlinarith [show U = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 from rfl]
          have hu2 : u 2 = 0 := by nlinarith [show U = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 from rfl]
          apply hba
          ext i
          fin_cases i
          · change b 0 = a 0; dsimp [u] at hu0; linarith
          · change b 1 = a 1; dsimp [u] at hu1; linarith
          · change b 2 = a 2; dsimp [u] at hu2; linarith
        have hU_ne : U ≠ 0 := ne_of_gt hU_pos
        let uv : ℝ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2
        let r_c : ℝ := uv / U
        have hL : ∀ i : Fin 3, U * v i = uv * u i := by
          intro i
          fin_cases i
          · change U * v 0 = uv * u 0
            have hid : U * v 0 - uv * u 0 =
                -u 1 * (u 0 * v 1 - u 1 * v 0) + u 2 * (u 2 * v 0 - u 0 * v 2) := by
              dsimp [U, uv]; ring
            linarith [hid, mul_eq_zero_of_right (-u 1) hcr2, mul_eq_zero_of_right (u 2) hcr1]
          · change U * v 1 = uv * u 1
            have hid : U * v 1 - uv * u 1 =
                -u 2 * (u 1 * v 2 - u 2 * v 1) + u 0 * (u 0 * v 1 - u 1 * v 0) := by
              dsimp [U, uv]; ring
            linarith [hid, mul_eq_zero_of_right (-u 2) hcr0, mul_eq_zero_of_right (u 0) hcr2]
          · change U * v 2 = uv * u 2
            have hid : U * v 2 - uv * u 2 =
                -u 0 * (u 2 * v 0 - u 0 * v 2) + u 1 * (u 1 * v 2 - u 2 * v 1) := by
              dsimp [U, uv]; ring
            linarith [hid, mul_eq_zero_of_right (-u 0) hcr1, mul_eq_zero_of_right (u 1) hcr0]
        have hc_eq : c = r_c • u + a := by
          ext i
          have hci : U * c i = uv * u i + U * a i := by
            calc U * c i = U * v i + U * a i := by dsimp [v]; ring
              _ = uv * u i + U * a i := by rw [hL i]
          change c i = (r_c • u + a) i
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, r_c]
          field_simp [hU_ne]
          linarith [hci]
        apply hτ
        change Collinear ℝ ({a, b, c} : Set R3)
        rw [collinear_iff_of_mem (Set.mem_insert a {b, c})]
        refine ⟨u, ?_⟩
        intro p hp
        rcases hp with rfl | rfl | hp3
        · exact ⟨0, by simp⟩
        · refine ⟨1, ?_⟩
          rw [one_smul, vadd_eq_add]
          dsimp [u]
          exact (sub_add_cancel b a).symm
        · have hp3' : p = c := hp3
          rw [hp3']
          refine ⟨r_c, ?_⟩
          rw [vadd_eq_add]
          exact hc_eq
    have hD_ne : D ≠ 0 := ne_of_gt hD_pos
    apply Set.Subset.antisymm
    · refine convexHull_min ?_ (hConv_poly (caps_triPolyCell3 τ))
      intro y hy
      rw [hCaps_eq]
      simp only [polyCellSet, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq]
      have hw1_u : inner ℝ w₁ (b - a) = 0 := by
        dsimp [w₁, n, u, v]
        simp only [hInner3, hCross0, hCross1, hCross2, PiLp.sub_apply]
        ring
      have hw1_v : inner ℝ w₁ (c - a) = D := by
        dsimp [w₁, D, n, u, v]
        simp only [hInner3, hCross0, hCross1, hCross2, PiLp.sub_apply]
        ring
      have hw2_cb : inner ℝ w₂ (c - b) = 0 := by
        dsimp [w₂, n, u, v]
        simp only [hInner3, hCross0, hCross1, hCross2, PiLp.sub_apply]
        ring
      have hw2_ab : inner ℝ w₂ (a - b) = D := by
        dsimp [w₂, D, n, u, v]
        simp only [hInner3, hCross0, hCross1, hCross2, PiLp.sub_apply]
        ring
      have hw3_ac : inner ℝ w₃ (a - c) = 0 := by
        dsimp [w₃, n, u, v]
        simp only [hInner3, hCross0, hCross1, hCross2, PiLp.sub_apply]
        ring
      have hw3_bc : inner ℝ w₃ (b - c) = D := by
        dsimp [w₃, D, n, u, v]
        simp only [hInner3, hCross0, hCross1, hCross2, PiLp.sub_apply]
        ring
      have hn_u : inner ℝ n (b - a) = 0 := by
        dsimp [n, u, v]
        simp only [hInner3, hCross0, hCross1, hCross2, PiLp.sub_apply]
        ring
      have hn_v : inner ℝ n (c - a) = 0 := by
        dsimp [n, u, v]
        simp only [hInner3, hCross0, hCross1, hCross2, PiLp.sub_apply]
        ring
      have hInner_sub : ∀ x y z : R3, inner ℝ x (y - z) = inner ℝ x y - inner ℝ x z :=
        fun x y z => inner_sub_right x y z
      rcases hy with rfl | rfl | hy3
      · refine ⟨le_rfl, ?_, ?_, ?_, ?_⟩
        · rw [inner_neg_left]
        · rw [inner_neg_left]
        · rw [inner_neg_left]; linarith [hInner_sub w₂ a b]
        · rw [inner_neg_left]; linarith [hInner_sub w₃ a c]
      · refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · linarith [hInner_sub n b a]
        · rw [inner_neg_left]; linarith [hInner_sub n b a]
        · rw [inner_neg_left]; linarith [hInner_sub w₁ b a]
        · rw [inner_neg_left]
        · rw [inner_neg_left]; linarith [hInner_sub w₃ b c]
      · have hy3' : y = c := hy3
        rw [hy3']
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · linarith [hInner_sub n c a]
        · rw [inner_neg_left]; linarith [hInner_sub n c a]
        · rw [inner_neg_left]; linarith [hInner_sub w₁ c a]
        · rw [inner_neg_left]; linarith [hInner_sub w₂ c b]
        · rw [inner_neg_left]
    · intro y hy
      rw [hCaps_eq] at hy
      simp only [polyCellSet, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, inner_neg_left] at hy
      rcases hy with ⟨h1, h2, h3, h4, h5⟩
      let μ₀ : ℝ := inner ℝ w₂ (y - b)
      let μ₁ : ℝ := inner ℝ w₃ (y - c)
      let μ₂ : ℝ := inner ℝ w₁ (y - a)
      let η : ℝ := inner ℝ n (y - a)
      have hη_zero : η = 0 := by
        dsimp [η]; rw [inner_sub_right]; linarith
      have hμ₀_nonneg : 0 ≤ μ₀ := by
        dsimp [μ₀]; rw [inner_sub_right]; linarith
      have hμ₁_nonneg : 0 ≤ μ₁ := by
        dsimp [μ₁]; rw [inner_sub_right]; linarith
      have hμ₂_nonneg : 0 ≤ μ₂ := by
        dsimp [μ₂]; rw [inner_sub_right]; linarith
      have hμ_sum : μ₀ + μ₁ + μ₂ = D := by
        dsimp [μ₀, μ₁, μ₂, D, w₁, w₂, w₃, n, u, v]
        simp only [hInner3, hCross0, hCross1, hCross2, PiLp.sub_apply]
        ring
      have hrec : ∀ i : Fin 3, D * y i = μ₀ * a i + μ₁ * b i + μ₂ * c i + η * n i := by
        intro i
        fin_cases i <;>
        · dsimp [μ₀, μ₁, μ₂, η, D, w₁, w₂, w₃, n, u, v]
          simp only [hInner3, hCross0, hCross1, hCross2, PiLp.sub_apply]
          ring
      let lam₀ : ℝ := μ₀ / D
      let lam₁ : ℝ := μ₁ / D
      let lam₂ : ℝ := μ₂ / D
      have hlam₀ : 0 ≤ lam₀ := div_nonneg hμ₀_nonneg (le_of_lt hD_pos)
      have hlam₁ : 0 ≤ lam₁ := div_nonneg hμ₁_nonneg (le_of_lt hD_pos)
      have hlam₂ : 0 ≤ lam₂ := div_nonneg hμ₂_nonneg (le_of_lt hD_pos)
      have hlam_sum : lam₀ + lam₁ + lam₂ = 1 := by
        dsimp [lam₀, lam₁, lam₂]
        field_simp [hD_ne]
        linarith [hμ_sum]
      have hy_eq : y = lam₀ • a + lam₁ • b + lam₂ • c := by
        ext i
        have hreci := hrec i
        rw [hη_zero, zero_mul, add_zero] at hreci
        change y i = (lam₀ • a + lam₁ • b + lam₂ • c) i
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, lam₀, lam₁, lam₂]
        field_simp [hD_ne]
        linarith [hreci]
      change y ∈ convexHull ℝ ({a, b, c} : Set R3)
      rw [hy_eq]
      exact hConv3 a b c lam₀ lam₁ lam₂ hlam₀ hlam₁ hlam₂ hlam_sum

  have hCore : ∀ (d τ : AnnTri3),
      ¬ Collinear ℝ ({τ.1, τ.2.1, τ.2.2} : Set R3) →
      triCentroid d ∈ annTriSet τ →
      (∀ hp ∈ caps_triPolyCell3 τ,
        (∀ y ∈ annTriSet d, inner ℝ hp.1 y ≤ hp.2) ∨
        (∀ y ∈ annTriSet d, hp.2 ≤ inner ℝ hp.1 y)) →
      annTriSet d ⊆ annTriSet τ := by
    intro d τ hτ hg hcaps
    have hEq := hTriEqCell τ hτ
    rw [hEq] at hg ⊢
    exact hCell_contain d (caps_triPolyCell3 τ) hg hcaps

  exact ⟨fun d τ _ _ _ hτ _ _ hg hcaps => hCore d τ hτ hg hcaps,
         fun _ _ _ d τ _ _ hτ _ _ hg hcaps => hCore d τ hτ hg hcaps⟩


theorem sq_tube_strip_collar_continuous_inj_gluing : ∀ (c_cut c₁ : ℝ) (p : ℝ × ℝ) (r₀ : ℝ) (g_col : R3 → R3)
      (s_cuts : List ℝ) (Ψ_al : Fin s_cuts.length → ℝ × ℝ → R3),
      0 < c_cut →
      c_cut < c₁ →
      0 < r₀ →
      ContinuousOn g_col {x : R3 | x ∈ sqTubeDom c₁ p r₀ ∧ c_cut ≤ |x 0|} →
      Set.InjOn g_col {x : R3 | x ∈ sqTubeDom c₁ p r₀ ∧ c_cut ≤ |x 0|} →
      2 ≤ s_cuts.length →
      List.IsChain (· < ·) s_cuts →
      (∀ s ∈ s_cuts, 0 < s ∧ s < 8 * r₀) →
      (∀ i : Fin s_cuts.length,
        ContinuousOn (Ψ_al i) (closedSquare2 1) ∧ Set.InjOn (Ψ_al i) (closedSquare2 1)) →
      (∀ i : Fin s_cuts.length,
        let i_nxt : Fin s_cuts.length :=
          ⟨(i.val + 1) % s_cuts.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
        let s_lo : ℝ := s_cuts[i.val]'i.isLt
        let s_hi : ℝ :=
          if i.val + 1 < s_cuts.length then s_cuts[i_nxt.val]'i_nxt.isLt
          else s_cuts[0]'(Nat.zero_lt_of_lt i.isLt) + 8 * r₀
        (∀ q₁ ∈ Set.Icc (-1 : ℝ) 1,
          let s := ((1 - q₁) / 2) * s_lo + ((1 + q₁) / 2) * s_hi
          Ψ_al i (q₁, -1) = g_col (sqTubePerimPt (-c_cut) p r₀ s) ∧
          Ψ_al i (q₁, 1) = g_col (sqTubePerimPt c_cut p r₀ s)) ∧
        (∀ q₂ ∈ Set.Icc (-1 : ℝ) 1, Ψ_al i (1, q₂) = Ψ_al i_nxt (-1, q₂))) →
      (∀ x ∈ sqTubeDom c₁ p r₀, c_cut < |x 0| →
        ∀ i : Fin s_cuts.length, ∀ q ∈ closedSquare2 1, g_col x ≠ Ψ_al i q) →
      (∀ x ∈ sqTubeDom c₁ p r₀, |x 0| = c_cut →
        ∀ i : Fin s_cuts.length, ∀ q ∈ closedSquare2 1, |q.2| < 1 → g_col x ≠ Ψ_al i q) →
      (∀ i j : Fin s_cuts.length, i ≠ j →
        let i_nxt : Fin s_cuts.length :=
          ⟨(i.val + 1) % s_cuts.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
        let j_nxt : Fin s_cuts.length :=
          ⟨(j.val + 1) % s_cuts.length, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩
        ∀ q ∈ closedSquare2 1, ∀ q' ∈ closedSquare2 1,
          Ψ_al i q = Ψ_al j q' →
          (q.1 = 1 ∧ j = i_nxt ∧ q' = (-1, q.2)) ∨
          (q.1 = -1 ∧ i = j_nxt ∧ q' = (1, q.2))) →
      ∃ f : R3 → R3,
        ContinuousOn f (sqTubeDom c₁ p r₀) ∧
        Set.InjOn f (sqTubeDom c₁ p r₀) ∧
        (∀ x ∈ sqTubeDom c₁ p r₀, c_cut ≤ |x 0| → f x = g_col x) ∧
        (∀ i : Fin s_cuts.length,
          let i_nxt : Fin s_cuts.length :=
            ⟨(i.val + 1) % s_cuts.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
          let s_lo : ℝ := s_cuts[i.val]'i.isLt
          let s_hi : ℝ :=
            if i.val + 1 < s_cuts.length then s_cuts[i_nxt.val]'i_nxt.isLt
            else s_cuts[0]'(Nat.zero_lt_of_lt i.isLt) + 8 * r₀
          ∀ x₀ ∈ Set.Icc (-c_cut) c_cut, ∀ s ∈ Set.Icc s_lo s_hi,
            f (sqTubePerimPt x₀ p r₀ s) =
              Ψ_al i ((2 * s - (s_lo + s_hi)) / (s_hi - s_lo), x₀ / c_cut)) :=
by
  intro c_cut c₁ p r₀ g_col s_cuts Ψ_al hc_pos hc_lt hr₀_pos hCont_col hInj_col
    hLen2 hSorted hValid_s hStrip hSeam hDisjStrictCol hDisjRimInt hCross
  classical
  have hc₁_pos : 0 < c₁ := lt_trans hc_pos hc_lt
  have hc_ne : c_cut ≠ 0 := ne_of_gt hc_pos
  have hr₀_ne : r₀ ≠ 0 := ne_of_gt hr₀_pos
  have h8r_pos : 0 < 8 * r₀ := by linarith
  have hCont_coord : ∀ j : Fin 3, Continuous (fun x : R3 => x j) :=
    fun j => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j
  have hR3_ext : ∀ {x y : R3}, x 0 = y 0 → x 1 = y 1 → x 2 = y 2 → x = y := by
    intro x y h0 h1 h2
    ext j; fin_cases j
    · exact h0
    · exact h1
    · exact h2

  
  have hPeriodicCont : ∀ {α : Type} [TopologicalSpace α] {P : ℝ} {g : ℝ → α},
      0 < P → (∀ s : ℝ, g (s + P) = g s) → ContinuousOn g (Set.Icc 0 P) → Continuous g := by
    intro α _ P g hP hPer hOn
    have hPerInt : ∀ (k : ℤ) (s : ℝ), g (s + (k : ℝ) * P) = g s := by
      intro k
      induction k using Int.induction_on with
      | zero => intro s; simp
      | succ k ih =>
        intro s; push_cast
        have h1 : s + ((k : ℝ) + 1) * P = (s + (k : ℝ) * P) + P := by ring
        have ih_s := ih s; push_cast at ih_s
        rw [h1, hPer]; exact ih_s
      | pred k ih =>
        intro s; push_cast
        have h2 : (s + (-(k : ℝ) - 1) * P) + P = s + (-(k : ℝ)) * P := by ring
        calc g (s + (-(k : ℝ) - 1) * P)
            = g ((s + (-(k : ℝ) - 1) * P) + P) := (hPer _).symm
          _ = g (s + (-(k : ℝ)) * P) := by rw [h2]
          _ = g (s + ((-(k : ℤ) : ℤ) : ℝ) * P) := by push_cast; rfl
          _ = g s := ih s
    have hOn2 : ContinuousOn g (Set.Icc P (2 * P)) := by
      have hShift : ContinuousOn (fun s : ℝ => g (s - P)) (Set.Icc P (2 * P)) :=
        hOn.comp (continuous_id.sub continuous_const).continuousOn
          (fun s ⟨hs1, hs2⟩ => ⟨by linarith, by linarith⟩)
      refine hShift.congr (fun s _ => ?_)
      have hEq := hPer (s - P); rwa [sub_add_cancel] at hEq
    have hUnionEq : Set.Icc (0 : ℝ) (2 * P) = Set.Icc 0 P ∪ Set.Icc P (2 * P) := by
      ext s; simp only [Set.mem_Icc, Set.mem_union]
      exact ⟨fun ⟨h0, h2⟩ => (le_total s P).elim (fun h => Or.inl ⟨h0, h⟩) (fun h => Or.inr ⟨h, h2⟩),
        fun h => h.elim (fun ⟨h0, h1⟩ => ⟨by linarith, by linarith⟩)
          (fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩)⟩
    have hOn02 : ContinuousOn g (Set.Icc 0 (2 * P)) := by
      rw [hUnionEq]; exact hOn.union_of_isClosed hOn2 isClosed_Icc isClosed_Icc
    rw [continuous_iff_continuousAt]
    intro s₀
    let m : ℤ := Int.floor (s₀ / P) - 1
    have hfl_lo : (Int.floor (s₀ / P) : ℝ) * P ≤ s₀ :=
      (le_div_iff₀ hP).mp (Int.floor_le (s₀ / P))
    have hfl_hi : s₀ < ((Int.floor (s₀ / P) : ℝ) + 1) * P :=
      (div_lt_iff₀ hP).mp (Int.lt_floor_add_one (s₀ / P))
    have hm_cast : (m : ℝ) = (Int.floor (s₀ / P) : ℝ) - 1 := by dsimp [m]; push_cast; ring
    have hs₀_gt : (m : ℝ) * P < s₀ := by rw [hm_cast]; linarith
    have hs₀_lt : s₀ < ((m : ℝ) + 2) * P := by rw [hm_cast]; linarith
    have hOnM : ContinuousOn g (Set.Icc ((m : ℝ) * P) (((m : ℝ) + 2) * P)) := by
      have hShift : ContinuousOn (fun s : ℝ => g (s - (m : ℝ) * P))
          (Set.Icc ((m : ℝ) * P) (((m : ℝ) + 2) * P)) :=
        hOn02.comp (continuous_id.sub continuous_const).continuousOn
          (fun s ⟨hs1, hs2⟩ => ⟨by linarith, by linarith⟩)
      refine hShift.congr (fun s _ => ?_)
      have hEq := hPerInt m (s - (m : ℝ) * P); rwa [sub_add_cancel] at hEq
    exact hOnM.continuousAt (Icc_mem_nhds hs₀_gt hs₀_lt)

  have hPerimPt0 : ∀ x₀ : ℝ, ∀ s : ℝ, (sqTubePerimPt x₀ p r₀ s) 0 = x₀ := fun _ _ => rfl
  have hPerimPt1 : ∀ x₀ : ℝ, ∀ s : ℝ,
      (sqTubePerimPt x₀ p r₀ s) 1 = p.1 + (sqPerimParam r₀ s).1 := fun _ _ => rfl
  have hPerimPt2 : ∀ x₀ : ℝ, ∀ s : ℝ,
      (sqTubePerimPt x₀ p r₀ s) 2 = p.2 + (sqPerimParam r₀ s).2 := fun _ _ => rfl

  have hSqPerim_eval : ∀ {r s : ℝ}, 0 < r → 0 ≤ s → s < 8 * r →
      sqPerimParam r s =
        if s < 2 * r then (r, -r + s)
        else if s < 4 * r then (3 * r - s, r)
        else if s < 6 * r then (-r, 5 * r - s)
        else (-7 * r + s, -r) := by
    intro r s hr hs0 hs8
    have hr_not_le : ¬ r ≤ 0 := not_le.mpr hr
    have h8r : 0 < 8 * r := by linarith
    have hfl : Int.floor (s / (8 * r)) = 0 := by
      rw [Int.floor_eq_iff]
      exact ⟨by simpa using div_nonneg hs0 (le_of_lt h8r),
        by simpa using (div_lt_one h8r).mpr hs8⟩
    unfold sqPerimParam
    rw [if_neg hr_not_le]; dsimp only; rw [hfl]; simp

  have hSqPerim_max : ∀ {r : ℝ} (s : ℝ), 0 < r →
      max (|(sqPerimParam r s).1|) (|(sqPerimParam r s).2|) = r := by
    intro r s hr
    have hr_not_le : ¬ r ≤ 0 := not_le.mpr hr
    have h8r : 0 < 8 * r := by linarith
    unfold sqPerimParam
    rw [if_neg hr_not_le]; dsimp only
    set u : ℝ := s - 8 * r * (Int.floor (s / (8 * r)) : ℝ)
    have hu_lo : 0 ≤ u := by
      have h1 : (Int.floor (s / (8 * r)) : ℝ) * (8 * r) ≤ s :=
        (le_div_iff₀ h8r).mp (Int.floor_le (s / (8 * r)))
      dsimp only [u]; linarith
    have hu_hi : u < 8 * r := by
      have h1 : s < ((Int.floor (s / (8 * r)) : ℝ) + 1) * (8 * r) :=
        (div_lt_iff₀ h8r).mp (Int.lt_floor_add_one (s / (8 * r)))
      dsimp only [u]; linarith
    split_ifs with h2 h4 h6
    · dsimp only; rw [abs_of_pos hr]; exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)
    · dsimp only; rw [abs_of_pos hr]; exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)
    · dsimp only; rw [abs_neg, abs_of_pos hr]; exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)
    · dsimp only; rw [abs_neg, abs_of_pos hr]; exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)

  have hPerimPt_mem_dom : ∀ {c : ℝ} {x₀ : ℝ} (s : ℝ),
      |x₀| ≤ c → sqTubePerimPt x₀ p r₀ s ∈ sqTubeDom c p r₀ := by
    intro c x₀ s hx₀
    refine ⟨hx₀, ?_⟩
    rw [hPerimPt1, hPerimPt2, add_sub_cancel_left, add_sub_cancel_left]
    exact hSqPerim_max s hr₀_pos

  have hSqPerim_period : ∀ {r : ℝ} (s : ℝ), 0 < r →
      sqPerimParam r (s + 8 * r) = sqPerimParam r s := by
    intro r s hr
    have hr_not_le : ¬ r ≤ 0 := not_le.mpr hr
    have h8r_ne : (8 * r : ℝ) ≠ 0 := ne_of_gt (by linarith)
    have hdiv : (s + 8 * r) / (8 * r) = s / (8 * r) + 1 := by field_simp [h8r_ne]
    unfold sqPerimParam
    rw [if_neg hr_not_le, if_neg hr_not_le]; dsimp only
    rw [hdiv, Int.floor_add_one]; push_cast
    have hsub : s + 8 * r - 8 * r * ((Int.floor (s / (8 * r)) : ℝ) + 1) =
        s - 8 * r * (Int.floor (s / (8 * r)) : ℝ) := by ring
    rw [hsub]

  have hSqPerim_period_int : ∀ {r : ℝ}, 0 < r → ∀ (k : ℤ) (s : ℝ),
      sqPerimParam r (s + 8 * r * (k : ℝ)) = sqPerimParam r s := by
    intro r hr k
    induction k using Int.induction_on with
    | zero => intro s; simp
    | succ k ih =>
      intro s; push_cast
      have h1 : s + 8 * r * ((k : ℝ) + 1) = (s + 8 * r * (k : ℝ)) + 8 * r := by ring
      have ih_s := ih s; push_cast at ih_s
      rw [h1, hSqPerim_period _ hr, ih_s]
    | pred k ih =>
      intro s; push_cast
      have h2 : (s + 8 * r * (-(k : ℝ) - 1)) + 8 * r = s + 8 * r * (-(k : ℝ)) := by ring
      calc sqPerimParam r (s + 8 * r * (-(k : ℝ) - 1))
          = sqPerimParam r ((s + 8 * r * (-(k : ℝ) - 1)) + 8 * r) := (hSqPerim_period _ hr).symm
        _ = sqPerimParam r (s + 8 * r * (-(k : ℝ))) := by rw [h2]
        _ = sqPerimParam r (s + 8 * r * ((-(k : ℤ) : ℤ) : ℝ)) := by push_cast; rfl
        _ = sqPerimParam r s := ih s

  have hSqPerim_coord : ∀ {r w₁ w₂ : ℝ}, 0 < r → max (|w₁|) (|w₂|) = r →
      0 ≤ (sqPerimCoord w₁ w₂).2 ∧ (sqPerimCoord w₁ w₂).2 < 8 * r ∧
      sqPerimParam r (sqPerimCoord w₁ w₂).2 = (w₁, w₂) := by
    intro r w₁ w₂ hr hmax
    have hr_ne : r ≠ 0 := ne_of_gt hr
    rcases max_le_iff.mp (le_of_eq hmax) with ⟨hw₁_abs, hw₂_abs⟩
    rcases abs_le.mp hw₁_abs with ⟨hw₁_lo, hw₁_hi⟩
    rcases abs_le.mp hw₂_abs with ⟨hw₂_lo, hw₂_hi⟩
    unfold sqPerimCoord; dsimp only; rw [hmax, if_neg hr_ne]
    split_ifs with hB1 hB2 hB3
    · rcases hB1 with ⟨rfl, hw₂_lt⟩
      refine ⟨by linarith, by linarith, ?_⟩
      rw [hSqPerim_eval hr (by linarith) (by linarith), if_pos (by linarith)]
      ext <;> dsimp <;> ring
    · rcases hB2 with ⟨rfl, hw₁_gt⟩
      refine ⟨by linarith, by linarith, ?_⟩
      rw [hSqPerim_eval hr (by linarith) (by linarith), if_neg (by linarith), if_pos (by linarith)]
      ext <;> dsimp <;> ring
    · rcases hB3 with ⟨hw₁_eq, hw₂_gt⟩
      refine ⟨by linarith, by linarith, ?_⟩
      rw [hSqPerim_eval hr (by linarith) (by linarith),
        if_neg (by linarith), if_neg (by linarith), if_pos (by linarith)]
      ext <;> dsimp <;> linarith
    · have hw₂_eq : w₂ = -r := by
        rcases max_choice (|w₁|) (|w₂|) with hm1 | hm2
        · rw [hm1] at hmax
          rcases (abs_eq (le_of_lt hr)).mp hmax with h1p | h1n
          · exfalso
            rcases lt_or_eq_of_le hw₂_hi with hlt | heq
            · exact hB1 ⟨h1p, hlt⟩
            · exact hB2 ⟨heq, by linarith⟩
          · have hnot : ¬ (-r < w₂) := fun hgt => hB3 ⟨h1n, hgt⟩
            linarith
        · rw [hm2] at hmax
          rcases (abs_eq (le_of_lt hr)).mp hmax with h2p | h2n
          · exfalso
            rcases lt_or_eq_of_le hw₁_lo with hlt | heq
            · exact hB2 ⟨h2p, hlt⟩
            · exact hB3 ⟨heq.symm, by linarith⟩
          · exact h2n
      have hw₁_lt : w₁ < r := by
        rcases lt_or_eq_of_le hw₁_hi with hlt | heq
        · exact hlt
        · exfalso; exact hB1 ⟨heq, by linarith⟩
      refine ⟨by linarith, by linarith, ?_⟩
      rw [hSqPerim_eval hr (by linarith) (by linarith),
        if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)]
      ext <;> dsimp <;> linarith

  have hSqPerim_leftInv : ∀ {r u : ℝ}, 0 < r → 0 ≤ u → u < 8 * r →
      (sqPerimCoord (sqPerimParam r u).1 (sqPerimParam r u).2).2 = u := by
    intro r u hr hu0 hu8
    have hr_ne : r ≠ 0 := ne_of_gt hr
    have hmax := hSqPerim_max u hr
    rw [hSqPerim_eval hr hu0 hu8] at hmax ⊢
    by_cases h2 : u < 2 * r
    · rw [if_pos h2] at hmax ⊢
      unfold sqPerimCoord; dsimp only; rw [hmax, if_neg hr_ne, if_pos ⟨rfl, by linarith⟩]; ring
    · by_cases h4 : u < 4 * r
      · rw [if_neg h2, if_pos h4] at hmax ⊢
        unfold sqPerimCoord; dsimp only
        rw [hmax, if_neg hr_ne, if_neg (fun h => by linarith [h.2]),
          if_pos ⟨rfl, by linarith⟩]; ring
      · by_cases h6 : u < 6 * r
        · rw [if_neg h2, if_neg h4, if_pos h6] at hmax ⊢
          unfold sqPerimCoord; dsimp only
          rw [hmax, if_neg hr_ne, if_neg (fun h => by linarith [h.1]),
            if_neg (fun h => by linarith [h.2]), if_pos ⟨rfl, by linarith⟩]; ring
        · rw [if_neg h2, if_neg h4, if_neg h6] at hmax ⊢
          unfold sqPerimCoord; dsimp only
          rw [hmax, if_neg hr_ne, if_neg (fun h => by linarith [h.1]),
            if_neg (fun h => by linarith [h.1]), if_neg (fun h => by linarith [h.2])]; ring

  have hSqPerim_eq_iff : ∀ {r : ℝ}, 0 < r → ∀ s₁ s₂ : ℝ,
      sqPerimParam r s₁ = sqPerimParam r s₂ ↔ ∃ k : ℤ, s₁ - s₂ = 8 * r * (k : ℝ) := by
    intro r hr s₁ s₂
    have h8r : 0 < 8 * r := by linarith
    constructor
    · intro hEq
      let k₁ : ℤ := Int.floor (s₁ / (8 * r))
      let k₂ : ℤ := Int.floor (s₂ / (8 * r))
      let u₁ : ℝ := s₁ - 8 * r * (k₁ : ℝ)
      let u₂ : ℝ := s₂ - 8 * r * (k₂ : ℝ)
      have hu₁_0 : 0 ≤ u₁ := by
        have := (le_div_iff₀ h8r).mp (Int.floor_le (s₁ / (8 * r)))
        dsimp [u₁, k₁]; linarith
      have hu₁_8 : u₁ < 8 * r := by
        have := (div_lt_iff₀ h8r).mp (Int.lt_floor_add_one (s₁ / (8 * r)))
        dsimp [u₁, k₁]; linarith
      have hu₂_0 : 0 ≤ u₂ := by
        have := (le_div_iff₀ h8r).mp (Int.floor_le (s₂ / (8 * r)))
        dsimp [u₂, k₂]; linarith
      have hu₂_8 : u₂ < 8 * r := by
        have := (div_lt_iff₀ h8r).mp (Int.lt_floor_add_one (s₂ / (8 * r)))
        dsimp [u₂, k₂]; linarith
      have hp₁ : sqPerimParam r s₁ = sqPerimParam r u₁ := by
        have hs₁ : s₁ = u₁ + 8 * r * (k₁ : ℝ) := by dsimp [u₁]; ring
        rw [hs₁, hSqPerim_period_int hr k₁ u₁]
      have hp₂ : sqPerimParam r s₂ = sqPerimParam r u₂ := by
        have hs₂ : s₂ = u₂ + 8 * r * (k₂ : ℝ) := by dsimp [u₂]; ring
        rw [hs₂, hSqPerim_period_int hr k₂ u₂]
      have hu_eq : u₁ = u₂ := by
        calc u₁ = (sqPerimCoord (sqPerimParam r u₁).1 (sqPerimParam r u₁).2).2 :=
              (hSqPerim_leftInv hr hu₁_0 hu₁_8).symm
          _ = (sqPerimCoord (sqPerimParam r u₂).1 (sqPerimParam r u₂).2).2 := by
              rw [← hp₁, hEq, hp₂]
          _ = u₂ := hSqPerim_leftInv hr hu₂_0 hu₂_8
      refine ⟨k₁ - k₂, ?_⟩
      push_cast; dsimp [u₁, u₂] at hu_eq; linarith
    · rintro ⟨k, hk⟩
      have hs₁ : s₁ = s₂ + 8 * r * (k : ℝ) := by linarith
      rw [hs₁, hSqPerim_period_int hr k s₂]

  have hCont_sqPerim : ∀ {r : ℝ}, 0 < r → Continuous (sqPerimParam r) := by
    intro r hr
    refine hPeriodicCont (by linarith : 0 < 8 * r) (fun s => hSqPerim_period s hr) ?_
    have hOn02 : ContinuousOn (sqPerimParam r) (Set.Icc 0 (2 * r)) := by
      have hC02 : Continuous (fun s : ℝ => (r, -r + s)) :=
        continuous_const.prodMk (continuous_const.add continuous_id)
      refine hC02.continuousOn.congr ?_
      intro s ⟨hs0, hs2⟩
      rcases lt_or_eq_of_le hs2 with hlt | rfl
      · rw [hSqPerim_eval hr hs0 (by linarith), if_pos hlt]
      · rw [hSqPerim_eval hr hs0 (by linarith), if_neg (lt_irrefl _), if_pos (by linarith)]
        ext <;> dsimp <;> ring
    have hOn24 : ContinuousOn (sqPerimParam r) (Set.Icc (2 * r) (4 * r)) := by
      have hC24 : Continuous (fun s : ℝ => (3 * r - s, r)) :=
        (continuous_const.sub continuous_id).prodMk continuous_const
      refine hC24.continuousOn.congr ?_
      intro s ⟨hs2, hs4⟩
      rcases lt_or_eq_of_le hs4 with hlt | rfl
      · rw [hSqPerim_eval hr (by linarith) (by linarith), if_neg (by linarith), if_pos hlt]
      · rw [hSqPerim_eval hr (by linarith) (by linarith),
          if_neg (by linarith), if_neg (lt_irrefl _), if_pos (by linarith)]
        ext <;> dsimp <;> ring
    have hOn46 : ContinuousOn (sqPerimParam r) (Set.Icc (4 * r) (6 * r)) := by
      have hC46 : Continuous (fun s : ℝ => (-r, 5 * r - s)) :=
        continuous_const.prodMk (continuous_const.sub continuous_id)
      refine hC46.continuousOn.congr ?_
      intro s ⟨hs4, hs6⟩
      rcases lt_or_eq_of_le hs6 with hlt | rfl
      · rw [hSqPerim_eval hr (by linarith) (by linarith),
          if_neg (by linarith), if_neg (by linarith), if_pos hlt]
      · rw [hSqPerim_eval hr (by linarith) (by linarith),
          if_neg (by linarith), if_neg (by linarith), if_neg (lt_irrefl _)]
        ext <;> dsimp <;> ring
    have hOn68 : ContinuousOn (sqPerimParam r) (Set.Icc (6 * r) (8 * r)) := by
      have hC68 : Continuous (fun s : ℝ => (-7 * r + s, -r)) :=
        (continuous_const.add continuous_id).prodMk continuous_const
      refine hC68.continuousOn.congr ?_
      intro s ⟨hs6, hs8⟩
      rcases lt_or_eq_of_le hs8 with hlt | rfl
      · rw [hSqPerim_eval hr (by linarith) hlt,
          if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)]
      · have hp : sqPerimParam r (8 * r) = sqPerimParam r 0 := by
          simpa using hSqPerim_period (0 : ℝ) hr
        rw [hp, hSqPerim_eval hr le_rfl (by linarith), if_pos (by linarith)]
        ext <;> dsimp <;> ring
    have hU1 : Set.Icc (0 : ℝ) (4 * r) = Set.Icc 0 (2 * r) ∪ Set.Icc (2 * r) (4 * r) := by
      ext s; simp only [Set.mem_Icc, Set.mem_union]
      exact ⟨fun ⟨h0, h4⟩ => (le_total s (2 * r)).elim (fun h => Or.inl ⟨h0, h⟩) (fun h => Or.inr ⟨h, h4⟩),
        fun h => h.elim (fun ⟨h0, h2⟩ => ⟨h0, by linarith⟩) (fun ⟨h2, h4⟩ => ⟨by linarith, h4⟩)⟩
    have hU2 : Set.Icc (0 : ℝ) (6 * r) = Set.Icc 0 (4 * r) ∪ Set.Icc (4 * r) (6 * r) := by
      ext s; simp only [Set.mem_Icc, Set.mem_union]
      exact ⟨fun ⟨h0, h6⟩ => (le_total s (4 * r)).elim (fun h => Or.inl ⟨h0, h⟩) (fun h => Or.inr ⟨h, h6⟩),
        fun h => h.elim (fun ⟨h0, h4⟩ => ⟨h0, by linarith⟩) (fun ⟨h4, h6⟩ => ⟨by linarith, h6⟩)⟩
    have hU3 : Set.Icc (0 : ℝ) (8 * r) = Set.Icc 0 (6 * r) ∪ Set.Icc (6 * r) (8 * r) := by
      ext s; simp only [Set.mem_Icc, Set.mem_union]
      exact ⟨fun ⟨h0, h8⟩ => (le_total s (6 * r)).elim (fun h => Or.inl ⟨h0, h⟩) (fun h => Or.inr ⟨h, h8⟩),
        fun h => h.elim (fun ⟨h0, h6⟩ => ⟨h0, by linarith⟩) (fun ⟨h6, h8⟩ => ⟨by linarith, h8⟩)⟩
    rw [hU3]
    refine ContinuousOn.union_of_isClosed ?_ hOn68 isClosed_Icc isClosed_Icc
    rw [hU2]
    refine ContinuousOn.union_of_isClosed ?_ hOn46 isClosed_Icc isClosed_Icc
    rw [hU1]
    exact ContinuousOn.union_of_isClosed hOn02 hOn24 isClosed_Icc isClosed_Icc

  let E : ℝ × ℝ → R3 := fun q => sqTubePerimPt q.1 p r₀ q.2
  have hCont_E : Continuous E := by
    have hC := hCont_sqPerim hr₀_pos
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun j => ?_)
    fin_cases j <;> dsimp [E, sqTubePerimPt, BraidClosure.mkR3]
    · exact continuous_fst
    · exact continuous_const.add (continuous_fst.comp (hC.comp continuous_snd))
    · exact continuous_const.add (continuous_snd.comp (hC.comp continuous_snd))

  
  have hN_pos : 0 < s_cuts.length := by omega
  have hScuts_lt : ∀ (a b : ℕ) (ha : a < s_cuts.length) (hb : b < s_cuts.length),
      a < b → s_cuts[a]'ha < s_cuts[b]'hb :=
    List.pairwise_iff_getElem.mp (List.IsChain.pairwise hSorted)
  have hScuts_le : ∀ (a b : ℕ) (ha : a < s_cuts.length) (hb : b < s_cuts.length),
      a ≤ b → s_cuts[a]'ha ≤ s_cuts[b]'hb := by
    intro a b ha hb hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (hScuts_lt a b ha hb hlt)
  have hScuts_bounds : ∀ (a : ℕ) (ha : a < s_cuts.length),
      0 < s_cuts[a]'ha ∧ s_cuts[a]'ha < 8 * r₀ :=
    fun a ha => hValid_s _ (List.getElem_mem ha)

  let iNxt : Fin s_cuts.length → Fin s_cuts.length := fun i =>
    ⟨(i.val + 1) % s_cuts.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
  let sLo : Fin s_cuts.length → ℝ := fun i => s_cuts[i.val]'i.isLt
  let sHi : Fin s_cuts.length → ℝ := fun i =>
    if i.val + 1 < s_cuts.length then s_cuts[(iNxt i).val]'(iNxt i).isLt
    else s_cuts[0]'(Nat.zero_lt_of_lt i.isLt) + 8 * r₀

  have hStripBounds : ∀ i : Fin s_cuts.length,
      s_cuts[0]'hN_pos ≤ sLo i ∧
      sLo i < sHi i ∧
      sHi i - sLo i < 8 * r₀ ∧
      sHi i ≤ s_cuts[0]'hN_pos + 8 * r₀ := by
    intro i
    have h0_le : s_cuts[0]'hN_pos ≤ sLo i :=
      hScuts_le 0 i.val hN_pos i.isLt (Nat.zero_le _)
    have h0_bd := hScuts_bounds 0 hN_pos
    have hi_bd := hScuts_bounds i.val i.isLt
    refine ⟨h0_le, ?_⟩
    by_cases hlt : i.val + 1 < s_cuts.length
    · have hmod : (iNxt i).val = i.val + 1 := Nat.mod_eq_of_lt hlt
      have hlt_s : sLo i < s_cuts[(iNxt i).val]'(iNxt i).isLt :=
        hScuts_lt i.val (iNxt i).val i.isLt (iNxt i).isLt (by omega)
      have hHi_bd := hScuts_bounds (iNxt i).val (iNxt i).isLt
      dsimp only [sHi]; rw [if_pos hlt]
      exact ⟨hlt_s, by linarith, by linarith⟩
    · have hi_pos : 0 < i.val := by have := i.isLt; omega
      have h0_lt_i : s_cuts[0]'hN_pos < sLo i :=
        hScuts_lt 0 i.val hN_pos i.isLt hi_pos
      dsimp only [sHi]; rw [if_neg hlt]
      exact ⟨by linarith, by linarith, le_rfl⟩

  have hHalfOpenUnique : ∀ (i j : Fin s_cuts.length) {s s' : ℝ},
      sLo i ≤ s → s < sHi i → sLo j ≤ s' → s' < sHi j →
      sqPerimParam r₀ s = sqPerimParam r₀ s' → i = j ∧ s = s' := by
    intro i j s s' hsi_lo hsi_hi hsj_lo hsj_hi hEqPerim
    have hBi := hStripBounds i
    have hBj := hStripBounds j
    obtain ⟨k, hk⟩ := (hSqPerim_eq_iff hr₀_pos s s').mp hEqPerim
    have hk_div : (k : ℝ) = (s - s') / (8 * r₀) := by
      rw [hk, mul_div_cancel_left₀ _ (ne_of_gt h8r_pos)]
    have hk_gt : (-1 : ℝ) < (k : ℝ) := by rw [hk_div, lt_div_iff₀ h8r_pos]; linarith
    have hk_lt : (k : ℝ) < (1 : ℝ) := by rw [hk_div, div_lt_iff₀ h8r_pos]; linarith
    have hk_gt_z : (-1 : ℤ) < k := by exact_mod_cast hk_gt
    have hk_lt_z : k < (1 : ℤ) := by exact_mod_cast hk_lt
    have hk0 : k = 0 := by omega
    have hs_eq : s = s' := by rw [hk0] at hk; push_cast at hk; linarith
    refine ⟨?_, hs_eq⟩
    have hNotLt : ∀ (a b : Fin s_cuts.length) {u v : ℝ},
        sLo a ≤ u → u < sHi a → sLo b ≤ v → u = v → ¬ (a.val < b.val) := by
      intro a b u v ha_lo ha_hi hb_lo huv hab
      have hlt_a : a.val + 1 < s_cuts.length := by have := b.isLt; omega
      have hmod_a : (iNxt a).val = a.val + 1 := Nat.mod_eq_of_lt hlt_a
      have hle_ab : s_cuts[(iNxt a).val]'(iNxt a).isLt ≤ sLo b :=
        hScuts_le (iNxt a).val b.val (iNxt a).isLt b.isLt (by omega)
      dsimp only [sHi] at ha_hi
      rw [if_pos hlt_a] at ha_hi
      linarith
    have hn1 := hNotLt i j hsi_lo hsi_hi hsj_lo hs_eq
    have hn2 := hNotLt j i hsj_lo hsj_hi hsi_lo hs_eq.symm
    exact Fin.ext (by omega)

  let i_0 : Fin s_cuts.length := ⟨0, hN_pos⟩
  let i_L : Fin s_cuts.length := ⟨s_cuts.length - 1, by omega⟩
  let lookupStrip : ℝ → Fin s_cuts.length × ℝ := fun s_x =>
    if h0 : s_x < s_cuts[0]'hN_pos then
      (i_L, s_x + 8 * r₀)
    else if _hL : s_cuts[i_L.val]'i_L.isLt ≤ s_x then
      (i_L, s_x)
    else
      let S_le : Finset (Fin s_cuts.length) :=
        Finset.univ.filter (fun j : Fin s_cuts.length => s_cuts[j.val]'j.isLt ≤ s_x)
      (S_le.max' ⟨i_0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp h0⟩⟩, s_x)

  have hLookup_spec : ∀ {s_x : ℝ}, 0 ≤ s_x → s_x < 8 * r₀ →
      sLo (lookupStrip s_x).1 ≤ (lookupStrip s_x).2 ∧
      (lookupStrip s_x).2 < sHi (lookupStrip s_x).1 ∧
      sqPerimParam r₀ (lookupStrip s_x).2 = sqPerimParam r₀ s_x := by
    intro s_x hs_lo hs_hi
    have hiL_not_lt : ¬ (i_L.val + 1 < s_cuts.length) := by dsimp [i_L]; omega
    have hsHi_L : sHi i_L = s_cuts[0]'hN_pos + 8 * r₀ := by
      dsimp only [sHi]; rw [if_neg hiL_not_lt]
    have h0_bd := hScuts_bounds 0 hN_pos
    have hL_bd := hScuts_bounds i_L.val i_L.isLt
    by_cases h0 : s_x < s_cuts[0]'hN_pos
    · dsimp only [lookupStrip]; rw [dif_pos h0]; dsimp only
      rw [hsHi_L]
      exact ⟨by dsimp [sLo]; linarith, by linarith, hSqPerim_period s_x hr₀_pos⟩
    · by_cases hL : s_cuts[i_L.val]'i_L.isLt ≤ s_x
      · dsimp only [lookupStrip]; rw [dif_neg h0, dif_pos hL]; dsimp only
        rw [hsHi_L]
        exact ⟨hL, by linarith, rfl⟩
      · dsimp only [lookupStrip]; rw [dif_neg h0, dif_neg hL]; dsimp only
        let S_le : Finset (Fin s_cuts.length) :=
          Finset.univ.filter (fun j : Fin s_cuts.length => s_cuts[j.val]'j.isLt ≤ s_x)
        have hS_ne : S_le.Nonempty :=
          ⟨i_0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp h0⟩⟩
        set i_star : Fin s_cuts.length := S_le.max' hS_ne
        have hi_mem : i_star ∈ S_le := Finset.max'_mem S_le hS_ne
        have hi_lo : sLo i_star ≤ s_x := (Finset.mem_filter.mp hi_mem).2
        have hi_ne_L : i_star.val ≠ s_cuts.length - 1 := by
          intro hEqVal
          have hi_eq : i_star = i_L := Fin.ext hEqVal
          rw [hi_eq] at hi_lo
          exact hL hi_lo
        have hi_lt : i_star.val + 1 < s_cuts.length := by
          have := i_star.isLt; omega
        have hi_mod : (iNxt i_star).val = i_star.val + 1 := Nat.mod_eq_of_lt hi_lt
        have hi_hi : s_x < sHi i_star := by
          dsimp only [sHi]; rw [if_pos hi_lt]
          by_contra hNotLt
          have hNxt_mem : iNxt i_star ∈ S_le :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hNotLt⟩
          have hLeMax : iNxt i_star ≤ i_star := Finset.le_max' S_le (iNxt i_star) hNxt_mem
          have hValLe : (iNxt i_star).val ≤ i_star.val := hLeMax
          omega
        exact ⟨hi_lo, hi_hi, rfl⟩

  
  let q1Of : Fin s_cuts.length → ℝ → ℝ := fun i s =>
    (2 * s - (sLo i + sHi i)) / (sHi i - sLo i)

  have hS_of_q1 : ∀ (i : Fin s_cuts.length) (s : ℝ),
      ((1 - q1Of i s) / 2) * sLo i + ((1 + q1Of i s) / 2) * sHi i = s := by
    intro i s
    have hDiff_ne : sHi i - sLo i ≠ 0 := ne_of_gt (by linarith [(hStripBounds i).2.1])
    dsimp only [q1Of]; field_simp [hDiff_ne]; ring

  have hQ1_lo : ∀ i : Fin s_cuts.length, q1Of i (sLo i) = -1 := by
    intro i
    have hDiff_ne : sHi i - sLo i ≠ 0 := ne_of_gt (by linarith [(hStripBounds i).2.1])
    dsimp only [q1Of]; field_simp [hDiff_ne]; ring

  have hQ1_hi : ∀ i : Fin s_cuts.length, q1Of i (sHi i) = 1 := by
    intro i
    have hDiff_ne : sHi i - sLo i ≠ 0 := ne_of_gt (by linarith [(hStripBounds i).2.1])
    dsimp only [q1Of]; field_simp [hDiff_ne]; ring

  have hQ1_Icc : ∀ (i : Fin s_cuts.length) {s : ℝ},
      s ∈ Set.Icc (sLo i) (sHi i) → q1Of i s ∈ Set.Icc (-1 : ℝ) 1 := by
    intro i s hs
    have hDiff_pos : 0 < sHi i - sLo i := by linarith [(hStripBounds i).2.1]
    dsimp only [q1Of]
    exact ⟨(le_div_iff₀ hDiff_pos).mpr (by linarith [hs.1]),
      (div_le_iff₀ hDiff_pos).mpr (by linarith [hs.2])⟩

  have hQ1_lt1 : ∀ (i : Fin s_cuts.length) {s : ℝ},
      s < sHi i → q1Of i s < 1 := by
    intro i s hs
    have hDiff_pos : 0 < sHi i - sLo i := by linarith [(hStripBounds i).2.1]
    dsimp only [q1Of]
    exact (div_lt_iff₀ hDiff_pos).mpr (by linarith)

  let f : R3 → R3 := fun x =>
    if c_cut ≤ |x 0| then g_col x
    else
      let res := lookupStrip (sqPerimCoord (x 1 - p.1) (x 2 - p.2)).2
      Ψ_al res.1 (q1Of res.1 res.2, x 0 / c_cut)

  have hCol_f : ∀ x ∈ sqTubeDom c₁ p r₀, c_cut ≤ |x 0| → f x = g_col x := by
    intro x _ hx
    dsimp only [f]; exact if_pos hx

  have hCore_decomp : ∀ {x : R3}, x ∈ sqTubeDom c₁ p r₀ → ¬ (c_cut ≤ |x 0|) →
      ∃ (i : Fin s_cuts.length) (s : ℝ),
        sLo i ≤ s ∧ s < sHi i ∧
        sqPerimParam r₀ s = (x 1 - p.1, x 2 - p.2) ∧
        x = sqTubePerimPt (x 0) p r₀ s ∧
        f x = Ψ_al i (q1Of i s, x 0 / c_cut) ∧
        (q1Of i s, x 0 / c_cut) ∈ closedSquare2 1 ∧
        q1Of i s < 1 ∧
        |x 0 / c_cut| < 1 := by
    intro x hx_dom hx_not
    have hx_lt : |x 0| < c_cut := not_le.mp hx_not
    obtain ⟨hsx_lo, hsx_hi, hsx_eq⟩ := hSqPerim_coord hr₀_pos hx_dom.2
    let res := lookupStrip (sqPerimCoord (x 1 - p.1) (x 2 - p.2)).2
    obtain ⟨hres_lo, hres_hi, hres_perim⟩ := hLookup_spec hsx_lo hsx_hi
    have hPerimEq : sqPerimParam r₀ res.2 = (x 1 - p.1, x 2 - p.2) :=
      hres_perim.trans hsx_eq
    have hx_eq : x = sqTubePerimPt (x 0) p r₀ res.2 := by
      refine hR3_ext rfl ?_ ?_
      · rw [hPerimPt1, hPerimEq]; dsimp; ring
      · rw [hPerimPt2, hPerimEq]; dsimp; ring
    have hq1_mem : q1Of res.1 res.2 ∈ Set.Icc (-1 : ℝ) 1 :=
      hQ1_Icc res.1 ⟨hres_lo, le_of_lt hres_hi⟩
    have hq2_lt : |x 0 / c_cut| < 1 := by
      rw [abs_div, abs_of_pos hc_pos]
      exact (div_lt_one hc_pos).mpr hx_lt
    have hq_sq : (q1Of res.1 res.2, x 0 / c_cut) ∈ closedSquare2 1 :=
      ⟨abs_le.mpr hq1_mem, le_of_lt hq2_lt⟩
    refine ⟨res.1, res.2, hres_lo, hres_hi, hPerimEq, hx_eq, ?_, hq_sq,
      hQ1_lt1 res.1 hres_hi, hq2_lt⟩
    dsimp only [f]; exact if_neg hx_not

  have hStripEval : ∀ (i : Fin s_cuts.length) {x₀ s : ℝ},
      x₀ ∈ Set.Icc (-c_cut) c_cut → s ∈ Set.Icc (sLo i) (sHi i) →
      f (sqTubePerimPt x₀ p r₀ s) = Ψ_al i (q1Of i s, x₀ / c_cut) := by
    intro i x₀ s hx₀ hs
    let x : R3 := sqTubePerimPt x₀ p r₀ s
    have hx₀_abs : |x₀| ≤ c_cut := abs_le.mpr hx₀
    have hx_dom : x ∈ sqTubeDom c₁ p r₀ :=
      hPerimPt_mem_dom s (le_trans hx₀_abs (le_of_lt hc_lt))
    have hq₁ : q1Of i s ∈ Set.Icc (-1 : ℝ) 1 := hQ1_Icc i hs
    have hq₂ : x₀ / c_cut ∈ Set.Icc (-1 : ℝ) 1 := by
      refine abs_le.mp ?_
      rw [abs_div, abs_of_pos hc_pos]
      exact (div_le_one hc_pos).mpr hx₀_abs
    by_cases hx_col : c_cut ≤ |x 0|
    · have hfx : f x = g_col x := hCol_f x hx_dom hx_col
      rw [hPerimPt0] at hx_col
      have h_abs_eq : |x₀| = c_cut := le_antisymm hx₀_abs hx_col
      rcases (abs_eq (le_of_lt hc_pos)).mp h_abs_eq with rfl | rfl
      · have hSeamTop := ((hSeam i).1 (q1Of i s) hq₁).2
        dsimp only at hSeamTop
        rw [hS_of_q1 i s] at hSeamTop
        rw [hfx, div_self hc_ne, ← hSeamTop]
      · have hSeamBot := ((hSeam i).1 (q1Of i s) hq₁).1
        dsimp only at hSeamBot
        rw [hS_of_q1 i s] at hSeamBot
        have hdiv_neg : (-c_cut) / c_cut = (-1 : ℝ) := by field_simp [hc_ne]
        rw [hfx, hdiv_neg, ← hSeamBot]
    · obtain ⟨i_star, s_star, hs_lo, hs_hi, hs_perim, _, hfx, _, _, _⟩ :=
        hCore_decomp hx_dom hx_col
      have hPerim_s : sqPerimParam r₀ s_star = sqPerimParam r₀ s := by
        rw [hs_perim]
        dsimp only [x]
        rw [hPerimPt1, hPerimPt2, add_sub_cancel_left, add_sub_cancel_left]
      rw [hPerimPt0] at hfx
      rcases lt_or_eq_of_le hs.2 with hs_lt | rfl
      · obtain ⟨rfl, rfl⟩ := hHalfOpenUnique i_star i hs_lo hs_hi hs.1 hs_lt hPerim_s
        exact hfx
      · have hPerim_nxt : sqPerimParam r₀ (sLo (iNxt i)) = sqPerimParam r₀ (sHi i) := by
          by_cases hlt : i.val + 1 < s_cuts.length
          · dsimp only [sHi]; rw [if_pos hlt]
          · have hi_eq : iNxt i = ⟨0, hN_pos⟩ := by
              ext
              dsimp [iNxt]
              have hEqLen : i.val + 1 = s_cuts.length := by have := i.isLt; omega
              rw [hEqLen, Nat.mod_self]
            dsimp only [sHi]
            rw [if_neg hlt, hi_eq]
            exact (hSqPerim_period (s_cuts[0]'hN_pos) hr₀_pos).symm
        have hNxt_lt : sLo (iNxt i) < sHi (iNxt i) := (hStripBounds (iNxt i)).2.1
        obtain ⟨rfl, rfl⟩ := hHalfOpenUnique i_star (iNxt i) hs_lo hs_hi le_rfl hNxt_lt
          (hPerim_s.trans hPerim_nxt.symm)
        have hSeamVert := (hSeam i).2 (x₀ / c_cut) hq₂
        rw [hfx, hQ1_lo (iNxt i), ← hSeamVert, hQ1_hi i]

  
  let D : Fin s_cuts.length → Set (ℝ × ℝ) :=
    fun i => Set.Icc (-c_cut) c_cut ×ˢ Set.Icc (sLo i) (sHi i)
  let S_i : Fin s_cuts.length → Set R3 := fun i => E '' D i
  let S_core : Set R3 := ⋃ i : Fin s_cuts.length, S_i i
  let α : Fin s_cuts.length → ℝ × ℝ → ℝ × ℝ := fun i q => (q1Of i q.2, q.1 / c_cut)
  let g : Fin s_cuts.length → ℝ × ℝ → R3 := fun i q => Ψ_al i (α i q)

  have hClosed_D : ∀ i : Fin s_cuts.length, IsClosed (D i) :=
    fun _ => isClosed_Icc.prod isClosed_Icc
  have hComp_D : ∀ i : Fin s_cuts.length, IsCompact (D i) :=
    fun _ => isCompact_Icc.prod isCompact_Icc
  have hClosed_Score : IsClosed S_core :=
    isClosed_iUnion_of_finite fun i => ((hComp_D i).image hCont_E).isClosed

  have hCont_α : ∀ i : Fin s_cuts.length, Continuous (α i) := by
    intro i
    refine Continuous.prodMk ?_ (continuous_fst.div_const _)
    dsimp [q1Of]
    exact ((continuous_const.mul continuous_snd).sub continuous_const).div_const _

  have hMaps_α : ∀ i : Fin s_cuts.length, Set.MapsTo (α i) (D i) (closedSquare2 1) := by
    intro i q ⟨hq1, hq2⟩
    refine ⟨abs_le.mpr (hQ1_Icc i hq2), ?_⟩
    dsimp [α]
    rw [abs_div, abs_of_pos hc_pos]
    exact (div_le_one hc_pos).mpr (abs_le.mpr hq1)

  have hCont_g : ∀ i : Fin s_cuts.length, ContinuousOn (g i) (D i) :=
    fun i => (hStrip i).1.comp (hCont_α i).continuousOn (hMaps_α i)

  have hfE_eq_g : ∀ (i : Fin s_cuts.length) {q : ℝ × ℝ}, q ∈ D i → f (E q) = g i q :=
    fun i {_} ⟨hq1, hq2⟩ => hStripEval i hq1 hq2

  have hCont_Score : ContinuousOn f S_core := by
    rw [continuousOn_iff_isClosed]
    intro t ht
    let u : Set R3 := ⋃ i : Fin s_cuts.length, E '' (D i ∩ g i ⁻¹' t)
    have hClosed_u : IsClosed u := by
      refine isClosed_iUnion_of_finite fun i => ?_
      have hCl : IsClosed (D i ∩ g i ⁻¹' t) :=
        (hCont_g i).preimage_isClosed_of_isClosed (hClosed_D i) ht
      have hCp : IsCompact (D i ∩ g i ⁻¹' t) :=
        (hComp_D i).of_isClosed_subset hCl Set.inter_subset_left
      exact (hCp.image hCont_E).isClosed
    refine ⟨u, hClosed_u, ?_⟩
    ext y
    simp only [Set.mem_inter_iff, Set.mem_preimage, S_core, S_i, u, Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨hfy, ⟨i, q, hqD, rfl⟩⟩
      have hgy : g i q ∈ t := by rwa [← hfE_eq_g i hqD]
      exact ⟨⟨i, q, ⟨hqD, hgy⟩, rfl⟩, ⟨i, q, hqD, rfl⟩⟩
    · rintro ⟨⟨i, q, ⟨hqD, hgy⟩, rfl⟩, _⟩
      have hfy : f (E q) ∈ t := by rwa [hfE_eq_g i hqD]
      exact ⟨hfy, ⟨i, q, hqD, rfl⟩⟩

  let D_col : Set R3 := {x : R3 | x ∈ sqTubeDom c₁ p r₀ ∧ c_cut ≤ |x 0|}
  have hClosed_dom : IsClosed (sqTubeDom c₁ p r₀) :=
    (isClosed_le (hCont_coord 0).abs continuous_const).inter
      (isClosed_eq (((hCont_coord 1).sub continuous_const).abs.max
        ((hCont_coord 2).sub continuous_const).abs) continuous_const)
  have hClosed_Dcol : IsClosed D_col :=
    hClosed_dom.inter (isClosed_le continuous_const (hCont_coord 0).abs)
  have hCont_f_col : ContinuousOn f D_col :=
    hCont_col.congr (fun x hx => hCol_f x hx.1 hx.2)

  have hDom_union : sqTubeDom c₁ p r₀ = D_col ∪ S_core := by
    ext x
    simp only [Set.mem_union, D_col, Set.mem_setOf_eq, S_core, S_i, Set.mem_iUnion, Set.mem_image]
    constructor
    · intro hx_dom
      by_cases hx_col : c_cut ≤ |x 0|
      · exact Or.inl ⟨hx_dom, hx_col⟩
      · obtain ⟨i_star, s_star, hs_lo, hs_hi, _, hx_eq, _, _, _, _⟩ :=
          hCore_decomp hx_dom hx_col
        have hx0_mem : x 0 ∈ Set.Icc (-c_cut) c_cut :=
          abs_le.mp (le_of_lt (not_le.mp hx_col))
        exact Or.inr ⟨i_star, (x 0, s_star), ⟨hx0_mem, ⟨hs_lo, le_of_lt hs_hi⟩⟩, hx_eq.symm⟩
    · rintro (⟨hx_dom, _⟩ | ⟨i, ⟨x₀, s⟩, ⟨hx₀, _⟩, rfl⟩)
      · exact hx_dom
      · exact hPerimPt_mem_dom s (le_trans (abs_le.mpr hx₀) (le_of_lt hc_lt))

  have hCont_f : ContinuousOn f (sqTubeDom c₁ p r₀) := by
    rw [hDom_union]
    exact hCont_f_col.union_of_isClosed hCont_Score hClosed_Dcol hClosed_Score

  
  have hInj_f : Set.InjOn f (sqTubeDom c₁ p r₀) := by
    intro x hx_dom x' hx'_dom hEq
    by_cases hx : c_cut ≤ |x 0|
    · by_cases hx' : c_cut ≤ |x' 0|
      · rw [hCol_f x hx_dom hx, hCol_f x' hx'_dom hx'] at hEq
        exact hInj_col ⟨hx_dom, hx⟩ ⟨hx'_dom, hx'⟩ hEq
      · exfalso
        obtain ⟨i', s', _, _, _, _, hfx', hq'_sq, _, hq'2_lt⟩ := hCore_decomp hx'_dom hx'
        rw [hCol_f x hx_dom hx, hfx'] at hEq
        rcases lt_or_eq_of_le hx with hlt | heq
        · exact hDisjStrictCol x hx_dom hlt i' _ hq'_sq hEq
        · exact hDisjRimInt x hx_dom heq.symm i' _ hq'_sq hq'2_lt hEq
    · by_cases hx' : c_cut ≤ |x' 0|
      · exfalso
        obtain ⟨i, s, _, _, _, _, hfx, hq_sq, _, hq2_lt⟩ := hCore_decomp hx_dom hx
        rw [hfx, hCol_f x' hx'_dom hx'] at hEq
        rcases lt_or_eq_of_le hx' with hlt | heq
        · exact hDisjStrictCol x' hx'_dom hlt i _ hq_sq hEq.symm
        · exact hDisjRimInt x' hx'_dom heq.symm i _ hq_sq hq2_lt hEq.symm
      · obtain ⟨i, s, _, _, _, hx_eq, hfx, hq_sq, hq1_lt, _⟩ := hCore_decomp hx_dom hx
        obtain ⟨i', s', _, _, _, hx'_eq, hfx', hq'_sq, hq'1_lt, _⟩ := hCore_decomp hx'_dom hx'
        rw [hfx, hfx'] at hEq
        have hi_eq : i = i' := by
          by_contra hne
          rcases hCross i i' hne _ hq_sq _ hq'_sq hEq with ⟨h1, _, _⟩ | ⟨_, _, hq'_pair⟩
          · dsimp only at h1; linarith
          · have h1' : q1Of i' s' = 1 := congrArg Prod.fst hq'_pair
            linarith
        subst hi_eq
        have hq_eq := (hStrip i).2 hq_sq hq'_sq hEq
        have hq1_eq : q1Of i s = q1Of i s' := congrArg Prod.fst hq_eq
        have hq2_eq : x 0 / c_cut = x' 0 / c_cut := congrArg Prod.snd hq_eq
        have hx0_eq : x 0 = x' 0 := by
          have := congrArg (· * c_cut) hq2_eq
          dsimp only at this
          rwa [div_mul_cancel₀ _ hc_ne, div_mul_cancel₀ _ hc_ne] at this
        have hs_eq : s = s' := by
          calc s = ((1 - q1Of i s) / 2) * sLo i + ((1 + q1Of i s) / 2) * sHi i :=
                (hS_of_q1 i s).symm
            _ = ((1 - q1Of i s') / 2) * sLo i + ((1 + q1Of i s') / 2) * sHi i := by
                rw [hq1_eq]
            _ = s' := hS_of_q1 i s'
        rw [hx_eq, hx'_eq, hx0_eq, hs_eq]

  exact ⟨f, hCont_f, hInj_f, hCol_f, fun i x₀ hx₀ s hs => hStripEval i hx₀ hs⟩


theorem sq_tube_perim_wall_subrect_strip_charts : ∀ (p : ℝ × ℝ) (r₀ : ℝ) (s_cuts : List ℝ),
      0 < r₀ →
      2 ≤ s_cuts.length →
      List.IsChain (· < ·) s_cuts →
      (∀ s ∈ s_cuts, 0 < s ∧ s < 8 * r₀ ∧ s ≠ 2 * r₀ ∧ s ≠ 4 * r₀ ∧ s ≠ 6 * r₀) →
      ∃ (B_wall : Fin 4 → List ℝ)
        (idx_wall : (k : Fin 4) → Fin ((B_wall k).length - 1) → Fin s_cuts.length × ℝ),
        (∀ k : Fin 4,
          2 ≤ (B_wall k).length ∧
          List.Pairwise (· < ·) (B_wall k) ∧
          (∀ h0 : 0 < (B_wall k).length, (B_wall k)[0]'h0 = 2 * (k.val : ℝ) * r₀) ∧
          (∀ hL : (B_wall k).length - 1 < (B_wall k).length,
            (B_wall k)[(B_wall k).length - 1]'hL = 2 * ((k.val + 1 : ℕ) : ℝ) * r₀)) ∧
        (∀ (k : Fin 4) (x : R3),
          max (|x 1 - p.1|) (|x 2 - p.2|) = r₀ →
          (if k.val = 0 then x 1 = p.1 + r₀
           else if k.val = 1 then x 2 = p.2 + r₀
           else if k.val = 2 then x 1 = p.1 - r₀
           else x 2 = p.2 - r₀) →
          let s_x : ℝ :=
            if k.val = 0 then (x 2 - p.2) + r₀
            else if k.val = 1 then 3 * r₀ - (x 1 - p.1)
            else if k.val = 2 then 5 * r₀ - (x 2 - p.2)
            else 7 * r₀ + (x 1 - p.1)
          2 * (k.val : ℝ) * r₀ ≤ s_x ∧ s_x ≤ 2 * ((k.val + 1 : ℕ) : ℝ) * r₀) ∧
        (∀ (k : Fin 4) (r : Fin ((B_wall k).length - 1)),
          let a := (B_wall k)[r.val]'(Nat.lt_of_lt_of_le r.isLt (Nat.sub_le _ _))
          let b := (B_wall k)[r.val + 1]'(Nat.add_lt_of_lt_sub r.isLt)
          let i := (idx_wall k r).1
          let σ := (idx_wall k r).2
          let i_nxt : Fin s_cuts.length :=
            ⟨(i.val + 1) % s_cuts.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
          let s_lo : ℝ := s_cuts[i.val]'i.isLt
          let s_hi : ℝ :=
            if i.val + 1 < s_cuts.length then s_cuts[i_nxt.val]'i_nxt.isLt
            else s_cuts[0]'(Nat.zero_lt_of_lt i.isLt) + 8 * r₀
          s_lo < s_hi ∧ s_lo ≤ a + σ ∧ b + σ ≤ s_hi ∧
          ∀ x : R3,
            (if k.val = 0 then x 1 = p.1 + r₀
             else if k.val = 1 then x 2 = p.2 + r₀
             else if k.val = 2 then x 1 = p.1 - r₀
             else x 2 = p.2 - r₀) →
            let s_x : ℝ :=
              if k.val = 0 then (x 2 - p.2) + r₀
              else if k.val = 1 then 3 * r₀ - (x 1 - p.1)
              else if k.val = 2 then 5 * r₀ - (x 2 - p.2)
              else 7 * r₀ + (x 1 - p.1)
            a ≤ s_x → s_x ≤ b →
            x = sqTubePerimPt (x 0) p r₀ (s_x + σ)) :=
by
  classical
  intro p r₀ s_cuts hr₀ hLen2 hChain hValid_s
  have h8r_pos : 0 < 8 * r₀ := by linarith
  have h8r_ne : 8 * r₀ ≠ 0 := ne_of_gt h8r_pos
  have hr_not_le : ¬ (r₀ ≤ 0) := not_le.mpr hr₀
  have hSqPerim_eval : ∀ s : ℝ, 0 ≤ s → s < 8 * r₀ →
      sqPerimParam r₀ s =
        if s < 2 * r₀ then (r₀, -r₀ + s)
        else if s < 4 * r₀ then (3 * r₀ - s, r₀)
        else if s < 6 * r₀ then (-r₀, 5 * r₀ - s)
        else (-7 * r₀ + s, -r₀) := by
    intro s hs0 hs8
    have hfl : Int.floor (s / (8 * r₀)) = 0 := by
      rw [Int.floor_eq_iff]
      norm_num
      exact ⟨div_nonneg hs0 (le_of_lt h8r_pos), (div_lt_one h8r_pos).mpr hs8⟩
    unfold sqPerimParam
    rw [if_neg hr_not_le]
    dsimp only
    rw [hfl]
    simp only [Int.cast_zero, mul_zero, sub_zero]
  have hSqPerim_period : ∀ s : ℝ, sqPerimParam r₀ (s + 8 * r₀) = sqPerimParam r₀ s := by
    intro s
    have hdiv : (s + 8 * r₀) / (8 * r₀) = s / (8 * r₀) + 1 := by
      rw [add_div, div_self h8r_ne]
    have hfl : Int.floor ((s + 8 * r₀) / (8 * r₀)) = Int.floor (s / (8 * r₀)) + 1 := by
      rw [hdiv, Int.floor_add_one]
    have hu : (s + 8 * r₀) - 8 * r₀ * (Int.floor ((s + 8 * r₀) / (8 * r₀)) : ℝ) =
        s - 8 * r₀ * (Int.floor (s / (8 * r₀)) : ℝ) := by
      rw [hfl, Int.cast_add, Int.cast_one]
      ring
    unfold sqPerimParam
    rw [if_neg hr_not_le, if_neg hr_not_le]
    dsimp only
    rw [hu]
  have hP0 : sqPerimParam r₀ 0 = (r₀, -r₀) := by
    rw [hSqPerim_eval 0 le_rfl h8r_pos, if_pos (by linarith)]
    ext <;> dsimp <;> ring
  have hP2 : sqPerimParam r₀ (2 * r₀) = (r₀, r₀) := by
    rw [hSqPerim_eval (2 * r₀) (by linarith) (by linarith),
      if_neg (by linarith), if_pos (by linarith)]
    ext <;> dsimp <;> ring
  have hP4 : sqPerimParam r₀ (4 * r₀) = (-r₀, r₀) := by
    rw [hSqPerim_eval (4 * r₀) (by linarith) (by linarith),
      if_neg (by linarith), if_neg (by linarith), if_pos (by linarith)]
    ext <;> dsimp <;> ring
  have hP6 : sqPerimParam r₀ (6 * r₀) = (-r₀, -r₀) := by
    rw [hSqPerim_eval (6 * r₀) (by linarith) (by linarith),
      if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)]
    ext <;> dsimp <;> ring
  have hP8 : sqPerimParam r₀ (8 * r₀) = (r₀, -r₀) := by
    rw [show 8 * r₀ = 0 + 8 * r₀ by ring, hSqPerim_period 0, hP0]
  have hPt_of_param : ∀ (x : R3) (s : ℝ),
      sqPerimParam r₀ s = (x 1 - p.1, x 2 - p.2) →
      x = sqTubePerimPt (x 0) p r₀ s := by
    intro x s hpar
    have h1 : (sqPerimParam r₀ s).1 = x 1 - p.1 := congrArg Prod.fst hpar
    have h2 : (sqPerimParam r₀ s).2 = x 2 - p.2 := congrArg Prod.snd hpar
    have hc0 : (sqTubePerimPt (x 0) p r₀ s) 0 = x 0 := rfl
    have hc1 : (sqTubePerimPt (x 0) p r₀ s) 1 = p.1 + (sqPerimParam r₀ s).1 := rfl
    have hc2 : (sqTubePerimPt (x 0) p r₀ s) 2 = p.2 + (sqPerimParam r₀ s).2 := rfl
    ext j
    fin_cases j
    · exact hc0.symm
    · change x 1 = (sqTubePerimPt (x 0) p r₀ s) 1
      rw [hc1, h1]; ring
    · change x 2 = (sqTubePerimPt (x 0) p r₀ s) 2
      rw [hc2, h2]; ring
  let wLo : Fin 4 → ℝ := fun k => 2 * (k.val : ℝ) * r₀
  let wHi : Fin 4 → ℝ := fun k => 2 * ((k.val + 1 : ℕ) : ℝ) * r₀
  let wallEq : Fin 4 → R3 → Prop := fun k x =>
    if k.val = 0 then x 1 = p.1 + r₀
    else if k.val = 1 then x 2 = p.2 + r₀
    else if k.val = 2 then x 1 = p.1 - r₀
    else x 2 = p.2 - r₀
  let s_wall : Fin 4 → R3 → ℝ := fun k x =>
    if k.val = 0 then (x 2 - p.2) + r₀
    else if k.val = 1 then 3 * r₀ - (x 1 - p.1)
    else if k.val = 2 then 5 * r₀ - (x 2 - p.2)
    else 7 * r₀ + (x 1 - p.1)
  have hSwall_range : ∀ (k : Fin 4) (x : R3),
      max (|x 1 - p.1|) (|x 2 - p.2|) = r₀ →
      wallEq k x →
      wLo k ≤ s_wall k x ∧ s_wall k x ≤ wHi k := by
    intro k x hmax _
    have h1 : |x 1 - p.1| ≤ r₀ := by linarith [le_max_left (|x 1 - p.1|) (|x 2 - p.2|)]
    have h2 : |x 2 - p.2| ≤ r₀ := by linarith [le_max_right (|x 1 - p.1|) (|x 2 - p.2|)]
    rcases abs_le.mp h1 with ⟨h1_lo, h1_hi⟩
    rcases abs_le.mp h2 with ⟨h2_lo, h2_hi⟩
    fin_cases k <;> simp [wLo, wHi, s_wall] <;> constructor <;> linarith
  have hPerimParamWall : ∀ (k : Fin 4) (x : R3),
      wallEq k x →
      wLo k ≤ s_wall k x →
      s_wall k x ≤ wHi k →
      sqPerimParam r₀ (s_wall k x) = (x 1 - p.1, x 2 - p.2) := by
    intro k x hwall hlo hhi
    fin_cases k
    · dsimp [wallEq, wLo, wHi, s_wall] at hwall hlo hhi ⊢
      norm_num at hlo hhi
      have hlo0 : 0 ≤ x 2 - p.2 + r₀ := by linarith
      have hhi2 : x 2 - p.2 + r₀ ≤ 2 * r₀ := by linarith
      rcases lt_or_eq_of_le hhi2 with hlt | heq
      · rw [hSqPerim_eval _ hlo0 (by linarith), if_pos hlt]
        ext <;> dsimp <;> linarith
      · rw [heq, hP2]
        ext <;> dsimp <;> linarith
    · dsimp [wallEq, wLo, wHi, s_wall] at hwall hlo hhi ⊢
      norm_num at hlo hhi
      have hlo2 : 2 * r₀ ≤ 3 * r₀ - (x 1 - p.1) := by linarith
      have hhi4 : 3 * r₀ - (x 1 - p.1) ≤ 4 * r₀ := by linarith
      rcases lt_or_eq_of_le hhi4 with hlt | heq
      · rw [hSqPerim_eval _ (by linarith) (by linarith), if_neg (by linarith), if_pos hlt]
        ext <;> dsimp <;> linarith
      · rw [heq, hP4]
        ext <;> dsimp <;> linarith
    · dsimp [wallEq, wLo, wHi, s_wall] at hwall hlo hhi ⊢
      norm_num at hlo hhi
      have hlo4 : 4 * r₀ ≤ 5 * r₀ - (x 2 - p.2) := by linarith
      have hhi6 : 5 * r₀ - (x 2 - p.2) ≤ 6 * r₀ := by linarith
      rcases lt_or_eq_of_le hhi6 with hlt | heq
      · rw [hSqPerim_eval _ (by linarith) (by linarith),
          if_neg (by linarith), if_neg (by linarith), if_pos hlt]
        ext <;> dsimp <;> linarith
      · rw [heq, hP6]
        ext <;> dsimp <;> linarith
    · dsimp [wallEq, wLo, wHi, s_wall] at hwall hlo hhi ⊢
      norm_num at hlo hhi
      have hlo6 : 6 * r₀ ≤ 7 * r₀ + (x 1 - p.1) := by linarith
      have hhi8 : 7 * r₀ + (x 1 - p.1) ≤ 8 * r₀ := by linarith
      rcases lt_or_eq_of_le hhi8 with hlt | heq
      · rw [hSqPerim_eval _ (by linarith) hlt,
          if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)]
        ext <;> dsimp <;> linarith
      · rw [heq, hP8]
        ext <;> dsimp <;> linarith
  have hPair_cuts : List.Pairwise (· < ·) s_cuts := List.IsChain.pairwise hChain
  let L_wall : Fin 4 → List ℝ := fun k =>
    s_cuts.filter (fun s => decide (wLo k < s ∧ s < wHi k))
  let B_wall : Fin 4 → List ℝ := fun k => (wLo k :: L_wall k) ++ [wHi k]
  have hwBounds : ∀ k : Fin 4, 0 ≤ wLo k ∧ wLo k < wHi k ∧ wHi k ≤ 8 * r₀ := by
    intro k
    have hk0 : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg k.val
    have hk4 : ((k.val + 1 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast (Nat.succ_le_of_lt k.isLt)
    have hk1 : ((k.val + 1 : ℕ) : ℝ) = (k.val : ℝ) + 1 := by push_cast; rfl
    dsimp [wLo, wHi]
    refine ⟨mul_nonneg (by linarith) (le_of_lt hr₀), ?_, ?_⟩
    · rw [hk1]
      have hstep : 2 * ((k.val : ℝ) + 1) * r₀ = 2 * (k.val : ℝ) * r₀ + 2 * r₀ := by ring
      linarith
    · calc 2 * ((k.val + 1 : ℕ) : ℝ) * r₀
          ≤ 2 * 4 * r₀ := mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hr₀)
        _ = 8 * r₀ := by ring
  have hB_props : ∀ k : Fin 4,
      2 ≤ (B_wall k).length ∧
      List.Pairwise (· < ·) (B_wall k) ∧
      (∀ h0 : 0 < (B_wall k).length, (B_wall k)[0]'h0 = 2 * (k.val : ℝ) * r₀) ∧
      (∀ hL : (B_wall k).length - 1 < (B_wall k).length,
        (B_wall k)[(B_wall k).length - 1]'hL = 2 * ((k.val + 1 : ℕ) : ℝ) * r₀) := by
    intro k
    have hL_mem : ∀ s ∈ L_wall k, wLo k < s ∧ s < wHi k := by
      intro s hs
      simpa [L_wall] using (List.mem_filter.mp hs).2
    have hPair_L : List.Pairwise (· < ·) (L_wall k) := hPair_cuts.filter _
    have hPair_B : List.Pairwise (· < ·) (B_wall k) := by
      change List.Pairwise (· < ·) (wLo k :: (L_wall k ++ [wHi k]))
      rw [List.pairwise_cons]
      refine ⟨?_, ?_⟩
      · intro s hs
        rcases List.mem_append.mp hs with hsL | hsH
        · exact (hL_mem s hsL).1
        · simp only [List.mem_singleton] at hsH
          rw [hsH]
          exact (hwBounds k).2.1
      · rw [List.pairwise_append]
        refine ⟨hPair_L, List.pairwise_singleton (· < ·) (wHi k), ?_⟩
        intro s hs t ht
        simp only [List.mem_singleton] at ht
        rw [ht]
        exact (hL_mem s hs).2
    refine ⟨?_, hPair_B, ?_, ?_⟩
    · simp [B_wall]
    · intro h0
      rfl
    · intro hL
      have hlen : (wLo k :: L_wall k).length = (B_wall k).length - 1 := by
        simp [B_wall]
      change ((wLo k :: L_wall k) ++ [wHi k])[(B_wall k).length - 1]'hL = wHi k
      rw [List.getElem_append_right (Nat.le_of_eq hlen)]
      simp [hlen]
  have hN_pos : 0 < s_cuts.length := by omega
  have hLast_lt : s_cuts.length - 1 < s_cuts.length := by omega
  let idx_wall : (k : Fin 4) → Fin ((B_wall k).length - 1) → Fin s_cuts.length × ℝ :=
    fun k r =>
      let a := (B_wall k)[r.val]'(Nat.lt_of_lt_of_le r.isLt (Nat.sub_le _ _))
      let b := (B_wall k)[r.val + 1]'(Nat.add_lt_of_lt_sub r.isLt)
      let S_le : Finset (Fin s_cuts.length) :=
        Finset.univ.filter (fun j : Fin s_cuts.length => s_cuts[j.val]'j.isLt ≤ a)
      if b ≤ s_cuts[0]'hN_pos then
        (⟨s_cuts.length - 1, hLast_lt⟩, 8 * r₀)
      else if s_cuts[s_cuts.length - 1]'hLast_lt ≤ a then
        (⟨s_cuts.length - 1, hLast_lt⟩, 0)
      else if hne : S_le.Nonempty then
        (S_le.max' hne, 0)
      else
        (⟨0, hN_pos⟩, 0)
  refine ⟨B_wall, idx_wall, hB_props, ?_, ?_⟩
  · intro k x hmax hwall
    exact hSwall_range k x hmax hwall
  · intro k r
    let a := (B_wall k)[r.val]'(Nat.lt_of_lt_of_le r.isLt (Nat.sub_le _ _))
    let b := (B_wall k)[r.val + 1]'(Nat.add_lt_of_lt_sub r.isLt)
    have hBk := hB_props k
    have hPairBk := List.pairwise_iff_getElem.mp hBk.2.1
    have hB_pos : 0 < (B_wall k).length := by have := hBk.1; omega
    have hB_last_lt : (B_wall k).length - 1 < (B_wall k).length := by have := hBk.1; omega
    have hwLo_le_a : wLo k ≤ a := by
      change 2 * (k.val : ℝ) * r₀ ≤ a
      rw [← hBk.2.2.1 hB_pos]
      rcases Nat.eq_zero_or_pos r.val with hr0 | hr_pos
      · simp [a, hr0]
      · exact le_of_lt (hPairBk 0 r.val hB_pos (Nat.lt_of_lt_of_le r.isLt (Nat.sub_le _ _)) hr_pos)
    have hb_le_wHi : b ≤ wHi k := by
      change b ≤ 2 * ((k.val + 1 : ℕ) : ℝ) * r₀
      rw [← hBk.2.2.2 hB_last_lt]
      have hr1_le : r.val + 1 ≤ (B_wall k).length - 1 := Nat.succ_le_of_lt r.isLt
      rcases lt_or_eq_of_le hr1_le with hr1_lt | hr1_eq
      · exact le_of_lt (hPairBk (r.val + 1) ((B_wall k).length - 1)
          (Nat.add_lt_of_lt_sub r.isLt) hB_last_lt hr1_lt)
      · simp [b, hr1_eq]
    have ha_nonneg : 0 ≤ a := le_trans (hwBounds k).1 hwLo_le_a
    have hb_le_8r : b ≤ 8 * r₀ := le_trans hb_le_wHi (hwBounds k).2.2
    have hNoCut : ∀ s ∈ s_cuts, ¬ (a < s ∧ s < b) := by
      intro s hs ⟨has, hsb⟩
      have hs_in_L : s ∈ L_wall k := by
        simp only [L_wall, List.mem_filter, decide_eq_true_eq]
        exact ⟨hs, lt_of_le_of_lt hwLo_le_a has, lt_of_lt_of_le hsb hb_le_wHi⟩
      have hs_in_B : s ∈ B_wall k := by
        simp only [B_wall, List.mem_append, List.mem_cons]
        exact Or.inl (Or.inr hs_in_L)
      obtain ⟨m, hm, hBm⟩ := List.mem_iff_getElem.mp hs_in_B
      by_cases hmr : m ≤ r.val
      · rcases lt_or_eq_of_le hmr with hlt | heq
        · have := hPairBk m r.val hm (Nat.lt_of_lt_of_le r.isLt (Nat.sub_le _ _)) hlt
          linarith [show (B_wall k)[r.val]'(Nat.lt_of_lt_of_le r.isLt (Nat.sub_le _ _)) = a from rfl]
        · have hma : (B_wall k)[m]'hm = a := by simp [a, heq]
          linarith
      · have hr1_le_m : r.val + 1 ≤ m := by omega
        rcases lt_or_eq_of_le hr1_le_m with hlt | heq
        · have := hPairBk (r.val + 1) m (Nat.add_lt_of_lt_sub r.isLt) hm hlt
          linarith [show (B_wall k)[r.val + 1]'(Nat.add_lt_of_lt_sub r.isLt) = b from rfl]
        · have hmb : (B_wall k)[m]'hm = b := by simp [b, ← heq]
          linarith
    have hs0_valid := hValid_s (s_cuts[0]'hN_pos) (List.getElem_mem hN_pos)
    have hsL_valid := hValid_s (s_cuts[s_cuts.length - 1]'hLast_lt) (List.getElem_mem hLast_lt)
    have hPairCutsGet := List.pairwise_iff_getElem.mp hPair_cuts
    let i := (idx_wall k r).1
    let σ := (idx_wall k r).2
    let i_nxt : Fin s_cuts.length :=
      ⟨(i.val + 1) % s_cuts.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
    let s_lo : ℝ := s_cuts[i.val]'i.isLt
    let s_hi : ℝ :=
      if i.val + 1 < s_cuts.length then s_cuts[i_nxt.val]'i_nxt.isLt
      else s_cuts[0]'(Nat.zero_lt_of_lt i.isLt) + 8 * r₀
    have hRegimes : s_lo < s_hi ∧ s_lo ≤ a + σ ∧ b + σ ≤ s_hi ∧ (σ = 0 ∨ σ = 8 * r₀) := by
      by_cases hb0 : b ≤ s_cuts[0]'hN_pos
      · have hi_eq : i = ⟨s_cuts.length - 1, hLast_lt⟩ := by simp [i, idx_wall, b, hb0]
        have hσ_eq : σ = 8 * r₀ := by simp [σ, idx_wall, b, hb0]
        have hnot_lt : ¬ (i.val + 1 < s_cuts.length) := by rw [hi_eq]; dsimp; omega
        have hslo_eq : s_lo = s_cuts[s_cuts.length - 1]'hLast_lt := by simp [s_lo, hi_eq]
        have hshi_eq : s_hi = s_cuts[0]'hN_pos + 8 * r₀ := by simp [s_hi, hnot_lt]
        rw [hslo_eq, hshi_eq, hσ_eq]
        exact ⟨by linarith [hsL_valid.2.1, hs0_valid.1],
          by linarith [hsL_valid.2.1],
          by linarith,
          Or.inr rfl⟩
      · by_cases haL : s_cuts[s_cuts.length - 1]'hLast_lt ≤ a
        · have hi_eq : i = ⟨s_cuts.length - 1, hLast_lt⟩ := by simp [i, idx_wall, a, b, hb0, haL]
          have hσ_eq : σ = 0 := by simp [σ, idx_wall, a, b, hb0, haL]
          have hnot_lt : ¬ (i.val + 1 < s_cuts.length) := by rw [hi_eq]; dsimp; omega
          have hslo_eq : s_lo = s_cuts[s_cuts.length - 1]'hLast_lt := by simp [s_lo, hi_eq]
          have hshi_eq : s_hi = s_cuts[0]'hN_pos + 8 * r₀ := by simp [s_hi, hnot_lt]
          rw [hslo_eq, hshi_eq, hσ_eq]
          exact ⟨by linarith [hsL_valid.2.1, hs0_valid.1],
            by linarith,
            by linarith [hs0_valid.1],
            Or.inl rfl⟩
        · let S_le : Finset (Fin s_cuts.length) :=
            Finset.univ.filter (fun j : Fin s_cuts.length => s_cuts[j.val]'j.isLt ≤ a)
          have hs0_lt_b : s_cuts[0]'hN_pos < b := not_le.mp hb0
          have ha_lt_sL : a < s_cuts[s_cuts.length - 1]'hLast_lt := not_le.mp haL
          have hs0_le_a : s_cuts[0]'hN_pos ≤ a := by
            by_contra hlt_not
            exact hNoCut (s_cuts[0]'hN_pos) (List.getElem_mem hN_pos) ⟨not_le.mp hlt_not, hs0_lt_b⟩
          have h0_mem : (⟨0, hN_pos⟩ : Fin s_cuts.length) ∈ S_le := by
            simp [S_le, hs0_le_a]
          have hne : S_le.Nonempty := ⟨⟨0, hN_pos⟩, h0_mem⟩
          have hi_eq : i = S_le.max' hne := by simp [i, idx_wall, a, b, hb0, haL, S_le, hne]
          have hσ_eq : σ = 0 := by simp [σ, idx_wall, a, b, hb0, haL, S_le, hne]
          have hi_mem : i ∈ S_le := by rw [hi_eq]; exact Finset.max'_mem S_le hne
          have hslo_le_a : s_cuts[i.val]'i.isLt ≤ a := (Finset.mem_filter.mp hi_mem).2
          have hi_lt : i.val + 1 < s_cuts.length := by
            by_contra hge
            have heq_last : i.val = s_cuts.length - 1 := by have := i.isLt; omega
            have : s_cuts[i.val]'i.isLt = s_cuts[s_cuts.length - 1]'hLast_lt := by simp [heq_last]
            linarith
          have hinxt_val : i_nxt.val = i.val + 1 := Nat.mod_eq_of_lt hi_lt
          have hshi_eq : s_hi = s_cuts[i.val + 1]'hi_lt := by
            simp [s_hi, hi_lt, hinxt_val]
          have hslo_lt_shi : s_lo < s_hi := by
            rw [hshi_eq]
            exact hPairCutsGet i.val (i.val + 1) i.isLt hi_lt (Nat.lt_succ_self _)
          have hb_le_shi : b ≤ s_hi := by
            rw [hshi_eq]
            by_contra hlt_not
            have hlt_b : s_cuts[i.val + 1]'hi_lt < b := not_le.mp hlt_not
            have hle_a : s_cuts[i.val + 1]'hi_lt ≤ a := by
              by_contra hgt_not
              exact hNoCut (s_cuts[i.val + 1]'hi_lt) (List.getElem_mem hi_lt)
                ⟨not_le.mp hgt_not, hlt_b⟩
            have hj1_mem : (⟨i.val + 1, hi_lt⟩ : Fin s_cuts.length) ∈ S_le := by
              simp [S_le, hle_a]
            have hj1_le : (⟨i.val + 1, hi_lt⟩ : Fin s_cuts.length) ≤ S_le.max' hne :=
              Finset.le_max' S_le ⟨i.val + 1, hi_lt⟩ hj1_mem
            have hi_val : i.val = (S_le.max' hne).val := congrArg Fin.val hi_eq
            change i.val + 1 ≤ (S_le.max' hne).val at hj1_le
            omega
          rw [hσ_eq]
          exact ⟨hslo_lt_shi, by linarith, by linarith, Or.inl rfl⟩
    refine ⟨hRegimes.1, hRegimes.2.1, hRegimes.2.2.1, ?_⟩
    intro x hwall
    dsimp only
    intro ha_le hle_b
    have hpar : sqPerimParam r₀ (s_wall k x) = (x 1 - p.1, x 2 - p.2) :=
      hPerimParamWall k x hwall (le_trans hwLo_le_a ha_le) (le_trans hle_b hb_le_wHi)
    apply hPt_of_param x (s_wall k x + σ)
    rcases hRegimes.2.2.2 with hσ0 | hσ8
    · rw [hσ0, add_zero, hpar]
    · rw [hσ8, hSqPerim_period, hpar]


theorem square_tube_strip_collar_pa_synthesis : ∀ (_hCut : CutSurfByPlanesProp)
      (c_cut c₁ : ℝ) (p : ℝ × ℝ) (r₀ : ℝ)
      (g_col : R3 → R3) (domTris_col : List AnnTri3)
      (s_cuts : List ℝ)
      (sqTris_al : Fin s_cuts.length → List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
      (Ψ_al : Fin s_cuts.length → ℝ × ℝ → R3),
      0 < c_cut →
      c_cut < c₁ →
      0 < r₀ →
      IsPAOnTriSurf domTris_col
        {x : R3 | x ∈ sqTubeDom c₁ p r₀ ∧ c_cut ≤ |x 0|} g_col →
      Set.InjOn g_col {x : R3 | x ∈ sqTubeDom c₁ p r₀ ∧ c_cut ≤ |x 0|} →
      2 ≤ s_cuts.length →
      List.IsChain (· < ·) s_cuts →
      (∀ s ∈ s_cuts, 0 < s ∧ s < 8 * r₀ ∧ s ≠ 2 * r₀ ∧ s ≠ 4 * r₀ ∧ s ≠ 6 * r₀) →
      (∀ i : Fin s_cuts.length,
        (∀ T ∈ sqTris_al i, 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1)) ∧
        closedSquare2 1 = {q : ℝ × ℝ | ∃ T ∈ sqTris_al i, q ∈ triHull2D T} ∧
        ContinuousOn (Ψ_al i) (closedSquare2 1) ∧
        Set.InjOn (Ψ_al i) (closedSquare2 1) ∧
        (∀ T ∈ sqTris_al i, ∃ A : (ℝ × ℝ) →ᵃ[ℝ] R3, Set.EqOn (Ψ_al i) A (triHull2D T))) →
      (∀ i : Fin s_cuts.length,
        let i_nxt : Fin s_cuts.length :=
          ⟨(i.val + 1) % s_cuts.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
        let s_lo : ℝ := s_cuts[i.val]'i.isLt
        let s_hi : ℝ :=
          if i.val + 1 < s_cuts.length then s_cuts[i_nxt.val]'i_nxt.isLt
          else s_cuts[0]'(Nat.zero_lt_of_lt i.isLt) + 8 * r₀
        (∀ q₁ ∈ Set.Icc (-1 : ℝ) 1,
          let s := ((1 - q₁) / 2) * s_lo + ((1 + q₁) / 2) * s_hi
          Ψ_al i (q₁, -1) = g_col (sqTubePerimPt (-c_cut) p r₀ s) ∧
          Ψ_al i (q₁, 1) = g_col (sqTubePerimPt c_cut p r₀ s)) ∧
        (∀ q₂ ∈ Set.Icc (-1 : ℝ) 1, Ψ_al i (1, q₂) = Ψ_al i_nxt (-1, q₂))) →
      (∀ x ∈ sqTubeDom c₁ p r₀, c_cut < |x 0| →
        ∀ i : Fin s_cuts.length, ∀ q ∈ closedSquare2 1, g_col x ≠ Ψ_al i q) →
      (∀ x ∈ sqTubeDom c₁ p r₀, |x 0| = c_cut →
        ∀ i : Fin s_cuts.length, ∀ q ∈ closedSquare2 1, |q.2| < 1 → g_col x ≠ Ψ_al i q) →
      (∀ i j : Fin s_cuts.length, i ≠ j →
        let i_nxt : Fin s_cuts.length :=
          ⟨(i.val + 1) % s_cuts.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
        let j_nxt : Fin s_cuts.length :=
          ⟨(j.val + 1) % s_cuts.length, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩
        ∀ q ∈ closedSquare2 1, ∀ q' ∈ closedSquare2 1,
          Ψ_al i q = Ψ_al j q' →
          (q.1 = 1 ∧ j = i_nxt ∧ q' = (-1, q.2)) ∨
          (q.1 = -1 ∧ i = j_nxt ∧ q' = (1, q.2))) →
      ∃ (domTris : List AnnTri3) (f : R3 → R3),
        IsPAOnTriSurf domTris (sqTubeDom c₁ p r₀) f ∧
        Set.InjOn f (sqTubeDom c₁ p r₀) ∧
        (∀ x ∈ sqTubeDom c₁ p r₀, c_cut ≤ |x 0| → f x = g_col x) ∧
        (∀ i : Fin s_cuts.length,
          let i_nxt : Fin s_cuts.length :=
            ⟨(i.val + 1) % s_cuts.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
          let s_lo : ℝ := s_cuts[i.val]'i.isLt
          let s_hi : ℝ :=
            if i.val + 1 < s_cuts.length then s_cuts[i_nxt.val]'i_nxt.isLt
            else s_cuts[0]'(Nat.zero_lt_of_lt i.isLt) + 8 * r₀
          ∀ x₀ ∈ Set.Icc (-c_cut) c_cut, ∀ s ∈ Set.Icc s_lo s_hi,
            f (sqTubePerimPt x₀ p r₀ s) =
              Ψ_al i ((2 * s - (s_lo + s_hi)) / (s_hi - s_lo), x₀ / c_cut)) :=
by
  intro _hCut c_cut c₁ p r₀ g_col domTris_col s_cuts sqTris_al Ψ_al
    hc_pos hc_lt hr₀_pos hPA_col hInj_col hLen2 hSorted hValid_s
    hStripPA hSeam hDisjStrictCol hDisjRimInt hCross
  have hc₁_pos : 0 < c₁ := lt_trans hc_pos hc_lt
  have hc_ne : c_cut ≠ 0 := ne_of_gt hc_pos
  have hc₁_ne : c₁ ≠ 0 := ne_of_gt hc₁_pos
  have hr₀_ne : r₀ ≠ 0 := ne_of_gt hr₀_pos

  have hMk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun _ _ _ => rfl
  have hMk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun _ _ _ => rfl
  have hMk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun _ _ _ => rfl

  have hFin4_cases : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
    intro k; fin_cases k <;> simp

  have hInner3 : ∀ u v : R3, inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
    intro u v
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    change inner ℝ (u 0) (v 0) + inner ℝ (u 1) (v 1) + inner ℝ (u 2) (v 2) = _
    simp
    ring

  have hCentroid_mem : ∀ t : AnnTri3, triCentroid t ∈ annTriSet t := by
    intro t
    have ht1 : t.1 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
    have ht2 : t.2.1 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
    have ht3 : t.2.2 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
    have hconv : Convex ℝ (annTriSet t) := convex_convexHull ℝ _
    have hm12 : (1 / 2 : ℝ) • t.1 + (1 / 2 : ℝ) • t.2.1 ∈ annTriSet t :=
      hconv ht1 ht2 (by norm_num) (by norm_num) (by norm_num)
    have hm123 :
        (2 / 3 : ℝ) • ((1 / 2 : ℝ) • t.1 + (1 / 2 : ℝ) • t.2.1) + (1 / 3 : ℝ) • t.2.2 ∈
          annTriSet t :=
      hconv hm12 ht3 (by norm_num) (by norm_num) (by norm_num)
    have heq :
        (2 / 3 : ℝ) • ((1 / 2 : ℝ) • t.1 + (1 / 2 : ℝ) • t.2.1) + (1 / 3 : ℝ) • t.2.2 =
          triCentroid t := by
      unfold triCentroid
      ext j
      simp
      ring
    rwa [← heq]

  
  obtain ⟨S_unit, hOri_unit, hCar_unit, hWalls_unit⟩ := unit_sq_cyl_oriented_tri_surf

  obtain ⟨A_tube, hAtube_apply⟩ :
      ∃ A : R3 →ᵃ[ℝ] R3,
        ∀ z : R3, A z = BraidClosure.mkR3 (c₁ * z 0) (p.1 + r₀ * z 1) (p.2 + r₀ * z 2) := by
    refine ⟨{
      toFun := fun z => BraidClosure.mkR3 (c₁ * z 0) (p.1 + r₀ * z 1) (p.2 + r₀ * z 2)
      linear :=
        { toFun := fun z => BraidClosure.mkR3 (c₁ * z 0) (r₀ * z 1) (r₀ * z 2)
          map_add' := by
            intro x y; ext j; fin_cases j <;> simp [BraidClosure.mkR3] <;> ring
          map_smul' := by
            intro m x; ext j; fin_cases j <;> simp [BraidClosure.mkR3] <;> ring }
      map_vadd' := by
        intro z v; ext j; fin_cases j <;> simp [vadd_eq_add, BraidClosure.mkR3] <;> ring
    }, fun _ => rfl⟩

  obtain ⟨A_tube_inv, hAtube_inv_apply⟩ :
      ∃ g : R3 → R3,
        ∀ x : R3, g x = BraidClosure.mkR3 (x 0 / c₁) ((x 1 - p.1) / r₀) ((x 2 - p.2) / r₀) :=
    ⟨fun x => BraidClosure.mkR3 (x 0 / c₁) ((x 1 - p.1) / r₀) ((x 2 - p.2) / r₀), fun _ => rfl⟩

  have hAtube_left : Function.LeftInverse A_tube_inv A_tube := by
    intro z
    rw [hAtube_inv_apply, hAtube_apply]
    ext j
    fin_cases j <;> simp [BraidClosure.mkR3, hc₁_ne, hr₀_ne]

  have hAtube_right : ∀ x : R3, A_tube (A_tube_inv x) = x := by
    intro x
    rw [hAtube_apply, hAtube_inv_apply]
    ext j
    fin_cases j
    · simp [BraidClosure.mkR3]; field_simp [hc₁_ne]
    · simp [BraidClosure.mkR3]; field_simp [hr₀_ne]; ring
    · simp [BraidClosure.mkR3]; field_simp [hr₀_ne]; ring

  have hAtube_inj : Function.Injective A_tube := hAtube_left.injective

  obtain ⟨S_tube0, hStube0_def⟩ :
      ∃ S : List AnnTri3, S = S_unit.map (fun t => (A_tube t.1, A_tube t.2.1, A_tube t.2.2)) :=
    ⟨_, rfl⟩
  have hPush :=
    inj_affine_map_preserves_tri_surf_and_chi.2 S_unit A_tube hOri_unit hAtube_inj.injOn
      (fun t _ => ⟨A_tube, fun _ _ => rfl⟩)
  have hOri_tube0 : IsOrientedTriSurf2 S_tube0 := by
    rw [hStube0_def]; exact hPush.1
  have hCar_tube0 : annSurfCarrier S_tube0 = sqTubeDom c₁ p r₀ := by
    rw [hStube0_def, hPush.2.1, hCar_unit]
    ext x
    constructor
    · rintro ⟨z, ⟨hz0, hzmax⟩, rfl⟩
      rw [hAtube_apply]
      have h0 : |c₁ * z 0| ≤ c₁ := by
        rw [abs_mul, abs_of_pos hc₁_pos]
        nlinarith [abs_nonneg (z 0)]
      have h12 : max (|p.1 + r₀ * z 1 - p.1|) (|p.2 + r₀ * z 2 - p.2|) = r₀ := by
        have e1 : p.1 + r₀ * z 1 - p.1 = r₀ * z 1 := by ring
        have e2 : p.2 + r₀ * z 2 - p.2 = r₀ * z 2 := by ring
        rw [e1, e2, abs_mul, abs_mul, abs_of_pos hr₀_pos]
        rcases le_total (|z 1|) (|z 2|) with hle | hle
        · have hz2 : |z 2| = 1 := by rwa [max_eq_right hle] at hzmax
          rw [max_eq_right (mul_le_mul_of_nonneg_left hle (le_of_lt hr₀_pos)), hz2, mul_one]
        · have hz1 : |z 1| = 1 := by rwa [max_eq_left hle] at hzmax
          rw [max_eq_left (mul_le_mul_of_nonneg_left hle (le_of_lt hr₀_pos)), hz1, mul_one]
      exact ⟨h0, h12⟩
    · intro hx
      rcases hx with ⟨hx0, hxmax⟩
      refine ⟨A_tube_inv x, ⟨?_, ?_⟩, hAtube_right x⟩
      · rw [hAtube_inv_apply, hMk0, abs_div, abs_of_pos hc₁_pos]
        exact (div_le_one hc₁_pos).mpr hx0
      · rw [hAtube_inv_apply, hMk1, hMk2, abs_div, abs_div, abs_of_pos hr₀_pos]
        rcases le_total (|x 1 - p.1|) (|x 2 - p.2|) with hle | hle
        · have hx2 : |x 2 - p.2| = r₀ := by rwa [max_eq_right hle] at hxmax
          rw [max_eq_right (div_le_div_of_nonneg_right hle (le_of_lt hr₀_pos)), hx2,
            div_self hr₀_ne]
        · have hx1 : |x 1 - p.1| = r₀ := by rwa [max_eq_left hle] at hxmax
          rw [max_eq_left (div_le_div_of_nonneg_right hle (le_of_lt hr₀_pos)), hx1,
            div_self hr₀_ne]

  let wallEq : Fin 4 → R3 → Prop := fun k y =>
    if k.val = 0 then y 1 = p.1 + r₀
    else if k.val = 1 then y 2 = p.2 + r₀
    else if k.val = 2 then y 1 = p.1 - r₀
    else y 2 = p.2 - r₀

  have hWalls_tube0 : ∀ t₀ ∈ S_tube0, ∃ k : Fin 4, ∀ y ∈ annTriSet t₀, wallEq k y := by
    intro t₀ ht₀
    rw [hStube0_def] at ht₀
    rcases List.mem_map.mp ht₀ with ⟨t, ht, rfl⟩
    have hTriImg :
        annTriSet (A_tube t.1, A_tube t.2.1, A_tube t.2.2) = A_tube '' annTriSet t := by
      unfold annTriSet
      simpa [Set.image_insert_eq] using
        (AffineMap.image_convexHull A_tube ({t.1, t.2.1, t.2.2} : Set R3)).symm
    rcases hWalls_unit t ht with hw1 | hw2 | hw3 | hw4
    · refine ⟨0, fun y hy => ?_⟩
      rw [hTriImg] at hy; rcases hy with ⟨z, hz, rfl⟩
      simp [wallEq, hAtube_apply, BraidClosure.mkR3, hw1 z hz]
    · refine ⟨1, fun y hy => ?_⟩
      rw [hTriImg] at hy; rcases hy with ⟨z, hz, rfl⟩
      simp [wallEq, hAtube_apply, BraidClosure.mkR3, hw2 z hz]
    · refine ⟨2, fun y hy => ?_⟩
      rw [hTriImg] at hy; rcases hy with ⟨z, hz, rfl⟩
      simp [wallEq, hAtube_apply, BraidClosure.mkR3, hw3 z hz]
      ring
    · refine ⟨3, fun y hy => ?_⟩
      rw [hTriImg] at hy; rcases hy with ⟨z, hz, rfl⟩
      simp [wallEq, hAtube_apply, BraidClosure.mkR3, hw4 z hz]
      ring

  
  rcases hPA_col with ⟨hOri_col, hCar_col, hCont_col, hAff_col⟩

  obtain ⟨f, hCont_f, hInj_f, hCol_f, hStrip_f⟩ :=
    sq_tube_strip_collar_continuous_inj_gluing c_cut c₁ p r₀ g_col s_cuts Ψ_al
      hc_pos hc_lt hr₀_pos hCont_col hInj_col hLen2 hSorted
      (fun s hs => ⟨(hValid_s s hs).1, (hValid_s s hs).2.1⟩)
      (fun i => ⟨(hStripPA i).2.2.1, (hStripPA i).2.2.2.1⟩)
      hSeam hDisjStrictCol hDisjRimInt hCross

  obtain ⟨B_wall, idx_wall, hB_props, hSwall_range, hSubrect⟩ :=
    sq_tube_perim_wall_subrect_strip_charts p r₀ s_cuts hr₀_pos hLen2 hSorted hValid_s

  let s_wall : Fin 4 → R3 → ℝ := fun k y =>
    if k.val = 0 then (y 2 - p.2) + r₀
    else if k.val = 1 then 3 * r₀ - (y 1 - p.1)
    else if k.val = 2 then 5 * r₀ - (y 2 - p.2)
    else 7 * r₀ + (y 1 - p.1)

  let w_wall : Fin 4 → R3 := fun k =>
    if k.val = 0 then BraidClosure.mkR3 0 0 1
    else if k.val = 1 then BraidClosure.mkR3 0 (-1) 0
    else if k.val = 2 then BraidClosure.mkR3 0 0 (-1)
    else BraidClosure.mkR3 0 1 0

  let c_wall : Fin 4 → ℝ → ℝ := fun k b =>
    if k.val = 0 then p.2 - r₀ + b
    else if k.val = 1 then b - 3 * r₀ - p.1
    else if k.val = 2 then b - 5 * r₀ - p.2
    else b - 7 * r₀ + p.1

  have hWallPlane : ∀ (k : Fin 4) (b : ℝ) (y : R3),
      inner ℝ (w_wall k) y - c_wall k b = s_wall k y - b := by
    intro k b y
    rw [hInner3]
    rcases hFin4_cases k with hk | hk | hk | hk <;>
      simp [w_wall, c_wall, s_wall, hk, BraidClosure.mkR3] <;> ring

  have hSwall_centroid : ∀ (k : Fin 4) (t : AnnTri3),
      s_wall k (triCentroid t) =
        (1 / 3 : ℝ) * (s_wall k t.1 + s_wall k t.2.1 + s_wall k t.2.2) := by
    intro k t
    unfold triCentroid
    rcases hFin4_cases k with hk | hk | hk | hk <;>
      simp [s_wall, hk] <;> ring

  obtain ⟨φ_chart, hPhi_apply⟩ :
      ∃ φ : Fin 4 → ℝ → ℝ → ℝ → R3 →ᵃ[ℝ] (ℝ × ℝ),
        ∀ (k : Fin 4) (s_lo s_hi σ : ℝ) (y : R3),
          φ k s_lo s_hi σ y =
            ((2 * (s_wall k y + σ) - (s_lo + s_hi)) / (s_hi - s_lo), y 0 / c_cut) := by
    let s_wall_lin : Fin 4 → R3 → ℝ := fun k v =>
      if k.val = 0 then v 2
      else if k.val = 1 then -v 1
      else if k.val = 2 then -v 2
      else v 1
    refine ⟨fun k s_lo s_hi σ =>
      { toFun := fun y =>
          ((2 * (s_wall k y + σ) - (s_lo + s_hi)) / (s_hi - s_lo), y 0 / c_cut)
        linear :=
          { toFun := fun v =>
              ((2 * s_wall_lin k v) / (s_hi - s_lo), v 0 / c_cut)
            map_add' := by
              intro u v
              rcases hFin4_cases k with hk | hk | hk | hk <;>
                ext <;> simp [s_wall_lin, hk] <;> ring
            map_smul' := by
              intro m v
              rcases hFin4_cases k with hk | hk | hk | hk <;>
                ext <;> simp [s_wall_lin, hk] <;> ring }
        map_vadd' := by
          intro y v
          rcases hFin4_cases k with hk | hk | hk | hk <;>
            ext <;> simp [vadd_eq_add, s_wall, s_wall_lin, hk] <;> ring },
      fun _ _ _ _ _ => rfl⟩

  obtain ⟨ψ_chart, hPsi_apply⟩ :
      ∃ ψ : Fin 4 → ℝ → ℝ → ℝ → (ℝ × ℝ) →ᵃ[ℝ] R3,
        ∀ (k : Fin 4) (s_lo s_hi σ : ℝ) (q : ℝ × ℝ),
          ψ k s_lo s_hi σ q =
            let s_aff := ((1 - q.1) / 2) * s_lo + ((1 + q.1) / 2) * s_hi - σ
            if k.val = 0 then BraidClosure.mkR3 (c_cut * q.2) (p.1 + r₀) (p.2 - r₀ + s_aff)
            else if k.val = 1 then BraidClosure.mkR3 (c_cut * q.2) (p.1 + 3 * r₀ - s_aff) (p.2 + r₀)
            else if k.val = 2 then BraidClosure.mkR3 (c_cut * q.2) (p.1 - r₀) (p.2 + 5 * r₀ - s_aff)
            else BraidClosure.mkR3 (c_cut * q.2) (p.1 - 7 * r₀ + s_aff) (p.2 - r₀) := by
    refine ⟨fun k s_lo s_hi σ =>
      { toFun := fun q =>
          let s_aff := ((1 - q.1) / 2) * s_lo + ((1 + q.1) / 2) * s_hi - σ
          if k.val = 0 then BraidClosure.mkR3 (c_cut * q.2) (p.1 + r₀) (p.2 - r₀ + s_aff)
          else if k.val = 1 then BraidClosure.mkR3 (c_cut * q.2) (p.1 + 3 * r₀ - s_aff) (p.2 + r₀)
          else if k.val = 2 then BraidClosure.mkR3 (c_cut * q.2) (p.1 - r₀) (p.2 + 5 * r₀ - s_aff)
          else BraidClosure.mkR3 (c_cut * q.2) (p.1 - 7 * r₀ + s_aff) (p.2 - r₀)
        linear :=
          { toFun := fun dq =>
              let ds := ((s_hi - s_lo) / 2) * dq.1
              if k.val = 0 then BraidClosure.mkR3 (c_cut * dq.2) 0 ds
              else if k.val = 1 then BraidClosure.mkR3 (c_cut * dq.2) (-ds) 0
              else if k.val = 2 then BraidClosure.mkR3 (c_cut * dq.2) 0 (-ds)
              else BraidClosure.mkR3 (c_cut * dq.2) ds 0
            map_add' := by
              intro u v
              rcases hFin4_cases k with hk | hk | hk | hk <;>
                ext j <;> fin_cases j <;> simp [hk, BraidClosure.mkR3] <;> ring
            map_smul' := by
              intro m v
              rcases hFin4_cases k with hk | hk | hk | hk <;>
                ext j <;> fin_cases j <;> simp [hk, BraidClosure.mkR3] <;> ring }
        map_vadd' := by
          intro q dq
          rcases hFin4_cases k with hk | hk | hk | hk <;>
            ext j <;> fin_cases j <;> simp [vadd_eq_add, hk, BraidClosure.mkR3] <;> ring },
      fun _ _ _ _ _ => rfl⟩

  have hChart_wall : ∀ (k : Fin 4) (s_lo s_hi σ : ℝ) (q : ℝ × ℝ),
      wallEq k (ψ_chart k s_lo s_hi σ q) := by
    intro k s_lo s_hi σ q
    rw [hPsi_apply]
    rcases hFin4_cases k with hk | hk | hk | hk <;>
      simp [wallEq, hk, BraidClosure.mkR3]

  have hChart_left : ∀ (k : Fin 4) (s_lo s_hi σ : ℝ) (q : ℝ × ℝ),
      s_lo < s_hi → φ_chart k s_lo s_hi σ (ψ_chart k s_lo s_hi σ q) = q := by
    intro k s_lo s_hi σ q hlt
    have hdiff_ne : s_hi - s_lo ≠ 0 := ne_of_gt (sub_pos.mpr hlt)
    have hsw : s_wall k (ψ_chart k s_lo s_hi σ q) =
        ((1 - q.1) / 2) * s_lo + ((1 + q.1) / 2) * s_hi - σ := by
      rw [hPsi_apply]
      rcases hFin4_cases k with hk | hk | hk | hk <;>
        simp [s_wall, hk, BraidClosure.mkR3] <;> ring
    have hy0 : (ψ_chart k s_lo s_hi σ q) 0 = c_cut * q.2 := by
      rw [hPsi_apply]
      rcases hFin4_cases k with hk | hk | hk | hk <;>
        simp [hk, BraidClosure.mkR3]
    rw [hPhi_apply, hsw, hy0]
    ext
    · dsimp only; field_simp [hdiff_ne]; ring
    · dsimp only; exact mul_div_cancel_left₀ q.2 hc_ne

  have hChart_right : ∀ (k : Fin 4) (s_lo s_hi σ : ℝ) (y : R3),
      s_lo < s_hi → wallEq k y → ψ_chart k s_lo s_hi σ (φ_chart k s_lo s_hi σ y) = y := by
    intro k s_lo s_hi σ y hlt hy
    have hdiff_ne : s_hi - s_lo ≠ 0 := ne_of_gt (sub_pos.mpr hlt)
    set q := φ_chart k s_lo s_hi σ y
    have hq1 : q.1 = (2 * (s_wall k y + σ) - (s_lo + s_hi)) / (s_hi - s_lo) := by
      dsimp [q]; rw [hPhi_apply]
    have hq2 : q.2 = y 0 / c_cut := by
      dsimp [q]; rw [hPhi_apply]
    have hs_aff :
        ((1 - q.1) / 2) * s_lo + ((1 + q.1) / 2) * s_hi - σ = s_wall k y := by
      rw [hq1]; field_simp [hdiff_ne]; ring
    have hc_q2 : c_cut * q.2 = y 0 := by
      rw [hq2]; exact mul_div_cancel₀ (y 0) hc_ne
    rw [hPsi_apply]
    dsimp only
    rw [hs_aff, hc_q2]
    rcases hFin4_cases k with hk | hk | hk | hk
    · simp [wallEq, hk] at hy
      ext j; fin_cases j <;> simp [hk, s_wall, hy, BraidClosure.mkR3]
    · simp [wallEq, hk] at hy
      (ext j; fin_cases j <;> simp [hk, s_wall, hy, BraidClosure.mkR3]); ring
    · simp [wallEq, hk] at hy
      (ext j; fin_cases j <;> simp [hk, s_wall, hy, BraidClosure.mkR3]); ring
    · simp [wallEq, hk] at hy
      (ext j; fin_cases j <;> simp [hk, s_wall, hy, BraidClosure.mkR3]); ring

  let sLoOf : Fin s_cuts.length → ℝ := fun i => s_cuts[i.val]'i.isLt
  let sHiOf : Fin s_cuts.length → ℝ := fun i =>
    let i_nxt : Fin s_cuts.length :=
      ⟨(i.val + 1) % s_cuts.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
    if i.val + 1 < s_cuts.length then s_cuts[i_nxt.val]'i_nxt.isLt
    else s_cuts[0]'(Nat.zero_lt_of_lt i.isLt) + 8 * r₀

  let liftTri :
      Fin 4 → ℝ → ℝ → ℝ → ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → AnnTri3 :=
    fun k s_lo s_hi σ T =>
      (ψ_chart k s_lo s_hi σ T.1, ψ_chart k s_lo s_hi σ T.2.1, ψ_chart k s_lo s_hi σ T.2.2)

  have hLiftTri_set : ∀ (k : Fin 4) (s_lo s_hi σ : ℝ)
      (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      annTriSet (liftTri k s_lo s_hi σ T) = ψ_chart k s_lo s_hi σ '' triHull2D T := by
    intro k s_lo s_hi σ T
    unfold annTriSet triHull2D liftTri
    simpa [Set.image_insert_eq] using
      (AffineMap.image_convexHull (ψ_chart k s_lo s_hi σ) ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ))).symm

  have hLiftTri_noncol : ∀ (k : Fin 4) (s_lo s_hi σ : ℝ)
      (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      s_lo < s_hi →
      0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
      ¬ Collinear ℝ
          ({(liftTri k s_lo s_hi σ T).1,
            (liftTri k s_lo s_hi σ T).2.1,
            (liftTri k s_lo s_hi σ T).2.2} : Set R3) := by
    intro k s_lo s_hi σ T hlt hdet_pos hCol
    rw [collinear_iff_of_mem (Set.mem_insert _ _)] at hCol
    rcases hCol with ⟨v, hv⟩
    rcases hv (ψ_chart k s_lo s_hi σ T.2.1) (by simp [liftTri]) with ⟨t₁, ht₁⟩
    rcases hv (ψ_chart k s_lo s_hi σ T.2.2) (by simp [liftTri]) with ⟨t₂, ht₂⟩
    have hu1 : T.2.1 = t₁ • (φ_chart k s_lo s_hi σ).linear v + T.1 := by
      have h1 := congrArg (φ_chart k s_lo s_hi σ) ht₁
      rw [hChart_left k s_lo s_hi σ T.2.1 hlt, AffineMap.map_vadd, LinearMap.map_smul,
        hChart_left k s_lo s_hi σ T.1 hlt, vadd_eq_add] at h1
      exact h1
    have hu2 : T.2.2 = t₂ • (φ_chart k s_lo s_hi σ).linear v + T.1 := by
      have h2 := congrArg (φ_chart k s_lo s_hi σ) ht₂
      rw [hChart_left k s_lo s_hi σ T.2.2 hlt, AffineMap.map_vadd, LinearMap.map_smul,
        hChart_left k s_lo s_hi σ T.1 hlt, vadd_eq_add] at h2
      exact h2
    have hd0 : det2D (T.2.1 - T.1) (T.2.2 - T.1) = 0 := by
      rw [hu1, hu2, add_sub_cancel_right, add_sub_cancel_right]
      unfold det2D
      simp
      ring
    linarith

  
  let P_rim : List (R3 × ℝ) :=
    [(BraidClosure.mkR3 1 0 0, -c_cut), (BraidClosure.mkR3 1 0 0, c_cut)]
  let P_wall : List (R3 × ℝ) :=
    (List.finRange 4).flatMap (fun k => (B_wall k).map (fun b => (w_wall k, c_wall k b)))
  let P_col : List (R3 × ℝ) :=
    domTris_col.flatMap caps_triPolyCell3
  let P_strip : List (R3 × ℝ) :=
    (List.finRange 4).flatMap (fun k =>
      (List.finRange ((B_wall k).length - 1)).flatMap (fun r =>
        let i := (idx_wall k r).1
        let σ := (idx_wall k r).2
        (sqTris_al i).flatMap (fun T =>
          caps_triPolyCell3 (liftTri k (sLoOf i) (sHiOf i) σ T))))

  obtain ⟨planes_dom, hPlanes_def⟩ :
      ∃ P : List (R3 × ℝ), P = P_rim ++ P_wall ++ P_col ++ P_strip := ⟨_, rfl⟩
  obtain ⟨domTris, hDomTris_def⟩ :
      ∃ D : List AnnTri3, D = cutSurfByPlanes planes_dom S_tube0 := ⟨_, rfl⟩

  have hCutRes := _hCut planes_dom S_tube0 hOri_tube0
  have hOri_dom : IsOrientedTriSurf2 domTris := by
    rw [hDomTris_def]; exact hCutRes.2.1
  have hCar_dom : annSurfCarrier domTris = sqTubeDom c₁ p r₀ := by
    rw [hDomTris_def]; exact hCutRes.2.2.1.trans hCar_tube0
  have hSub_dom : ∀ d ∈ domTris, ∃ t₀ ∈ S_tube0, annTriSet d ⊆ annTriSet t₀ := by
    rw [hDomTris_def]; exact hCutRes.2.2.2.2.2.1
  have hSign_dom : ∀ d ∈ domTris, ∀ hp ∈ planes_dom,
      (∀ y ∈ annTriSet d, inner ℝ hp.1 y ≤ hp.2) ∨
      (∀ y ∈ annTriSet d, hp.2 ≤ inner ℝ hp.1 y) := by
    rw [hDomTris_def]; exact hCutRes.2.2.2.2.2.2

  have hInner_e0 : ∀ y : R3, inner ℝ (BraidClosure.mkR3 1 0 0) y = y 0 := by
    intro y
    rw [hInner3]
    simp [BraidClosure.mkR3]

  refine ⟨domTris, f, ⟨hOri_dom, hCar_dom, hCont_f, ?_⟩, hInj_f, hCol_f, hStrip_f⟩
  intro d hd
  have hd_noncol : ¬ Collinear ℝ ({d.1, d.2.1, d.2.2} : Set R3) :=
    hOri_dom.2.2.1 d hd
  have hd_sub_tube : annTriSet d ⊆ sqTubeDom c₁ p r₀ := by
    intro y hy
    rw [← hCar_dom]
    exact ⟨d, hd, hy⟩
  have hg_mem_d : triCentroid d ∈ annTriSet d := hCentroid_mem d

  have hRim_neg :
      (∀ y ∈ annTriSet d, y 0 ≤ -c_cut) ∨ (∀ y ∈ annTriSet d, -c_cut ≤ y 0) := by
    have hp_mem : (BraidClosure.mkR3 1 0 0, -c_cut) ∈ planes_dom := by
      rw [hPlanes_def]; simp [P_rim]
    rcases hSign_dom d hd _ hp_mem with hle | hge
    · left; intro y hy; simpa [hInner_e0] using hle y hy
    · right; intro y hy; simpa [hInner_e0] using hge y hy

  have hRim_pos :
      (∀ y ∈ annTriSet d, y 0 ≤ c_cut) ∨ (∀ y ∈ annTriSet d, c_cut ≤ y 0) := by
    have hp_mem : (BraidClosure.mkR3 1 0 0, c_cut) ∈ planes_dom := by
      rw [hPlanes_def]; simp [P_rim]
    rcases hSign_dom d hd _ hp_mem with hle | hge
    · left; intro y hy; simpa [hInner_e0] using hle y hy
    · right; intro y hy; simpa [hInner_e0] using hge y hy

  by_cases hColCase : (∀ y ∈ annTriSet d, y 0 ≤ -c_cut) ∨ (∀ y ∈ annTriSet d, c_cut ≤ y 0)
  · 
    have hd_in_col :
        annTriSet d ⊆ {x : R3 | x ∈ sqTubeDom c₁ p r₀ ∧ c_cut ≤ |x 0|} := by
      intro y hy
      refine ⟨hd_sub_tube hy, ?_⟩
      rcases hColCase with hneg | hpos
      · exact le_abs.mpr (Or.inr (by linarith [hneg y hy]))
      · exact le_abs.mpr (Or.inl (hpos y hy))
    have hg_in_col : triCentroid d ∈ annSurfCarrier domTris_col := by
      rw [hCar_col]
      exact hd_in_col hg_mem_d
    rcases hg_in_col with ⟨τ, hτ, hg_mem_τ⟩
    have hτ_noncol : ¬ Collinear ℝ ({τ.1, τ.2.1, τ.2.2} : Set R3) :=
      hOri_col.2.2.1 τ hτ
    have hτ_sub_tube : annTriSet τ ⊆ sqTubeDom c₁ p r₀ := by
      intro y hy
      have hy_car : y ∈ annSurfCarrier domTris_col := ⟨τ, hτ, hy⟩
      rw [hCar_col] at hy_car
      exact hy_car.1
    have hcaps_τ : ∀ hp ∈ caps_triPolyCell3 τ,
        (∀ y ∈ annTriSet d, inner ℝ hp.1 y ≤ hp.2) ∨
        (∀ y ∈ annTriSet d, hp.2 ≤ inner ℝ hp.1 y) := by
      intro hp hhp
      apply hSign_dom d hd hp
      have hp_col : hp ∈ P_col := List.mem_flatMap.mpr ⟨τ, hτ, hhp⟩
      rw [hPlanes_def]
      simp only [List.mem_append]
      exact Or.inl (Or.inr hp_col)
    have hd_sub_τ : annTriSet d ⊆ annTriSet τ :=
      coplanar_and_sq_tube_tri_contain_of_caps.2 c₁ p r₀ d τ hr₀_pos
        hd_noncol hτ_noncol hd_sub_tube hτ_sub_tube hg_mem_τ hcaps_τ
    obtain ⟨A_τ, hEq_τ⟩ := hAff_col τ hτ
    refine ⟨A_τ, fun y hy => ?_⟩
    have hy_col := hd_in_col hy
    rw [hCol_f y hy_col.1 hy_col.2]
    exact hEq_τ (hd_sub_τ hy)
  · 
    rcases not_or.mp hColCase with ⟨hnot_neg, hnot_pos⟩
    have hy0_lo : ∀ y ∈ annTriSet d, -c_cut ≤ y 0 := by
      rcases hRim_neg with hle | hge
      · exact False.elim (hnot_neg hle)
      · exact hge
    have hy0_hi : ∀ y ∈ annTriSet d, y 0 ≤ c_cut := by
      rcases hRim_pos with hle | hge
      · exact hle
      · exact False.elim (hnot_pos hge)

    rcases hSub_dom d hd with ⟨t₀, ht₀, hd_sub_t0⟩
    rcases hWalls_tube0 t₀ ht₀ with ⟨k, hk_t0⟩
    have hd_wall : ∀ y ∈ annTriSet d, wallEq k y :=
      fun y hy => hk_t0 y (hd_sub_t0 hy)

    have hd_srange : ∀ y ∈ annTriSet d,
        2 * (k.val : ℝ) * r₀ ≤ s_wall k y ∧ s_wall k y ≤ 2 * ((k.val + 1 : ℕ) : ℝ) * r₀ := by
      intro y hy
      exact hSwall_range k y (hd_sub_tube hy).2 (hd_wall y hy)

    have hSign_wall : ∀ b ∈ B_wall k,
        (∀ y ∈ annTriSet d, s_wall k y ≤ b) ∨ (∀ y ∈ annTriSet d, b ≤ s_wall k y) := by
      intro b hb
      have hp_mem : (w_wall k, c_wall k b) ∈ planes_dom := by
        have hp_w : (w_wall k, c_wall k b) ∈ P_wall :=
          List.mem_flatMap.mpr ⟨k, List.mem_finRange k, List.mem_map.mpr ⟨b, hb, rfl⟩⟩
        rw [hPlanes_def]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hp_w))
      rcases hSign_dom d hd _ hp_mem with hle | hge
      · left
        intro y hy
        have h := hle y hy
        have hw := hWallPlane k b y
        linarith
      · right
        intro y hy
        have h := hge y hy
        have hw := hWallPlane k b y
        linarith

    
    have hg_ne_b : ∀ b ∈ B_wall k, s_wall k (triCentroid d) ≠ b := by
      intro b hb heq
      have hd1_mem : d.1 ∈ annTriSet d := subset_convexHull ℝ _ (by simp)
      have hd2_mem : d.2.1 ∈ annTriSet d := subset_convexHull ℝ _ (by simp)
      have hd3_mem : d.2.2 ∈ annTriSet d := subset_convexHull ℝ _ (by simp)
      have hcent_eq := hSwall_centroid k d
      have h_all_b : s_wall k d.1 = b ∧ s_wall k d.2.1 = b ∧ s_wall k d.2.2 = b := by
        rcases hSign_wall b hb with hle | hge
        · have h1 := hle d.1 hd1_mem
          have h2 := hle d.2.1 hd2_mem
          have h3 := hle d.2.2 hd3_mem
          exact ⟨by linarith, by linarith, by linarith⟩
        · have h1 := hge d.1 hd1_mem
          have h2 := hge d.2.1 hd2_mem
          have h3 := hge d.2.2 hd3_mem
          exact ⟨by linarith, by linarith, by linarith⟩
      have hw1 := hd_wall d.1 hd1_mem
      have hw2 := hd_wall d.2.1 hd2_mem
      have hw3 := hd_wall d.2.2 hd3_mem
      have hcoords2 : d.2.1 1 = d.1 1 ∧ d.2.1 2 = d.1 2 := by
        rcases hFin4_cases k with hk | hk | hk | hk <;>
          simp [wallEq, s_wall, hk] at hw1 hw2 h_all_b <;>
          exact ⟨by linarith, by linarith⟩
      have hcoords3 : d.2.2 1 = d.1 1 ∧ d.2.2 2 = d.1 2 := by
        rcases hFin4_cases k with hk | hk | hk | hk <;>
          simp [wallEq, s_wall, hk] at hw1 hw3 h_all_b <;>
          exact ⟨by linarith, by linarith⟩
      apply hd_noncol
      rw [collinear_iff_of_mem (Set.mem_insert d.1 _)]
      refine ⟨BraidClosure.mkR3 1 0 0, ?_⟩
      intro x hx
      rcases hx with rfl | rfl | hx3
      · refine ⟨0, ?_⟩; simp
      · refine ⟨d.2.1 0 - d.1 0, ?_⟩
        ext j; fin_cases j <;>
          simp [vadd_eq_add, BraidClosure.mkR3, hcoords2.1, hcoords2.2]
      · have hx3' : x = d.2.2 := hx3
        rw [hx3']
        refine ⟨d.2.2 0 - d.1 0, ?_⟩
        ext j; fin_cases j <;>
          simp [vadd_eq_add, BraidClosure.mkR3, hcoords3.1, hcoords3.2]

    
    have hBk := hB_props k
    have hM2 : 2 ≤ (B_wall k).length := hBk.1
    have hM_pos : 0 < (B_wall k).length := by omega
    have hM_last_lt : (B_wall k).length - 1 < (B_wall k).length := by omega
    let sg : ℝ := s_wall k (triCentroid d)
    have hsg_range := hd_srange (triCentroid d) hg_mem_d
    have hB0_eq : (B_wall k)[0]'hM_pos = 2 * (k.val : ℝ) * r₀ := hBk.2.2.1 hM_pos
    have hBL_eq :
        (B_wall k)[(B_wall k).length - 1]'hM_last_lt = 2 * ((k.val + 1 : ℕ) : ℝ) * r₀ :=
      hBk.2.2.2 hM_last_lt
    have hB0_lt : (B_wall k)[0]'hM_pos < sg :=
      lt_of_le_of_ne (by linarith [hsg_range.1])
        (Ne.symm (hg_ne_b _ (List.getElem_mem hM_pos)))
    have hsg_lt_BL : sg < (B_wall k)[(B_wall k).length - 1]'hM_last_lt :=
      lt_of_le_of_ne (by linarith [hsg_range.2])
        (hg_ne_b _ (List.getElem_mem hM_last_lt))

    let S_idx : Finset (Fin (B_wall k).length) :=
      Finset.univ.filter (fun m => (B_wall k)[m.val]'m.isLt < sg)
    have h0_mem : (⟨0, hM_pos⟩ : Fin (B_wall k).length) ∈ S_idx := by
      simp [S_idx, hB0_lt]
    let m₀ : Fin (B_wall k).length := S_idx.max' ⟨⟨0, hM_pos⟩, h0_mem⟩
    have hm₀_mem : m₀ ∈ S_idx := Finset.max'_mem S_idx ⟨⟨0, hM_pos⟩, h0_mem⟩
    have hm₀_lt_sg : (B_wall k)[m₀.val]'m₀.isLt < sg := (Finset.mem_filter.mp hm₀_mem).2
    have hm₀_lt_sub1 : m₀.val < (B_wall k).length - 1 := by
      by_contra hge
      have heq_last : m₀.val = (B_wall k).length - 1 := by have := m₀.isLt; omega
      have : (B_wall k)[m₀.val]'m₀.isLt = (B_wall k)[(B_wall k).length - 1]'hM_last_lt := by
        simp [heq_last]
      linarith

    let r : Fin ((B_wall k).length - 1) := ⟨m₀.val, hm₀_lt_sub1⟩
    let a : ℝ := (B_wall k)[r.val]'(Nat.lt_of_lt_of_le r.isLt (Nat.sub_le _ _))
    let b : ℝ := (B_wall k)[r.val + 1]'(Nat.add_lt_of_lt_sub r.isLt)
    have ha_lt_sg : a < sg := hm₀_lt_sg
    have hsg_lt_b : sg < b := by
      have hb_le : sg ≤ b := by
        by_contra hlt_not
        have hlt : b < sg := not_le.mp hlt_not
        let m₁ : Fin (B_wall k).length := ⟨r.val + 1, Nat.add_lt_of_lt_sub r.isLt⟩
        have hm₁_mem : m₁ ∈ S_idx := by
          simp [S_idx, m₁, b, hlt]
        have hm₁_le : m₁ ≤ m₀ := Finset.le_max' S_idx m₁ hm₁_mem
        change r.val + 1 ≤ m₀.val at hm₁_le
        change m₀.val + 1 ≤ m₀.val at hm₁_le
        omega
      exact lt_of_le_of_ne hb_le
        (hg_ne_b b (List.getElem_mem (Nat.add_lt_of_lt_sub r.isLt)))

    have hd_in_ab : ∀ y ∈ annTriSet d, a ≤ s_wall k y ∧ s_wall k y ≤ b := by
      have ha_mem : a ∈ B_wall k :=
        List.getElem_mem (Nat.lt_of_lt_of_le r.isLt (Nat.sub_le _ _))
      have hb_mem : b ∈ B_wall k :=
        List.getElem_mem (Nat.add_lt_of_lt_sub r.isLt)
      have ha_all : ∀ y ∈ annTriSet d, a ≤ s_wall k y := by
        rcases hSign_wall a ha_mem with hle | hge
        · exact False.elim (by linarith [hle (triCentroid d) hg_mem_d])
        · exact hge
      have hb_all : ∀ y ∈ annTriSet d, s_wall k y ≤ b := by
        rcases hSign_wall b hb_mem with hle | hge
        · exact hle
        · exact False.elim (by linarith [hge (triCentroid d) hg_mem_d])
      exact fun y hy => ⟨ha_all y hy, hb_all y hy⟩

    let i : Fin s_cuts.length := (idx_wall k r).1
    let σ : ℝ := (idx_wall k r).2
    let s_lo : ℝ := sLoOf i
    let s_hi : ℝ := sHiOf i
    have hSub_kr := hSubrect k r
    have hslo_lt_shi : s_lo < s_hi := hSub_kr.1
    have hslo_le_a : s_lo ≤ a + σ := hSub_kr.2.1
    have hb_le_shi : b + σ ≤ s_hi := hSub_kr.2.2.1
    have hPerim_kr := hSub_kr.2.2.2

    have hPhi_in_sq : ∀ y ∈ annTriSet d, φ_chart k s_lo s_hi σ y ∈ closedSquare2 1 := by
      intro y hy
      have hab := hd_in_ab y hy
      have hlo : s_lo ≤ s_wall k y + σ := by linarith [hab.1]
      have hhi : s_wall k y + σ ≤ s_hi := by linarith [hab.2]
      have hdiff_pos : 0 < s_hi - s_lo := sub_pos.mpr hslo_lt_shi
      rw [hPhi_apply]
      refine ⟨?_, ?_⟩
      · dsimp only
        rw [abs_div, abs_of_pos hdiff_pos, div_le_one hdiff_pos]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · dsimp only
        rw [abs_div, abs_of_pos hc_pos, div_le_one hc_pos]
        exact abs_le.mpr ⟨hy0_lo y hy, hy0_hi y hy⟩

    have hf_eq_chart : ∀ y ∈ annTriSet d, f y = Ψ_al i (φ_chart k s_lo s_hi σ y) := by
      intro y hy
      have hab := hd_in_ab y hy
      have hy_perim : y = sqTubePerimPt (y 0) p r₀ (s_wall k y + σ) :=
        hPerim_kr y (hd_wall y hy) hab.1 hab.2
      have hlo : s_lo ≤ s_wall k y + σ := by linarith [hab.1]
      have hhi : s_wall k y + σ ≤ s_hi := by linarith [hab.2]
      conv_lhs => rw [hy_perim]
      rw [hPhi_apply]
      exact hStrip_f i (y 0) ⟨hy0_lo y hy, hy0_hi y hy⟩ (s_wall k y + σ) ⟨hlo, hhi⟩

    have hg_in_sq : φ_chart k s_lo s_hi σ (triCentroid d) ∈ closedSquare2 1 :=
      hPhi_in_sq (triCentroid d) hg_mem_d
    rw [(hStripPA i).2.1] at hg_in_sq
    rcases hg_in_sq with ⟨T, hT, hg_in_T⟩

    let τ : AnnTri3 := liftTri k s_lo s_hi σ T
    have hg_mem_τ : triCentroid d ∈ annTriSet τ := by
      rw [hLiftTri_set]
      exact ⟨φ_chart k s_lo s_hi σ (triCentroid d), hg_in_T,
        hChart_right k s_lo s_hi σ (triCentroid d) hslo_lt_shi (hd_wall _ hg_mem_d)⟩
    have hτ_noncol : ¬ Collinear ℝ ({τ.1, τ.2.1, τ.2.2} : Set R3) :=
      hLiftTri_noncol k s_lo s_hi σ T hslo_lt_shi ((hStripPA i).1 T hT)

    let j_k : Fin 3 := if k.val = 0 ∨ k.val = 2 then 1 else 2
    let c_Wk : ℝ :=
      if k.val = 0 then p.1 + r₀
      else if k.val = 1 then p.2 + r₀
      else if k.val = 2 then p.1 - r₀
      else p.2 - r₀

    have hWall_iff_plane : ∀ y : R3, wallEq k y → y j_k = c_Wk := by
      intro y hy
      rcases hFin4_cases k with hk | hk | hk | hk <;>
        simpa [wallEq, j_k, c_Wk, hk] using hy

    have hd_plane : ∀ y ∈ annTriSet d, y j_k = c_Wk :=
      fun y hy => hWall_iff_plane y (hd_wall y hy)
    have hτ_plane : ∀ y ∈ annTriSet τ, y j_k = c_Wk := by
      intro y hy
      rw [hLiftTri_set] at hy
      rcases hy with ⟨q, _, rfl⟩
      exact hWall_iff_plane _ (hChart_wall k s_lo s_hi σ q)

    have hcaps_τ : ∀ hp ∈ caps_triPolyCell3 τ,
        (∀ y ∈ annTriSet d, inner ℝ hp.1 y ≤ hp.2) ∨
        (∀ y ∈ annTriSet d, hp.2 ≤ inner ℝ hp.1 y) := by
      intro hp hhp
      apply hSign_dom d hd hp
      have hp_strip : hp ∈ P_strip :=
        List.mem_flatMap.mpr ⟨k, List.mem_finRange k,
          List.mem_flatMap.mpr ⟨r, List.mem_finRange r,
            List.mem_flatMap.mpr ⟨T, hT, hhp⟩⟩⟩
      rw [hPlanes_def]
      simp only [List.mem_append]
      exact Or.inr hp_strip

    have hd_sub_τ : annTriSet d ⊆ annTriSet τ :=
      coplanar_and_sq_tube_tri_contain_of_caps.1 d τ j_k c_Wk
        hd_noncol hτ_noncol hd_plane hτ_plane hg_mem_τ hcaps_τ

    obtain ⟨A_T, hEq_T⟩ := (hStripPA i).2.2.2.2 T hT
    refine ⟨A_T.comp (φ_chart k s_lo s_hi σ), fun y hy => ?_⟩
    have hy_τ : y ∈ annTriSet τ := hd_sub_τ hy
    rw [hLiftTri_set] at hy_τ
    rcases hy_τ with ⟨q, hq_T, hq_eq⟩
    have hphi_mem : φ_chart k s_lo s_hi σ y ∈ triHull2D T := by
      rw [← hq_eq, hChart_left k s_lo s_hi σ q hslo_lt_shi]
      exact hq_T
    rw [hf_eq_chart y hy, AffineMap.comp_apply]
    exact hEq_T hphi_mem

