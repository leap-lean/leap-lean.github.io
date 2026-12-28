import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part02

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

def IsParabolaChordTri (M : ℕ) (uTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) : Prop :=
  3 ≤ M ∧
  uTris ≠ [] ∧
  uTris.Nodup ∧
  (∀ i j : Fin uTris.length, i ≠ j →
    ({(uTris[i.val]'i.isLt).1, (uTris[i.val]'i.isLt).2.1, (uTris[i.val]'i.isLt).2.2} :
      Set (ℝ × ℝ)) ≠
    {(uTris[j.val]'j.isLt).1, (uTris[j.val]'j.isLt).2.1, (uTris[j.val]'j.isLt).2.2}) ∧
  (⋃ u ∈ uTris, triHull2D u) = convexHull ℝ {p : ℝ × ℝ | p ∈ parabolaPoly M} ∧
  (∀ u ∈ uTris,
    u.1 ∈ parabolaPoly M ∧
    u.2.1 ∈ parabolaPoly M ∧
    u.2.2 ∈ parabolaPoly M ∧
    0 < det2D (u.2.1 - u.1) (u.2.2 - u.1)) ∧
  List.Pairwise (fun u₁ u₂ => Disjoint (triInt2D u₁) (triInt2D u₂)) uTris ∧
  (∀ u₁ ∈ uTris, ∀ u₂ ∈ uTris,
    triHull2D u₁ ∩ triHull2D u₂ =
      convexHull ℝ (({u₁.1, u₁.2.1, u₁.2.2} : Set (ℝ × ℝ)) ∩ {u₂.1, u₂.2.1, u₂.2.2})) ∧
  (∀ k : Fin M,
    (∃! idx : Fin uTris.length,
      let u := uTris[idx.val]'idx.isLt
      (parabolaPt2D k.val, parabolaPt2D ((k.val + 1) % M)) ∈
        [(u.1, u.2.1), (u.2.1, u.2.2), (u.2.2, u.1)]) ∧
    ∀ u ∈ uTris,
      (parabolaPt2D ((k.val + 1) % M), parabolaPt2D k.val) ∉
        [(u.1, u.2.1), (u.2.1, u.2.2), (u.2.2, u.1)]) ∧
  (∀ idx : Fin uTris.length, ∀ a b : ℝ × ℝ,
    let u := uTris[idx.val]'idx.isLt
    (a, b) ∈ [(u.1, u.2.1), (u.2.1, u.2.2), (u.2.2, u.1)] →
    (¬ ∃ k : Fin M, a = parabolaPt2D k.val ∧ b = parabolaPt2D ((k.val + 1) % M)) →
    ∃! idx' : Fin uTris.length,
      let u' := uTris[idx'.val]'idx'.isLt
      (b, a) ∈ [(u'.1, u'.2.1), (u'.2.1, u'.2.2), (u'.2.2, u'.1)])


def SignedParabolaChordHomeo (P : List (ℝ × ℝ)) (σ : ℤ)
    (uTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
    (Φ : ℝ × ℝ → ℝ × ℝ) : Prop :=
  let M := P.length
  let convC : Set (ℝ × ℝ) := convexHull ℝ {p : ℝ × ℝ | p ∈ parabolaPoly M}
  (σ = 1 ∨ σ = -1) ∧
  P.Nodup ∧
  IsParabolaChordTri M uTris ∧
  Set.BijOn Φ convC (jordanDisk2D P) ∧
  ContinuousOn Φ convC ∧
  (∀ u ∈ uTris,
    ∃ A : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ),
      Set.EqOn Φ A (triHull2D u) ∧
      ∀ p q r : ℝ × ℝ,
        0 < det2D (q - p) (r - p) →
        0 < (σ : ℝ) * det2D (A q - A p) (A r - A p)) ∧
  (∀ k : Fin M, ∀ α ∈ Set.Icc (0 : ℝ) 1,
    Φ ((1 - α) • parabolaPt2D k.val + α • parabolaPt2D ((k.val + 1) % M)) =
      (1 - α) • (P[k.val]'k.isLt) +
        α • (P[(k.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))))


def ParabolaCellConeData (M : ℕ) (u₁ u₂ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))
    (W : List (ℝ × ℝ)) (c_P : ℝ × ℝ) : Prop :=
  let P : Set (ℝ × ℝ) := triHull2D u₁ ∩ triHull2D u₂
  let edges₁ : List ((ℝ × ℝ) × (ℝ × ℝ)) := [(u₁.1, u₁.2.1), (u₁.2.1, u₁.2.2), (u₁.2.2, u₁.1)]
  let edges₂ : List ((ℝ × ℝ) × (ℝ × ℝ)) := [(u₂.1, u₂.2.1), (u₂.2.1, u₂.2.2), (u₂.2.2, u₂.1)]
  let cellTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
    (List.finRange W.length).map (fun j =>
      (c_P, W[j.val]'j.isLt,
       W[(j.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))))
  3 ≤ W.length ∧
  W.Nodup ∧
  StrictConvexCCW W ∧
  c_P ∈ triInt2D u₁ ∩ triInt2D u₂ ∧
  (∀ w : ℝ × ℝ, w ∈ W ↔
    w ∈ P ∧
    (w ∈ ({u₁.1, u₁.2.1, u₁.2.2} : Set (ℝ × ℝ)) ∨
     w ∈ ({u₂.1, u₂.2.1, u₂.2.2} : Set (ℝ × ℝ)) ∨
     ∃ e₁ ∈ edges₁, ∃ e₂ ∈ edges₂,
       det2D (e₁.2 - e₁.1) (e₂.2 - e₂.1) ≠ 0 ∧
       w ∈ openSegment ℝ e₁.1 e₁.2 ∩ openSegment ℝ e₂.1 e₂.2)) ∧
  (∀ w ∈ W, w ∉ parabolaPoly M →
    w ∈ triEdges2D u₁ ∩ triEdges2D u₂ ∧
    w ∈ convexHull ℝ {p : ℝ × ℝ | p ∈ parabolaPoly M}) ∧
  (∀ j : Fin W.length,
    let w₀ := W[j.val]'j.isLt
    let w₁ := W[(j.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))
    ∃ e ∈ edges₁ ++ edges₂,
      P ∩ segment ℝ e.1 e.2 = segment ℝ w₀ w₁ ∧
      ∃ κ : ℝ, 0 < κ ∧ w₁ - w₀ = κ • (e.2 - e.1)) ∧
  (∀ e ∈ edges₁ ++ edges₂,
    (∃ p q : ℝ × ℝ, p ≠ q ∧ p ∈ P ∩ segment ℝ e.1 e.2 ∧ q ∈ P ∩ segment ℝ e.1 e.2) →
    ∃! j : Fin W.length,
      let w₀ := W[j.val]'j.isLt
      let w₁ := W[(j.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))
      P ∩ segment ℝ e.1 e.2 = segment ℝ w₀ w₁ ∧
      ∃ κ : ℝ, 0 < κ ∧ w₁ - w₀ = κ • (e.2 - e.1)) ∧
  (∀ τ ∈ cellTris, 0 < det2D (τ.2.1 - τ.1) (τ.2.2 - τ.1)) ∧
  List.Pairwise (fun τ₁ τ₂ => Disjoint (triInt2D τ₁) (triInt2D τ₂)) cellTris ∧
  (⋃ τ ∈ cellTris, triHull2D τ) = P ∧
  (∀ i j : Fin W.length,
    let τ_i := (c_P, W[i.val]'i.isLt,
      W[(i.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
    let τ_j := (c_P, W[j.val]'j.isLt,
      W[(j.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))
    triHull2D τ_i ∩ triHull2D τ_j =
      convexHull ℝ (({τ_i.1, τ_i.2.1, τ_i.2.2} : Set (ℝ × ℝ)) ∩
        {τ_j.1, τ_j.2.1, τ_j.2.2}))


def ParabolaCellConeSpec : Prop :=
  ∀ (M : ℕ) (u₁ u₂ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
    3 ≤ M →
    StrictConvexCCW (parabolaPoly M) →
    u₁.1 ∈ parabolaPoly M → u₁.2.1 ∈ parabolaPoly M → u₁.2.2 ∈ parabolaPoly M →
    0 < det2D (u₁.2.1 - u₁.1) (u₁.2.2 - u₁.1) →
    u₂.1 ∈ parabolaPoly M → u₂.2.1 ∈ parabolaPoly M → u₂.2.2 ∈ parabolaPoly M →
    0 < det2D (u₂.2.1 - u₂.1) (u₂.2.2 - u₂.1) →
    (triInt2D u₁ ∩ triInt2D u₂).Nonempty →
    ∃ (W : List (ℝ × ℝ)) (c_P : ℝ × ℝ), ParabolaCellConeData M u₁ u₂ W c_P


def ParabolaOverlayMesh (M centStart : ℕ) (intParab : List (ℝ × ℝ))
    (idxTris : List (ℕ × ℕ × ℕ))
    (uTris₁ uTris₂ : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) : Prop :=
  let R := intParab.length
  let C := parabolaPoly M
  let convC : Set (ℝ × ℝ) := convexHull ℝ {p : ℝ × ℝ | p ∈ C}
  let V : ℕ → ℝ × ℝ := evalIdxVert2D intParab C
  let parabTris := idxTris.map (evalIdxTri2D intParab C)
  3 ≤ M ∧
  centStart < R ∧
  idxTris ≠ [] ∧
  idxTris.Nodup ∧
  (∀ i : ℕ, i < R → intParab.getD i (0, 0) ∈ convC) ∧
  (∀ t ∈ idxTris,
    centStart ≤ t.1 ∧ t.1 < R ∧
    (t.2.1 < centStart ∨ (R ≤ t.2.1 ∧ t.2.1 < R + M)) ∧
    (t.2.2 < centStart ∨ (R ≤ t.2.2 ∧ t.2.2 < R + M)) ∧
    t.2.1 ≠ t.2.2) ∧
  (∀ t ∈ idxTris,
    ∃ u₁ ∈ uTris₁, ∃ u₂ ∈ uTris₂,
      triHull2D (evalIdxTri2D intParab C t) ⊆ triHull2D u₁ ∩ triHull2D u₂) ∧
  Function.Injective (fun i : Fin (R + M) => V i.val) ∧
  IsConforming2DTriList parabTris ∧
  (∀ t₁ ∈ idxTris, ∀ t₂ ∈ idxTris,
    triHull2D (evalIdxTri2D intParab C t₁) ∩ triHull2D (evalIdxTri2D intParab C t₂) =
      convexHull ℝ (V '' (({t₁.1, t₁.2.1, t₁.2.2} : Set ℕ) ∩ {t₂.1, t₂.2.1, t₂.2.2}))) ∧
  (⋃ τ ∈ parabTris, triHull2D τ) = convC ∧
  (∀ k : Fin M,
    (∃! c : ℕ, (c, R + k.val, R + (k.val + 1) % M) ∈ idxTris) ∧
    ∀ c : ℕ, (c, R + (k.val + 1) % M, R + k.val) ∉ idxTris) ∧
  (∀ c u v : ℕ, (c, u, v) ∈ idxTris →
    (¬ ∃ k : Fin M, u = R + k.val ∧ v = R + (k.val + 1) % M) →
    ∃! c' : ℕ, (c', v, u) ∈ idxTris) ∧
  (∀ w : ℕ, w < centStart → ∃ c x : ℕ, (c, w, x) ∈ idxTris) ∧
  (∀ c v_idx : ℕ,
    ((∃ x : ℕ, (c, v_idx, x) ∈ idxTris) ∨ (∃ y : ℕ, (c, y, v_idx) ∈ idxTris)) →
    (∃! x : ℕ, (c, v_idx, x) ∈ idxTris) ∧
    (∃! y : ℕ, (c, y, v_idx) ∈ idxTris) ∧
    ∀ x y : ℕ, (c, v_idx, x) ∈ idxTris → (c, y, v_idx) ∈ idxTris →
      0 < det2D (V x - V v_idx) (V y - V v_idx))

def ocNhdDisk2D (K : Set (ℝ × ℝ)) (r : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | ∃ p₀ ∈ K, ‖mkCubePt p 0 - mkCubePt p₀ 0‖ ≤ r}


noncomputable def ocTriPrismCell3 (ε₀ : ℝ) (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) : PolyCell3 :=
  let A := T.1
  let B := T.2.1
  let C := T.2.2
  let nAB : ℝ × ℝ := ((B - A).2, -(B - A).1)
  let nBC : ℝ × ℝ := ((C - B).2, -(C - B).1)
  let nCA : ℝ × ℝ := ((A - C).2, -(A - C).1)
  [(mkCubePt nAB 0, dot2D nAB A),
   (mkCubePt nBC 0, dot2D nBC B),
   (mkCubePt nCA 0, dot2D nCA C),
   (mkCubePt (0, 0) 1, ε₀),
   (mkCubePt (0, 0) (-1), ε₀)]


noncomputable def ocSplitPolyCellByPlane (p : R3 × ℝ) (H : PolyCell3) : List PolyCell3 :=
  if @decide (p.1 = 0) (Classical.propDecidable _) then
    [H]
  else
    ([H ++ [p], H ++ [(-p.1, -p.2)]]).filter (fun H' =>
      @decide (interior (polyCellSet H')).Nonempty (Classical.propDecidable _))


noncomputable def ocSplitPolyCellsList (p : R3 × ℝ) : List PolyCell3 → List PolyCell3
  | [] => []
  | H :: rest => ocSplitPolyCellByPlane p H ++ ocSplitPolyCellsList p rest


noncomputable def ocSplitPolyCellsMany : List (R3 × ℝ) → List PolyCell3 → List PolyCell3
  | [], L => L
  | p :: ps, L => ocSplitPolyCellsMany ps (ocSplitPolyCellsList p L)

noncomputable def ms96_rotZ90Inv (u : R3) : R3 :=
  BraidClosure.mkR3 (u 1) (-u 0) (u 2)


noncomputable def ms96_rotTet (n : ℕ) (T : Tet3) : Tet3 :=
  (((rotZ90)^[n]) T.1, ((rotZ90)^[n]) T.2.1, ((rotZ90)^[n]) T.2.2.1, ((rotZ90)^[n]) T.2.2.2)


noncomputable def ms96_symXZ (u : R3) : R3 :=
  BraidClosure.mkR3 (-u 0) (u 1) (-u 2)


noncomputable def ms96_symXZTet (T : Tet3) : Tet3 :=
  (ms96_symXZ T.1, ms96_symXZ T.2.1, ms96_symXZ T.2.2.1, ms96_symXZ T.2.2.2)


def ms96_flipIdx4 (i : Fin 4) : Fin 4 :=
  ⟨(5 - i.val) % 4, Nat.mod_lt _ (by decide)⟩


def ms96_negIdx4 (i : Fin 4) : Fin 4 :=
  ⟨(4 - i.val) % 4, Nat.mod_lt _ (by decide)⟩


noncomputable def ms96_baryWeight (idx : ShellIdx) (b₀ b₁ b₂ b₃ : ℝ)
    (vl : ShellVertLay) : ℝ :=
  let (v₀, v₁, v₂, v₃) := shellTetVerts idx
  (if vl = v₀ then b₀ else 0) +
  (if vl = v₁ then b₁ else 0) +
  (if vl = v₂ then b₂ else 0) +
  (if vl = v₃ then b₃ else 0)


noncomputable def ms96_evalWeights (W : ShellVertLay → ℝ) (Q : ShellVertLay → R3) : R3 :=
  ∑ k : Fin 4, ∑ j : Fin 4, ∑ lay : Fin 2, W ((k, j), lay) • Q ((k, j), lay)


noncomputable def ms96_northMerQ (w : R3) (j : Fin 4) : ℝ :=
  let rw := plTorusDist w
  let c := stdCorner2 j
  max (0 : ℝ) (min (rw + c.1 * (w 1 - 2)) (rw + c.2 * w 2)) / 2


noncomputable def ms96_northRay1B0 (r₁ r₂ : ℝ) (w : R3) (j₀ : Fin 4) : ℝ :=
  let rw := plTorusDist w
  let tau := (rw - r₁) / (r₂ - r₁)
  let L₁ := (w 1 - w 0) / 2
  let jp1 := nextCornerIdx j₀
  let M₁_j0 := 2 + r₁ * (stdCorner2 j₀).1
  let M₂_j0 := 2 + r₂ * (stdCorner2 j₀).1
  let M₁_jp1 := 2 + r₁ * (stdCorner2 jp1).1
  let M₂_jp1 := 2 + r₂ * (stdCorner2 jp1).1
  let diag1 := min tau (ms96_northMerQ w jp1 / r₂)
  let diag0 := max (0 : ℝ) (ms96_northMerQ w jp1 - r₂ * tau) / r₁
  let L_diag := M₁_jp1 * diag0 + M₂_jp1 * diag1
  let tau_rem := tau - diag1
  let L_rem := max (0 : ℝ) (L₁ - L_diag)
  max (0 : ℝ) (min ((ms96_northMerQ w j₀ - r₂ * tau_rem) / r₁)
                   ((L_rem - M₂_j0 * tau_rem) / M₁_j0))


noncomputable def ms96_northRay1B1 (r₁ r₂ : ℝ) (w : R3) (j₀ : Fin 4) : ℝ :=
  let rw := plTorusDist w
  let tau := (rw - r₁) / (r₂ - r₁)
  let L₁ := (w 1 - w 0) / 2
  let jp1 := nextCornerIdx j₀
  let M₁_jp1 := 2 + r₁ * (stdCorner2 jp1).1
  let M₂_j0 := 2 + r₂ * (stdCorner2 j₀).1
  let M₂_jp1 := 2 + r₂ * (stdCorner2 jp1).1
  let diag1 := min tau (ms96_northMerQ w jp1 / r₂)
  let diag0 := max (0 : ℝ) (ms96_northMerQ w jp1 - r₂ * tau) / r₁
  let L_diag := M₁_jp1 * diag0 + M₂_jp1 * diag1
  let tau_rem := tau - diag1
  let L_rem := max (0 : ℝ) (L₁ - L_diag)
  min tau_rem (min (ms96_northMerQ w j₀ / r₂) (L_rem / M₂_j0))


noncomputable def ms96_northSliceWeight (r₁ r₂ : ℝ) (w : R3) (vl : ShellVertLay) : ℝ :=
  let rw := plTorusDist w
  let tau := (rw - r₁) / (r₂ - r₁)
  let k₀ := vl.1.1
  let j₀ := vl.1.2
  let lay := vl.2
  if k₀.val = 1 then
    if lay.val = 0 then ms96_northRay1B0 r₁ r₂ w j₀ else ms96_northRay1B1 r₁ r₂ w j₀
  else if k₀.val = 0 then
    let jp1 := nextCornerIdx j₀
    let Q_rem_j0 := ms96_northMerQ w j₀ - r₁ * ms96_northRay1B0 r₁ r₂ w j₀ -
      r₂ * ms96_northRay1B1 r₁ r₂ w j₀
    let Q_rem_jp1 := ms96_northMerQ w jp1 - r₁ * ms96_northRay1B0 r₁ r₂ w jp1 -
      r₂ * ms96_northRay1B1 r₁ r₂ w jp1
    let tau_after := tau - ∑ q : Fin 4, ms96_northRay1B1 r₁ r₂ w q
    let a1 := min (max (0 : ℝ) (tau_after - Q_rem_jp1 / r₂)) (Q_rem_j0 / r₂)
    if lay.val = 0 then (Q_rem_j0 - r₂ * a1) / r₁ else a1
  else 0

noncomputable def zhReflectX3 (p : R3) : R3 :=
  BraidClosure.mkR3 (-(p 0)) (p 1) (p 2)


noncomputable abbrev zhNormalizeLoopMan3 {N_base : ℕ} (K : ZHLoopMan3 N_base) : ZHLoopMan3 N_base where
  n := K.n
  starPos := fun u w =>
    if @decide (∃ t ∈ K.tets, u ∈ tetFinset t ∧
        0 < det3Vec (K.starPos u t.2.1 - K.starPos u t.1)
          (K.starPos u t.2.2.1 - K.starPos u t.1)
          (K.starPos u t.2.2.2 - K.starPos u t.1)) (Classical.propDecidable _) then
      K.starPos u w
    else
      zhReflectX3 (K.starPos u w)
  baseVert := K.baseVert
  tets := K.tets
  oldBdry := ((Finset.univ : Finset (Finset (Fin K.n))).filter
    (fun f => f.card = 3 ∧
      (K.tets.filter (fun t => decide (f ⊆ tetFinset t))).length = 1)).toList


noncomputable def zhRayVec {N_base : ℕ} (K : ZHLoopMan3 N_base) (u y : Fin K.n) : R3 :=
  K.starPos u y - K.starPos u u


def zhRayCone {α : Type} (r : α → R3) (s : Finset α) : Set R3 :=
  {v : R3 | ∃ w : α → ℝ, (∀ y ∈ s, 0 ≤ w y) ∧ v = ∑ y ∈ s, w y • r y}


def ZHR3LineAvoidProp : Prop :=
  (∀ (c : R3) (ρ : ℝ) (planes : List (R3 × ℝ)),
    0 < ρ →
    (∀ p ∈ planes, p.1 ≠ 0) →
    ∃ x ∈ Metric.ball c ρ, ∀ p ∈ planes, inner ℝ p.1 x ≠ p.2) ∧
  (∀ (c : R3) (ρ : ℝ) (lines : List (R3 × R3)),
    0 < ρ →
    ∃ x ∈ Metric.ball c ρ, ∀ l ∈ lines, ∀ t : ℝ, x ≠ l.1 + t • l.2) ∧
  (∀ (W : Set R3) (lines : List (R3 × R3)),
    IsOpen W →
    IsPreconnected W →
    IsPreconnected (W \ {x : R3 | ∃ l ∈ lines, ∃ t : ℝ, x = l.1 + t • l.2}))


def ZHStarConeGeomSpec (M : ZHCombMan3) (K : ZHLoopMan3 M.n) : Prop :=
  (∀ u : Fin K.n,
    let lkTris := (K.tets.filter (fun t => decide (u ∈ tetFinset t))).map (fun t => tetFinset t \ {u})
    lkTris ≠ [] ∧
    lkTris.Nodup ∧
    (∀ f ∈ lkTris, f.card = 3 ∧ u ∉ f ∧
      ∀ c : Fin K.n → ℝ, (∑ y ∈ f, c y • zhRayVec K u y = 0) → ∀ y ∈ f, c y = 0) ∧
    (∀ f ∈ lkTris, ∀ s : Finset (Fin K.n), s ⊆ f → IsClosed (zhRayCone (zhRayVec K u) s)) ∧
    (∀ f₁ ∈ lkTris, ∀ f₂ ∈ lkTris,
      zhRayCone (zhRayVec K u) f₁ ∩ zhRayCone (zhRayVec K u) f₂ ⊆
        zhRayCone (zhRayVec K u) (f₁ ∩ f₂)) ∧
    (K.baseVert u ∉ M.bdryCarrier →
      ∀ v : R3, ∃ f ∈ lkTris, v ∈ zhRayCone (zhRayVec K u) f) ∧
    (K.baseVert u ∈ M.bdryCarrier →
      (∀ f ∈ lkTris, ∀ y ∈ f, 0 ≤ (zhRayVec K u y) 2) ∧
      (∀ v : R3, 0 ≤ v 2 → ∃ f ∈ lkTris, v ∈ zhRayCone (zhRayVec K u) f))) ∧
  (∀ f : Finset (Fin K.n), f.card = 3 → K.isSimplexOf f →
    ((K.tets.filter (fun t => decide (f ⊆ tetFinset t))).length = 1 ∨
     (K.tets.filter (fun t => decide (f ⊆ tetFinset t))).length = 2) ∧
    (∀ u ∈ f, K.isBdryFace f ↔
      (K.baseVert u ∈ M.bdryCarrier ∧ ∀ y ∈ f, (zhRayVec K u y) 2 = 0))) ∧
  (∀ u : Fin K.n,
    (∃ f : Finset (Fin K.n), K.isBdryFace f ∧ u ∈ f) ↔ K.baseVert u ∈ M.bdryCarrier) ∧
  (∀ u : Fin K.n, K.baseVert u ∈ M.bdryCarrier →
    ∀ w : Fin K.n, w ≠ u → K.isSimplexOf ({u, w} : Finset (Fin K.n)) →
      (zhRayVec K u w) 2 = 0 →
      (Finset.univ.filter (fun z : Fin K.n =>
        ({u, w, z} : Finset (Fin K.n)).card = 3 ∧
        (K.tets.filter (fun t => decide (({u, w, z} : Finset (Fin K.n)) ⊆ tetFinset t))).length = 1)).card = 2)

noncomputable abbrev zhSliceMan {N_base : ℕ} (K : ZHLoopMan3 N_base) : CombMan3 where
  n := K.n
  pos := fun _ => 0
  tets := K.tets
  oldBdry := K.oldBdry

noncomputable def zhSdAnchor {N_base : ℕ} (K₀ : ZHLoopMan3 N_base)
    (u : Fin (sdVertCard (zhToDummyCombMan K₀))) : Fin K₀.n :=
  let D₀ := zhToDummyCombMan K₀
  let s := sdSimplexDef D₀ u
  have hs : s.Nonempty := (Finset.mem_filter.mp ((sdVertEquiv D₀).symm u).2).2.1
  s.min' hs


noncomputable def zhSdStarPos {N_base : ℕ} (K₀ : ZHLoopMan3 N_base)
    (u w : Fin (sdVertCard (zhToDummyCombMan K₀))) : R3 :=
  let D₀ := zhToDummyCombMan K₀
  K₀.starGeom (zhSdAnchor K₀ u) (simpBarycenter K₀.n (sdSimplexDef D₀ w))


noncomputable def zhSdBaseVert {N_base : ℕ} (K₀ : ZHLoopMan3 N_base)
    (w : Fin (sdVertCard (zhToDummyCombMan K₀))) : Fin N_base → ℝ :=
  let D₀ := zhToDummyCombMan K₀
  K₀.baseMap (simpBarycenter K₀.n (sdSimplexDef D₀ w))


noncomputable abbrev zhSdLoopMan {N_base : ℕ} (K₀ : ZHLoopMan3 N_base) : ZHLoopMan3 N_base where
  n := sdVertCard (zhToDummyCombMan K₀)
  starPos := zhSdStarPos K₀
  baseVert := zhSdBaseVert K₀
  tets := sdTets (zhToDummyCombMan K₀)
  oldBdry := []


noncomputable def zhSdInclusion {N_base : ℕ} (K₀ : ZHLoopMan3 N_base) :
    (Fin (zhSdLoopMan K₀).n → ℝ) →ₗ[ℝ] (Fin K₀.n → ℝ) where
  toFun := fun w i =>
    ∑ u : Fin (sdVertCard (zhToDummyCombMan K₀)),
      w u * simpBarycenter K₀.n (sdSimplexDef (zhToDummyCombMan K₀) u) i
  map_add' := fun w₁ w₂ => by
    funext i
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' := fun r w => by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum]


noncomputable def zhSdPsi {N_base : ℕ} (K₀ : ZHLoopMan3 N_base)
    (z : Fin K₀.n → ℝ) (u : Fin (zhSdLoopMan K₀).n) : ℝ :=
  let D₀ := zhToDummyCombMan K₀
  let s := sdSimplexDef D₀ u
  let hs : s.Nonempty := (Finset.mem_filter.mp ((sdVertEquiv D₀).symm u).2).2.1
  (s.card : ℝ) * max (0 : ℝ) (s.inf' hs z - sdOutMax K₀.n s z)

def scspAllGridVerts (m : ℕ) : List (GridVert m) :=
  (List.finRange (2 * m + 1)).flatMap fun ix =>
    (List.finRange (2 * m + 1)).map fun iy => (ix, iy)


noncomputable def scspStaticAvoidPts (m : ℕ)
    (allMaps : List (R3 →ᵃ[ℝ] R3))
    (extPlanes₁ : List (R3 × ℝ))
    (gv : GridVert m → R3) : List R3 :=
  let rawVerts : List R3 := (scspAllGridVerts m).map gv
  let planeCuts : List R3 :=
    (allCrossTriIndices m).flatMap fun τ' =>
      let sv' := sqSideVerts m τ'.1 τ'.2
      extPlanes₁.map fun h =>
        mcLinePlaneHit (gv sv'.1) (gv sv'.2 - gv sv'.1) h
  let lineCuts : List R3 :=
    (allCrossTriIndices m).flatMap fun τ' =>
      let sv' := sqSideVerts m τ'.1 τ'.2
      extPlanes₁.flatMap fun h₁ =>
        extPlanes₁.map fun h₂ =>
          mcLineLineHit (gv sv'.1) (gv sv'.2 - gv sv'.1)
            (mcPlaneInterPt h₁ h₂) (crossR3 h₁.1 h₂.1)
  let arrPts : List R3 :=
    extPlanes₁.flatMap fun h₁ =>
      extPlanes₁.flatMap fun h₂ =>
        let p₀ := mcPlaneInterPt h₁ h₂
        [p₀, p₀ + crossR3 h₁.1 h₂.1]
  let basePts : List R3 := rawVerts ++ planeCuts ++ lineCuts ++ arrPts
  allMaps.flatMap fun (M : R3 →ᵃ[ℝ] R3) => basePts.map (fun x => M x)


noncomputable def scspLocalSqAvoidPlanes (m : ℕ)
    (allMaps : List (R3 →ᵃ[ℝ] R3))
    (extPlanes₁ extPlanes₂ : List (R3 × ℝ))
    (gv : GridVert m → R3)
    (c : Fin (2 * m) × Fin (2 * m)) : List (R3 × ℝ) :=
  let staticPts := scspStaticAvoidPts m allMaps extPlanes₁ gv
  let qcVsGridLines : List (R3 × ℝ) :=
    (allCrossTriIndices m).flatMap fun τ' =>
      let sv' := sqSideVerts m τ'.1 τ'.2
      allMaps.flatMap fun M' =>
        mcAvoidDirPlanes3 (M' (gv sv'.1)) (M' (gv sv'.2) - M' (gv sv'.1))
  let perQuad : List (R3 × ℝ) :=
    (List.finRange 4).flatMap fun q =>
      let sv := sqSideVerts m c q
      let Qa := gv sv.1
      let Qb := gv sv.2
      let ur := Qb - Qa
      let b1Planes : List (R3 × ℝ) :=
        extPlanes₂.flatMap fun g =>
          [(g.1, inner ℝ g.1 Qa), (g.1, inner ℝ g.1 Qb)]
      let b2Planes : List (R3 × ℝ) :=
        (allCrossTriIndices m).flatMap fun τ' =>
          let sv' := sqSideVerts m τ'.1 τ'.2
          allMaps.map fun M' =>
            let ng := crossR3 (M' (gv sv'.2) - M' (gv sv'.1)) ur
            (ng, inner ℝ ng Qa)
      let b3Planes : List (R3 × ℝ) :=
        staticPts.map fun w =>
          let nw := crossR3 ur (w - Qa)
          (nw, inner ℝ nw Qa)
      let b4Planes : List (R3 × ℝ) :=
        ([Qa, Qb] : List R3).flatMap fun Qv =>
          ((scspAllGridVerts m).flatMap fun w =>
            allMaps.flatMap fun M' =>
              mcAvoidDirPlanes3 Qv (M' (gv w) - Qv)) ++
          ((allCrossTriIndices m).flatMap fun τ' =>
            let sv' := sqSideVerts m τ'.1 τ'.2
            allMaps.flatMap fun M' =>
              mcAvoidLineFromPtPlanes3 Qv (M' (gv sv'.1)) (M' (gv sv'.2) - M' (gv sv'.1)))
      b1Planes ++ b2Planes ++ b3Planes ++ b4Planes
  extPlanes₂ ++ qcVsGridLines ++ perQuad


noncomputable def scspPairSqAvoidPlanes (m : ℕ)
    (allMaps : List (R3 →ᵃ[ℝ] R3))
    (extPlanes₁ : List (R3 × ℝ))
    (gv : GridVert m → R3)
    (c₁ c₂ : Fin (2 * m) × Fin (2 * m))
    (Q_c2 : R3) : List (R3 × ℝ) :=
  (List.finRange 4).flatMap fun q₁ =>
    let sv₁ := sqSideVerts m c₁ q₁
    let Qa1 := gv sv₁.1
    let Qb1 := gv sv₁.2
    let u₁ := Qb1 - Qa1
    (List.finRange 4).flatMap fun q₂ =>
      let sv₂ := sqSideVerts m c₂ q₂
      let Qa2 := gv sv₂.1
      let Qb2 := gv sv₂.2
      allMaps.flatMap fun M =>
        let MQc2 := M Q_c2
        let MQa2 := M Qa2
        let MQb2 := M Qb2
        let n₂' := crossR3 (MQa2 - MQc2) (MQb2 - MQc2)
        let d₂' := inner ℝ n₂' MQc2
        let p_aff : List (R3 × ℝ) :=
          [(n₂', d₂'), (n₂', inner ℝ n₂' Qa1)]
        let p_verts : List (R3 × ℝ) :=
          ([MQc2, MQa2, MQb2] : List R3).map fun V =>
            let nv := crossR3 u₁ (V - Qa1)
            (nv, inner ℝ nv Qa1)
        let p_edges : List (R3 × ℝ) :=
          ([Qa1, Qb1] : List R3).flatMap fun Qv =>
            ([(MQc2, MQa2), (MQc2, MQb2), (MQa2, MQb2)] : List (R3 × R3)).flatMap fun e =>
              mcAvoidLineFromPtPlanes3 Qv e.1 (e.2 - e.1)
        let p_cut1 : List (R3 × ℝ) :=
          extPlanes₁.flatMap fun h =>
            let d_ih := crossR3 n₂' h.1
            let p_ih := mcPlaneInterPt (n₂', d₂') h
            ([Qa1, Qb1] : List R3).flatMap fun Qv =>
              mcAvoidLineFromPtPlanes3 Qv p_ih d_ih
        let p_cut2 : List (R3 × ℝ) :=
          ([(Q_c2, Qa2), (Q_c2, Qb2)] : List (R3 × R3)).flatMap fun e =>
            extPlanes₁.map fun h =>
              let y₀ := mcLinePlaneHit e.1 (e.2 - e.1) h
              let ny := crossR3 u₁ (M y₀ - Qa1)
              (ny, inner ℝ ny Qa1)
        let p_arr : List (R3 × ℝ) :=
          extPlanes₁.flatMap fun h₁ =>
            extPlanes₁.map fun h₂ =>
              let z_L := mcLinePlaneHit (mcPlaneInterPt h₁ h₂) (crossR3 h₁.1 h₂.1) (n₂', d₂')
              let nz := crossR3 u₁ (z_L - Qa1)
              (nz, inner ℝ nz Qa1)
        let p_det : List (R3 × ℝ) :=
          extPlanes₁.map fun h =>
            let n_tr := crossR3 (crossR3 n₂' h.1) u₁
            (n_tr, inner ℝ n_tr Qa1)
        p_aff ++ p_verts ++ p_edges ++ p_cut1 ++ p_cut2 ++ p_arr ++ p_det


def SCGridStaticProps (m : ℕ) (ρ_gp : ℝ)
    (allMaps : List (R3 →ᵃ[ℝ] R3))
    (extPlanes₁ : List (R3 × ℝ))
    (gv : GridVert m → R3) : Prop :=
  (∀ (c : Fin (2 * m) × Fin (2 * m)) (q : Fin 4) (Q_c : R3),
    (∀ k : Fin 3, |Q_c k - (mkCubePt (sqCenterNom2D m c) 0) k| < ρ_gp) →
    let sv := sqSideVerts m c q
    crossR3 (gv sv.1 - Q_c) (gv sv.2 - Q_c) ≠ 0) ∧
  (∀ (τ₁ τ₂ : (Fin (2 * m) × Fin (2 * m)) × Fin 4),
    let sv₁ := sqSideVerts m τ₁.1 τ₁.2
    let sv₂ := sqSideVerts m τ₂.1 τ₂.2
    Disjoint ({sv₁.1, sv₁.2} : Set (GridVert m)) {sv₂.1, sv₂.2} →
    ∀ M ∈ allMaps, ∀ h₁ ∈ extPlanes₁, ∀ h₂ ∈ extPlanes₁,
      crossR3 h₁.1 h₂.1 ≠ 0 →
      ∀ (x : R3) (s t : ℝ),
        x = gv sv₁.1 + s • (gv sv₁.2 - gv sv₁.1) →
        x = M (gv sv₂.1) + t • (M (gv sv₂.2) - M (gv sv₂.1)) →
        ¬ (inner ℝ h₁.1 x = h₁.2 ∧ inner ℝ h₂.1 x = h₂.2)) ∧
  (∀ (τ : (Fin (2 * m) × Fin (2 * m)) × Fin 4) (M : R3 →ᵃ[ℝ] R3) (h₁ h₂ : R3 × ℝ),
    M ∈ allMaps → h₁ ∈ extPlanes₁ → h₂ ∈ extPlanes₁ →
    crossR3 h₁.1 h₂.1 ≠ 0 →
    let sv := sqSideVerts m τ.1 τ.2
    let p₀ := mcPlaneInterPt h₁ h₂
    let p₁ := p₀ + crossR3 h₁.1 h₂.1
    crossR3 (M p₀ - gv sv.1) (gv sv.2 - gv sv.1) ≠ 0 ∨
    crossR3 (M p₁ - gv sv.1) (gv sv.2 - gv sv.1) ≠ 0)


def IsSingleSquareLocalGP (m : ℕ) (ρ_gp : ℝ)
    (allMaps : List (R3 →ᵃ[ℝ] R3))
    (extPlanes₁ extPlanes₂ : List (R3 × ℝ))
    (gv : GridVert m → R3)
    (c : Fin (2 * m) × Fin (2 * m)) (Q_c : R3) : Prop :=
  ((∀ k : Fin 3, |Q_c k - (mkCubePt (sqCenterNom2D m c) 0) k| < ρ_gp) ∧
   (∀ h ∈ extPlanes₂, inner ℝ h.1 Q_c ≠ h.2)) ∧
  (∀ (τ' : (Fin (2 * m) × Fin (2 * m)) × Fin 4) (M' : R3 →ᵃ[ℝ] R3),
    M' ∈ allMaps →
    let sv' := sqSideVerts m τ'.1 τ'.2
    crossR3 (Q_c - M' (gv sv'.1)) (M' (gv sv'.2) - M' (gv sv'.1)) ≠ 0) ∧
  (∀ q : Fin 4,
    let sv := sqSideVerts m c q
    let Qa := gv sv.1
    let Qb := gv sv.2
    let n_Δ := crossR3 (Qa - Q_c) (Qb - Q_c)
    (n_Δ ≠ 0 ∧
     ∀ h ∈ extPlanes₂,
       crossR3 n_Δ h.1 ≠ 0 ∧
       inner ℝ h.1 (Qa - Q_c) ≠ 0 ∧
       inner ℝ h.1 (Qb - Q_c) ≠ 0) ∧
    (∀ (τ' : (Fin (2 * m) × Fin (2 * m)) × Fin 4),
      let sv' := sqSideVerts m τ'.1 τ'.2
      Disjoint ({sv.1, sv.2} : Set (GridVert m)) {sv'.1, sv'.2} →
      ∀ M' ∈ allMaps, inner ℝ n_Δ (M' (gv sv'.2) - M' (gv sv'.1)) ≠ 0) ∧
    (∀ M' ∈ allMaps, ∀ v : GridVert m,
      v ∉ ({sv.1, sv.2} : Set (GridVert m)) →
      inner ℝ n_Δ (M' (gv v) - Q_c) ≠ 0) ∧
    (∀ (τ' : (Fin (2 * m) × Fin (2 * m)) × Fin 4),
      let sv' := sqSideVerts m τ'.1 τ'.2
      ¬ isBdryCrossTri m τ' →
      Disjoint ({sv.1, sv.2} : Set (GridVert m)) {sv'.1, sv'.2} →
      ∀ M' ∈ allMaps, ∀ h ∈ extPlanes₁,
        inner ℝ n_Δ (M' (mcLinePlaneHit (gv sv'.1) (gv sv'.2 - gv sv'.1) h) - Q_c) ≠ 0) ∧
    (∀ (τ' : (Fin (2 * m) × Fin (2 * m)) × Fin 4),
      let sv' := sqSideVerts m τ'.1 τ'.2
      ∀ M' ∈ allMaps, ∀ h₁ ∈ extPlanes₁, ∀ h₂ ∈ extPlanes₁,
        let z₀ := mcLineLineHit (gv sv'.1) (gv sv'.2 - gv sv'.1)
          (mcPlaneInterPt h₁ h₂) (crossR3 h₁.1 h₂.1)
        crossR3 (Qb - Qa) (M' z₀ - Qa) ≠ 0 →
        inner ℝ n_Δ (M' z₀ - Q_c) ≠ 0) ∧
    (∀ M' ∈ allMaps, ∀ h₁ ∈ extPlanes₁, ∀ h₂ ∈ extPlanes₁,
      crossR3 h₁.1 h₂.1 ≠ 0 →
      let p₀ := mcPlaneInterPt h₁ h₂
      let p₁ := p₀ + crossR3 h₁.1 h₂.1
      inner ℝ n_Δ (M' p₀ - Q_c) ≠ 0 ∨ inner ℝ n_Δ (M' p₁ - Q_c) ≠ 0) ∧
    (∀ Qv ∈ ({Qa, Qb} : Set R3), ∀ M' ∈ allMaps, ∀ w : GridVert m,
      w ∉ ({sv.1, sv.2} : Set (GridVert m)) →
      crossR3 (Q_c - Qv) (M' (gv w) - Qv) ≠ 0) ∧
    (∀ Qv ∈ ({Qa, Qb} : Set R3), ∀ (τ' : (Fin (2 * m) × Fin (2 * m)) × Fin 4),
      let sv' := sqSideVerts m τ'.1 τ'.2
      Disjoint ({sv.1, sv.2} : Set (GridVert m)) {sv'.1, sv'.2} →
      ∀ M' ∈ allMaps, ∀ s t : ℝ,
        Qv + s • (Q_c - Qv) ≠ M' (gv sv'.1) + t • (M' (gv sv'.2) - M' (gv sv'.1))))


def IsForwardPairTriGP (m : ℕ) (extPlanes₁ : List (R3 × ℝ))
    (gv : GridVert m → R3)
    (τ₁ τ₂ : (Fin (2 * m) × Fin (2 * m)) × Fin 4)
    (Q_c1 Q_c2 : R3) (M : R3 →ᵃ[ℝ] R3) : Prop :=
  let sv₁ := sqSideVerts m τ₁.1 τ₁.2
  let sv₂ := sqSideVerts m τ₂.1 τ₂.2
  let Δ₁ : R3 × R3 × R3 := (Q_c1, gv sv₁.1, gv sv₁.2)
  let Δ₂ : R3 × R3 × R3 := (Q_c2, gv sv₂.1, gv sv₂.2)
  let n₁ := crossR3 (Δ₁.2.1 - Δ₁.1) (Δ₁.2.2 - Δ₁.1)
  let n₂' := crossR3 (M Δ₂.2.1 - M Δ₂.1) (M Δ₂.2.2 - M Δ₂.1)
  let aff₁ : Set R3 := {y : R3 | inner ℝ n₁ (y - Δ₁.1) = 0}
  let aff₂' : Set R3 := {y : R3 | inner ℝ n₂' (y - M Δ₂.1) = 0}
  crossR3 n₁ n₂' ≠ 0 ∧
  (∀ v₁ ∈ ({Δ₁.1, Δ₁.2.1, Δ₁.2.2} : Set R3), v₁ ∉ aff₂') ∧
  (∀ v₂ ∈ ({M Δ₂.1, M Δ₂.2.1, M Δ₂.2.2} : Set R3), v₂ ∉ aff₁) ∧
  (∀ e₁ ∈ ([segment ℝ Δ₁.1 Δ₁.2.1, segment ℝ Δ₁.1 Δ₁.2.2] : List (Set R3)),
   ∀ e₂ ∈ ([segment ℝ (M Δ₂.1) (M Δ₂.2.1), segment ℝ (M Δ₂.1) (M Δ₂.2.2),
            segment ℝ (M Δ₂.2.1) (M Δ₂.2.2)] : List (Set R3)),
     Disjoint e₁ e₂) ∧
  (∀ e₁ ∈ ([segment ℝ Δ₁.1 Δ₁.2.1, segment ℝ Δ₁.1 Δ₁.2.2,
            segment ℝ Δ₁.2.1 Δ₁.2.2] : List (Set R3)),
   ∀ e₂ ∈ ([segment ℝ (M Δ₂.1) (M Δ₂.2.1), segment ℝ (M Δ₂.1) (M Δ₂.2.2)] : List (Set R3)),
     Disjoint e₁ e₂) ∧
  (∀ e₁ ∈ ([segment ℝ Δ₁.1 Δ₁.2.1, segment ℝ Δ₁.1 Δ₁.2.2] ++
            if isBdryCrossTri m τ₁ then [] else [segment ℝ Δ₁.2.1 Δ₁.2.2]),
   ∀ h ∈ extPlanes₁, ∀ x ∈ e₁, inner ℝ h.1 x = h.2 → x ∉ aff₂') ∧
  (∀ e₂ ∈ ([segment ℝ Δ₂.1 Δ₂.2.1, segment ℝ Δ₂.1 Δ₂.2.2] ++
            if isBdryCrossTri m τ₂ then [] else [segment ℝ Δ₂.2.1 Δ₂.2.2]),
   ∀ h ∈ extPlanes₁, ∀ y ∈ e₂, inner ℝ h.1 y = h.2 → M y ∉ aff₁) ∧
  (∀ h₁ ∈ extPlanes₁, ∀ h₂ ∈ extPlanes₁, ¬ IsCoplanarPlanePair h₁ h₂ →
    ∀ x ∈ aff₁ ∩ aff₂', ¬ (inner ℝ h₁.1 x = h₁.2 ∧ inner ℝ h₂.1 x = h₂.2)) ∧
  (∀ h ∈ extPlanes₁, det3Vec n₁ n₂' h.1 ≠ 0)

noncomputable abbrev zhRimSubdivMan {N_base : ℕ} (W : ZHLoopMan3 N_base)
    (σ : Finset (Fin W.n)) : ZHLoopMan3 N_base where
  n := W.n + 1
  starPos := fun u' w' =>
    if hne : σ.Nonempty then
      let v₀ : Fin W.n := Fin.lastCases (σ.min' hne) id u'
      Fin.lastCases (W.starGeom v₀ (simpBarycenter W.n σ)) (W.starPos v₀) w'
    else (0 : R3)
  baseVert := Fin.lastCases (W.baseMap (simpBarycenter W.n σ)) W.baseVert
  tets := rimSubdivTets W.n W.tets σ
  oldBdry := rimSubdivTris W.n W.oldBdry σ

def ParabolaTriGeomSpec (M : ℕ)
    (uTris₁ uTris₂ : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) : Prop :=
  let C := parabolaPoly M
  let convC : Set (ℝ × ℝ) := convexHull ℝ {p : ℝ × ℝ | p ∈ C}
  (∀ U : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
    0 < det2D (U.2.1 - U.1) (U.2.2 - U.1) →
    IsOpen (triInt2D U) ∧
    (∀ p ∈ triHull2D U, ∀ a b : ℝ × ℝ,
      (a, b) ∈ [(U.1, U.2.1), (U.2.1, U.2.2), (U.2.2, U.1)] →
      0 ≤ det2D (b - a) (p - a) ∧
      (det2D (b - a) (p - a) = 0 ↔ p ∈ segment ℝ a b)) ∧
    (∀ c ∈ triInt2D U, ∀ w₀ ∈ triHull2D U, ∀ w₁ ∈ triHull2D U,
      0 < det2D (w₀ - c) (w₁ - c) →
      triInt2D (c, w₀, w₁) ⊆ triInt2D U)) ∧
  (∀ T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
    0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
    ∀ a b : ℝ × ℝ, (a, b) ∈ [(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)] →
    ∀ m ∈ openSegment ℝ a b, ∀ v : ℝ × ℝ,
    0 < det2D (b - a) v →
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ → m + δ • v ∈ triInt2D T) ∧
  (∀ w₀ ∈ convC, ∀ w₁ ∈ convC, w₀ ≠ w₁ →
    (1 / 2 : ℝ) • w₀ + (1 / 2 : ℝ) • w₁ ∉ C) ∧
  (∀ k : Fin M, ∀ p ∈ convC,
    0 ≤ det2D (parabolaPt2D ((k.val + 1) % M) - parabolaPt2D k.val)
              (p - parabolaPt2D k.val)) ∧
  (∃ i₁ : Fin uTris₁.length, ∃ i₂ : Fin uTris₂.length,
    (triInt2D (uTris₁[i₁.val]'i₁.isLt) ∩ triInt2D (uTris₂[i₂.val]'i₂.isLt)).Nonempty) ∧
  (⋃ q ∈ {p : Fin uTris₁.length × Fin uTris₂.length |
      (triInt2D (uTris₁[p.1.val]'p.1.isLt) ∩
        triInt2D (uTris₂[p.2.val]'p.2.isLt)).Nonempty},
    triHull2D (uTris₁[q.1.val]'q.1.isLt) ∩
      triHull2D (uTris₂[q.2.val]'q.2.isLt)) = convC


def IsActiveParabolaCellSystem (M : ℕ)
    (uTris₁ uTris₂ : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
    (pairs : List (Fin uTris₁.length × Fin uTris₂.length))
    (W_cell : Fin pairs.length → List (ℝ × ℝ))
    (c_cell : Fin pairs.length → ℝ × ℝ) : Prop :=
  pairs ≠ [] ∧
  pairs.Nodup ∧
  (∀ i₁ : Fin uTris₁.length, ∀ i₂ : Fin uTris₂.length,
    (i₁, i₂) ∈ pairs ↔
      (triInt2D (uTris₁[i₁.val]'i₁.isLt) ∩ triInt2D (uTris₂[i₂.val]'i₂.isLt)).Nonempty) ∧
  (∀ a : Fin pairs.length,
    let p := pairs[a.val]'a.isLt
    ParabolaCellConeData M (uTris₁[p.1.val]'p.1.isLt) (uTris₂[p.2.val]'p.2.isLt)
      (W_cell a) (c_cell a))


noncomputable def overlayIntCross (M N_cells : ℕ) (W_cell : Fin N_cells → List (ℝ × ℝ)) :
    List (ℝ × ℝ) :=
  letI : DecidableEq (ℝ × ℝ) := Classical.decEq (ℝ × ℝ)
  ((List.finRange N_cells).flatMap (fun a =>
    (W_cell a).filter (fun w => decide (w ∉ parabolaPoly M)))).dedup


noncomputable def overlayIntParab (M N_cells : ℕ) (W_cell : Fin N_cells → List (ℝ × ℝ))
    (c_cell : Fin N_cells → ℝ × ℝ) : List (ℝ × ℝ) :=
  overlayIntCross M N_cells W_cell ++ List.ofFn c_cell


noncomputable def overlayIdxOf (M N_cells : ℕ) (W_cell : Fin N_cells → List (ℝ × ℝ))
    (c_cell : Fin N_cells → ℝ × ℝ) (w : ℝ × ℝ) : ℕ :=
  letI : DecidableEq (ℝ × ℝ) := Classical.decEq (ℝ × ℝ)
  let C := parabolaPoly M
  let R := (overlayIntParab M N_cells W_cell c_cell).length
  if w ∈ C then R + C.idxOf w else (overlayIntCross M N_cells W_cell).idxOf w


noncomputable def overlayIdxTris (M N_cells : ℕ) (W_cell : Fin N_cells → List (ℝ × ℝ))
    (c_cell : Fin N_cells → ℝ × ℝ) : List (ℕ × ℕ × ℕ) :=
  let centStart := (overlayIntCross M N_cells W_cell).length
  let idxOf := overlayIdxOf M N_cells W_cell c_cell
  (List.finRange N_cells).flatMap (fun a =>
    let W := W_cell a
    (List.finRange W.length).map (fun j =>
      (centStart + a.val,
       idxOf (W[j.val]'j.isLt),
       idxOf (W[(j.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))))))

def tetVertSet3 (T : Tet3) : Set R3 :=
  {T.1, T.2.1, T.2.2.1, T.2.2.2}


def CollarBaseTriSpec (C₂ C₂_rim : List (ℝ × ℝ)) (Φ₂₁ : R3 → R3)
    (C₂_sub : List (ℝ × ℝ))
    (T₀ : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) : Prop :=
  let B_col2 : Set (ℝ × ℝ) := jordanDisk2D C₂_rim \ jordanInt2D C₂
  IsSimplePoly2D C₂_sub ∧
  polyEdgeSet2D C₂_sub = polyEdgeSet2D C₂ ∧
  (∀ x : ℝ × ℝ, x ∉ polyEdgeSet2D C₂_sub → wRay C₂_sub x = 0 ∨ wRay C₂_sub x = 1) ∧
  T₀ ≠ [] ∧
  T₀.Nodup ∧
  (∀ Δ ∈ T₀, 0 < det2D (Δ.2.1 - Δ.1) (Δ.2.2 - Δ.1)) ∧
  List.Pairwise (fun Δ₁ Δ₂ => Disjoint (triInt2D Δ₁) (triInt2D Δ₂)) T₀ ∧
  (⋃ Δ ∈ T₀, triHull2D Δ) = B_col2 ∧
  (∀ Δ₁ ∈ T₀, ∀ Δ₂ ∈ T₀,
    triHull2D Δ₁ ∩ triHull2D Δ₂ = convexHull ℝ (tri2Verts Δ₁ ∩ tri2Verts Δ₂)) ∧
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
      ∀ Δ ∈ T₀, ({u, v} : Set (ℝ × ℝ)) ⊆ tri2Verts Δ → Δ = Δ₁ ∨ Δ = Δ₂) ∧
  (∀ Δ ∈ T₀, ∃ A : R3 →ᵃ[ℝ] R3,
    ∀ q ∈ triHull2D Δ, Φ₂₁ (mkCubePt q 0) = A (mkCubePt q 0))


def CollarHalfSlabMeshSpec (C₂ C₂_rim : List (ℝ × ℝ)) (ε₀ : ℝ) (Φ₂₁ : R3 → R3)
    (T₀ : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
    (isPos : Bool) (tets : List Tet3)
    (mainApex : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → R3)
    (edgeFan : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) →
               ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) →
               (ℝ × ℝ) → (ℝ × ℝ) → List R3) : Prop :=
  let B_col2 : Set (ℝ × ℝ) := jordanDisk2D C₂_rim \ jordanInt2D C₂
  let sgn : ℝ := if isPos then 1 else -1
  let W_half : Set R3 := {y : R3 | (y 0, y 1) ∈ B_col2 ∧ 0 ≤ sgn * (y 2) ∧ |y 2| ≤ ε₀}
  tets ≠ [] ∧
  tets.Nodup ∧
  (∀ T ∈ tets, 0 < tetDet T ∧
    (∀ v ∈ tetVertSet3 T, 0 ≤ sgn * (v 2)) ∧
    (∃ v ∈ tetVertSet3 T, 0 < sgn * (v 2))) ∧
  (⋃ T ∈ tets, polyCellSet (tetCell T)) = W_half ∧
  (∀ T₁ ∈ tets, ∀ T₂ ∈ tets,
    polyCellSet (tetCell T₁) ∩ polyCellSet (tetCell T₂) =
      convexHull ℝ (tetVertSet3 T₁ ∩ tetVertSet3 T₂)) ∧
  (∀ T ∈ tets, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn Φ₂₁ A (polyCellSet (tetCell T))) ∧
  (∀ T ∈ tets, ∃ Δ ∈ T₀,
    {v ∈ tetVertSet3 T | v 2 = 0} ⊆ (fun p => mkCubePt p 0) '' tri2Verts Δ) ∧
  (∀ Δ ∈ T₀,
    0 < sgn * ((mainApex Δ) 2) ∧
    ∃! T : Tet3, T ∈ tets ∧
      ({mkCubePt Δ.1 0, mkCubePt Δ.2.1 0, mkCubePt Δ.2.2 0} : Set R3) ⊆ tetVertSet3 T ∧
      tetVertSet3 T = {mkCubePt Δ.1 0, mkCubePt Δ.2.1 0, mkCubePt Δ.2.2 0, mainApex Δ}) ∧
  (∀ Δ_L ∈ T₀, ∀ Δ_R ∈ T₀, Δ_L ≠ Δ_R →
    ∀ u v : ℝ × ℝ, u ∈ polyEdgeSet2D C₂ → v ∉ polyEdgeSet2D C₂ →
      ({u, v} : Set (ℝ × ℝ)) ⊆ tri2Verts Δ_L →
      ({u, v} : Set (ℝ × ℝ)) ⊆ tri2Verts Δ_R →
      let fan := edgeFan Δ_L Δ_R u v
      1 ≤ fan.length ∧
      fan.Nodup ∧
      (∀ w ∈ fan, 0 < sgn * (w 2)) ∧
      (∀ h0 : 0 < fan.length, fan[0]'h0 = mainApex Δ_L) ∧
      (∀ hL : fan.length - 1 < fan.length, fan[fan.length - 1]'hL = mainApex Δ_R) ∧
      (∀ (j : ℕ) (hj : j + 1 < fan.length),
        ∃ T ∈ tets, tetVertSet3 T =
          {mkCubePt u 0, mkCubePt v 0, fan[j]'(Nat.lt_of_succ_lt hj), fan[j + 1]'hj}) ∧
      (∀ T ∈ tets, ({mkCubePt u 0, mkCubePt v 0} : Set R3) ⊆ tetVertSet3 T →
        tetVertSet3 T = {mkCubePt Δ_L.1 0, mkCubePt Δ_L.2.1 0, mkCubePt Δ_L.2.2 0, mainApex Δ_L} ∨
        tetVertSet3 T = {mkCubePt Δ_R.1 0, mkCubePt Δ_R.2.1 0, mkCubePt Δ_R.2.2 0, mainApex Δ_R} ∨
        ∃ (j : ℕ) (hj : j + 1 < fan.length),
          tetVertSet3 T =
            {mkCubePt u 0, mkCubePt v 0, fan[j]'(Nat.lt_of_succ_lt hj), fan[j + 1]'hj}))


def CollarTouchingRingSpec (C₁ C₂ C₂_rim : List (ℝ × ℝ)) (σ_side : ℝ) (Φ₂₁ : R3 → R3)
    (C₂_sub : List (ℝ × ℝ)) (T₀ : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
    (d_rim h_touch h_rim : ℝ) (M₀ : ℕ)
    (idx_base : Fin M₀ → Fin C₂_sub.length)
    (first_ring last_ring : Fin C₂_sub.length → Fin M₀)
    (u_base v_out : Fin M₀ → ℝ × ℝ)
    (Δ_ring : Fin M₀ → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))
    (W₁ : List (ℝ × ℝ)) : Prop :=
  let B_col2 : Set (ℝ × ℝ) := jordanDisk2D C₂_rim \ jordanInt2D C₂
  0 < d_rim ∧ 0 < h_touch ∧ 0 < h_rim ∧ 3 ≤ M₀ ∧
  (∀ p ∈ jordanDisk2D C₂, ∀ r ∈ (jordanInt2D C₂_rim)ᶜ,
    d_rim ≤ ‖mkCubePt p 0 - mkCubePt r 0‖) ∧
  (∀ q ∈ B_col2,
    (∃ r ∈ (jordanInt2D C₂_rim)ᶜ, ‖mkCubePt q 0 - mkCubePt r 0‖ ≤ d_rim) →
    h_rim ≤ σ_side * (Φ₂₁ (mkCubePt q 0)) 2) ∧
  (∀ Δ ∈ T₀, ∀ p ∈ tri2Verts Δ, p ∉ polyEdgeSet2D C₂ →
    h_touch ≤ σ_side * (Φ₂₁ (mkCubePt p 0)) 2) ∧
  IsSimplePoly2D W₁ ∧
  W₁.length = C₂_sub.length ∧
  polyEdgeSet2D W₁ = polyEdgeSet2D C₁ ∧
  (∀ j : Fin C₂_sub.length,
    Φ₂₁ (mkCubePt (C₂_sub[j.val]'j.isLt) 0) = mkCubePt (W₁.getD j.val (0, 0)) 0) ∧
  Monotone (fun k : Fin M₀ => (idx_base k).val) ∧
  (∀ j : Fin C₂_sub.length,
    (first_ring j).val ≤ (last_ring j).val ∧
    (∀ k : Fin M₀, idx_base k = j ↔
      (first_ring j).val ≤ k.val ∧ k.val ≤ (last_ring j).val)) ∧
  (∀ h0 : 0 < C₂_sub.length, (first_ring ⟨0, h0⟩).val = 0) ∧
  (∀ (j : Fin C₂_sub.length) (hj1 : j.val + 1 < C₂_sub.length),
    (last_ring j).val + 1 = (first_ring ⟨j.val + 1, hj1⟩).val) ∧
  (∀ hL : 0 < C₂_sub.length,
    (last_ring ⟨C₂_sub.length - 1, Nat.sub_lt hL Nat.zero_lt_one⟩).val + 1 = M₀) ∧
  Function.Injective Δ_ring ∧
  (∀ k : Fin M₀,
    u_base k = C₂_sub[(idx_base k).val]'(idx_base k).isLt ∧
    v_out k ∈ B_col2 \ polyEdgeSet2D C₂ ∧
    Δ_ring k ∈ T₀ ∧
    let km1 : Fin M₀ := ⟨(k.val + M₀ - 1) % M₀, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
    let kp1 : Fin M₀ := ⟨(k.val + 1) % M₀, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
    ({u_base k, v_out k} : Set (ℝ × ℝ)) ⊆ tri2Verts (Δ_ring km1) ∧
    ({u_base k, v_out k} : Set (ℝ × ℝ)) ⊆ tri2Verts (Δ_ring k) ∧
    ((u_base k = u_base kp1 ∧ v_out k ≠ v_out kp1 ∧
        tri2Verts (Δ_ring k) = {u_base k, v_out k, v_out kp1}) ∨
     (v_out k = v_out kp1 ∧ u_base k ≠ u_base kp1 ∧
        tri2Verts (Δ_ring k) = {u_base k, u_base kp1, v_out k}))) ∧
  (∀ Δ ∈ T₀, (∃ p ∈ tri2Verts Δ, p ∈ polyEdgeSet2D C₂) ↔ ∃ k : Fin M₀, Δ = Δ_ring k) ∧
  (∀ c ∈ Set.Ioo (0 : ℝ) (min (h_touch / 4) (h_rim / 4)),
    let K_c : List (ℝ × ℝ) := List.ofFn (fun k : Fin M₀ =>
      let hv := σ_side * (Φ₂₁ (mkCubePt (v_out k) 0)) 2
      (1 - c / hv) • u_base k + (c / hv) • v_out k)
    let Γ_c : List (ℝ × ℝ) := List.ofFn (fun k : Fin M₀ =>
      let hv := σ_side * (Φ₂₁ (mkCubePt (v_out k) 0)) 2
      let qk := (1 - c / hv) • u_base k + (c / hv) • v_out k
      ((Φ₂₁ (mkCubePt qk 0)) 0, (Φ₂₁ (mkCubePt qk 0)) 1))
    IsSimplePoly2D K_c ∧
    IsSimplePoly2D Γ_c ∧
    (∀ x : ℝ × ℝ, x ∉ polyEdgeSet2D K_c → wRay K_c x = 0 ∨ wRay K_c x = 1) ∧
    polyEdgeSet2D K_c = {q ∈ B_col2 | σ_side * (Φ₂₁ (mkCubePt q 0)) 2 = c} ∧
    jordanDisk2D K_c =
      jordanDisk2D C₂ ∪ {q ∈ B_col2 | σ_side * (Φ₂₁ (mkCubePt q 0)) 2 ≤ c} ∧
    jordanDisk2D K_c ⊆ jordanInt2D C₂_rim ∧
    (∀ k : Fin M₀,
      K_c.getD k.val (0, 0) ∈ B_col2 ∧
      Φ₂₁ (mkCubePt (K_c.getD k.val (0, 0)) 0) =
        mkCubePt (Γ_c.getD k.val (0, 0)) (σ_side * c)))

noncomputable def kstOrigVerts (K_raw : ZHCombMan3) (u₀ : Fin K_raw.n → ℝ) (c : ℝ) :
    List (Fin K_raw.n) :=
  (List.finRange K_raw.n).filter (fun v => @decide (c < u₀ v) (Classical.propDecidable _))


noncomputable def kstCutEdges (K_raw : ZHCombMan3) (u₀ : Fin K_raw.n → ℝ) (c : ℝ) :
    List (Fin K_raw.n × Fin K_raw.n) :=
  ((List.finRange K_raw.n).flatMap fun a => (List.finRange K_raw.n).map fun b => (a, b)).filter
    (fun ab => @decide
      (u₀ ab.1 < c ∧ c < u₀ ab.2 ∧ ∃ t ∈ K_raw.tets, ab.1 ∈ zhTetFinset t ∧ ab.2 ∈ zhTetFinset t)
      (Classical.propDecidable _))


noncomputable def kstNumVerts (K_raw : ZHCombMan3) (u₀ : Fin K_raw.n → ℝ) (c : ℝ) : ℕ :=
  (kstCutEdges K_raw u₀ c).length + (kstOrigVerts K_raw u₀ c).length


def kstFindFin {α : Type} [DecidableEq α] (l : List α) (x : α) : Option (Fin l.length) :=
  (List.finRange l.length).find? (fun i => l[i.val]'i.isLt == x)


noncomputable def kstCutIdx (K_raw : ZHCombMan3) (u₀ : Fin K_raw.n → ℝ) (c : ℝ)
    (ab : Fin K_raw.n × Fin K_raw.n) : Option (Fin (kstNumVerts K_raw u₀ c)) :=
  match kstFindFin (kstCutEdges K_raw u₀ c) ab with
  | some i => some ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩
  | none => none


noncomputable def kstOrigIdx (K_raw : ZHCombMan3) (u₀ : Fin K_raw.n → ℝ) (c : ℝ)
    (v : Fin K_raw.n) : Option (Fin (kstNumVerts K_raw u₀ c)) :=
  match kstFindFin (kstOrigVerts K_raw u₀ c) v with
  | some j => some ⟨(kstCutEdges K_raw u₀ c).length + j.val, Nat.add_lt_add_left j.isLt _⟩
  | none => none


noncomputable def kstIsCut (K_raw : ZHCombMan3) (u₀ : Fin K_raw.n → ℝ) (c : ℝ)
    (z : Fin (kstNumVerts K_raw u₀ c)) : Bool :=
  decide (z.val < (kstCutEdges K_raw u₀ c).length)


def kstInvCount4 (a b d e : ℕ) : ℕ :=
  (if b < a then 1 else 0) + (if d < a then 1 else 0) + (if e < a then 1 else 0) +
  (if d < b then 1 else 0) + (if e < b then 1 else 0) + (if e < d then 1 else 0)


def kstOrientFix {N : ℕ} (tet : Fin N × Fin N × Fin N × Fin N) (posPar : Bool) :
    Fin N × Fin N × Fin N × Fin N :=
  if posPar then tet else (tet.1, tet.2.1, tet.2.2.2, tet.2.2.1)


def kstPrism3 {N : ℕ} (B T : Fin N × Fin N × Fin N) (posPar : Bool) :
    List (Fin N × Fin N × Fin N × Fin N) :=
  [kstOrientFix (B.1, B.2.1, B.2.2, T.2.2) posPar,
   kstOrientFix (B.1, B.2.1, T.2.2, T.2.1) posPar,
   kstOrientFix (B.1, T.1, T.2.1, T.2.2) posPar]


noncomputable def kstEmitTets (K_raw : ZHCombMan3) (u₀ : Fin K_raw.n → ℝ) (c : ℝ)
    (t : Fin K_raw.n × Fin K_raw.n × Fin K_raw.n × Fin K_raw.n) :
    List (Fin (kstNumVerts K_raw u₀ c) × Fin (kstNumVerts K_raw u₀ c) ×
          Fin (kstNumVerts K_raw u₀ c) × Fin (kstNumVerts K_raw u₀ c)) :=
  let s := zhTetFinset t
  let A := (List.finRange K_raw.n).filter
    (fun v => @decide (v ∈ s ∧ u₀ v < c) (Classical.propDecidable _))
  let Bp := (List.finRange K_raw.n).filter
    (fun v => @decide (v ∈ s ∧ c < u₀ v) (Classical.propDecidable _))
  let rawPar := kstInvCount4 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val % 2
  match A, Bp with
  | [], [_, _, _, _] =>
      match kstOrigIdx K_raw u₀ c t.1, kstOrigIdx K_raw u₀ c t.2.1,
            kstOrigIdx K_raw u₀ c t.2.2.1, kstOrigIdx K_raw u₀ c t.2.2.2 with
      | some z₀, some z₁, some z₂, some z₃ => [(z₀, z₁, z₂, z₃)]
      | _, _, _, _ => []
  | [a₀, a₁, a₂], [b] =>
      let posPar := decide (rawPar = kstInvCount4 a₀.val a₁.val a₂.val b.val % 2)
      match kstCutIdx K_raw u₀ c (a₀, b), kstCutIdx K_raw u₀ c (a₁, b),
            kstCutIdx K_raw u₀ c (a₂, b), kstOrigIdx K_raw u₀ c b with
      | some e₀, some e₁, some e₂, some zb => [kstOrientFix (e₀, e₁, e₂, zb) posPar]
      | _, _, _, _ => []
  | [a], [b₀, b₁, b₂] =>
      let posPar := decide (rawPar = kstInvCount4 a.val b₀.val b₁.val b₂.val % 2)
      match kstCutIdx K_raw u₀ c (a, b₀), kstCutIdx K_raw u₀ c (a, b₁),
            kstCutIdx K_raw u₀ c (a, b₂),
            kstOrigIdx K_raw u₀ c b₀, kstOrigIdx K_raw u₀ c b₁, kstOrigIdx K_raw u₀ c b₂ with
      | some B₀, some B₁, some B₂, some T₀, some T₁, some T₂ =>
          kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) posPar
      | _, _, _, _, _, _ => []
  | [a₀, a₁], [b₀, b₁] =>
      let posPar := decide (rawPar = kstInvCount4 a₀.val a₁.val b₀.val b₁.val % 2)
      match kstCutIdx K_raw u₀ c (a₀, b₀), kstCutIdx K_raw u₀ c (a₁, b₀), kstOrigIdx K_raw u₀ c b₀,
            kstCutIdx K_raw u₀ c (a₀, b₁), kstCutIdx K_raw u₀ c (a₁, b₁), kstOrigIdx K_raw u₀ c b₁ with
      | some B₀, some B₁, some B₂, some T₀, some T₁, some T₂ =>
          kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) posPar
      | _, _, _, _, _, _ => []
  | _, _ => []


noncomputable def kstCutMan (K_raw : ZHCombMan3) (u₀ : Fin K_raw.n → ℝ) (c : ℝ) : ZHCombMan3 where
  n := kstNumVerts K_raw u₀ c
  tets := K_raw.tets.flatMap (kstEmitTets K_raw u₀ c)


noncomputable def kstVertCarrier (K_raw : ZHCombMan3) (u₀ : Fin K_raw.n → ℝ) (c : ℝ)
    (z : Fin (kstNumVerts K_raw u₀ c)) : Fin K_raw.n → ℝ :=
  if h : z.val < (kstCutEdges K_raw u₀ c).length then
    let ab := (kstCutEdges K_raw u₀ c)[z.val]'h
    ((u₀ ab.2 - c) / (u₀ ab.2 - u₀ ab.1)) • Pi.single ab.1 (1 : ℝ) +
    ((c - u₀ ab.1) / (u₀ ab.2 - u₀ ab.1)) • Pi.single ab.2 (1 : ℝ)
  else
    have h' : z.val - (kstCutEdges K_raw u₀ c).length < (kstOrigVerts K_raw u₀ c).length := by
      have hz := z.isLt
      dsimp [kstNumVerts] at hz
      omega
    Pi.single ((kstOrigVerts K_raw u₀ c)[z.val - (kstCutEdges K_raw u₀ c).length]'h') (1 : ℝ)


noncomputable def kstIotaCarr (K_raw : ZHCombMan3) (u₀ : Fin K_raw.n → ℝ) (c : ℝ) :
    (Fin (kstCutMan K_raw u₀ c).n → ℝ) →ₗ[ℝ] (Fin K_raw.n → ℝ) :=
  Fintype.linearCombination ℝ (kstVertCarrier K_raw u₀ c)

def pbtcHCP_HalfCubeMinusSet : Set R3 :=
  {x : R3 | x ∈ closedCube3 1 ∧ x 2 ≤ 0}


def pbtcHCP_PyrMinusSet : Set R3 :=
  {y : R3 | -1 ≤ y 2 ∧ y 2 ≤ 0 ∧ max (|y 0|) (|y 1|) ≤ 1 + y 2}


noncomputable def pbtcHCP_Theta (u t : ℝ) : ℝ :=
  min (u + t / 2) (max (u / 2) (u - t / 2))


noncomputable def pbtcHCP_ThetaInv (v t : ℝ) : ℝ :=
  max (v - t / 2) (min (2 * v) (v + t / 2))


noncomputable def pbtcHCP_HalfCubeToPyr (x : R3) : R3 :=
  let t := -x 2
  let m := max (|x 0|) (|x 1|)
  BraidClosure.mkR3 (pbtcHCP_Theta (x 0) t) (pbtcHCP_Theta (x 1) t)
    (min (x 2 / 2) (x 2 + m / 2))


noncomputable def pbtcHCP_PyrToHalfCube (y : R3) : R3 :=
  let mp := max (|y 0|) (|y 1|)
  let t := min (-2 * y 2) (mp - y 2)
  BraidClosure.mkR3 (pbtcHCP_ThetaInv (y 0) t) (pbtcHCP_ThetaInv (y 1) t) (-t)


noncomputable def pbtcHCP_PyrConePsi {N : ℕ} (ψ_plus : R3 → (Fin N → ℝ))
    (y : R3) : Fin (N + 1) → ℝ :=
  if y 2 ≤ -1 then Pi.single (Fin.last N) 1
  else
    (-y 2) • Pi.single (Fin.last N) 1 +
      (1 + y 2) • pbtcLiftZero
        (ψ_plus (BraidClosure.mkR3 (y 0 / (1 + y 2)) (y 1 / (1 + y 2)) 0))


noncomputable def pbtcHCP_StarPastePsi {N : ℕ} (F_pyr : R3 → R3)
    (ψ_plus : R3 → (Fin N → ℝ)) (x : R3) : Fin (N + 1) → ℝ :=
  if 0 ≤ x 2 then pbtcLiftZero (ψ_plus x)
  else pbtcHCP_PyrConePsi ψ_plus (F_pyr x)


noncomputable def pbtcHCP_StarPastePhi {N : ℕ} (F_pyr_inv : R3 → R3)
    (φ_plus : (Fin N → ℝ) → R3) (w : Fin (N + 1) → ℝ) : R3 :=
  let w_drop : Fin N → ℝ := fun i => w (Fin.castSucc i)
  if w (Fin.last N) ≤ 0 then φ_plus w_drop
  else if 1 ≤ w (Fin.last N) then BraidClosure.mkR3 0 0 (-1)
  else
    let s := 1 - w (Fin.last N)
    let p := φ_plus (s⁻¹ • w_drop)
    F_pyr_inv (BraidClosure.mkR3 (s * p 0) (s * p 1) (s - 1))


noncomputable def pbtcHCP_ConeRayMap {N : ℕ} (φ_plus : (Fin N → ℝ) → R3)
    (c₀ c₁ c₂ : Fin N) (u : R3) : R3 :=
  let s := u 0 + u 1 + u 2
  if s ≤ 0 then BraidClosure.mkR3 0 0 (-1)
  else
    let z : Fin N → ℝ :=
      (s⁻¹ * u 0) • Pi.single c₀ 1 +
      (s⁻¹ * u 1) • Pi.single c₁ 1 +
      (s⁻¹ * u 2) • Pi.single c₂ 1
    let p := φ_plus z
    BraidClosure.mkR3 (s * p 0) (s * p 1) (s - 1)

def mcAllGridVerts (m : ℕ) : List (GridVert m) :=
  (List.finRange (2 * m + 1)).flatMap fun ix =>
    (List.finRange (2 * m + 1)).map fun iy => (ix, iy)


def mcIsGridCornerBool (m : ℕ) (u : GridVert m) : Bool :=
  (u.1.val == 0 || u.1.val == 2 * m) && (u.2.val == 0 || u.2.val == 2 * m)


def mcIsGridBdryBool (m : ℕ) (u : GridVert m) : Bool :=
  u.1.val == 0 || u.1.val == 2 * m || u.2.val == 0 || u.2.val == 2 * m


def mcVertStage (m : ℕ) (u : GridVert m) : ℕ :=
  if mcIsGridCornerBool m u then 0
  else if mcIsGridBdryBool m u then 1
  else 2


def mcVertBaseIdx (m : ℕ) (u : GridVert m) : ℕ :=
  u.1.val * (2 * m + 1) + u.2.val


def mcVertRank (m : ℕ) (u : GridVert m) : ℕ :=
  mcVertStage m u * ((2 * m + 1) * (2 * m + 1)) + mcVertBaseIdx m u


def mcIsAdjGridVert (m : ℕ) (u v : GridVert m) : Prop :=
  (u.2 = v.2 ∧ (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val)) ∨
  (u.1 = v.1 ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val))


def mcOpenSidePinAx (m : ℕ) (u : GridVert m) : Fin 3 :=
  if u.1.val == 0 || u.1.val == 2 * m then 0 else 1


noncomputable def mcOpenSideSign (m : ℕ) (u : GridVert m) : ℝ :=
  if u.1.val == 0 || u.1.val == 2 * m then
    (if u.1.val == 0 then -1 else 1)
  else
    (if u.2.val == 0 then -1 else 1)


noncomputable def mcWallPlane3 (pinAx : Fin 3) (ε : ℝ) : R3 × ℝ :=
  (if pinAx = 0 then BraidClosure.mkR3 ε 0 0 else BraidClosure.mkR3 0 ε 0, 1)


noncomputable def mcOpenSideWall (m : ℕ) (u : GridVert m) : R3 × ℝ :=
  mcWallPlane3 (mcOpenSidePinAx m u) (mcOpenSideSign m u)


noncomputable def mcAvoidPtPlane3 (Z : R3) : R3 × ℝ :=
  (BraidClosure.mkR3 0 0 1, Z 2)


noncomputable def mcWallAvoidDirPlane3 (h_wall : R3 × ℝ) (Q d : R3) : R3 × ℝ :=
  (crossR3 h_wall.1 d, inner ℝ (crossR3 h_wall.1 d) Q)


noncomputable def mcWallAvoidLinePlanes3 (h_wall : R3 × ℝ) (P₀ d : R3) : List (R3 × ℝ) :=
  [mcWallAvoidDirPlane3 h_wall P₀ d, mcAvoidPtPlane3 (mcLinePlaneHit P₀ d h_wall)]


def IsValidGridVertPt (m : ℕ) (ρ_gp : ℝ) (u : GridVert m) (p : R3) : Prop :=
  (∀ k : Fin 3, |p k - (mkCubePt (gridVertNom2D m u) 0) k| < ρ_gp) ∧
  (u.1.val = 0 → p 0 = -1) ∧
  (u.1.val = 2 * m → p 0 = 1) ∧
  (u.2.val = 0 → p 1 = -1) ∧
  (u.2.val = 2 * m → p 1 = 1)


def MCGridRankWallFacts (m : ℕ) (ρ_gp : ℝ) : Prop :=
  (∀ u : GridVert m, u ∈ mcAllGridVerts m) ∧
  (∀ τ : (Fin (2 * m) × Fin (2 * m)) × Fin 4, τ ∈ allCrossTriIndices m) ∧
  Function.Injective (mcVertRank m) ∧
  (∀ u : GridVert m, mcVertRank m u < 3 * ((2 * m + 1) * (2 * m + 1))) ∧
  (∀ u : GridVert m,
    (mcVertStage m u = 0 ∨ mcVertStage m u = 1 ∨ mcVertStage m u = 2) ∧
    (mcVertStage m u = 0 ↔ ((u.1.val = 0 ∨ u.1.val = 2 * m) ∧ (u.2.val = 0 ∨ u.2.val = 2 * m))) ∧
    (mcVertStage m u = 2 ↔ ¬ isGridBdryVert m u) ∧
    (mcVertStage m u < 2 ↔ isGridBdryVert m u)) ∧
  (∀ u v : GridVert m, mcVertStage m u = 0 → mcVertRank m v < mcVertRank m u → mcVertStage m v = 0) ∧
  (∀ u v : GridVert m, mcVertStage m u = 1 → mcVertRank m v < mcVertRank m u → mcVertStage m v < 2) ∧
  (∀ τ : (Fin (2 * m) × Fin (2 * m)) × Fin 4,
    let sv := sqSideVerts m τ.1 τ.2
    mcIsAdjGridVert m sv.1 sv.2 ∧ mcIsAdjGridVert m sv.2 sv.1 ∧ sv.1 ≠ sv.2) ∧
  (∀ u v : GridVert m, mcVertStage m u = 0 → mcVertStage m v = 0 → ¬ mcIsAdjGridVert m u v) ∧
  (∀ τ : (Fin (2 * m) × Fin (2 * m)) × Fin 4,
    let sv := sqSideVerts m τ.1 τ.2
    (isBdryCrossTri m τ ↔ (mcVertStage m sv.1 < 2 ∧ mcVertStage m sv.2 < 2)) ∧
    (isBdryCrossTri m τ → (mcVertStage m sv.1 = 1 ∨ mcVertStage m sv.2 = 1))) ∧
  (∀ u : GridVert m,
    (u.1.val = 0 → (mkCubePt (gridVertNom2D m u) 0) 0 = -1) ∧
    (u.1.val = 2 * m → (mkCubePt (gridVertNom2D m u) 0) 0 = 1) ∧
    (u.2.val = 0 → (mkCubePt (gridVertNom2D m u) 0) 1 = -1) ∧
    (u.2.val = 2 * m → (mkCubePt (gridVertNom2D m u) 0) 1 = 1)) ∧
  (∀ u : GridVert m, mcVertStage m u ≠ 1 → ∀ h_wall ∈ pullbackCubePlanes 1,
    ¬ (h_wall.1 2 = 0 ∧ inner ℝ h_wall.1 (mkCubePt (gridVertNom2D m u) 0) = 1 ∧
      |(gridVertNom2D m u).1| ≠ |(gridVertNom2D m u).2|)) ∧
  (∀ u : GridVert m, mcVertStage m u = 1 →
    (mcOpenSidePinAx m u = 0 ∨ mcOpenSidePinAx m u = 1) ∧
    (mcOpenSideSign m u = -1 ∨ mcOpenSideSign m u = 1) ∧
    (mkCubePt (gridVertNom2D m u) 0) (mcOpenSidePinAx m u) = mcOpenSideSign m u ∧
    mcOpenSideWall m u ∈ pullbackCubePlanes 1 ∧
    (mcOpenSideWall m u).1 ≠ 0 ∧
    (mcOpenSideWall m u).1 2 = 0 ∧
    inner ℝ (mcOpenSideWall m u).1 (mkCubePt (gridVertNom2D m u) 0) = 1 ∧
    |(gridVertNom2D m u).1| ≠ |(gridVertNom2D m u).2| ∧
    (∀ p : R3, p (mcOpenSidePinAx m u) = mcOpenSideSign m u →
      (u.1.val = 0 → p 0 = -1) ∧ (u.1.val = 2 * m → p 0 = 1) ∧
      (u.2.val = 0 → p 1 = -1) ∧ (u.2.val = 2 * m → p 1 = 1)) ∧
    (∀ h_wall ∈ pullbackCubePlanes 1,
      h_wall.1 2 = 0 → inner ℝ h_wall.1 (mkCubePt (gridVertNom2D m u) 0) = 1 →
      h_wall = mcOpenSideWall m u)) ∧
  (∀ u v : GridVert m, ∀ p_u p_v : R3,
    mcIsAdjGridVert m u v → IsValidGridVertPt m ρ_gp u p_u → IsValidGridVertPt m ρ_gp v p_v →
    p_v - p_u ≠ 0) ∧
  (∀ u : GridVert m, ∀ p : R3, IsValidGridVertPt m ρ_gp u p →
    ∀ h_wall ∈ pullbackCubePlanes 1, h_wall.1 2 = 0 → inner ℝ h_wall.1 p ≤ 1) ∧
  (∀ u : GridVert m, ∀ p : R3, mcVertStage m u = 1 → IsValidGridVertPt m ρ_gp u p →
    ∀ h_wall ∈ pullbackCubePlanes 1, h_wall.1 2 = 0 → inner ℝ h_wall.1 p = 1 →
    h_wall = mcOpenSideWall m u) ∧
  (∀ u a : GridVert m, ∀ p_a : R3,
    mcVertStage m u = 1 → mcVertStage m a < 2 → mcIsAdjGridVert m a u →
    IsValidGridVertPt m ρ_gp a p_a →
    p_a (mcOpenSidePinAx m u) = mcOpenSideSign m u ∧ inner ℝ (mcOpenSideWall m u).1 p_a = 1)


def MCAffineWallGadgets : Prop :=
  (∀ Z X : R3,
    (mcAvoidPtPlane3 Z).1 ≠ 0 ∧
    (mcAvoidPtPlane3 Z).1 2 ≠ 0 ∧
    (∀ pinAx : Fin 3, (pinAx = 0 ∨ pinAx = 1) →
      ∃ j : Fin 3, j ≠ pinAx ∧ (mcAvoidPtPlane3 Z).1 j ≠ 0) ∧
    (inner ℝ (mcAvoidPtPlane3 Z).1 X ≠ (mcAvoidPtPlane3 Z).2 → X ≠ Z)) ∧
  (∀ A B W V : R3,
    (crossR3 (W - B) (A - B) ≠ 0 ↔ crossR3 (B - A) (W - A) ≠ 0) ∧
    (crossR3 (W - A) (B - A) ≠ 0 ↔ crossR3 (B - A) (W - A) ≠ 0) ∧
    (crossR3 (A - B) V ≠ 0 ↔ crossR3 (B - A) V ≠ 0) ∧
    (crossR3 V (A - B) ≠ 0 ↔ crossR3 V (B - A) ≠ 0) ∧
    (∀ x : R3, (∃ s : ℝ, x = B + s • (A - B)) ↔ (∃ s : ℝ, x = A + s • (B - A))) ∧
    (B - A ≠ 0 → (crossR3 (W - A) (B - A) = 0 ↔ ∃ s : ℝ, W = A + s • (B - A)))) ∧
  (∀ (M M_inv : R3 →ᵃ[ℝ] R3),
    (∀ x : R3, M_inv (M x) = x) → (∀ y : R3, M (M_inv y) = y) →
    (∀ A B : R3, B - A ≠ 0 → M B - M A ≠ 0) ∧
    (∀ X A B : R3, B - A ≠ 0 →
      (crossR3 (M X - A) (B - A) ≠ 0 ↔ crossR3 (X - M_inv A) (M_inv B - M_inv A) ≠ 0)) ∧
    (∀ u₁ v₁ u₂ v₂ : R3, v₁ - u₁ ≠ 0 → v₂ - u₂ ≠ 0 →
      (crossR3 (v₁ - u₁) (M v₂ - M u₂) ≠ 0 ↔ crossR3 (v₂ - u₂) (M_inv v₁ - M_inv u₁) ≠ 0)) ∧
    (∀ u₁ v₁ u₂ v₂ : R3,
      (∀ s t : ℝ, u₁ + s • (v₁ - u₁) ≠ M u₂ + t • (M v₂ - M u₂)) ↔
      (∀ s t : ℝ, u₂ + s • (v₂ - u₂) ≠ M_inv u₁ + t • (M_inv v₁ - M_inv u₁))) ∧
    (∀ h₁ h₂ : R3 × ℝ,
      h₁.1 ≠ 0 → h₂.1 ≠ 0 → (pullbackPlane3 M h₁).1 ≠ 0 → (pullbackPlane3 M h₂).1 ≠ 0 →
      (IsCoplanarPlanePair (pullbackPlane3 M h₁) (pullbackPlane3 M h₂) ↔
        IsCoplanarPlanePair h₁ h₂))) ∧
  (∀ (pinAx : Fin 3) (ε : ℝ) (X : R3),
    (pinAx = 0 ∨ pinAx = 1) → (ε = -1 ∨ ε = 1) → X pinAx = ε →
    let h_wall := mcWallPlane3 pinAx ε
    (∀ h : R3 × ℝ, ¬ IsCoplanarPlanePair h_wall h →
      ((∃ j : Fin 3, j ≠ pinAx ∧ h.1 j ≠ 0) → inner ℝ h.1 X ≠ h.2) →
      inner ℝ h.1 X ≠ h.2) ∧
    (∀ Q d : R3, Q pinAx = ε → X ≠ Q → d ≠ 0 →
      ((∃ j : Fin 3, j ≠ pinAx ∧ (mcWallAvoidDirPlane3 h_wall Q d).1 j ≠ 0) →
        inner ℝ (mcWallAvoidDirPlane3 h_wall Q d).1 X ≠ (mcWallAvoidDirPlane3 h_wall Q d).2) →
      crossR3 (X - Q) d ≠ 0) ∧
    (∀ P₀ d : R3, d ≠ 0 →
      (∀ p ∈ mcWallAvoidLinePlanes3 h_wall P₀ d,
        (∃ j : Fin 3, j ≠ pinAx ∧ p.1 j ≠ 0) → inner ℝ p.1 X ≠ p.2) →
      crossR3 (X - P₀) d ≠ 0))


def IsPartialGrid1SkeletonGP (m : ℕ) (ρ_gp : ℝ)
    (allMaps : List (R3 →ᵃ[ℝ] R3))
    (extPlanes₁ extPlanes₂ : List (R3 × ℝ))
    (r : ℕ) (gv : GridVert m → R3) : Prop :=
  (∀ u : GridVert m, mcVertRank m u < r → IsValidGridVertPt m ρ_gp u (gv u)) ∧
  (∀ u : GridVert m, mcVertRank m u < r → ¬ isGridBdryVert m u →
    ∀ h ∈ extPlanes₂, inner ℝ h.1 (gv u) ≠ h.2) ∧
  (∀ u : GridVert m, mcVertRank m u < r → ∀ h_wall ∈ pullbackCubePlanes 1,
    (h_wall.1 2 = 0 ∧ inner ℝ h_wall.1 (mkCubePt (gridVertNom2D m u) 0) = 1 ∧
      |(gridVertNom2D m u).1| ≠ |(gridVertNom2D m u).2|) →
    ∀ h ∈ extPlanes₂, ¬ IsCoplanarPlanePair h_wall h → inner ℝ h.1 (gv u) ≠ h.2) ∧
  (∀ u : GridVert m, mcVertRank m u < r →
    (u.1.val = 0 ∨ u.1.val = 2 * m) → (u.2.val = 0 ∨ u.2.val = 2 * m) →
    ∀ h ∈ extPlanes₂, h.1 2 ≠ 0 → inner ℝ h.1 (gv u) ≠ h.2) ∧
  (∀ τ : (Fin (2 * m) × Fin (2 * m)) × Fin 4,
    let sv := sqSideVerts m τ.1 τ.2
    mcVertRank m sv.1 < r → mcVertRank m sv.2 < r →
    gv sv.2 - gv sv.1 ≠ 0 ∧
    (¬ isBdryCrossTri m τ → ∀ h ∈ extPlanes₂, inner ℝ h.1 (gv sv.2 - gv sv.1) ≠ 0)) ∧
  (∀ M ∈ allMaps,
    (∀ u v : GridVert m, mcVertRank m u < r → mcVertRank m v < r → u ≠ v → gv u ≠ M (gv v)) ∧
    (∀ (w : GridVert m) (τ : (Fin (2 * m) × Fin (2 * m)) × Fin 4),
      let sv := sqSideVerts m τ.1 τ.2
      mcVertRank m w < r → mcVertRank m sv.1 < r → mcVertRank m sv.2 < r →
      w ∉ ({sv.1, sv.2} : Set (GridVert m)) →
      crossR3 (M (gv w) - gv sv.1) (gv sv.2 - gv sv.1) ≠ 0)) ∧
  (∀ τ₁ τ₂ : (Fin (2 * m) × Fin (2 * m)) × Fin 4,
    let sv₁ := sqSideVerts m τ₁.1 τ₁.2
    let sv₂ := sqSideVerts m τ₂.1 τ₂.2
    mcVertRank m sv₁.1 < r → mcVertRank m sv₁.2 < r →
    mcVertRank m sv₂.1 < r → mcVertRank m sv₂.2 < r →
    Disjoint ({sv₁.1, sv₁.2} : Set (GridVert m)) {sv₂.1, sv₂.2} →
    ∀ M ∈ allMaps,
      crossR3 (gv sv₁.2 - gv sv₁.1) (M (gv sv₂.2) - M (gv sv₂.1)) ≠ 0 ∧
      ((¬ isBdryCrossTri m τ₁ ∨ ¬ isBdryCrossTri m τ₂) →
        ∀ s t : ℝ,
          gv sv₁.1 + s • (gv sv₁.2 - gv sv₁.1) ≠
          M (gv sv₂.1) + t • (M (gv sv₂.2) - M (gv sv₂.1))) ∧
      (isBdryCrossTri m τ₁ → isBdryCrossTri m τ₂ →
        ∀ s t : ℝ,
          let x := gv sv₁.1 + s • (gv sv₁.2 - gv sv₁.1)
          x = M (gv sv₂.1) + t • (M (gv sv₂.2) - M (gv sv₂.1)) →
          ∀ h_wall ∈ pullbackCubePlanes 1,
            (h_wall.1 2 = 0 ∧ inner ℝ h_wall.1 (gv sv₁.1) = 1 ∧ inner ℝ h_wall.1 (gv sv₁.2) = 1) →
            ∀ h ∈ extPlanes₁, ¬ IsCoplanarPlanePair h_wall h → inner ℝ h.1 x ≠ h.2))

noncomputable def pbtcCupPerimPt (s : Fin 4) (t : ℝ) : ℝ × ℝ :=
  match s.val with
  | 0 => (1, t)
  | 1 => (-t, 1)
  | 2 => (-1, -t)
  | _ => (t, -1)


noncomputable def pbtcCupBary3 {N : ℕ} (f₀ : Fin N × Fin N × Fin N) : Fin N → ℝ :=
  (1 / 3 : ℝ) • (Pi.single f₀.1 1 + Pi.single f₀.2.1 1 + Pi.single f₀.2.2 1)


noncomputable def pbtcCupWallInterp {N : ℕ} (b w₀ w₁ : Fin N → ℝ) (α τ : ℝ) : Fin N → ℝ :=
  let m : ℝ := min α ((α + τ) / 2)
  ((1 - τ) / 2) • b + ((1 + τ) / 2 - m) • w₀ + m • w₁


noncomputable def pbtcCupSegEval {N : ℕ} (Φ : ℝ × ℝ → (Fin N → ℝ))
    (f₀ : Fin N × Fin N × Fin N) (s : Fin 4) : List ℝ → ℝ → ℝ → (Fin N → ℝ)
  | a :: b :: rest, t, z =>
      letI := Classical.propDecidable
      if rest = [] ∨ t ≤ b then
        pbtcCupWallInterp (pbtcCupBary3 f₀)
          (Φ (pbtcCupPerimPt s a)) (Φ (pbtcCupPerimPt s b))
          ((t - a) / (b - a)) ((1 + z) / 2)
      else
        pbtcCupSegEval Φ f₀ s (b :: rest) t z
  | _, _, _ => pbtcCupBary3 f₀


noncomputable def pbtcCupMap {N : ℕ} (Φ : ℝ × ℝ → (Fin N → ℝ))
    (f₀ : Fin N × Fin N × Fin N) (ts : Fin 4 → List ℝ) (x : R3) : Fin N → ℝ :=
  letI := Classical.propDecidable
  if x 2 = 1 then
    Φ (x 0, x 1)
  else if x 2 = -1 then
    let ρ : ℝ := max (|x 0|) (|x 1|)
    if ρ = 0 then pbtcCupBary3 f₀
    else (1 - ρ / 2) • pbtcCupBary3 f₀ + (ρ / 2) • Φ (ρ⁻¹ * x 0, ρ⁻¹ * x 1)
  else if x 0 = 1 then
    pbtcCupSegEval Φ f₀ 0 (ts 0) (x 1) (x 2)
  else if x 1 = 1 then
    pbtcCupSegEval Φ f₀ 1 (ts 1) (-x 0) (x 2)
  else if x 0 = -1 then
    pbtcCupSegEval Φ f₀ 2 (ts 2) (-x 1) (x 2)
  else
    pbtcCupSegEval Φ f₀ 3 (ts 3) (x 0) (x 2)


noncomputable def pbtcCupOrientCone (P₀ P₁ P₂ : R3) : Tet3 :=
  letI := Classical.propDecidable
  if 0 < det3Vec P₀ P₁ P₂ then (0, P₀, P₁, P₂) else (0, P₀, P₂, P₁)


def IsPBTCValidPerimCuts (N : ℕ) (f₀ : Fin N × Fin N × Fin N)
    (Φ : ℝ × ℝ → (Fin N → ℝ)) (ts : Fin 4 → List ℝ) : Prop :=
  ∀ s : Fin 4,
    2 ≤ (ts s).length ∧
    (∀ h0 : 0 < (ts s).length, (ts s)[0]'h0 = -1) ∧
    (∀ hL : (ts s).length - 1 < (ts s).length, (ts s)[(ts s).length - 1]'hL = 1) ∧
    (∀ k : ℕ, ∀ hk : k + 1 < (ts s).length,
      (ts s)[k]'(Nat.lt_of_succ_lt hk) < (ts s)[k + 1]'hk) ∧
    (∀ k : ℕ, ∀ hk : k + 1 < (ts s).length,
      let t₀ := (ts s)[k]'(Nat.lt_of_succ_lt hk)
      let t₁ := (ts s)[k + 1]'hk
      let p₀ := pbtcCupPerimPt s t₀
      let p₁ := pbtcCupPerimPt s t₁
      let w₀ := Φ p₀
      let w₁ := Φ p₁
      (∀ α ∈ Set.Icc (0 : ℝ) 1, Φ ((1 - α) • p₀ + α • p₁) = (1 - α) • w₀ + α • w₁) ∧
      w₀ ≠ w₁ ∧
      w₀ ∈ zhSimplexCarrier N (pbtcTriFinset f₀) ∧
      w₁ ∈ zhSimplexCarrier N (pbtcTriFinset f₀) ∧
      ∃ v ∈ pbtcTriFinset f₀, w₀ v = 0 ∧ w₁ v = 0)

def pccTriEdges (u : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) : List ((ℝ × ℝ) × (ℝ × ℝ)) :=
  [(u.1, u.2.1), (u.2.1, u.2.2), (u.2.2, u.1)]


noncomputable def pccCramerCross (e₁ e₂ : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ × ℝ :=
  let s : ℝ := det2D (e₂.1 - e₁.1) (e₂.2 - e₂.1) / det2D (e₁.2 - e₁.1) (e₂.2 - e₂.1)
  (1 - s) • e₁.1 + s • e₁.2


noncomputable def pccCandVerts (u₁ u₂ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) : List (ℝ × ℝ) :=
  letI : DecidableEq (ℝ × ℝ) := Classical.decEq (ℝ × ℝ)
  let P : Set (ℝ × ℝ) := triHull2D u₁ ∩ triHull2D u₂
  let vRaw : List (ℝ × ℝ) :=
    ([u₁.1, u₁.2.1, u₁.2.2, u₂.1, u₂.2.1, u₂.2.2].filter (fun v =>
      @decide (v ∈ P) (Classical.propDecidable _))) ++
    ((pccTriEdges u₁).flatMap (fun e₁ =>
      (pccTriEdges u₂).filterMap (fun e₂ =>
        let w := pccCramerCross e₁ e₂
        if @decide (det2D (e₁.2 - e₁.1) (e₂.2 - e₂.1) ≠ 0 ∧
            w ∈ P ∧
            w ∈ openSegment ℝ e₁.1 e₁.2 ∧
            w ∈ openSegment ℝ e₂.1 e₂.2) (Classical.propDecidable _)
        then some w else none)))
  vRaw.dedup


noncomputable def pccCentroid (V : List (ℝ × ℝ)) : ℝ × ℝ :=
  ((V.length : ℝ))⁻¹ • V.sum


def pccIsUpper (d : ℝ × ℝ) : Prop :=
  0 < d.2 ∨ (d.2 = 0 ∧ 0 < d.1)


noncomputable def pccIsUpperBool (c₀ v : ℝ × ℝ) : Bool :=
  @decide (pccIsUpper (v - c₀)) (Classical.propDecidable _)


noncomputable def pccRayRepU (c₀ v : ℝ × ℝ) : ℝ × ℝ :=
  if pccIsUpperBool c₀ v then v - c₀ else (1, 0)


noncomputable def pccRayRepL (c₀ v : ℝ × ℝ) : ℝ × ℝ :=
  if @decide (!pccIsUpperBool c₀ v = true ∧ v ≠ c₀) (Classical.propDecidable _) then v - c₀
  else (-1, 0)


def pccLeRayU (c₀ a b : ℝ × ℝ) : Prop :=
  0 ≤ det2D (pccRayRepU c₀ a) (pccRayRepU c₀ b)


def pccLeRayL (c₀ a b : ℝ × ℝ) : Prop :=
  0 ≤ det2D (pccRayRepL c₀ a) (pccRayRepL c₀ b)


noncomputable def pccPolarSort (V : List (ℝ × ℝ)) : List (ℝ × ℝ) :=
  let c₀ := pccCentroid V
  let U := V.filter (pccIsUpperBool c₀)
  let L := V.filter (fun v => !pccIsUpperBool c₀ v)
  @List.insertionSort (ℝ × ℝ) (pccLeRayU c₀) (fun _ _ => Classical.propDecidable _) U ++
  @List.insertionSort (ℝ × ℝ) (pccLeRayL c₀) (fun _ _ => Classical.propDecidable _) L

def IsZHDiskSeedTet {N_base : ℕ} (K₁ : ZHLoopMan3 N_base)
    (DVerts : Finset (Fin K₁.n))
    (τ : Fin K₁.n × Fin K₁.n × Fin K₁.n) (b : Bool)
    (t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) : Prop :=
  t₁ ∈ K₁.tets ∧ dTriFinset τ ⊆ tetFinset t₁ ∧
  ∀ w ∈ tetFinset t₁ \ dTriFinset τ, w ∉ DVerts ∧
    (if b then zhTetHasOrientedFace t₁ τ.1 τ.2.2 τ.2.1 = true
     else zhTetHasOrientedFace t₁ τ.1 τ.2.1 τ.2.2 = true) ∧
    (∀ v ∈ tetFinset t₁,
      if b then 0 < det3Vec (K₁.starPos v τ.2.1 - K₁.starPos v τ.1)
                       (K₁.starPos v τ.2.2 - K₁.starPos v τ.1)
                       (K₁.starPos v w - K₁.starPos v τ.1)
      else det3Vec (K₁.starPos v τ.2.1 - K₁.starPos v τ.1)
             (K₁.starPos v τ.2.2 - K₁.starPos v τ.1)
             (K₁.starPos v w - K₁.starPos v τ.1) < 0)


def ZHNonDiskDualStep {N_base : ℕ} (K₁ : ZHLoopMan3 N_base)
    (DVerts : Finset (Fin K₁.n)) (u : Fin K₁.n)
    (x y : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) : Prop :=
  x ∈ K₁.tets ∧ y ∈ K₁.tets ∧ u ∈ tetFinset x ∧ u ∈ tetFinset y ∧
  (tetFinset x ∩ tetFinset y).card = 3 ∧ ¬ (tetFinset x ∩ tetFinset y ⊆ DVerts)


def ZHValidDiskStarFans {N_base : ℕ} (K₁ : ZHLoopMan3 N_base)
    (DVerts : Finset (Fin K₁.n))
    (qPos : Fin K₁.n → ℝ × ℝ)
    (dTris : List (Fin K₁.n × Fin K₁.n × Fin K₁.n))
    (dStarVerts : Fin K₁.n → List (Fin K₁.n)) : Prop :=
  ∀ u ∈ DVerts,
    let zs := dStarVerts u
    zs.Nodup ∧ u ∉ zs ∧ (∀ w ∈ zs, w ∈ DVerts) ∧
    (max (|(qPos u).1|) (|(qPos u).2|) < 1 →
      3 ≤ zs.length ∧
      (∀ w ∈ DVerts, w ≠ u → (w ∈ zs ↔ ∃ τ ∈ dTris, ({u, w} : Finset (Fin K₁.n)) ⊆ dTriFinset τ)) ∧
      (∀ k : Fin zs.length,
        let w₁ := zs[k.val]'k.isLt
        let w₂ := zs[(k.val + 1) % zs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
        0 < det2D (qPos w₁ - qPos u) (qPos w₂ - qPos u) ∧
        ∃ τ ∈ dTris, dTriFinset τ = {u, w₁, w₂})) ∧
    (max (|(qPos u).1|) (|(qPos u).2|) = 1 →
      2 ≤ zs.length ∧
      (∀ w ∈ DVerts, w ≠ u → (w ∈ zs ↔ ∃ τ ∈ dTris, ({u, w} : Finset (Fin K₁.n)) ⊆ dTriFinset τ)) ∧
      (∀ k : ℕ, ∀ hk : k + 1 < zs.length,
        let w₁ := zs[k]'(by omega)
        let w₂ := zs[k + 1]'hk
        0 < det2D (qPos w₁ - qPos u) (qPos w₂ - qPos u) ∧
        ∃ τ ∈ dTris, dTriFinset τ = {u, w₁, w₂}) ∧
      (∀ k : Fin zs.length,
        (∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ ({u, zs[k.val]'k.isLt} : Finset (Fin K₁.n)) ⊆ f) ↔
          (k.val = 0 ∨ k.val + 1 = zs.length)))

def zhFlagTriVerts {n : ℕ} (T : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {T.1, T.2.1, T.2.2}


def zhFlagTriHull {n : ℕ} (T : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  convexHull ℝ (zhFlagTriVerts T)


def zhFlagHasUndirEdge {α : Type*} (T : α × α × α) (x y : α) : Prop :=
  ({x, y} : Set α) = {T.1, T.2.1} ∨
  ({x, y} : Set α) = {T.2.1, T.2.2} ∨
  ({x, y} : Set α) = {T.2.2, T.1}


abbrev ZHResFlagItem {N_base : ℕ} (K₁ : ZHLoopMan3 N_base) : Type :=
  Fin K₁.n × Finset (Fin K₁.n) × (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) ×
    ((Fin K₁.n → ℝ) × (Fin K₁.n → ℝ) × (Fin K₁.n → ℝ))


def ZHResidualCapComplexData {N_base : ℕ} (K₁ : ZHLoopMan3 N_base)
    (DVerts : Finset (Fin K₁.n))
    (qPos : Fin K₁.n → ℝ × ℝ)
    (sideOfTet : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Bool)
    (puncData : Fin K₁.n → Bool → R3 × Fin 3 × ℝ × ℝ × ℝ)
    (rimSegs : Fin K₁.n → Bool →
      List ((ℝ × ℝ) × (ℝ × ℝ) × Finset (Fin K₁.n) × Finset (Fin K₁.n)))
    (u : Fin K₁.n) (b : Bool)
    (items : List (ZHResFlagItem K₁))
    (bdryChain : List (Finset (Fin K₁.n) × Finset (Fin K₁.n))) : Prop :=
  let q_c := (puncData u b).1
  let i₀ := (puncData u b).2.1
  let σ₀ := (puncData u b).2.2.1
  let ρ := (puncData u b).2.2.2.1
  let η := (puncData u b).2.2.2.2
  let S_dom := plCubeBdry ρ \ cubeFacePatchOpen ρ i₀ σ₀ q_c η
  let rimPairs := (rimSegs u b).map (fun s => (s.2.2.1, s.2.2.2))
  let fullBdry := rimPairs ++ bdryChain
  let R_car : Set (Fin K₁.n → ℝ) := ⋃ r ∈ items, zhFlagTriHull r.2.2.2
  0 < ρ ∧ (σ₀ = 1 ∨ σ₀ = -1) ∧ q_c ∈ plCubeBdry ρ ∧ q_c i₀ = σ₀ * ρ ∧ 0 < η ∧
  (∀ j : Fin 3, j ≠ i₀ → |q_c j| + η < ρ) ∧
  items ≠ [] ∧
  (∀ r ∈ items,
    let w := r.1; let s₂ := r.2.1; let t₁ := r.2.2.1; let fTri := r.2.2.2
    w ∉ DVerts ∧ w ≠ u ∧ t₁ ∈ K₁.tets ∧ sideOfTet t₁ = b ∧
    ({u, w} : Finset (Fin K₁.n)) ⊂ s₂ ∧ s₂ ⊂ tetFinset t₁ ∧
    zhFlagTriVerts fTri =
      ({simpBarycenter K₁.n {u, w}, simpBarycenter K₁.n s₂,
        simpBarycenter K₁.n (tetFinset t₁)} : Set (Fin K₁.n → ℝ)) ∧
    0 < det3Vec (K₁.starGeom u fTri.1 - K₁.starPos u u)
                (K₁.starGeom u fTri.2.1 - K₁.starPos u u)
                (K₁.starGeom u fTri.2.2 - K₁.starPos u u) ∧
    (∀ z ∈ zhFlagTriHull fTri,
      z u = z w ∧
      0 < cubeNorm3 (K₁.starGeom u z - K₁.starPos u u) ∧
      cubeSphereProj ρ (K₁.starGeom u z - K₁.starPos u u) ∈ S_dom)) ∧
  Set.InjOn (fun z => cubeSphereProj ρ (K₁.starGeom u z - K₁.starPos u u)) R_car ∧
  (∀ i j : Fin items.length,
    let T₁ := (items[i.val]'i.isLt).2.2.2
    let T₂ := (items[j.val]'j.isLt).2.2.2
    (i = j → T₁ = T₂) ∧
    zhFlagTriHull T₁ ∩ zhFlagTriHull T₂ = convexHull ℝ (zhFlagTriVerts T₁ ∩ zhFlagTriVerts T₂) ∧
    (i ≠ j → zhFlagTriVerts T₁ ≠ zhFlagTriVerts T₂)) ∧
  3 ≤ fullBdry.length ∧
  ((fullBdry.map (fun e => simpBarycenter K₁.n e.1)).Nodup) ∧
  (∀ k : Fin fullBdry.length,
    (fullBdry[k.val]'k.isLt).1 ≠ (fullBdry[k.val]'k.isLt).2 ∧
    (fullBdry[k.val]'k.isLt).2 =
      (fullBdry[(k.val + 1) % fullBdry.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))).1) ∧
  (max (|(qPos u).1|) (|(qPos u).2|) < 1 → bdryChain = []) ∧
  (max (|(qPos u).1|) (|(qPos u).2|) = 1 → 2 ≤ bdryChain.length) ∧
  (∀ k : Fin fullBdry.length,
    let e := fullBdry[k.val]'k.isLt
    ∃! idx : Fin items.length,
      zhFlagHasUndirEdge ((items[idx.val]'idx.isLt).2.2.2)
        (simpBarycenter K₁.n e.1) (simpBarycenter K₁.n e.2)) ∧
  (∀ idx : Fin items.length, ∀ x y : Fin K₁.n → ℝ,
    x ≠ y →
    zhFlagHasUndirEdge ((items[idx.val]'idx.isLt).2.2.2) x y →
    (¬ ∃ k : Fin fullBdry.length,
      let e := fullBdry[k.val]'k.isLt
      ({x, y} : Set (Fin K₁.n → ℝ)) = {simpBarycenter K₁.n e.1, simpBarycenter K₁.n e.2}) →
    ∃! idx₂ : Fin items.length,
      idx₂ ≠ idx ∧ zhFlagHasUndirEdge ((items[idx₂.val]'idx₂.isLt).2.2.2) x y) ∧
  (∀ z ∈ R_car,
    z ∈ K₁.bdryCarrier ↔
      ∃ e ∈ bdryChain, z ∈ segment ℝ (simpBarycenter K₁.n e.1) (simpBarycenter K₁.n e.2))


noncomputable def zhSubdivSegPts {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a b : E) (ts : List ℝ) : List E :=
  ts.map (fun t => (1 - t) • a + t • b)


def ZHConeSlicedChartData {N_base : ℕ} (K₁ : ZHLoopMan3 N_base)
    (rimSegs : Fin K₁.n → Bool →
      List ((ℝ × ℝ) × (ℝ × ℝ) × Finset (Fin K₁.n) × Finset (Fin K₁.n)))
    (u : Fin K₁.n) (b : Bool)
    (items : List (ZHResFlagItem K₁))
    (bdryChain : List (Finset (Fin K₁.n) × Finset (Fin K₁.n)))
    (alphas : List (List ℝ))
    (Q_hat : List (ℝ × ℝ))
    (P_list : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
    (Θ_inv : ℝ × ℝ → (Fin K₁.n → ℝ)) : Prop :=
  let fullBdry := (rimSegs u b).map (fun s => (s.2.2.1, s.2.2.2)) ++ bdryChain
  let R_car : Set (Fin K₁.n → ℝ) := ⋃ r ∈ items, zhFlagTriHull r.2.2.2
  let P_car : Set (ℝ × ℝ) := ⋃ P ∈ P_list, triHull2D P
  alphas.length = fullBdry.length ∧
  (∀ ts ∈ alphas,
    ts ≠ [] ∧
    (∀ h0 : 0 < ts.length, ts[0]'h0 = 0) ∧
    (∀ m : ℕ, ∀ hm : m + 1 < ts.length, ts[m]'(Nat.lt_of_succ_lt hm) < ts[m + 1]'hm) ∧
    (∀ t ∈ ts, 0 ≤ t ∧ t < 1)) ∧
  IsSimplePoly2D Q_hat ∧
  Q_hat.length = (alphas.map List.length).sum ∧
  P_list ≠ [] ∧
  (∀ P ∈ P_list, 0 < det2D (P.2.1 - P.1) (P.2.2 - P.1)) ∧
  List.Pairwise (fun P₁ P₂ => Disjoint (triInt2D P₁) (triInt2D P₂)) P_list ∧
  (∀ i : Fin Q_hat.length,
    let a := Q_hat[i.val]'i.isLt
    let c := Q_hat[(i.val + 1) % Q_hat.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
    ∃! idx : Fin P_list.length, zhFlagHasUndirEdge (P_list[idx.val]'idx.isLt) a c) ∧
  (∀ idx : Fin P_list.length, ∀ x y : ℝ × ℝ,
    x ≠ y →
    zhFlagHasUndirEdge (P_list[idx.val]'idx.isLt) x y →
    (¬ ∃ i : Fin Q_hat.length,
      ({x, y} : Set (ℝ × ℝ)) =
        {Q_hat[i.val]'i.isLt,
         Q_hat[(i.val + 1) % Q_hat.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))}) →
    ∃! idx₂ : Fin P_list.length,
      idx₂ ≠ idx ∧ zhFlagHasUndirEdge (P_list[idx₂.val]'idx₂.isLt) x y) ∧
  ContinuousOn Θ_inv P_car ∧
  Set.BijOn Θ_inv P_car R_car ∧
  (∀ P ∈ P_list,
    (∃ A : (ℝ × ℝ) →ᵃ[ℝ] (Fin K₁.n → ℝ), Set.EqOn Θ_inv A (triHull2D P)) ∧
    (∃ r ∈ items, Θ_inv '' (triHull2D P) ⊆ zhFlagTriHull r.2.2.2)) ∧
  (∀ j : Fin fullBdry.length, ∀ hj : j.val < alphas.length,
    let e := fullBdry[j.val]'j.isLt
    let ts := alphas[j.val]'hj
    let off := ((alphas.take j.val).map List.length).sum
    ∀ m : Fin ts.length,
      let t_lo := ts[m.val]'m.isLt
      let t_hi := if hm : m.val + 1 < ts.length then ts[m.val + 1]'hm else 1
      ∀ h_idx : off + m.val < Q_hat.length,
        let q₀ := Q_hat[off + m.val]'h_idx
        let q₁ := Q_hat[(off + m.val + 1) % Q_hat.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt h_idx))
        ∀ β ∈ Set.Icc (0 : ℝ) 1,
          let α := (1 - β) * t_lo + β * t_hi
          Θ_inv ((1 - β) • q₀ + β • q₁) =
            (1 - α) • simpBarycenter K₁.n e.1 + α • simpBarycenter K₁.n e.2)


def ZHPlanarOverlayEngineProp : Prop :=
  WindingEngineSpec ∧
  (∀ (Q_base : List (ℝ × ℝ)) (alphas : List (List ℝ)),
    IsPosOrientedSimplePoly2D Q_base →
    alphas.length = Q_base.length →
    (∀ ts ∈ alphas,
      ts ≠ [] ∧
      (∀ h0 : 0 < ts.length, ts[0]'h0 = 0) ∧
      (∀ m : ℕ, ∀ hm : m + 1 < ts.length, ts[m]'(Nat.lt_of_succ_lt hm) < ts[m + 1]'hm) ∧
      (∀ t ∈ ts, 0 ≤ t ∧ t < 1)) →
    let Q_sub := (List.finRange Q_base.length).flatMap (fun j =>
      let a := Q_base[j.val]'j.isLt
      let b := Q_base[(j.val + 1) % Q_base.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))
      zhSubdivSegPts a b (alphas.getD j.val [0]))
    IsPosOrientedSimplePoly2D Q_sub ∧
    Q_sub.length = (alphas.map List.length).sum ∧
    polyEdgeSet2D Q_sub = polyEdgeSet2D Q_base ∧
    (∀ x : ℝ × ℝ, wRay Q_sub x = wRay Q_base x)) ∧
  (∀ (Q : List (ℝ × ℝ)) (u : ℕ),
    u < Q.length → IsPosOrientedSimplePoly2D Q → IsPosOrientedSimplePoly2D (rotList2D Q u)) ∧
  (∀ (Q_dom Q_hat : List (ℝ × ℝ))
     (domFan P_list : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
    IsPosOrientedSimplePoly2D Q_dom →
    IsSimplePoly2D Q_hat →
    Q_dom.length = Q_hat.length →
    domFan ≠ [] →
    (∀ T ∈ domFan, 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1)) →
    List.Pairwise (fun T₁ T₂ => Disjoint (triInt2D T₁) (triInt2D T₂)) domFan →
    polyEdgeSet2D Q_dom ⊆ (⋃ T ∈ domFan, triHull2D T) →
    (∀ x : ℝ × ℝ, ((domFan.map (fun T => wRay [T.1, T.2.1, T.2.2] x)).sum) = wRay Q_dom x) →
    P_list ≠ [] →
    (∀ P ∈ P_list, 0 < det2D (P.2.1 - P.1) (P.2.2 - P.1)) →
    List.Pairwise (fun P₁ P₂ => Disjoint (triInt2D P₁) (triInt2D P₂)) P_list →
    (∀ i : Fin Q_hat.length,
      let a := Q_hat[i.val]'i.isLt
      let c := Q_hat[(i.val + 1) % Q_hat.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
      ∃! idx : Fin P_list.length, zhFlagHasUndirEdge (P_list[idx.val]'idx.isLt) a c) →
    (∀ idx : Fin P_list.length, ∀ x y : ℝ × ℝ,
      x ≠ y →
      zhFlagHasUndirEdge (P_list[idx.val]'idx.isLt) x y →
      (¬ ∃ i : Fin Q_hat.length,
        ({x, y} : Set (ℝ × ℝ)) =
          {Q_hat[i.val]'i.isLt,
           Q_hat[(i.val + 1) % Q_hat.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))}) →
      ∃! idx₂ : Fin P_list.length,
        idx₂ ≠ idx ∧ zhFlagHasUndirEdge (P_list[idx₂.val]'idx₂.isLt) x y) →
    ∃ (domTris2D : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
      (ψ_2d : ℝ × ℝ → ℝ × ℝ),
      let D_dom : Set (ℝ × ℝ) := ⋃ T ∈ domFan, triHull2D T
      let P_car : Set (ℝ × ℝ) := ⋃ P ∈ P_list, triHull2D P
      domTris2D ≠ [] ∧
      (⋃ d ∈ domTris2D, triHull2D d) = D_dom ∧
      (∀ d ∈ domTris2D, 0 < det2D (d.2.1 - d.1) (d.2.2 - d.1)) ∧
      List.Pairwise (fun d₁ d₂ => Disjoint (triInt2D d₁) (triInt2D d₂)) domTris2D ∧
      ContinuousOn ψ_2d D_dom ∧
      Set.BijOn ψ_2d D_dom P_car ∧
      (∀ d ∈ domTris2D,
        (∃ A : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ), Set.EqOn ψ_2d A (triHull2D d)) ∧
        (∃ P ∈ P_list, ψ_2d '' (triHull2D d) ⊆ triHull2D P)) ∧
      (∀ i : Fin Q_dom.length, ∀ hi : i.val < Q_hat.length,
        ∀ hj : (i.val + 1) % Q_dom.length < Q_hat.length,
        ∀ β ∈ Set.Icc (0 : ℝ) 1,
          ψ_2d ((1 - β) • (Q_dom[i.val]'i.isLt) +
                β • (Q_dom[(i.val + 1) % Q_dom.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) =
            (1 - β) • (Q_hat[i.val]'hi) + β • (Q_hat[(i.val + 1) % Q_dom.length]'hj)))

def IsFC1CombMan3 (K : ZHCombMan3) : Prop :=
  K.tets ≠ [] ∧
  (K.tets.map zhTetFinset).Nodup ∧
  (∀ t ∈ K.tets, (zhTetFinset t).card = 4) ∧
  (∀ v : Fin K.n, ∃ t ∈ K.tets, v ∈ zhTetFinset t) ∧
  (∀ f : Finset (Fin K.n), f.card = 3 → (∃ t ∈ K.tets, f ⊆ zhTetFinset t) →
    (K.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 1 ∨
    (K.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 2) ∧
  (∀ t₁ ∈ K.tets, ∀ t₂ ∈ K.tets, t₁ ≠ t₂ → ∀ a b c : Fin K.n,
    ¬ (zhTetHasOrientedFace t₁ a b c = true ∧ zhTetHasOrientedFace t₂ a b c = true)) ∧
  (∀ v : Fin K.n,
    let lkTris := (K.tets.filter (fun t => decide (v ∈ zhTetFinset t))).map
      (fun t => zhTetFinset t \ {v})
    ((∀ f : Finset (Fin K.n), K.isBdryFace f → v ∉ f) →
      IsClosedCombSurf2 K.n lkTris ∧
      IsSimpleGraphConn (surf2Verts K.n lkTris) lkTris ∧
      ((surf2Verts K.n lkTris).card : ℤ) - ((surf2Edges K.n lkTris).card : ℤ) +
        (lkTris.length : ℤ) = 2) ∧
    ((∃ f : Finset (Fin K.n), K.isBdryFace f ∧ v ∈ f) →
      IsCombDisk2 K.n lkTris ∧
      (∀ e : Finset (Fin K.n),
        e ∈ surf2BdryEdges K.n lkTris ↔ (e.card = 2 ∧ v ∉ e ∧ K.isBdryFace (insert v e))) ∧
      K.closedStar v ∩ K.bdryCarrier =
        {w : Fin K.n → ℝ | ∃ f : Finset (Fin K.n),
          K.isBdryFace f ∧ v ∈ f ∧ w ∈ zhSimplexCarrier K.n f}))


noncomputable def fc1SurfTris (K : ZHCombMan3) (X₀ : Finset (Fin K.n)) : List (Finset (Fin K.n)) :=
  (X₀.powersetCard 3).toList.filter (fun f => decide (∃ t ∈ K.tets, f ⊆ zhTetFinset t))


def fc1SurfAdj {n : ℕ} (tris : List (Finset (Fin n))) (u v : Fin n) : Prop :=
  ∃ f ∈ tris, u ∈ f ∧ v ∈ f


noncomputable def fc1CompVerts (K : ZHCombMan3) (X₀ : Finset (Fin K.n)) (v : Fin K.n) :
    Finset (Fin K.n) :=
  @Finset.filter _ (fun u => Relation.ReflTransGen (fc1SurfAdj (fc1SurfTris K X₀)) v u)
    (Classical.decPred _) X₀


noncomputable def fc1SurfComps (K : ZHCombMan3) (X₀ : Finset (Fin K.n)) :
    Finset (Finset (Fin K.n)) :=
  X₀.image (fc1CompVerts K X₀)


noncomputable def fc1CompGenus (K : ZHCombMan3) (X₀ C : Finset (Fin K.n)) : ℕ :=
  let trisC := (fc1SurfTris K X₀).filter (fun f => decide (f ⊆ C))
  let edgesC := surf2Edges K.n trisC
  let chi : ℤ := (C.card : ℤ) - (edgesC.card : ℤ) + (trisC.length : ℤ)
  ((2 - chi) / 2).toNat


noncomputable def fc1GenusSqSum (K : ZHCombMan3) (X₀ : Finset (Fin K.n)) : ℕ :=
  ∑ C ∈ fc1SurfComps K X₀, (fc1CompGenus K X₀ C) ^ 2


def fc1WalkCrossMod2 {n : ℕ} (X₀ : Finset (Fin n)) (σ_side : Fin n → ℤ)
    (W : List (Fin n)) : ZMod 2 :=
  let L := W.length
  (((List.finRange L).filter (fun k =>
    let prev := W[(k.val + L - 1) % L]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
    let cur  := W[k.val]'k.isLt
    let next := W[(k.val + 1) % L]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
    decide (cur ∈ X₀ ∧ σ_side prev * σ_side next = -1))).length : ZMod 2)


def IsFC1SliceState (W₁₁ : ZHCombMan3)
    (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
    (K : ZHCombMan3)
    (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
    (f_minus_K : Finset (Fin K.n))
    (X₀ : Finset (Fin K.n))
    (σ_side : Fin K.n → ℤ)
    (W_loop : List (Fin K.n)) : Prop :=
  IsFC1CombMan3 K ∧
  IsPreconnected K.carrier ∧
  Set.InjOn ι_K K.carrier ∧
  ι_K '' K.carrier = W₁₁.carrier \ (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet (1 / 4)) ∧
  ι_K '' K.bdryCarrier = zhStdTetEmbed W₁₁.n t₀ '' wtBdryHomTet (1 / 4) ∧
  K.isBdryFace f_minus_K ∧
  zhSimplexCarrier K.n f_minus_K ⊆ K.bdryCarrier ∧
  ι_K '' zhSimplexCarrier K.n f_minus_K =
    zhStdTetEmbed W₁₁.n t₀ '' convexHull ℝ
      {wtInnerTetVert 0, wtInnerTetVert 1, wtInnerTetVert 2} ∧
  (∃ A_mK : R3 →ᵃ[ℝ] (Fin K.n → ℝ),
    ∀ u ∈ convexHull ℝ {wtInnerTetVert 0, wtInnerTetVert 1, wtInnerTetVert 2},
      A_mK u ∈ zhSimplexCarrier K.n f_minus_K ∧
      ι_K (A_mK u) = zhStdTetEmbed W₁₁.n t₀ u) ∧
  IsClosedCombSurf2 K.n (fc1SurfTris K X₀) ∧
  surf2Verts K.n (fc1SurfTris K X₀) = X₀ ∧
  (∀ t ∈ K.tets, ¬ (zhTetFinset t ⊆ X₀)) ∧
  (∀ e : Finset (Fin K.n), e.card = 2 → e ⊆ X₀ →
    (∃ t ∈ K.tets, e ⊆ zhTetFinset t) → e ∈ surf2Edges K.n (fc1SurfTris K X₀)) ∧
  (∀ t ∈ K.tets, (zhTetFinset t ∩ X₀).Nonempty →
    Disjoint (ι_K '' zhSimplexCarrier K.n (zhTetFinset t))
      (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (3 / 8)) ∧
    ∀ v ∈ zhTetFinset t, ∀ f : Finset (Fin K.n), K.isBdryFace f → v ∉ f) ∧
  (∀ v : Fin K.n, σ_side v = 0 ↔ v ∈ X₀) ∧
  (∀ t ∈ K.tets, (zhTetFinset t ∩ X₀).Nonempty →
    ∀ v ∈ zhTetFinset t, v ∉ X₀ → (σ_side v = -1 ∨ σ_side v = 1)) ∧
  (∀ t ∈ K.tets, (zhTetFinset t ∩ X₀).Nonempty →
    ¬ ((∃ u ∈ zhTetFinset t, σ_side u = -1) ∧ (∃ w ∈ zhTetFinset t, σ_side w = 1))) ∧
  (∀ f ∈ fc1SurfTris K X₀,
    (∃ t_neg ∈ K.tets, f ⊆ zhTetFinset t_neg ∧
      ∀ u ∈ zhTetFinset t_neg \ f, σ_side u = -1) ∧
    (∃ t_pos ∈ K.tets, f ⊆ zhTetFinset t_pos ∧
      ∀ u ∈ zhTetFinset t_pos \ f, σ_side u = 1)) ∧
  3 ≤ W_loop.length ∧
  (∀ k : Fin W_loop.length,
    let u := W_loop[k.val]'k.isLt
    let v := W_loop[(k.val + 1) % W_loop.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
    (∃ t ∈ K.tets, ({u, v} : Finset (Fin K.n)) ⊆ zhTetFinset t) ∧
    ¬ (u ∈ X₀ ∧ v ∈ X₀)) ∧
  fc1WalkCrossMod2 X₀ σ_side W_loop = 1


def HasFC1CompressibleComp (W₁₁ K : ZHCombMan3)
    (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ)) (X₀ : Finset (Fin K.n)) : Prop :=
  ∃ C ∈ fc1SurfComps K X₀,
    let S_C := surf2Carrier K.n ((fc1SurfTris K X₀).filter (fun f => decide (f ⊆ C)))
    ∃ γ : ℝ → (Fin K.n → ℝ),
      ContinuousOn γ (Set.Icc (0 : ℝ) 1) ∧
      γ 0 = γ 1 ∧
      Set.MapsTo γ (Set.Icc (0 : ℝ) 1) S_C ∧
      ¬ IsZHNullhomotopicLoopIn S_C γ ∧
      IsZHNullhomotopicLoopIn W₁₁.carrier (ι_K ∘ γ)

def pssVertOld (n : ℕ) (i : Fin n) : Fin (n + 8) :=
  Fin.castAdd 8 i


def pssVertMid (n : ℕ) (j : Fin 4) : Fin (n + 8) :=
  ⟨n + j.val, by omega⟩


def pssVertIn (n : ℕ) (j : Fin 4) : Fin (n + 8) :=
  ⟨n + 4 + j.val, by omega⟩


noncomputable def pssStdVert3 (j : Fin 4) : R3 :=
  ![BraidClosure.mkR3 0 0 0, BraidClosure.mkR3 1 0 0,
    BraidClosure.mkR3 0 1 0, BraidClosure.mkR3 0 0 1] j


noncomputable def pssMidPt3 (j : Fin 4) : R3 :=
  (1 / 2 : ℝ) • wtBary3 + (1 / 2 : ℝ) • pssStdVert3 j


def pssLayer12 {m : ℕ} (O I : Fin 4 → Fin m) :
    List (Fin m × Fin m × Fin m × Fin m) :=
  [(O 1, O 2, I 3, O 3), (O 1, O 2, I 2, I 3), (O 1, I 1, I 3, I 2),
   (O 0, O 2, O 3, I 3), (O 0, O 2, I 3, I 2), (O 0, I 0, I 2, I 3),
   (O 0, O 1, I 3, O 3), (O 0, O 1, I 1, I 3), (O 0, I 0, I 3, I 1),
   (O 0, O 1, O 2, I 2), (O 0, O 1, I 2, I 1), (O 0, I 0, I 1, I 2)]


def pssShell24 (n : ℕ) (t₀ : Fin n × Fin n × Fin n × Fin n) :
    List (Fin (n + 8) × Fin (n + 8) × Fin (n + 8) × Fin (n + 8)) :=
  let V : Fin 4 → Fin (n + 8) :=
    ![pssVertOld n t₀.1, pssVertOld n t₀.2.1, pssVertOld n t₀.2.2.1, pssVertOld n t₀.2.2.2]
  pssLayer12 V (pssVertMid n) ++ pssLayer12 (pssVertMid n) (pssVertIn n)


def pssCombMan (W : ZHCombMan3) (t₀ : Fin W.n × Fin W.n × Fin W.n × Fin W.n) :
    ZHCombMan3 where
  n := W.n + 8
  tets :=
    (W.tets.filter (· != t₀)).map (fun t =>
      (pssVertOld W.n t.1, pssVertOld W.n t.2.1,
       pssVertOld W.n t.2.2.1, pssVertOld W.n t.2.2.2)) ++
    pssShell24 W.n t₀


noncomputable def pssVertImg (n : ℕ) (t₀ : Fin n × Fin n × Fin n × Fin n)
    (v : Fin (n + 8)) : Fin n → ℝ :=
  if h : v.val < n then
    Pi.single ⟨v.val, h⟩ 1
  else if h4 : v.val - n < 4 then
    zhStdTetEmbed n t₀ (pssMidPt3 ⟨v.val - n, h4⟩)
  else
    zhStdTetEmbed n t₀ (wtInnerTetVert ⟨v.val - n - 4, by omega⟩)


noncomputable def pssIncl (n : ℕ) (t₀ : Fin n × Fin n × Fin n × Fin n) :
    (Fin (n + 8) → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun w := ∑ v : Fin (n + 8), w v • pssVertImg n t₀ v
  map_add' x y := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r x := by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]


def pssInnerFace (n : ℕ) : Finset (Fin (n + 8)) :=
  {pssVertIn n 0, pssVertIn n 1, pssVertIn n 2}


noncomputable def pssModelTet3 : Tet3 :=
  (BraidClosure.mkR3 1 (-1) (-1), BraidClosure.mkR3 (-1) (-1) 1,
   BraidClosure.mkR3 1 1 1, BraidClosure.mkR3 (-1) 1 (-1))


noncomputable def pssModelPyr3 : Tet3 :=
  (BraidClosure.mkR3 2 (-1) 0, BraidClosure.mkR3 (-1) 2 0,
   BraidClosure.mkR3 (-1) (-1) 0, BraidClosure.mkR3 0 0 1)

noncomputable def chsPolyEdgePlanes (Q : List (ℝ × ℝ)) : List (R3 × ℝ) :=
  ((List.finRange Q.length).flatMap (fun i =>
    let a := Q[i.val]'i.isLt
    let b := Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
    let d : ℝ × ℝ := (b.1 - a.1, b.2 - a.2)
    let n : ℝ × ℝ := (-d.2, d.1)
    [(BraidClosure.mkR3 n.1 n.2 0, n.1 * a.1 + n.2 * a.2),
     (BraidClosure.mkR3 d.1 d.2 0, d.1 * a.1 + d.2 * a.2),
     (BraidClosure.mkR3 d.1 d.2 0, d.1 * b.1 + d.2 * b.2)])).filter
    (fun p => @decide (p.1 ≠ 0) (Classical.propDecidable _))


noncomputable def chsBaseFaces2 (planes : List (R3 × ℝ))
    (C₂ C₂_rim : List (ℝ × ℝ)) : Finset (ArrSign planes.length) :=
  let U_ann : Set (ℝ × ℝ) := jordanInt2D C₂_rim \ jordanDisk2D C₂
  @Finset.filter _ (fun τ₂ : ArrSign planes.length =>
    arrRank planes τ₂ = 2 ∧
    (arrBary planes 1 τ₂) 2 = 0 ∧
    ((arrBary planes 1 τ₂) 0, (arrBary planes 1 τ₂) 1) ∈ U_ann)
    (Classical.decPred _) (arrRealizable planes 1)


def IsChsBaseFlag2 (planes : List (R3 × ℝ)) (C₂ C₂_rim : List (ℝ × ℝ))
    (f : ArrSign planes.length × ArrSign planes.length × ArrSign planes.length) : Prop :=
  f.1 ∈ arrRealizable planes 1 ∧
  f.2.1 ∈ arrRealizable planes 1 ∧
  f.2.2 ∈ chsBaseFaces2 planes C₂ C₂_rim ∧
  arrRank planes f.1 = 0 ∧
  arrRank planes f.2.1 = 1 ∧
  arrSignLe f.1 f.2.1 ∧
  arrSignLe f.2.1 f.2.2


noncomputable def chsBaseFlags2 (planes : List (R3 × ℝ))
    (C₂ C₂_rim : List (ℝ × ℝ)) :
    Finset (ArrSign planes.length × ArrSign planes.length × ArrSign planes.length) :=
  @Finset.filter _ (IsChsBaseFlag2 planes C₂ C₂_rim) (Classical.decPred _) Finset.univ


noncomputable def chsMkTri2 (planes : List (R3 × ℝ))
    (f : ArrSign planes.length × ArrSign planes.length × ArrSign planes.length) :
    (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) :=
  let b₀ := arrBary planes 1 f.1
  let b₁ := arrBary planes 1 f.2.1
  let b₂ := arrBary planes 1 f.2.2
  let p₀ : ℝ × ℝ := (b₀ 0, b₀ 1)
  let p₁ : ℝ × ℝ := (b₁ 0, b₁ 1)
  let p₂ : ℝ × ℝ := (b₂ 0, b₂ 1)
  if @decide (0 < det2D (p₁ - p₀) (p₂ - p₀)) (Classical.propDecidable _) then
    (p₀, p₁, p₂)
  else
    (p₀, p₂, p₁)


noncomputable def chsBuildBaseT0 (planes : List (R3 × ℝ))
    (C₂ C₂_rim : List (ℝ × ℝ)) : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
  (chsBaseFlags2 planes C₂ C₂_rim).toList.map (chsMkTri2 planes)


noncomputable def chsHalfChambers (planes : List (R3 × ℝ))
    (C₂ C₂_rim : List (ℝ × ℝ)) (ε₀ : ℝ) (isPos : Bool) : Finset (ArrSign planes.length) :=
  let U_ann : Set (ℝ × ℝ) := jordanInt2D C₂_rim \ jordanDisk2D C₂
  let sgn : ℝ := if isPos then 1 else -1
  let V_half : Set R3 := {y : R3 | (y 0, y 1) ∈ U_ann ∧ 0 < sgn * (y 2) ∧ |y 2| < ε₀}
  @Finset.filter _ (fun τ₃ : ArrSign planes.length =>
    arrRank planes τ₃ = 3 ∧ (arrRelInt planes 1 τ₃ ∩ V_half).Nonempty)
    (Classical.decPred _) (arrRealizable planes 1)


noncomputable def chsBuildHalfTets (planes : List (R3 × ℝ))
    (C₂ C₂_rim : List (ℝ × ℝ)) (ε₀ : ℝ) (isPos : Bool) : List Tet3 :=
  let K := arrBuildCombMan3 planes 1 (chsHalfChambers planes C₂ C₂_rim ε₀ isPos)
  K.tets.map (fun t => (K.pos t.1, K.pos t.2.1, K.pos t.2.2.1, K.pos t.2.2.2))


def ChsPolySubdivAndTrapSpec (planes : List (R3 × ℝ))
    (C₂ C₂_rim C₂_sub : List (ℝ × ℝ)) : Prop :=
  let B_col2 : Set (ℝ × ℝ) := jordanDisk2D C₂_rim \ jordanInt2D C₂
  let U_ann : Set (ℝ × ℝ) := jordanInt2D C₂_rim \ jordanDisk2D C₂
  U_ann.Nonempty ∧
  IsOpen U_ann ∧
  closure U_ann = B_col2 ∧
  IsSimplePoly2D C₂_sub ∧
  polyEdgeSet2D C₂_sub = polyEdgeSet2D C₂ ∧
  (∀ x : ℝ × ℝ, x ∉ polyEdgeSet2D C₂_sub → wRay C₂_sub x = 0 ∨ wRay C₂_sub x = 1) ∧
  (∀ Q ∈ ([C₂, C₂_rim] : List (List (ℝ × ℝ))),
    ∀ τ ∈ arrRealizable planes 1,
      (∃ x ∈ arrRelInt planes 1 τ, (x 0, x 1) ∈ polyEdgeSet2D Q) →
      (∀ y ∈ arrClosedFace planes 1 τ, (y 0, y 1) ∈ polyEdgeSet2D Q) ∧
      ((arrBary planes 1 τ) 2 = 0 → arrRank planes τ ≤ 1)) ∧
  (∀ σ ∈ arrRealizable planes 1,
    arrRank planes σ ≤ 1 → (arrBary planes 1 σ) 2 = 0 →
      (((arrBary planes 1 σ) 0, (arrBary planes 1 σ) 1) ∈ polyEdgeSet2D C₂ ↔
        ((arrBary planes 1 σ) 0, (arrBary planes 1 σ) 1) ∈ C₂_sub)) ∧
  (∀ j : Fin C₂_sub.length,
    let u₀ := C₂_sub[j.val]'j.isLt
    let u₁ := C₂_sub[(j.val + 1) % C₂_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))
    ∃ τ₀ ∈ arrRealizable planes 1, ∃ τ₁ ∈ arrRealizable planes 1,
      arrRank planes τ₀ = 0 ∧
      arrRank planes τ₁ = 1 ∧
      arrSignLe τ₀ τ₁ ∧
      (arrBary planes 1 τ₀) 2 = 0 ∧
      (arrBary planes 1 τ₁) 2 = 0 ∧
      ({mkCubePt u₀ 0, mkCubePt u₁ 0} : Set R3) =
        {arrBary planes 1 τ₀, arrBary planes 1 τ₁} ∧
      ∃! τ₂ : ArrSign planes.length,
        τ₂ ∈ chsBaseFaces2 planes C₂ C₂_rim ∧ arrSignLe τ₁ τ₂)


def ChsHalfSlabCellsSpec (C₂ C₂_rim : List (ℝ × ℝ)) (ε₀ : ℝ) (Φ₂₁ : R3 → R3)
    (T₀ : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
    (isPos : Bool) (tets : List Tet3) : Prop :=
  let B_col2 : Set (ℝ × ℝ) := jordanDisk2D C₂_rim \ jordanInt2D C₂
  let sgn : ℝ := if isPos then 1 else -1
  let W_half : Set R3 := {y : R3 | (y 0, y 1) ∈ B_col2 ∧ 0 ≤ sgn * (y 2) ∧ |y 2| ≤ ε₀}
  tets ≠ [] ∧
  tets.Nodup ∧
  (∀ T ∈ tets, 0 < tetDet T ∧
    (∀ v ∈ tetVertSet3 T, 0 ≤ sgn * (v 2)) ∧
    (∃ v ∈ tetVertSet3 T, 0 < sgn * (v 2))) ∧
  (⋃ T ∈ tets, polyCellSet (tetCell T)) = W_half ∧
  (∀ T₁ ∈ tets, ∀ T₂ ∈ tets,
    polyCellSet (tetCell T₁) ∩ polyCellSet (tetCell T₂) =
      convexHull ℝ (tetVertSet3 T₁ ∩ tetVertSet3 T₂)) ∧
  (∀ T ∈ tets, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn Φ₂₁ A (polyCellSet (tetCell T))) ∧
  (∀ T ∈ tets, ∃ Δ ∈ T₀,
    {v ∈ tetVertSet3 T | v 2 = 0} ⊆ (fun p => mkCubePt p 0) '' tri2Verts Δ)


def ChsHalfSlabApexFanSpec (C₂ : List (ℝ × ℝ))
    (T₀ : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
    (isPos : Bool) (tets : List Tet3)
    (mainApex : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → R3)
    (edgeFan : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) →
               ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) →
               (ℝ × ℝ) → (ℝ × ℝ) → List R3) : Prop :=
  let sgn : ℝ := if isPos then 1 else -1
  (∀ Δ ∈ T₀,
    0 < sgn * ((mainApex Δ) 2) ∧
    ∃! T : Tet3, T ∈ tets ∧
      ({mkCubePt Δ.1 0, mkCubePt Δ.2.1 0, mkCubePt Δ.2.2 0} : Set R3) ⊆ tetVertSet3 T ∧
      tetVertSet3 T = {mkCubePt Δ.1 0, mkCubePt Δ.2.1 0, mkCubePt Δ.2.2 0, mainApex Δ}) ∧
  (∀ Δ_L ∈ T₀, ∀ Δ_R ∈ T₀, Δ_L ≠ Δ_R →
    ∀ u v : ℝ × ℝ, u ∈ polyEdgeSet2D C₂ → v ∉ polyEdgeSet2D C₂ →
      ({u, v} : Set (ℝ × ℝ)) ⊆ tri2Verts Δ_L →
      ({u, v} : Set (ℝ × ℝ)) ⊆ tri2Verts Δ_R →
      let fan := edgeFan Δ_L Δ_R u v
      1 ≤ fan.length ∧
      fan.Nodup ∧
      (∀ w ∈ fan, 0 < sgn * (w 2)) ∧
      (∀ h0 : 0 < fan.length, fan[0]'h0 = mainApex Δ_L) ∧
      (∀ hL : fan.length - 1 < fan.length, fan[fan.length - 1]'hL = mainApex Δ_R) ∧
      (∀ (j : ℕ) (hj : j + 1 < fan.length),
        ∃ T ∈ tets, tetVertSet3 T =
          {mkCubePt u 0, mkCubePt v 0, fan[j]'(Nat.lt_of_succ_lt hj), fan[j + 1]'hj}) ∧
      (∀ T ∈ tets, ({mkCubePt u 0, mkCubePt v 0} : Set R3) ⊆ tetVertSet3 T →
        tetVertSet3 T = {mkCubePt Δ_L.1 0, mkCubePt Δ_L.2.1 0, mkCubePt Δ_L.2.2 0, mainApex Δ_L} ∨
        tetVertSet3 T = {mkCubePt Δ_R.1 0, mkCubePt Δ_R.2.1 0, mkCubePt Δ_R.2.2 0, mainApex Δ_R} ∨
        ∃ (j : ℕ) (hj : j + 1 < fan.length),
          tetVertSet3 T =
            {mkCubePt u 0, mkCubePt v 0, fan[j]'(Nat.lt_of_succ_lt hj), fan[j + 1]'hj}))

noncomputable def wtTetGauge (u : R3) : ℝ :=
  4 * max (u 0 + u 1 + u 2 - 3 / 4)
    (max (1 / 4 - u 0) (max (1 / 4 - u 1) (1 / 4 - u 2)))


noncomputable def wtHomTetVert (α : ℝ) (j : Fin 4) : R3 :=
  (1 - α) • wtBary3 + α •
    (![BraidClosure.mkR3 0 0 0, BraidClosure.mkR3 1 0 0,
       BraidClosure.mkR3 0 1 0, BraidClosure.mkR3 0 0 1] j)


def wtShell12Pattern : List (Fin 4 × Fin 4 × Fin 4 × Fin 4 × Bool × Bool × Bool × Bool) :=
  [(1, 2, 3, 3, false, false, true, false),
   (1, 2, 2, 3, false, false, true, true),
   (1, 1, 3, 2, false, true, true, true),
   (0, 2, 3, 3, false, false, false, true),
   (0, 2, 3, 2, false, false, true, true),
   (0, 0, 2, 3, false, true, true, true),
   (0, 1, 3, 3, false, false, true, false),
   (0, 1, 1, 3, false, false, true, true),
   (0, 0, 3, 1, false, true, true, true),
   (0, 1, 2, 2, false, false, false, true),
   (0, 1, 2, 1, false, false, true, true),
   (0, 0, 1, 2, false, true, true, true)]


def wtHasOuterShell12 (W₁₁ M_ext : ZHCombMan3)
    (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
    (ι_ext : (Fin M_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
    (S_mid : Set (Fin M_ext.n → ℝ)) (r₂ r₃ : ℝ)
    (v_r2 v_r3 : Fin 4 → Fin M_ext.n) : Prop :=
  Function.Injective v_r2 ∧
  Function.Injective v_r3 ∧
  (∀ i j : Fin 4, v_r2 i ≠ v_r3 j) ∧
  (∀ j : Fin 4, ι_ext (Pi.single (v_r2 j) 1) = zhStdTetEmbed W₁₁.n t₀ (wtHomTetVert r₂ j)) ∧
  (∀ j : Fin 4, ι_ext (Pi.single (v_r3 j) 1) = zhStdTetEmbed W₁₁.n t₀ (wtHomTetVert r₃ j)) ∧
  S_mid = (⋃ i : Fin 4, zhSimplexCarrier M_ext.n
    ((Finset.univ.erase i).image v_r2)) ∧
  (∀ pat ∈ wtShell12Pattern,
    let u0 := if pat.2.2.2.2.1 then v_r2 pat.1 else v_r3 pat.1
    let u1 := if pat.2.2.2.2.2.1 then v_r2 pat.2.1 else v_r3 pat.2.1
    let u2 := if pat.2.2.2.2.2.2.1 then v_r2 pat.2.2.1 else v_r3 pat.2.2.1
    let u3 := if pat.2.2.2.2.2.2.2 then v_r2 pat.2.2.2.1 else v_r3 pat.2.2.2.1
    (u0, u1, u2, u3) ∈ M_ext.tets) ∧
  (∀ t ∈ M_ext.tets, (∃ j : Fin 4, v_r2 j ∈ zhTetFinset t) →
    ∃ pat ∈ wtShell12Pattern,
      let u0 := if pat.2.2.2.2.1 then v_r2 pat.1 else v_r3 pat.1
      let u1 := if pat.2.2.2.2.2.1 then v_r2 pat.2.1 else v_r3 pat.2.1
      let u2 := if pat.2.2.2.2.2.2.1 then v_r2 pat.2.2.1 else v_r3 pat.2.2.1
      let u3 := if pat.2.2.2.2.2.2.2 then v_r2 pat.2.2.2.1 else v_r3 pat.2.2.2.1
      t = (u0, u1, u2, u3))


def wtHasInnerShell12 (W₁₁ M_col : ZHCombMan3)
    (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
    (ι_col : (Fin M_col.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
    (S_mid_col : Set (Fin M_col.n → ℝ)) (r₁ r₂ : ℝ)
    (w_r2 w_r1 : Fin 4 → Fin M_col.n) : Prop :=
  Function.Injective w_r2 ∧
  Function.Injective w_r1 ∧
  (∀ i j : Fin 4, w_r2 i ≠ w_r1 j) ∧
  (∀ j : Fin 4, ι_col (Pi.single (w_r2 j) 1) = zhStdTetEmbed W₁₁.n t₀ (wtHomTetVert r₂ j)) ∧
  (∀ j : Fin 4, ι_col (Pi.single (w_r1 j) 1) = zhStdTetEmbed W₁₁.n t₀ (wtHomTetVert r₁ j)) ∧
  S_mid_col = (⋃ i : Fin 4, zhSimplexCarrier M_col.n
    ((Finset.univ.erase i).image w_r2)) ∧
  (∀ pat ∈ wtShell12Pattern,
    let u0 := if pat.2.2.2.2.1 then w_r1 pat.1 else w_r2 pat.1
    let u1 := if pat.2.2.2.2.2.1 then w_r1 pat.2.1 else w_r2 pat.2.1
    let u2 := if pat.2.2.2.2.2.2.1 then w_r1 pat.2.2.1 else w_r2 pat.2.2.1
    let u3 := if pat.2.2.2.2.2.2.2 then w_r1 pat.2.2.2.1 else w_r2 pat.2.2.2.1
    (u0, u1, u2, u3) ∈ M_col.tets) ∧
  (∀ t ∈ M_col.tets, (∃ j : Fin 4, w_r2 j ∈ zhTetFinset t) →
    ∃ pat ∈ wtShell12Pattern,
      let u0 := if pat.2.2.2.2.1 then w_r1 pat.1 else w_r2 pat.1
      let u1 := if pat.2.2.2.2.2.1 then w_r1 pat.2.1 else w_r2 pat.2.1
      let u2 := if pat.2.2.2.2.2.2.1 then w_r1 pat.2.2.1 else w_r2 pat.2.2.1
      let u3 := if pat.2.2.2.2.2.2.2 then w_r1 pat.2.2.2.1 else w_r2 pat.2.2.2.1
      t = (u0, u1, u2, u3))


def wtCutP12 : Set Torus3 :=
  torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ 1 / 8 ≤ max (|x 0|) (|x 1|)}


def wtCutP12Outer : Set Torus3 :=
  torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ 1 / 4 ≤ max (|x 0|) (|x 1|)}


def wtCutRcol : Set Torus3 :=
  torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧
    1 / 8 ≤ max (|x 0|) (|x 1|) ∧ max (|x 0|) (|x 1|) ≤ 1 / 4}


def wtCutP3 : Set Torus3 :=
  torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧
    |x 0| ≤ 1 / 8 ∧ |x 1| ≤ 1 / 8 ∧ 1 / 8 ≤ |x 2|}


def wtCutTmerModel : Set Torus3 :=
  torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ max (|x 0|) (|x 1|) = 1 / 8}


noncomputable def wtColBox (k : Fin 4) : Set R3 :=
  match k.val with
  | 0 => closedBox3 (BraidClosure.mkR3 (1 / 8) (-1 / 4) (-1 / 2))
           (BraidClosure.mkR3 (1 / 4) (1 / 4) (1 / 2))
  | 1 => closedBox3 (BraidClosure.mkR3 (-1 / 4) (-1 / 4) (-1 / 2))
           (BraidClosure.mkR3 (-1 / 8) (1 / 4) (1 / 2))
  | 2 => closedBox3 (BraidClosure.mkR3 (-1 / 8) (1 / 8) (-1 / 2))
           (BraidClosure.mkR3 (1 / 8) (1 / 4) (1 / 2))
  | _ => closedBox3 (BraidClosure.mkR3 (-1 / 8) (-1 / 4) (-1 / 2))
           (BraidClosure.mkR3 (1 / 8) (-1 / 8) (1 / 2))


noncomputable def wtMerTorusProj (p : ℝ × ℝ) : Torus3 :=
  let xy := sqPerimParam (1 / 8) p.1
  torus3Proj (BraidClosure.mkR3 xy.1 xy.2 p.2)


noncomputable def wtP3MapU (σ₀ σ₂ : ℝ) (x : R3) : R3 :=
  let u₂ : ℝ :=
    if x 2 ≤ 0 then -(4 / 3 : ℝ) * (x 2 + 1 / 2)
    else (4 / 3 : ℝ) * (1 / 2 - x 2)
  BraidClosure.mkR3 (σ₀ * (8 * x 0)) (8 * x 1) (σ₂ * u₂)


def wtIsValidPAWaistBand2D (e_rim : R3 → Torus3) (f_band : ℝ × ℝ → ℝ × ℝ) : Prop :=
  Continuous f_band ∧
  (∃ ε_m : ℤ, (ε_m = 1 ∨ ε_m = -1) ∧
    ∀ θ s : ℝ, f_band (θ + 1, s) = ((f_band (θ, s)).1 + (ε_m : ℝ), (f_band (θ, s)).2)) ∧
  Set.InjOn (fun p : ℝ × ℝ => ((QuotientAddGroup.mk (f_band p).1, QuotientAddGroup.mk (f_band p).2) : wtTorus2))
    (Set.Ico (0 : ℝ) 1 ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)) ∧
  (∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
    let xy := sqPerimParam 1 (8 * θ)
    wtMerTorusProj (f_band (θ, s)) = e_rim (BraidClosure.mkR3 xy.1 xy.2 s)) ∧
  (∃ bTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
    (∀ T ∈ bTris, 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1)) ∧
    (∀ i j : Fin bTris.length, i ≠ j →
      Disjoint (interior (triHull2D bTris[i])) (interior (triHull2D bTris[j]))) ∧
    (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)) =
      {p : ℝ × ℝ | ∃ T ∈ bTris, p ∈ triHull2D T} ∧
    (∀ T ∈ bTris, ∃ A : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ), Set.EqOn f_band A (triHull2D T)))

def ctr_TouchingTriDichotomy (C₂ C₂_rim C₂_sub : List (ℝ × ℝ))
    (T₀ : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) : Prop :=
  let B_col2 : Set (ℝ × ℝ) := jordanDisk2D C₂_rim \ jordanInt2D C₂
  (∀ Δ ∈ T₀, Disjoint (triInt2D Δ) (polyEdgeSet2D C₂)) ∧
  (∀ Δ ∈ T₀, ∃ v ∈ tri2Verts Δ, v ∉ polyEdgeSet2D C₂) ∧
  (∀ Δ ∈ T₀, (∃ p ∈ tri2Verts Δ, p ∈ polyEdgeSet2D C₂) →
    (∃ (j : Fin C₂_sub.length) (v₁ v₂ : ℝ × ℝ),
      v₁ ∈ B_col2 \ polyEdgeSet2D C₂ ∧
      v₂ ∈ B_col2 \ polyEdgeSet2D C₂ ∧
      v₁ ≠ v₂ ∧
      tri2Verts Δ = {C₂_sub[j.val]'j.isLt, v₁, v₂} ∧
      0 < det2D (v₁ - C₂_sub[j.val]'j.isLt) (v₂ - C₂_sub[j.val]'j.isLt)) ∨
    (∃ (j : Fin C₂_sub.length) (v : ℝ × ℝ),
      let u₀ := C₂_sub[j.val]'j.isLt
      let u₁ := C₂_sub[(j.val + 1) % C₂_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))
      v ∈ B_col2 \ polyEdgeSet2D C₂ ∧
      tri2Verts Δ = {u₀, u₁, v} ∧
      0 < det2D (v - u₀) (u₁ - u₀)))


def ctr_OrientedRingData (C₂ C₂_rim C₂_sub : List (ℝ × ℝ))
    (T₀ : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
    (M₀ : ℕ)
    (idx_base : Fin M₀ → Fin C₂_sub.length)
    (first_ring last_ring : Fin C₂_sub.length → Fin M₀)
    (u_base v_out : Fin M₀ → ℝ × ℝ)
    (Δ_ring : Fin M₀ → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) : Prop :=
  let B_col2 : Set (ℝ × ℝ) := jordanDisk2D C₂_rim \ jordanInt2D C₂
  3 ≤ M₀ ∧
  Monotone (fun k : Fin M₀ => (idx_base k).val) ∧
  (∀ j : Fin C₂_sub.length,
    (first_ring j).val ≤ (last_ring j).val ∧
    (∀ k : Fin M₀, idx_base k = j ↔
      (first_ring j).val ≤ k.val ∧ k.val ≤ (last_ring j).val)) ∧
  (∀ h0 : 0 < C₂_sub.length, (first_ring ⟨0, h0⟩).val = 0) ∧
  (∀ (j : Fin C₂_sub.length) (hj1 : j.val + 1 < C₂_sub.length),
    (last_ring j).val + 1 = (first_ring ⟨j.val + 1, hj1⟩).val) ∧
  (∀ hL : 0 < C₂_sub.length,
    (last_ring ⟨C₂_sub.length - 1, Nat.sub_lt hL Nat.zero_lt_one⟩).val + 1 = M₀) ∧
  Function.Injective Δ_ring ∧
  (∀ k : Fin M₀,
    u_base k = C₂_sub[(idx_base k).val]'(idx_base k).isLt ∧
    v_out k ∈ B_col2 \ polyEdgeSet2D C₂ ∧
    Δ_ring k ∈ T₀ ∧
    let km1 : Fin M₀ := ⟨(k.val + M₀ - 1) % M₀, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
    let kp1 : Fin M₀ := ⟨(k.val + 1) % M₀, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
    ({u_base k, v_out k} : Set (ℝ × ℝ)) ⊆ tri2Verts (Δ_ring km1) ∧
    ({u_base k, v_out k} : Set (ℝ × ℝ)) ⊆ tri2Verts (Δ_ring k) ∧
    ((u_base k = u_base kp1 ∧ v_out k ≠ v_out kp1 ∧
        tri2Verts (Δ_ring k) = {u_base k, v_out k, v_out kp1} ∧
        0 < det2D (v_out k - u_base k) (v_out kp1 - u_base k)) ∨
     (v_out k = v_out kp1 ∧ u_base k ≠ u_base kp1 ∧
        (idx_base kp1).val = ((idx_base k).val + 1) % C₂_sub.length ∧
        tri2Verts (Δ_ring k) = {u_base k, u_base kp1, v_out k} ∧
        0 < det2D (v_out k - u_base k) (u_base kp1 - u_base k)))) ∧
  (∀ Δ ∈ T₀, (∃ p ∈ tri2Verts Δ, p ∈ polyEdgeSet2D C₂) ↔ ∃ k : Fin M₀, Δ = Δ_ring k)

noncomputable def zhpewApplyOri (useRefl : Bool) (p : ℝ × ℝ) : ℝ × ℝ :=
  if useRefl then (p.1, -p.2) else p


def ZHPEWCommonTriRefinementProp : Prop :=
  ∀ (K : Set (ℝ × ℝ))
    (tris₁ tris₂ : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
    tris₁ ≠ [] →
    (∀ T ∈ tris₁, 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1)) →
    List.Pairwise (fun T₁ T₂ => Disjoint (triInt2D T₁) (triInt2D T₂)) tris₁ →
    (⋃ T ∈ tris₁, triHull2D T) = K →
    (∀ U ∈ tris₂, 0 < det2D (U.2.1 - U.1) (U.2.2 - U.1)) →
    List.Pairwise (fun U₁ U₂ => Disjoint (triInt2D U₁) (triInt2D U₂)) tris₂ →
    (⋃ U ∈ tris₂, triHull2D U) = K →
    let refTris := tris₁.flatMap (fun T => tris₂.flatMap (fun U => clipTriPair2D T U))
    refTris ≠ [] ∧
    (⋃ τ ∈ refTris, triHull2D τ) = K ∧
    (∀ τ ∈ refTris, 0 < det2D (τ.2.1 - τ.1) (τ.2.2 - τ.1)) ∧
    List.Pairwise (fun τ₁ τ₂ => Disjoint (triInt2D τ₁) (triInt2D τ₂)) refTris ∧
    (∀ τ ∈ refTris,
      (∃ T ∈ tris₁, triHull2D τ ⊆ triHull2D T) ∧
      (∃ U ∈ tris₂, triHull2D τ ⊆ triHull2D U))

noncomputable abbrev zhChordBisectMan {N_base : ℕ} (K : ZHLoopMan3 N_base) (a₀ b₀ : Fin K.n) :
    ZHLoopMan3 N_base where
  n := K.n + 1
  starPos := fun v' =>
    let pc := Fin.lastCases a₀ id v'
    Fin.snoc (K.starPos pc) ((1 / 2 : ℝ) • (K.starPos pc a₀ + K.starPos pc b₀))
  baseVert := Fin.snoc K.baseVert ((1 / 2 : ℝ) • (K.baseVert a₀ + K.baseVert b₀))
  tets := K.tets.flatMap (chordBisectTet a₀ b₀)
  oldBdry := K.oldBdry.flatMap (chordBisectFace a₀ b₀)


noncomputable def zhBadChordEdges {N_base m : ℕ} (K : ZHLoopMan3 N_base)
    (f : GridVert m → Fin K.n) : Finset (Finset (Fin K.n)) :=
  letI := Classical.propDecidable
  (Finset.univ : Finset (Finset (Fin K.n))).filter (fun e =>
    e.card = 2 ∧
    (∃ t ∈ K.tets, e ⊆ tetFinset t) ∧
    (∀ x ∈ e, ∃ u : GridVert m, f u = x) ∧
    (∀ x ∈ e, ∀ y ∈ e, x ≠ y → ¬ IsGridEdge f x y))

noncomputable def reflectZPolyCell (H : PolyCell3) : PolyCell3 :=
  H.map (fun p => (reflectZ p.1, p.2))


noncomputable def subdivPoly2D (Q : List (ℝ × ℝ)) (subPts : ℕ → List ℝ) :
    List (ℝ × ℝ) :=
  (List.finRange Q.length).flatMap (fun m =>
    let q₀ := Q[m.val]'m.isLt
    let q₁ := Q[(m.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt))
    ((0 : ℝ) :: subPts m.val).map (fun α => (1 - α) • q₀ + α • q₁))


def IsPairedPolyWitness (P₁ P₂ : List (ℝ × ℝ))
    (σ₂ : ℤ) (centStart : ℕ) (intDom intTgt : List (ℝ × ℝ))
    (idxTris : List (ℕ × ℕ × ℕ)) (φ φ_inv : ℝ × ℝ → ℝ × ℝ) : Prop :=
  let R := intDom.length
  let M := P₁.length
  let domTris := idxTris.map (evalIdxTri2D intDom P₁)
  let tgtTris := idxTris.map (evalIdxTri2D intTgt P₂)
  (σ₂ = 1 ∨ σ₂ = -1) ∧
  centStart < R ∧
  intTgt.length = R ∧
  idxTris ≠ [] ∧
  idxTris.Nodup ∧
  (∀ t ∈ idxTris,
    centStart ≤ t.1 ∧ t.1 < R ∧
    (t.2.1 < centStart ∨ (R ≤ t.2.1 ∧ t.2.1 < R + M)) ∧
    (t.2.2 < centStart ∨ (R ≤ t.2.2 ∧ t.2.2 < R + M)) ∧
    t.2.1 ≠ t.2.2) ∧
  IsConforming2DTriList domTris ∧
  (∀ u ∈ tgtTris, 0 < (σ₂ : ℝ) * det2D (u.2.1 - u.1) (u.2.2 - u.1)) ∧
  List.Pairwise (fun u₁ u₂ => Disjoint (triInt2D u₁) (triInt2D u₂)) tgtTris ∧
  (∀ t₁ ∈ idxTris, ∀ t₂ ∈ idxTris,
    triHull2D (evalIdxTri2D intDom P₁ t₁) ∩ triHull2D (evalIdxTri2D intDom P₁ t₂) =
      convexHull ℝ ((evalIdxVert2D intDom P₁) ''
        (({t₁.1, t₁.2.1, t₁.2.2} : Set ℕ) ∩ {t₂.1, t₂.2.1, t₂.2.2})) ∧
    triHull2D (evalIdxTri2D intTgt P₂ t₁) ∩ triHull2D (evalIdxTri2D intTgt P₂ t₂) =
      convexHull ℝ ((evalIdxVert2D intTgt P₂) ''
        (({t₁.1, t₁.2.1, t₁.2.2} : Set ℕ) ∩ {t₂.1, t₂.2.1, t₂.2.2}))) ∧
  Function.Injective (fun i : Fin (R + M) => evalIdxVert2D intDom P₁ i.val) ∧
  Function.Injective (fun i : Fin (R + M) => evalIdxVert2D intTgt P₂ i.val) ∧
  (⋃ d ∈ domTris, triHull2D d) = jordanDisk2D P₁ ∧
  (⋃ u ∈ tgtTris, triHull2D u) = jordanDisk2D P₂ ∧
  (∀ k : Fin M,
    (∃! c : ℕ, (c, R + k.val, R + (k.val + 1) % M) ∈ idxTris) ∧
    ∀ c : ℕ, (c, R + (k.val + 1) % M, R + k.val) ∉ idxTris) ∧
  (∀ c u v : ℕ, (c, u, v) ∈ idxTris →
    (¬ ∃ k : Fin M, u = R + k.val ∧ v = R + (k.val + 1) % M) →
    ∃! c' : ℕ, (c', v, u) ∈ idxTris) ∧
  (∀ w : ℕ, w < centStart →
    ∃ (fanV fanC : List ℕ) (hlen : fanV.length = fanC.length),
      3 ≤ fanC.length ∧ fanV.Nodup ∧ fanC.Nodup ∧
      ∀ c a b : ℕ, ((c, a, b) ∈ idxTris ∧ (a = w ∨ b = w)) ↔
        ∃ j : Fin fanC.length,
          let x := fanV[j.val]'(Nat.lt_of_lt_of_eq j.isLt hlen.symm)
          let y := fanV[(j.val + 1) % fanC.length]'(Nat.lt_of_lt_of_eq
            (Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) hlen.symm)
          let cj := fanC[j.val]'j.isLt
          (c = cj ∧ a = w ∧ b = x) ∨ (c = cj ∧ a = y ∧ b = w)) ∧
  (∀ k : Fin M,
    ∃ (fanV fanC : List ℕ) (hlen : fanV.length = fanC.length + 1),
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
          (c = cj ∧ a = R + k.val ∧ b = x) ∨ (c = cj ∧ a = y ∧ b = R + k.val)) ∧
  ContinuousOn φ (jordanDisk2D P₁) ∧
  ContinuousOn φ_inv (jordanDisk2D P₂) ∧
  Set.MapsTo φ (jordanDisk2D P₁) (jordanDisk2D P₂) ∧
  Set.MapsTo φ_inv (jordanDisk2D P₂) (jordanDisk2D P₁) ∧
  (∀ p ∈ jordanDisk2D P₁, φ_inv (φ p) = p) ∧
  (∀ q ∈ jordanDisk2D P₂, φ (φ_inv q) = q) ∧
  (∀ t ∈ idxTris,
    let d := evalIdxTri2D intDom P₁ t
    let u := evalIdxTri2D intTgt P₂ t
    ∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
      φ (α • d.1 + β • d.2.1 + γ • d.2.2) = α • u.1 + β • u.2.1 + γ • u.2.2) ∧
  (∀ k : Fin M, ∀ α ∈ Set.Icc (0 : ℝ) 1,
    φ ((1 - α) • (P₁[k.val]'k.isLt) +
        α • (P₁[(k.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))) =
      (1 - α) • (P₂.getD k.val (0, 0)) + α • (P₂.getD ((k.val + 1) % M) (0, 0)))


noncomputable def starMidPt2D (intV bdryV : List (ℝ × ℝ)) (c u : ℕ) : ℝ × ℝ :=
  (2 / 3 : ℝ) • evalIdxVert2D intV bdryV u + (1 / 3 : ℝ) • evalIdxVert2D intV bdryV c


noncomputable def starEdgeThird2D (intV bdryV : List (ℝ × ℝ))
    (M_s : ℕ) (firstIdx lastIdx : Fin bdryV.length → Fin M_s)
    (vMove : Fin M_s → ℝ × ℝ) (s : ℝ) (u v : ℕ) : ℝ × ℝ :=
  let R := intV.length
  let M₀ := bdryV.length
  if hM : 0 < M₀ then
    if hu : R ≤ u ∧ u < R + M₀ then
      if hv : R ≤ v ∧ v < R + M₀ then
        let ku : Fin M₀ := ⟨u - R, by omega⟩
        let kv : Fin M₀ := ⟨v - R, by omega⟩
        if (ku.val + 1) % M₀ = kv.val then
          let q₀ := bdryV.getD ku.val (0, 0) + s • vMove (lastIdx ku)
          let q₁ := bdryV.getD kv.val (0, 0) + s • vMove (firstIdx kv)
          (2 / 3 : ℝ) • q₀ + (1 / 3 : ℝ) • q₁
        else if (kv.val + 1) % M₀ = ku.val then
          let q₀ := bdryV.getD ku.val (0, 0) + s • vMove (firstIdx ku)
          let q₁ := bdryV.getD kv.val (0, 0) + s • vMove (lastIdx kv)
          (2 / 3 : ℝ) • q₀ + (1 / 3 : ℝ) • q₁
        else
          (2 / 3 : ℝ) • evalIdxVert2D intV bdryV u + (1 / 3 : ℝ) • evalIdxVert2D intV bdryV v
      else
        (2 / 3 : ℝ) • evalIdxVert2D intV bdryV u + (1 / 3 : ℝ) • evalIdxVert2D intV bdryV v
    else
      (2 / 3 : ℝ) • evalIdxVert2D intV bdryV u + (1 / 3 : ℝ) • evalIdxVert2D intV bdryV v
  else (0, 0)


noncomputable def wedgeStarPocket2D (intV bdryV : List (ℝ × ℝ))
    (M_s : ℕ) (firstIdx lastIdx : Fin bdryV.length → Fin M_s)
    (vMove : Fin M_s → ℝ × ℝ) (fanV fanC : List ℕ)
    (k : Fin bdryV.length) (s : ℝ) : List (ℝ × ℝ) :=
  let R := intV.length
  let basePt := bdryV.getD k.val (0, 0)
  let wedgePts := ((List.finRange M_s).filter (fun m =>
    decide ((firstIdx k).val ≤ m.val ∧ m.val ≤ (lastIdx k).val))).map
      (fun m => basePt + s • vMove m)
  let linkHead := [starEdgeThird2D intV bdryV M_s firstIdx lastIdx vMove s
    (R + k.val) (fanV.getD 0 0)]
  let linkTail := (List.finRange fanC.length).flatMap (fun j =>
    [starMidPt2D intV bdryV (fanC[j.val]'j.isLt) (R + k.val),
     starEdgeThird2D intV bdryV M_s firstIdx lastIdx vMove s
       (R + k.val) (fanV.getD (j.val + 1) 0)])
  wedgePts ++ linkHead ++ linkTail

noncomputable def zhrc_orientFlagTri {N_base : ℕ} (K₁ : ZHLoopMan3 N_base) (u : Fin K₁.n)
    (b₁ b₂ b₃ : Fin K₁.n → ℝ) : (Fin K₁.n → ℝ) × (Fin K₁.n → ℝ) × (Fin K₁.n → ℝ) :=
  letI := Classical.propDecidable
  if 0 < det3Vec (K₁.starGeom u b₁ - K₁.starPos u u)
                 (K₁.starGeom u b₂ - K₁.starPos u u)
                 (K₁.starGeom u b₃ - K₁.starPos u u) then
    (b₁, b₂, b₃)
  else
    (b₁, b₃, b₂)


noncomputable def zhrc_buildResFlags {N_base : ℕ} (K₁ : ZHLoopMan3 N_base)
    (DVerts : Finset (Fin K₁.n))
    (sideOfTet : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Bool)
    (u : Fin K₁.n) (b : Bool) : List (ZHResFlagItem K₁) :=
  if u ∈ DVerts then
    let lkB := K₁.tets.filter (fun t => decide (u ∈ tetFinset t) && (sideOfTet t == b))
    lkB.flatMap (fun t₁ =>
      ((List.finRange K₁.n).filter (fun w =>
        decide (w ∈ tetFinset t₁ ∧ w ≠ u ∧ w ∉ DVerts))).flatMap (fun w =>
        ((List.finRange K₁.n).filter (fun x =>
          decide (x ∈ tetFinset t₁ ∧ x ≠ u ∧ x ≠ w))).map (fun x =>
          let s₂ : Finset (Fin K₁.n) := {u, w, x}
          let b₁ := simpBarycenter K₁.n {u, w}
          let b₂ := simpBarycenter K₁.n s₂
          let b₃ := simpBarycenter K₁.n (tetFinset t₁)
          (w, s₂, t₁, zhrc_orientFlagTri K₁ u b₁ b₂ b₃))))
  else []


def zhrc_buildBdryChain {n : ℕ} (u : Fin n) (vs : List (Fin n)) :
    List (Finset (Fin n) × Finset (Fin n)) :=
  (List.finRange (vs.length - 2)).flatMap (fun (m : Fin (vs.length - 2)) =>
    have hm : m.val < vs.length - 2 := m.isLt
    let v₀ := vs[m.val]'(by omega)
    let v₁ := vs[m.val + 1]'(by omega)
    let v₂ := vs[m.val + 2]'(by omega)
    let F_lo : Finset (Fin n) := {u, v₀, v₁}
    let e_mid : Finset (Fin n) := {u, v₁}
    let F_hi : Finset (Fin n) := {u, v₁, v₂}
    [(F_lo, e_mid), (e_mid, F_hi)])


def ZHRC_ValidBdryArcWalk {N_base : ℕ} (K₁ : ZHLoopMan3 N_base)
    (DVerts : Finset (Fin K₁.n))
    (sideOfTet : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Bool)
    (s_first s_last : Finset (Fin K₁.n))
    (u : Fin K₁.n) (b : Bool) (vs : List (Fin K₁.n)) : Prop :=
  3 ≤ vs.length ∧
  vs.Nodup ∧
  (∀ v ∈ vs, v ≠ u) ∧
  (∀ h0 : 0 < vs.length, vs[0]'h0 ∈ DVerts) ∧
  (∀ hL : vs.length - 1 < vs.length, vs[vs.length - 1]'hL ∈ DVerts) ∧
  (∀ m : ℕ, ∀ hm : m + 1 < vs.length, 0 < m → vs[m]'(by omega) ∉ DVerts) ∧
  (∀ h1 : 1 < vs.length,
    ({u, vs[0]'(by omega), vs[1]'h1} : Finset (Fin K₁.n)) = s_last ∧
    ({u, vs[vs.length - 2]'(by omega), vs[vs.length - 1]'(by omega)} : Finset (Fin K₁.n)) = s_first) ∧
  (∀ r : ℕ, ∀ hr : r + 1 < vs.length,
    let F_r : Finset (Fin K₁.n) := {u, vs[r]'(by omega), vs[r + 1]'hr}
    K₁.isBdryFace F_r ∧ ∃ t ∈ K₁.tets, sideOfTet t = b ∧ F_r ⊆ tetFinset t) ∧
  (∀ f : Finset (Fin K₁.n), ∀ t ∈ K₁.tets,
    K₁.isBdryFace f → u ∈ f → f ⊆ tetFinset t → sideOfTet t = b →
    ∃ r : ℕ, ∃ hr : r + 1 < vs.length,
      f = ({u, vs[r]'(by omega), vs[r + 1]'hr} : Finset (Fin K₁.n)))

noncomputable def kiosZPt (q : PKSTZ3) : R3 :=
  BraidClosure.mkR3 (q.1 : ℝ) (q.2.1 : ℝ) (q.2.2 : ℝ)


noncomputable def kiosHat (q : PKSTZ3) (y : R3) : ℝ :=
  max 0 (1 + min 0 (min (y 0 - (q.1 : ℝ)) (min (y 1 - (q.2.1 : ℝ)) (y 2 - (q.2.2 : ℝ)))) -
             max 0 (max (y 0 - (q.1 : ℝ)) (max (y 1 - (q.2.1 : ℝ)) (y 2 - (q.2.2 : ℝ)))))

def IsContigBlockIdx (L M : ℕ) (owner : Fin M → Fin L)
    (firstIdx lastIdx : Fin L → Fin M) : Prop :=
  Monotone (fun m : Fin M => (owner m).val) ∧
  (∀ k : Fin L,
    (firstIdx k).val ≤ (lastIdx k).val ∧
    (∀ m : Fin M, owner m = k ↔ (firstIdx k).val ≤ m.val ∧ m.val ≤ (lastIdx k).val)) ∧
  (∀ h0 : 0 < L, (firstIdx ⟨0, h0⟩).val = 0) ∧
  (∀ (k : Fin L) (hk1 : k.val + 1 < L),
    (lastIdx k).val + 1 = (firstIdx ⟨k.val + 1, hk1⟩).val) ∧
  (∀ hL : 0 < L,
    (lastIdx ⟨L - 1, Nat.sub_lt hL Nat.zero_lt_one⟩).val + 1 = M)


def HalfSlabWedgeSliceSpec (C₂ C₂_rim : List (ℝ × ℝ)) (ε₀ σ_side : ℝ) (Φ₂₁ : R3 → R3)
    (h_touch h_rim : ℝ) (M₀ : ℕ) (u_base v_out : Fin M₀ → ℝ × ℝ) (δ₀ : ℝ)
    (isPos : Bool) (ε_half B_near : ℝ)
    (K₀ Γ₀ : List (ℝ × ℝ))
    (M_s : ℕ) (owner : Fin M_s → Fin K₀.length)
    (firstIdx lastIdx : Fin K₀.length → Fin M_s)
    (Q_half G_half : ℝ → ℝ → Fin M_s → ℝ × ℝ)
    (vDom_half vTgt_half : ℝ → Fin M_s → ℝ × ℝ)
    (ν_half : ℝ → Fin K₀.length → ℝ) : Prop :=
  let B_col2 : Set (ℝ × ℝ) := jordanDisk2D C₂_rim \ jordanInt2D C₂
  let sgn : ℝ := if isPos then 1 else -1
  ε_half ∈ Set.Ioo (0 : ℝ) ε₀ ∧
  ε_half ≤ δ₀ / 5 ∧
  δ₀ + ε_half < min (h_touch / 4) (h_rim / 4) ∧
  0 < B_near ∧
  K₀.length ≤ M_s ∧
  IsContigBlockIdx K₀.length M_s owner firstIdx lastIdx ∧
  (∀ m : Fin M_s,
    ContinuousOn (fun p : ℝ × ℝ => G_half p.1 p.2 m)
      (Set.Icc 0 ε_half ×ˢ Set.Icc (δ₀ - ε_half) (δ₀ + ε_half))) ∧
  (∀ c ∈ Set.Icc (δ₀ - ε_half) (δ₀ + ε_half),
    let Γ_c : List (ℝ × ℝ) := List.ofFn (fun k : Fin M₀ =>
      let hv := σ_side * (Φ₂₁ (mkCubePt (v_out k) 0)) 2
      let qk := (1 - c / hv) • u_base k + (c / hv) • v_out k
      ((Φ₂₁ (mkCubePt qk 0)) 0, (Φ₂₁ (mkCubePt qk 0)) 1))
    ∀ m : Fin M_s, G_half 0 c m = Γ_c.getD (owner m).val (0, 0)) ∧
  (∀ τ ∈ Set.Icc (0 : ℝ) ε_half, ∀ c ∈ Set.Icc (δ₀ - ε_half) (δ₀ + ε_half),
    ∀ m : Fin M_s,
      let mp1 : Fin M_s := ⟨(m.val + 1) % M_s, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
      convexHull ℝ ({K₀[(owner m).val]'(owner m).isLt,
        K₀[(owner mp1).val]'(owner mp1).isLt, Q_half τ c mp1, Q_half τ c m} : Set (ℝ × ℝ)) ⊆
        B_col2 ∧
      ∀ α ∈ Set.Icc (0 : ℝ) 1,
        let q_α := (1 - α) • Q_half τ c m + α • Q_half τ c mp1
        let g_α := (1 - α) • G_half τ c m + α • G_half τ c mp1
        q_α ∈ B_col2 ∧ Φ₂₁ (mkCubePt q_α (sgn * τ)) = mkCubePt g_α (σ_side * c)) ∧
  (∀ τ ∈ Set.Ioc (0 : ℝ) ε_half, ∀ c ∈ Set.Icc (δ₀ - ε_half) (δ₀ + ε_half),
    IsSimplePoly2D (List.ofFn (Q_half τ c)) ∧
    IsSimplePoly2D (List.ofFn (G_half τ c))) ∧
  (∀ τ ∈ Set.Icc (0 : ℝ) ε_half, ∀ c ∈ Set.Icc (δ₀ - ε_half) (δ₀ + ε_half),
    polyEdgeSet2D (List.ofFn (Q_half τ c)) =
      {q ∈ B_col2 | σ_side * (Φ₂₁ (mkCubePt q (sgn * τ))) 2 = c} ∧
    ∀ q ∈ B_col2,
      σ_side * (Φ₂₁ (mkCubePt q (sgn * τ))) 2 = c →
      ((Φ₂₁ (mkCubePt q (sgn * τ))) 0, (Φ₂₁ (mkCubePt q (sgn * τ))) 1) ∈
        polyEdgeSet2D (List.ofFn (G_half τ c))) ∧
  (∀ τ ∈ Set.Icc (0 : ℝ) ε_half, ∀ c ∈ Set.Icc (δ₀ - ε_half) (δ₀ + ε_half),
    ∀ q ∈ B_col2,
      σ_side * (Φ₂₁ (mkCubePt q (sgn * τ))) 2 < c →
      ∃ u₀ ∈ polyEdgeSet2D C₂, ∃ q_near ∈ B_col2,
        dist q_near u₀ ≤ B_near * τ ∧
        ∀ θ ∈ Set.Icc (0 : ℝ) 1,
          let q_θ := (1 - θ) • q + θ • q_near
          q_θ ∈ B_col2 ∧ σ_side * (Φ₂₁ (mkCubePt q_θ (sgn * τ))) 2 < c) ∧
  (∀ τ ∈ Set.Icc (0 : ℝ) ε_half, ∀ c ∈ Set.Icc (δ₀ - ε_half) (δ₀ + ε_half),
    ∀ q ∈ B_col2,
      σ_side * (Φ₂₁ (mkCubePt q (sgn * τ))) 2 = c →
      ∃ p_v ∈ B_col2,
        h_touch ≤ σ_side * (Φ₂₁ (mkCubePt p_v 0)) 2 ∧
        ∀ lam ∈ Set.Icc (0 : ℝ) 1,
          let y_lam := (1 - lam) • mkCubePt q (sgn * τ) + lam • mkCubePt p_v 0
          (y_lam 0, y_lam 1) ∈ B_col2 ∧
          σ_side * (Φ₂₁ y_lam) 2 = (1 - lam) * c + lam * (σ_side * (Φ₂₁ (mkCubePt p_v 0)) 2)) ∧
  (∀ μ : ℝ, (μ = 1 ∨ μ = -1) →
    (∀ τ ∈ Set.Icc (0 : ℝ) ε_half, ∀ m : Fin M_s,
      K₀[(owner m).val]'(owner m).isLt + τ • vDom_half μ m = Q_half τ (δ₀ + μ * τ) m ∧
      Γ₀.getD (owner m).val (0, 0) + τ • vTgt_half μ m = G_half τ (δ₀ + μ * τ) m) ∧
    (∀ k : Fin K₀.length,
      let kp1 : Fin K₀.length := ⟨(k.val + 1) % K₀.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
      let m₀ := lastIdx k
      let m₁ := firstIdx kp1
      vDom_half μ m₁ - vDom_half μ m₀ =
        (ν_half μ k) • (K₀[kp1.val]'kp1.isLt - K₀[k.val]'k.isLt) ∧
      vTgt_half μ m₁ - vTgt_half μ m₀ =
        (ν_half μ k) • (Γ₀.getD kp1.val (0, 0) - Γ₀.getD k.val (0, 0))))

noncomputable def zhcpsStarLin {N_base : ℕ} (K₁ : ZHLoopMan3 N_base) (u : Fin K₁.n) :
    (Fin K₁.n → ℝ) →ₗ[ℝ] R3 where
  toFun := K₁.starGeom u
  map_add' := fun x y => by
    simp only [ZHLoopMan3.starGeom, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' := fun r x => by
    simp only [ZHLoopMan3.starGeom, Pi.smul_apply, smul_eq_mul, mul_smul,
      RingHom.id_apply, Finset.smul_sum]


noncomputable def zhcpsStarAff {N_base : ℕ} (K₁ : ZHLoopMan3 N_base) (u : Fin K₁.n) :
    (Fin K₁.n → ℝ) →ᵃ[ℝ] R3 :=
  (zhcpsStarLin K₁ u).toAffineMap +
    AffineMap.const ℝ (Fin K₁.n → ℝ) (- K₁.starPos u u)


noncomputable def zhcpsPlaneEval {n : ℕ} (Φ : (Fin n → ℝ) →ᵃ[ℝ] R3) (n_pl : R3)
    (z : Fin n → ℝ) : ℝ :=
  inner ℝ n_pl (Φ z)


noncomputable def zhcpsEdgeZeroPt {n : ℕ} (Φ : (Fin n → ℝ) →ᵃ[ℝ] R3) (n_pl : R3)
    (x y : Fin n → ℝ) : (Fin n → ℝ) :=
  let lx := zhcpsPlaneEval Φ n_pl x
  let ly := zhcpsPlaneEval Φ n_pl y
  ((-ly) / (lx - ly)) • x + (lx / (lx - ly)) • y


def zhcpsRotFlagTri {α : Type*} (T : α × α × α) : α × α × α :=
  (T.2.1, T.2.2, T.1)


noncomputable def zhcpsCutCase1Head {n : ℕ} (Φ : (Fin n → ℝ) →ᵃ[ℝ] R3) (n_pl : R3)
    (T : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)) :
    List ((Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)) :=
  let p := zhcpsEdgeZeroPt Φ n_pl T.2.1 T.2.2
  [(T.1, T.2.1, p), (T.1, p, T.2.2)]


noncomputable def zhcpsCutCase2Head {n : ℕ} (Φ : (Fin n → ℝ) →ᵃ[ℝ] R3) (n_pl : R3)
    (T : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)) :
    List ((Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)) :=
  let pab := zhcpsEdgeZeroPt Φ n_pl T.1 T.2.1
  let pac := zhcpsEdgeZeroPt Φ n_pl T.1 T.2.2
  [(T.1, pab, pac), (pab, T.2.1, T.2.2), (pab, T.2.2, pac)]


open Classical in
noncomputable def zhcpsSplitFlagSingle {n : ℕ} (Φ : (Fin n → ℝ) →ᵃ[ℝ] R3) (n_pl : R3)
    (T : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)) :
    List ((Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)) :=
  let lA := zhcpsPlaneEval Φ n_pl T.1
  let lB := zhcpsPlaneEval Φ n_pl T.2.1
  let lC := zhcpsPlaneEval Φ n_pl T.2.2
  if (lA ≤ 0 ∧ lB ≤ 0 ∧ lC ≤ 0) ∨ (0 ≤ lA ∧ 0 ≤ lB ∧ 0 ≤ lC) then
    [T]
  else if lA = 0 then
    zhcpsCutCase1Head Φ n_pl T
  else if lB = 0 then
    zhcpsCutCase1Head Φ n_pl (zhcpsRotFlagTri T)
  else if lC = 0 then
    zhcpsCutCase1Head Φ n_pl (zhcpsRotFlagTri (zhcpsRotFlagTri T))
  else if (0 < lB ∧ 0 < lC) ∨ (lB < 0 ∧ lC < 0) then
    zhcpsCutCase2Head Φ n_pl T
  else if (0 < lC ∧ 0 < lA) ∨ (lC < 0 ∧ lA < 0) then
    zhcpsCutCase2Head Φ n_pl (zhcpsRotFlagTri T)
  else
    zhcpsCutCase2Head Φ n_pl (zhcpsRotFlagTri (zhcpsRotFlagTri T))


open Classical in
noncomputable def zhcpsRefineAux {n : ℕ} (Φ : (Fin n → ℝ) →ᵃ[ℝ] R3) (n_pl : R3)
    (a b : Fin n → ℝ) : List ℝ → List ℝ
  | [] => []
  | [t₀] =>
      let w₀ := (1 - t₀) • a + t₀ • b
      let w₁ := b
      let l₀ := zhcpsPlaneEval Φ n_pl w₀
      let l₁ := zhcpsPlaneEval Φ n_pl w₁
      if (l₀ < 0 ∧ 0 < l₁) ∨ (0 < l₀ ∧ l₁ < 0) then
        let lam := l₀ / (l₀ - l₁)
        [t₀, (1 - lam) * t₀ + lam * 1]
      else
        [t₀]
  | t₀ :: t₁ :: rest =>
      let w₀ := (1 - t₀) • a + t₀ • b
      let w₁ := (1 - t₁) • a + t₁ • b
      let l₀ := zhcpsPlaneEval Φ n_pl w₀
      let l₁ := zhcpsPlaneEval Φ n_pl w₁
      let head :=
        if (l₀ < 0 ∧ 0 < l₁) ∨ (0 < l₀ ∧ l₁ < 0) then
          let lam := l₀ / (l₀ - l₁)
          [t₀, (1 - lam) * t₀ + lam * t₁]
        else
          [t₀]
      head ++ zhcpsRefineAux Φ n_pl a b (t₁ :: rest)


noncomputable def zhcpsSegPairs {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a b : E) : List ℝ → List (E × E)
  | [] => []
  | [t₀] => [((1 - t₀) • a + t₀ • b, b)]
  | t₀ :: t₁ :: rest =>
      [((1 - t₀) • a + t₀ • b, (1 - t₁) • a + t₁ • b)] ++
        zhcpsSegPairs a b (t₁ :: rest)


open Classical in
noncomputable def zhcpsSplitSegPair {n : ℕ} (Φ : (Fin n → ℝ) →ᵃ[ℝ] R3) (n_pl : R3)
    (p : (Fin n → ℝ) × (Fin n → ℝ)) : List ((Fin n → ℝ) × (Fin n → ℝ)) :=
  let l₀ := zhcpsPlaneEval Φ n_pl p.1
  let l₁ := zhcpsPlaneEval Φ n_pl p.2
  if (l₀ < 0 ∧ 0 < l₁) ∨ (0 < l₀ ∧ l₁ < 0) then
    let z := zhcpsEdgeZeroPt Φ n_pl p.1 p.2
    [(p.1, z), (z, p.2)]
  else
    [p]


noncomputable def zhcpsFlatBdryVerts {E : Type*} [AddCommGroup E] [Module ℝ E]
    (V₀ : List E) (alphas : List (List ℝ)) : List E :=
  (List.finRange V₀.length).flatMap (fun j =>
    zhSubdivSegPts (V₀[j.val]'j.isLt)
      (V₀[(j.val + 1) % V₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))
      (alphas.getD j.val [0]))


noncomputable def zhcpsFlatBdryPairs {E : Type*} [AddCommGroup E] [Module ℝ E]
    (V₀ : List E) (alphas : List (List ℝ)) : List (E × E) :=
  (List.finRange V₀.length).flatMap (fun j =>
    zhcpsSegPairs (V₀[j.val]'j.isLt)
      (V₀[(j.val + 1) % V₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))
      (alphas.getD j.val [0]))


def ZHCPSMeshState {n : ℕ} (Φ : (Fin n → ℝ) →ᵃ[ℝ] R3)
    (T_orig : List ((Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)))
    (V₀ : List (Fin n → ℝ))
    (prevPlanes : List R3)
    (L : List ((Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)))
    (alphas : List (List ℝ)) : Prop :=
  let B := zhcpsFlatBdryPairs V₀ alphas
  L ≠ [] ∧
  alphas.length = V₀.length ∧
  (∀ ts ∈ alphas,
    ts ≠ [] ∧
    (∀ h0 : 0 < ts.length, ts[0]'h0 = 0) ∧
    (∀ m : ℕ, ∀ hm : m + 1 < ts.length, ts[m]'(Nat.lt_of_succ_lt hm) < ts[m + 1]'hm) ∧
    (∀ t ∈ ts, 0 ≤ t ∧ t < 1)) ∧
  (⋃ S ∈ L, zhFlagTriHull S) = (⋃ T₀ ∈ T_orig, zhFlagTriHull T₀) ∧
  (∀ S ∈ L,
    (∃ T₀ ∈ T_orig, zhFlagTriHull S ⊆ zhFlagTriHull T₀) ∧
    0 < det3Vec (Φ S.1) (Φ S.2.1) (Φ S.2.2) ∧
    (∀ n_pl ∈ prevPlanes,
      (∀ z ∈ zhFlagTriHull S, zhcpsPlaneEval Φ n_pl z ≤ 0) ∨
      (∀ z ∈ zhFlagTriHull S, 0 ≤ zhcpsPlaneEval Φ n_pl z))) ∧
  (∀ i j : Fin L.length,
    let S₁ := L[i.val]'i.isLt
    let S₂ := L[j.val]'j.isLt
    zhFlagTriHull S₁ ∩ zhFlagTriHull S₂ =
      convexHull ℝ (zhFlagTriVerts S₁ ∩ zhFlagTriVerts S₂) ∧
    (i ≠ j → zhFlagTriVerts S₁ ≠ zhFlagTriVerts S₂)) ∧
  (∀ k₁ k₂ : Fin B.length, k₁ ≠ k₂ →
    ({(B[k₁.val]'k₁.isLt).1, (B[k₁.val]'k₁.isLt).2} : Set (Fin n → ℝ)) ≠
      {(B[k₂.val]'k₂.isLt).1, (B[k₂.val]'k₂.isLt).2}) ∧
  (∀ k : Fin B.length,
    let e := B[k.val]'k.isLt
    e.1 ≠ e.2 ∧
    ∃! idx : Fin L.length, zhFlagHasUndirEdge (L[idx.val]'idx.isLt) e.1 e.2) ∧
  (∀ idx : Fin L.length, ∀ x y : Fin n → ℝ,
    x ≠ y →
    zhFlagHasUndirEdge (L[idx.val]'idx.isLt) x y →
    (¬ ∃ k : Fin B.length,
      ({x, y} : Set (Fin n → ℝ)) = {(B[k.val]'k.isLt).1, (B[k.val]'k.isLt).2}) →
    ∃! idx₂ : Fin L.length,
      idx₂ ≠ idx ∧ zhFlagHasUndirEdge (L[idx₂.val]'idx₂.isLt) x y)


noncomputable def zhcpsSliceAllPlanes {n : ℕ} (Φ : (Fin n → ℝ) →ᵃ[ℝ] R3)
    (V₀ : List (Fin n → ℝ))
    (L₀ : List ((Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)))
    (alphas₀ : List (List ℝ)) :
    List R3 →
    List ((Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)) × List (List ℝ)
  | [] => (L₀, alphas₀)
  | n_pl :: rest =>
      let st := zhcpsSliceAllPlanes Φ V₀ L₀ alphas₀ rest
      (st.1.flatMap (zhcpsSplitFlagSingle Φ n_pl),
       (List.finRange V₀.length).map (fun j =>
         zhcpsRefineAux Φ n_pl (V₀[j.val]'j.isLt)
           (V₀[(j.val + 1) % V₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))
           (st.2.getD j.val [0])))


noncomputable def zhcpsBaryLin2D {n : ℕ}
    (P : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))
    (S : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)) :
    (ℝ × ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun x :=
    let D := det2D (P.2.1 - P.1) (P.2.2 - P.1)
    (det2D x (P.2.2 - P.1) / D) • (S.2.1 - S.1) +
    (det2D (P.2.1 - P.1) x / D) • (S.2.2 - S.1)
  map_add' x y := by
    ext i
    dsimp only
    simp only [det2D, Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  map_smul' r x := by
    ext i
    dsimp only
    simp only [det2D, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply,
      Pi.add_apply, Pi.smul_apply]
    ring


noncomputable def zhcpsBaryAff2D {n : ℕ}
    (P : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))
    (S : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)) :
    (ℝ × ℝ) →ᵃ[ℝ] (Fin n → ℝ) :=
  let c₀ : Fin n → ℝ := S.1 - zhcpsBaryLin2D P S P.1
  (zhcpsBaryLin2D P S).toAffineMap + AffineMap.const ℝ (ℝ × ℝ) c₀


open Classical in
noncomputable def zhcpsEvalChartInv {n : ℕ} :
    List (((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) × ((Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ))) →
    (ℝ × ℝ) → (Fin n → ℝ)
  | [], _ => 0
  | (P, S) :: rest, x =>
      if x ∈ triHull2D P then zhcpsBaryAff2D P S x else zhcpsEvalChartInv rest x

def zhvlp_linkCarrier {N_base : ℕ} (K₁ : ZHLoopMan3 N_base) (u : Fin K₁.n) :
    Set (Fin K₁.n → ℝ) :=
  {w : Fin K₁.n → ℝ | ∃ t₁ ∈ K₁.tets,
    u ∈ tetFinset t₁ ∧ w ∈ simplexCarrier K₁.n (tetFinset t₁ \ {u})}


noncomputable def zhvlp_theta {N_base : ℕ} (K₁ : ZHLoopMan3 N_base) (u : Fin K₁.n)
    (ρ : ℝ) (w : Fin K₁.n → ℝ) : R3 :=
  cubeSphereProj ρ (K₁.starGeom u w - K₁.starPos u u)


def zhvlp_loopCarrier (n : ℕ) (L : List (Fin n)) : Set (Fin n → ℝ) :=
  {w : Fin n → ℝ | ∃ k : Fin L.length,
    w ∈ simplexCarrier n
      ({L[k.val]'k.isLt,
        L[(k.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
        Finset (Fin n))}

def zhBisectAnchor {n : ℕ} (a : Fin n) (u : Fin (n + 1)) : Fin n :=
  Fin.lastCases a id u


noncomputable def zhStellarBisectStarPos {N_base : ℕ} (K : ZHLoopMan3 N_base)
    (a b : Fin K.n) (lam : ℝ) (u : Fin (K.n + 1)) : Fin (K.n + 1) → R3 :=
  let v₀ : Fin K.n := zhBisectAnchor a u
  Fin.lastCases (lam • K.starPos v₀ a + (1 - lam) • K.starPos v₀ b) (K.starPos v₀)


noncomputable def zhStellarBisectBaseVert {N_base : ℕ} (K : ZHLoopMan3 N_base)
    (a b : Fin K.n) (lam : ℝ) : Fin (K.n + 1) → (Fin N_base → ℝ) :=
  Fin.lastCases (lam • K.baseVert a + (1 - lam) • K.baseVert b) K.baseVert


noncomputable abbrev zhStellarBisectMan {N_base : ℕ} (K : ZHLoopMan3 N_base)
    (a b : Fin K.n) (lam : ℝ) : ZHLoopMan3 N_base where
  n := K.n + 1
  starPos := zhStellarBisectStarPos K a b lam
  baseVert := zhStellarBisectBaseVert K a b lam
  tets := K.tets.flatMap (stellarBisectEmitTet a b)
  oldBdry := []


noncomputable def zhStellarBisectIncl {N_base : ℕ} (K : ZHLoopMan3 N_base)
    (a b : Fin K.n) (lam : ℝ) :
    (Fin (K.n + 1) → ℝ) →ₗ[ℝ] (Fin K.n → ℝ) where
  toFun := fun w i =>
    w i.castSucc + w (Fin.last K.n) * (if i = a then lam else if i = b then 1 - lam else 0)
  map_add' := fun w₁ w₂ => by
    funext i; simp only [Pi.add_apply]; ring
  map_smul' := fun r w => by
    funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring


noncomputable def zhStellarBisectInv {N_base : ℕ} (K : ZHLoopMan3 N_base)
    (a b : Fin K.n) (lam : ℝ)
    (z : Fin K.n → ℝ) : Fin (K.n + 1) → ℝ :=
  let theta : ℝ := max 0 (min (z a / lam) (z b / (1 - lam)))
  Fin.lastCases theta (fun i =>
    z i - (if i = a then lam else if i = b then 1 - lam else 0) * theta)

noncomputable def chsSubdivPoly2D (Q : List (ℝ × ℝ)) (ts : Fin Q.length → List ℝ) : List (ℝ × ℝ) :=
  (List.finRange Q.length).flatMap (fun i =>
    let a := Q[i.val]'i.isLt
    let b := Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
    (ts i).map (fun t => (1 - t) • a + t • b))


noncomputable def chsEdgeSubdivParams (planes : List (R3 × ℝ)) (Q : List (ℝ × ℝ))
    (i : Fin Q.length) : List ℝ :=
  let a := Q[i.val]'i.isLt
  let b := Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
  let d : ℝ × ℝ := (b.1 - a.1, b.2 - a.2)
  let L2 : ℝ := d.1 ^ 2 + d.2 ^ 2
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
        let q : ℝ × ℝ := ((arrBary planes 1 σ) 0, (arrBary planes 1 σ) 1)
        ((q.1 - a.1) * d.1 + (q.2 - a.2) * d.2) / L2) cand
  let iso := S.orderIsoOfFin rfl
  List.ofFn (fun m : Fin S.card => (iso m).val)

def IsSSBCCombStarAffineMan3 (M : ZHCombMan3) : Prop :=
  M.tets ≠ [] ∧
  (M.tets.map zhTetFinset).Nodup ∧
  (∀ t ∈ M.tets, (zhTetFinset t).card = 4) ∧
  (∀ v : Fin M.n, ∃ t ∈ M.tets, v ∈ zhTetFinset t) ∧
  (∀ f : Finset (Fin M.n), f.card = 3 → (∃ t ∈ M.tets, f ⊆ zhTetFinset t) →
    (M.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 1 ∨
    (M.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 2) ∧
  (∀ t₁ ∈ M.tets, ∀ t₂ ∈ M.tets, t₁ ≠ t₂ → ∀ a b c : Fin M.n,
    ¬ (zhTetHasOrientedFace t₁ a b c = true ∧ zhTetHasOrientedFace t₂ a b c = true)) ∧
  (∀ v : Fin M.n, ∃ starPos : Fin M.n → R3,
    let starMap : (Fin M.n → ℝ) → R3 := fun w => ∑ i : Fin M.n, w i • starPos i
    starPos v = 0 ∧
    Set.InjOn starMap (M.closedStar v) ∧
    ((∀ f : Finset (Fin M.n), M.isBdryFace f → v ∉ f) →
      ∃ ε > 0, Metric.ball (0 : R3) ε ⊆ starMap '' M.closedStar v) ∧
    ((∃ f : Finset (Fin M.n), M.isBdryFace f ∧ v ∈ f) →
      (∀ w ∈ M.closedStar v, 0 ≤ (starMap w) 2) ∧
      (∀ w ∈ M.closedStar v, (starMap w) 2 = 0 ↔ w ∈ M.bdryCarrier) ∧
      ∃ ε > 0, {x : R3 | ‖x‖ < ε ∧ 0 ≤ x 2} ⊆ starMap '' M.closedStar v))


def SSBCStarAffineUpgradeProp : Prop :=
  ∀ M : ZHCombMan3, IsSSBCCombStarAffineMan3 M → IsPECSStarAffineMan3 M


def ssbcPlugBox : Set R3 :=
  {x : R3 | max (|x 0|) (|x 1|) ≤ 2 ∧ |x 2| ≤ 1}


def ssbcRimCube : Set R3 :=
  {x : R3 | x ∈ closedCube3 1 ∧ max (|x 0|) (|x 1|) = 1}


def ssbcMidWall : Set R3 :=
  {x : R3 | max (|x 0|) (|x 1|) = 3 / 2 ∧ |x 2| ≤ 1 / 2}


def ssbcLidPos : Set R3 :=
  {x : R3 | max (|x 0|) (|x 1|) ≤ 3 / 2 ∧ x 2 = 1 / 2}


def ssbcLidNeg : Set R3 :=
  {x : R3 | max (|x 0|) (|x 1|) ≤ 3 / 2 ∧ x 2 = -(1 / 2)}


noncomputable def ssbcTauPlug (x : R3) : ℝ :=
  16 * min (|x 2| - 1 / 2) (3 / 2 - max (|x 0|) (|x 1|))


def IsSSBCValidPAHandle (N : ZHCombMan3)
    (m : ℕ)
    (S_fam : Fin m → PBTCCombSurf2)
    (bic_fam : (j : Fin m) → (Fin (S_fam j).n → ℝ) × ℝ → (Fin N.n → ℝ))
    (u_N : Fin N.n → ℝ)
    (c_in c_out : ℝ)
    (j_a : Fin m)
    (E_N : R3 → (Fin N.n → ℝ)) : Prop :=
  IsZHChartPAOn (closedCube3 1) E_N ∧
  Set.InjOn E_N (closedCube3 1) ∧
  Set.MapsTo E_N (closedCube3 1)
    ((N.carrier \ N.bdryCarrier) \
      ⋃ j : Fin m, bic_fam j '' ((S_fam j).carrier ×ˢ Set.Ioo (-1 : ℝ) 1)) ∧
  (∀ x ∈ closedCube3 1, pecsLinEval u_N (E_N x) ∈ Set.Ioo c_in c_out) ∧
  (∀ x ∈ closedCube3 1,
    E_N x ∈ (⋃ j : Fin m, bic_fam j '' ((S_fam j).carrier ×ˢ ({-1, 1} : Set ℝ))) ↔
      max (|x 0|) (|x 1|) = 1) ∧
  (∀ x ∈ closedCube3 1,
    max (|x 0|) (|x 1|) = 1 → E_N x ∈ bic_fam j_a '' ((S_fam j_a).carrier ×ˢ {(1 : ℝ)})) ∧
  ¬ IsZHNullhomotopicLoopIn (bic_fam j_a '' ((S_fam j_a).carrier ×ˢ {(1 : ℝ)}))
      (fun t => E_N (zhSqRim t))


noncomputable def pbtc_cbi_warpAux : List ℝ → ℝ → ℝ → ℝ
  | a :: c :: rest, t, z =>
      letI := Classical.propDecidable
      if rest = [] ∨ t ≤ c then
        let α : ℝ := (t - a) / (c - a)
        let τ : ℝ := (1 + z) / 2
        let α_til : ℝ := (2 * min α ((α + τ) / 2)) / (1 + τ)
        (1 - α_til) * a + α_til * c
      else
        pbtc_cbi_warpAux (c :: rest) t z
  | _, t, _ => t

def stpClamp (x lo hi : ℝ) : ℝ := max lo (min hi x)


def stpMin3 (l : Fin 4 → ℝ) : ℝ := min (l 0) (min (l 1) (l 2))


def stpMin4 (l : Fin 4 → ℝ) : ℝ := min (stpMin3 l) (l 3)


noncomputable def stpLam (v : R3) : Fin 4 → ℝ :=
  ![1 - v 0 - v 1 - v 2, v 0, v 1, v 2]


noncomputable def stpUnlam (l : Fin 4 → ℝ) : R3 :=
  BraidClosure.mkR3 (l 1) (l 2) (l 3)


noncomputable def stpMerF (τ t : ℝ) : ℝ :=
  (1 + τ / 2) * min t 1 + (1 - τ / 2) * max (t - 1) 0


noncomputable def stpMerG (τ s : ℝ) : ℝ :=
  min s (1 + τ / 2) / (1 + τ / 2) + max 0 (s - (1 + τ / 2)) / (1 - τ / 2)


noncomputable def stpScaleFwd (τ t : ℝ) : ℝ :=
  2 / stpClamp t (1 / (1 + τ / 2)) 1 - (1 + τ / 2)


noncomputable def stpScaleInv (τ s : ℝ) : ℝ :=
  let sc := stpClamp s 1 (1 + τ / 2)
  sc / ((1 + τ / 2) * (2 - sc))


noncomputable def stpBdryBuild (t₀ d₀ d₁ d₂ : ℝ) : Fin 4 → ℝ :=
  let m_out := max 0 (t₀ - 1) / 3
  ![m_out + d₀, m_out + d₁, m_out + d₂, max 0 (1 - t₀)]


noncomputable def stpBetaFwd (τ : ℝ) (l : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let m := stpMin3 l
  let t := 1 - l 3 + 3 * m
  let s_f := stpScaleFwd τ t
  stpBdryBuild (stpMerF τ t) (s_f * (l 0 - m)) (s_f * (l 1 - m)) (s_f * (l 2 - m))


noncomputable def stpBetaInv (τ : ℝ) (lp : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let mp := stpMin3 lp
  let s := 1 - lp 3 + 3 * mp
  let s_i := stpScaleInv τ s
  stpBdryBuild (stpMerG τ s) (s_i * (lp 0 - mp)) (s_i * (lp 1 - mp)) (s_i * (lp 2 - mp))


noncomputable def stpThetaBary (l : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let ρ := 1 - 4 * stpMin4 l
  if ρ ≤ 1 / 2 then l
  else
    let r := max ρ (1 / 2)
    let τ := stpClamp (2 * ρ - 1) 0 1
    let b := stpBetaFwd τ (fun j => 1 / 4 + (l j - 1 / 4) / r)
    fun j => (1 - r) * (1 / 4) + r * b j


noncomputable def stpThetaBaryInv (l : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let ρ := 1 - 4 * stpMin4 l
  if ρ ≤ 1 / 2 then l
  else
    let r := max ρ (1 / 2)
    let τ := stpClamp (2 * ρ - 1) 0 1
    let b := stpBetaInv τ (fun j => 1 / 4 + (l j - 1 / 4) / r)
    fun j => (1 - r) * (1 / 4) + r * b j


noncomputable def stpThetaTet (v : R3) : R3 :=
  stpUnlam (stpThetaBary (stpLam v))


noncomputable def stpThetaTetInv (v : R3) : R3 :=
  stpUnlam (stpThetaBaryInv (stpLam v))


def stpArea2 (B₀ B₁ B₂ : R3) : ℝ :=
  (B₁ 0 - B₀ 0) * (B₂ 1 - B₀ 1) - (B₁ 1 - B₀ 1) * (B₂ 0 - B₀ 0)


noncomputable def stpBaryLin (B₀ B₁ B₂ : R3) : R3 →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun v :=
    let q₀ := wtTabApex B₀ B₁ B₂
    let A := stpArea2 B₀ B₁ B₂
    let l₃ := 16 * v 2
    let qx := v 0 - l₃ * (q₀ 0 - B₀ 0)
    let qy := v 1 - l₃ * (q₀ 1 - B₀ 1)
    let l₁ := (qx * (B₂ 1 - B₀ 1) - qy * (B₂ 0 - B₀ 0)) / A
    let l₂ := ((B₁ 0 - B₀ 0) * qy - (B₁ 1 - B₀ 1) * qx) / A
    ![-l₁ - l₂ - l₃, l₁, l₂, l₃]
  map_add' u v := by
    ext j; fin_cases j <;> simp [PiLp.add_apply] <;> ring
  map_smul' r v := by
    ext j; fin_cases j <;> simp [PiLp.smul_apply, smul_eq_mul] <;> ring


noncomputable def stpBaryZero (B₀ B₁ B₂ : R3) : Fin 4 → ℝ :=
  let q₀ := wtTabApex B₀ B₁ B₂
  let A := stpArea2 B₀ B₁ B₂
  let z₃ : ℝ := 2
  let rx := B₀ 0 - 2 * q₀ 0
  let ry := B₀ 1 - 2 * q₀ 1
  let z₁ := (rx * (B₂ 1 - B₀ 1) - ry * (B₂ 0 - B₀ 0)) / A
  let z₂ := ((B₁ 0 - B₀ 0) * ry - (B₁ 1 - B₀ 1) * rx) / A
  ![1 - z₁ - z₂ - z₃, z₁, z₂, z₃]


noncomputable def stpBaryFull (B₀ B₁ B₂ : R3) : R3 →ᵃ[ℝ] (Fin 4 → ℝ) :=
  (stpBaryLin B₀ B₁ B₂).toAffineMap + AffineMap.const ℝ R3 (stpBaryZero B₀ B₁ B₂)


def stpPPrism (B₀ B₁ B₂ : R3) : Set R3 :=
  {y : R3 |
    let w := stpBaryFull B₀ B₁ B₂ y
    0 ≤ w 0 ∧ 0 ≤ w 1 ∧ 0 ≤ w 2 ∧ 0 ≤ w 3 ∧ w 3 ≤ 1 / 2}


def stpRStar (B₀ B₁ B₂ : R3) : Set R3 :=
  {y : R3 |
    y ∈ closedCube3 (1 / 8) ∧
    min (stpBaryFull B₀ B₁ B₂ y 0)
      (min (stpBaryFull B₀ B₁ B₂ y 1) (stpBaryFull B₀ B₁ B₂ y 2)) ≤ 0}


noncomputable def stpPsiPrism (B₀ B₁ B₂ : R3) (u : R3) : R3 :=
  (1 - u 2) • ((1 - u 0 - u 1) • B₀ + u 0 • B₁ + u 1 • B₂) +
  u 2 • ((1 - u 0 - u 1) • wtTabMid B₀ B₁ B₂ B₀ +
         u 0 • wtTabMid B₀ B₁ B₂ B₁ +
         u 1 • wtTabMid B₀ B₁ B₂ B₂)


noncomputable def stpPsiPrismInv (B₀ B₁ B₂ : R3) (y : R3) : R3 :=
  let w := stpBaryFull B₀ B₁ B₂ y
  BraidClosure.mkR3 (w 1 / (1 - w 3)) (w 2 / (1 - w 3)) (2 * w 3)


noncomputable def stpSupNorm3 (x : R3) : ℝ :=
  max (|x 0|) (max (|x 1|) (|x 2|))


noncomputable def stpCTop (B₀ B₁ B₂ : R3) : R3 :=
  let q₀ := wtTabApex B₀ B₁ B₂
  BraidClosure.mkR3 (q₀ 0) (q₀ 1) (1 / 16)


noncomputable def stpGCube (B₀ B₁ B₂ : R3) (v : R3) : ℝ :=
  let c := stpCTop B₀ B₁ B₂
  max (max (v 0 / (1 / 8 - c 0)) ((-v 0) / (1 / 8 + c 0)))
    (max (max (v 1 / (1 / 8 - c 1)) ((-v 1) / (1 / 8 + c 1)))
         (max (v 2 / (1 / 8 - c 2)) ((-v 2) / (1 / 8 + c 2))))


noncomputable def stpNStar (B₀ B₁ B₂ : R3) (v : R3) : ℝ :=
  max (stpGCube B₀ B₁ B₂ v)
    ((3 / 2 : ℝ) * min (stpBaryLin B₀ B₁ B₂ v 0)
      (min (stpBaryLin B₀ B₁ B₂ v 1) (stpBaryLin B₀ B₁ B₂ v 2)))


noncomputable def stpPsiStar (B₀ B₁ B₂ : R3) (x : R3) : R3 :=
  if stpSupNorm3 x = 0 then stpCTop B₀ B₁ B₂
  else stpCTop B₀ B₁ B₂ + (stpSupNorm3 x / stpNStar B₀ B₁ B₂ x) • x


noncomputable def stpPsiStarInv (B₀ B₁ B₂ : R3) (y : R3) : R3 :=
  let v := y - stpCTop B₀ B₁ B₂
  if stpSupNorm3 v = 0 then 0
  else (stpNStar B₀ B₁ B₂ v / stpSupNorm3 v) • v

def fc1iMapTet4 {m₁ m₂ : ℕ} (f : Fin m₁ → Fin m₂)
    (t : Fin m₁ × Fin m₁ × Fin m₁ × Fin m₁) :
    Fin m₂ × Fin m₂ × Fin m₂ × Fin m₂ :=
  (f t.1, f t.2.1, f t.2.2.1, f t.2.2.2)


def fc1iRepVert {n : ℕ} (target : Fin n) (x : Fin n) : Fin (n + 1) :=
  if x = target then Fin.last n else Fin.castSucc x


def fc1iMidBisect (K : ZHCombMan3) (a b : Fin K.n) : ZHCombMan3 where
  n := K.n + 1
  tets := K.tets.flatMap (fun t =>
    if a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t then
      [fc1iMapTet4 (fc1iRepVert b) t, fc1iMapTet4 (fc1iRepVert a) t]
    else
      [fc1iMapTet4 Fin.castSucc t])


noncomputable def fc1iMidIncl {n N_W : ℕ} (ι : (Fin n → ℝ) →ₗ[ℝ] (Fin N_W → ℝ))
    (a b : Fin n) : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin N_W → ℝ) where
  toFun w :=
    (∑ i : Fin n, w (Fin.castSucc i) • ι (Pi.single i 1)) +
    w (Fin.last n) • ((1 / 2 : ℝ) • ι (Pi.single a 1) + (1 / 2 : ℝ) • ι (Pi.single b 1))
  map_add' x y := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    abel
  map_smul' r x := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum, smul_add]


noncomputable def fc1iSqDist {N_W : ℕ} (p q : Fin N_W → ℝ) : ℝ :=
  ∑ i : Fin N_W, (p i - q i) ^ 2


def fc1iCircleClose (r : ℝ) (a b : AddCircle (1 : ℝ)) : Prop :=
  ∃ d : ℝ, |d| < r ∧ a - b = QuotientAddGroup.mk d


def IsFC1iManifoldShell (W₁₁ : ZHCombMan3)
    (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
    (K : ZHCombMan3)
    (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
    (f_minus_K : Finset (Fin K.n)) : Prop :=
  IsFC1CombMan3 K ∧
  IsPreconnected K.carrier ∧
  Set.InjOn ι_K K.carrier ∧
  ι_K '' K.carrier = W₁₁.carrier \ (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet (1 / 4)) ∧
  ι_K '' K.bdryCarrier = zhStdTetEmbed W₁₁.n t₀ '' wtBdryHomTet (1 / 4) ∧
  K.isBdryFace f_minus_K ∧
  zhSimplexCarrier K.n f_minus_K ⊆ K.bdryCarrier ∧
  ι_K '' zhSimplexCarrier K.n f_minus_K =
    zhStdTetEmbed W₁₁.n t₀ '' convexHull ℝ
      {wtInnerTetVert 0, wtInnerTetVert 1, wtInnerTetVert 2} ∧
  (∃ A_mK : R3 →ᵃ[ℝ] (Fin K.n → ℝ),
    ∀ u ∈ convexHull ℝ {wtInnerTetVert 0, wtInnerTetVert 1, wtInnerTetVert 2},
      A_mK u ∈ zhSimplexCarrier K.n f_minus_K ∧
      ι_K (A_mK u) = zhStdTetEmbed W₁₁.n t₀ u)


def FC1iMidBisectSpec : Prop :=
  ∀ (W₁₁ : ZHCombMan3)
    (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
    (K : ZHCombMan3)
    (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
    (f_minus_K : Finset (Fin K.n))
    (a b : Fin K.n),
    IsFC1iManifoldShell W₁₁ t₀ K ι_K f_minus_K →
    a ≠ b →
    (∃ t ∈ K.tets, a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t) →
    (∀ f : Finset (Fin K.n), K.isBdryFace f → ¬ (a ∈ f ∧ b ∈ f)) →
    let K' := fc1iMidBisect K a b
    let ι' := fc1iMidIncl ι_K a b
    let f_minus' := f_minus_K.image Fin.castSucc
    IsFC1iManifoldShell W₁₁ t₀ K' ι' f_minus' ∧
    (∀ f' : Finset (Fin (K.n + 1)),
      K'.isBdryFace f' ↔ ∃ f : Finset (Fin K.n), K.isBdryFace f ∧ f' = f.image Fin.castSucc) ∧
    (∀ i : Fin K.n, ι' (Pi.single (Fin.castSucc i) 1) = ι_K (Pi.single i 1)) ∧
    ι' (Pi.single (Fin.last K.n) 1) =
      (1 / 2 : ℝ) • ι_K (Pi.single a 1) + (1 / 2 : ℝ) • ι_K (Pi.single b 1)

noncomputable def pssEvalPAExpr {k : ℕ} : PSSPAExpr k → (Fin k → ℝ) → ℝ
  | .var i, z => z i
  | .const c, _ => c
  | .add e₁ e₂, z => pssEvalPAExpr e₁ z + pssEvalPAExpr e₂ z
  | .smul c e, z => c * pssEvalPAExpr e z
  | .max e₁ e₂, z => max (pssEvalPAExpr e₁ z) (pssEvalPAExpr e₂ z)
  | .min e₁ e₂, z => min (pssEvalPAExpr e₁ z) (pssEvalPAExpr e₂ z)


noncomputable def pssTetBaryVec (T : Tet3) (y : R3) : Fin 4 → ℝ :=
  ![tetBary0 T y, tetBary1 T y, tetBary2 T y, tetBary3 T y]


noncomputable def pssTetEval (T : Tet3) (b : Fin 4 → ℝ) : R3 :=
  b 0 • T.1 + b 1 • T.2.1 + b 2 • T.2.2.1 + b 3 • T.2.2.2

def hsIsFwdBdryPair (R M₀ u v : ℕ) : Bool :=
  decide (R ≤ u ∧ u < R + M₀ ∧ R ≤ v ∧ v < R + M₀ ∧ (u - R + 1) % M₀ = v - R)


def hsUseDvuCenter (R M₀ u v : ℕ) : Bool :=
  if hsIsFwdBdryPair R M₀ u v then false
  else if hsIsFwdBdryPair R M₀ v u then true
  else decide (u < v)


def hsPkBdryKeys (R M₀ M_s : ℕ) (firstIdx lastIdx : Fin M₀ → Fin M_s)
    (fanBdryV fanBdryC : Fin M₀ → List ℕ) (k : Fin M₀) : List (HSTopKey M₀ M_s) :=
  let wedgeKeys := ((List.finRange M_s).filter (fun m =>
    decide ((firstIdx k).val ≤ m.val ∧ m.val ≤ (lastIdx k).val))).map HSTopKey.wedge
  let linkHead := [HSTopKey.edgeD (R + k.val) ((fanBdryV k).getD 0 0)]
  let linkTail := (List.finRange (fanBdryC k).length).flatMap (fun j =>
    [HSTopKey.mid ((fanBdryC k)[j.val]'j.isLt) (R + k.val),
     HSTopKey.edgeD (R + k.val) ((fanBdryV k).getD (j.val + 1) 0)])
  wedgeKeys ++ linkHead ++ linkTail


def hsMapPkKey (R M₀ M_s : ℕ) (firstIdx lastIdx : Fin M₀ → Fin M_s)
    (fanBdryV fanBdryC : Fin M₀ → List ℕ) (R_pk : Fin M₀ → ℕ)
    (k : Fin M₀) (idx : ℕ) : HSTopKey M₀ M_s :=
  if idx < R_pk k then
    HSTopKey.pkInt k idx
  else
    (hsPkBdryKeys R M₀ M_s firstIdx lastIdx fanBdryV fanBdryC k).getD
      (idx - R_pk k) (HSTopKey.cent 0)


def hsRawTetsI (R M₀ M_s : ℕ) (idxTris : List (ℕ × ℕ × ℕ)) :
    List (ℕ × ℕ × ℕ × HSTopKey M₀ M_s) :=
  idxTris.map (fun t =>
    let c := t.1; let u := t.2.1; let v := t.2.2
    if hsUseDvuCenter R M₀ u v then (c, u, v, HSTopKey.edgeD v u)
    else (c, u, v, HSTopKey.edgeD u v))


def hsRawTetsII (R M₀ M_s : ℕ) (idxTris : List (ℕ × ℕ × ℕ)) :
    List (ℕ × ℕ × HSTopKey M₀ M_s × HSTopKey M₀ M_s) :=
  idxTris.flatMap (fun t =>
    let c := t.1; let u := t.2.1; let v := t.2.2
    let center :=
      if hsUseDvuCenter R M₀ u v then
        (c, u, HSTopKey.edgeD v u, HSTopKey.edgeD u v)
      else
        (c, v, HSTopKey.edgeD v u, HSTopKey.edgeD u v)
    [(c, u, HSTopKey.edgeD u v, HSTopKey.mid c u),
     (c, v, HSTopKey.mid c v, HSTopKey.edgeD v u),
     center])


def hsRawTetsIII (R M₀ M_s centStart : ℕ) (idxTris : List (ℕ × ℕ × ℕ))
    (firstIdx lastIdx : Fin M₀ → Fin M_s)
    (fanIntV fanIntC : Fin centStart → List ℕ)
    (fanBdryV fanBdryC : Fin M₀ → List ℕ)
    (R_pk : Fin M₀ → ℕ) (idxTris_pk : Fin M₀ → List (ℕ × ℕ × ℕ)) :
    List (ℕ × HSTopKey M₀ M_s × HSTopKey M₀ M_s × HSTopKey M₀ M_s) :=
  (idxTris.flatMap (fun t =>
    let c := t.1; let u := t.2.1; let v := t.2.2
    [(c, HSTopKey.cent c, HSTopKey.mid c u, HSTopKey.edgeD u v),
     (c, HSTopKey.cent c, HSTopKey.edgeD v u, HSTopKey.mid c v),
     (c, HSTopKey.cent c, HSTopKey.edgeD u v, HSTopKey.edgeD v u)])) ++
  ((List.finRange centStart).flatMap (fun w =>
    let L := (fanIntC w).length
    (List.finRange L).flatMap (fun j =>
      let x := (fanIntV w).getD j.val 0
      let y := (fanIntV w).getD ((j.val + 1) % L) 0
      let cj := (fanIntC w)[j.val]'j.isLt
      [(w.val, HSTopKey.intBase w.val, HSTopKey.edgeD w.val x, HSTopKey.mid cj w.val),
       (w.val, HSTopKey.intBase w.val, HSTopKey.mid cj w.val, HSTopKey.edgeD w.val y)]))) ++
  ((List.finRange M₀).flatMap (fun k =>
    (idxTris_pk k).map (fun tk =>
      let mp := hsMapPkKey R M₀ M_s firstIdx lastIdx fanBdryV fanBdryC R_pk k
      (R + k.val, mp tk.1, mp tk.2.1, mp tk.2.2))))


noncomputable def hsEvalTop (M₀ : ℕ) (intV bdryV : List (ℝ × ℝ)) (M_s : ℕ)
    (ownerK : Fin M_s → Fin M₀)
    (firstBdry lastBdry : Fin bdryV.length → Fin M_s)
    (vMove : Fin M_s → ℝ × ℝ)
    (intV_pk : Fin M₀ → List (ℝ × ℝ))
    (s : ℝ) : HSTopKey M₀ M_s → ℝ × ℝ
  | .cent c => evalIdxVert2D intV bdryV c
  | .intBase w => evalIdxVert2D intV bdryV w
  | .mid c u => starMidPt2D intV bdryV c u
  | .edgeD u v => starEdgeThird2D intV bdryV M_s firstBdry lastBdry vMove s u v
  | .wedge m => bdryV.getD (ownerK m).val (0, 0) + s • vMove m
  | .pkInt k r => (intV_pk k).getD r (0, 0)


def hsBdryKeys1 (R M₀ M_s : ℕ) (ownerK : Fin M_s → Fin M₀) : List (HSTopKey M₀ M_s) :=
  (List.finRange M_s).flatMap (fun m =>
    let mp1 : Fin M_s := ⟨(m.val + 1) % M_s, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
    if ownerK m = ownerK mp1 then
      [HSTopKey.wedge m]
    else
      let k := ownerK m
      let kp1 : Fin M₀ := ⟨(k.val + 1) % M₀, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
      [HSTopKey.wedge m,
       HSTopKey.edgeD (R + k.val) (R + kp1.val),
       HSTopKey.edgeD (R + kp1.val) (R + k.val)])


def hsRawBdryPairs (R M₀ M_s : ℕ) (ownerK : Fin M_s → Fin M₀) :
    List (ℕ × HSTopKey M₀ M_s) :=
  (List.finRange M_s).flatMap (fun m =>
    let mp1 : Fin M_s := ⟨(m.val + 1) % M_s, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
    let k := ownerK m
    if ownerK m = ownerK mp1 then
      [(R + k.val, HSTopKey.wedge m)]
    else
      let kp1 : Fin M₀ := ⟨(k.val + 1) % M₀, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
      [(R + k.val, HSTopKey.wedge m),
       (R + k.val, HSTopKey.edgeD (R + k.val) (R + kp1.val)),
       (R + kp1.val, HSTopKey.edgeD (R + k.val) (R + kp1.val)),
       (R + kp1.val, HSTopKey.edgeD (R + kp1.val) (R + k.val))])


def hsFaces001 {α β : Type*}
    (tI : List (α × α × α × β)) (tII : List (α × α × β × β)) : List (α × α × β) :=
  (tI.flatMap (fun q =>
    [(q.1, q.2.1, q.2.2.2), (q.2.1, q.2.2.1, q.2.2.2), (q.2.2.1, q.1, q.2.2.2)])) ++
  (tII.flatMap (fun q =>
    [(q.1, q.2.1, q.2.2.2), (q.2.1, q.1, q.2.2.1)]))


def hsFaces011 {α β : Type*}
    (tII : List (α × α × β × β)) (tIII : List (α × β × β × β)) : List (α × β × β) :=
  (tII.flatMap (fun q =>
    [(q.2.1, q.2.2.2, q.2.2.1), (q.1, q.2.2.1, q.2.2.2)])) ++
  (tIII.flatMap (fun q =>
    [(q.1, q.2.1, q.2.2.1), (q.1, q.2.2.1, q.2.2.2), (q.1, q.2.2.2, q.2.1)]))

noncomputable def fc1sTorusEndo (A : Matrix (Fin 3) (Fin 3) ℤ) (p : Torus3) : Torus3 :=
  (A 0 0 • p.1 + A 0 1 • p.2.1 + A 0 2 • p.2.2,
   A 1 0 • p.1 + A 1 1 • p.2.1 + A 1 2 • p.2.2,
   A 2 0 • p.1 + A 2 1 • p.2.1 + A 2 2 • p.2.2)


noncomputable def fc1sRealEndo (A : Matrix (Fin 3) (Fin 3) ℤ) (x : R3) : R3 :=
  BraidClosure.mkR3
    ((A 0 0 : ℝ) * x 0 + (A 0 1 : ℝ) * x 1 + (A 0 2 : ℝ) * x 2)
    ((A 1 0 : ℝ) * x 0 + (A 1 1 : ℝ) * x 1 + (A 1 2 : ℝ) * x 2)
    ((A 2 0 : ℝ) * x 0 + (A 2 1 : ℝ) * x 1 + (A 2 2 : ℝ) * x 2)


def fc1sSlabDom : Set (ℝ × wtTorus2) :=
  Set.Icc (1 / 8 : ℝ) (7 / 8) ×ˢ Set.univ


noncomputable def fc1sSlabBeta (uq : ℝ × wtTorus2) : Torus3 :=
  (QuotientAddGroup.mk uq.1, uq.2)


noncomputable def fc1sCovLift (d g : ℕ) (x : R3) : ℝ × wtTorus2 :=
  (x 0, (QuotientAddGroup.mk (x 1 / (d : ℝ)), QuotientAddGroup.mk (x 2 / (g : ℝ))))


noncomputable def fc1sCovProj (d g : ℕ) (rq : ℝ × wtTorus2) : Torus3 :=
  (QuotientAddGroup.mk rq.1, d • rq.2.1, g • rq.2.2)


def fc1sOutermostDiskProp : Prop :=
  ∀ (δ_fn : ℝ × ℝ → ℝ),
    ContinuousOn δ_fn (closedSquare2 1) →
    (∀ p ∈ closedSquare2 1, max (|p.1|) (|p.2|) = 1 → δ_fn p = 0) →
    ∃ (E_ext : Set (ℝ × ℝ))
      (disks : List ((ℝ × ℝ → ℝ × ℝ) × (ℝ × ℝ → ℝ × ℝ))),
      IsClosed E_ext ∧
      E_ext ⊆ closedSquare2 1 ∧
      {p ∈ closedSquare2 1 | max (|p.1|) (|p.2|) = 1} ⊆ E_ext ∧
      (∀ p ∈ E_ext, δ_fn p < 1 / 4) ∧
      (∀ i j : Fin disks.length, i ≠ j →
        Disjoint ((disks[i.val]'i.isLt).1 '' closedSquare2 1)
                 ((disks[j.val]'j.isLt).1 '' closedSquare2 1)) ∧
      (∀ d ∈ disks,
        ContinuousOn d.1 (closedSquare2 1) ∧
        ContinuousOn d.2 (d.1 '' closedSquare2 1) ∧
        (∀ q ∈ closedSquare2 1, d.2 (d.1 q) = q) ∧
        (∀ p ∈ d.1 '' closedSquare2 1, d.1 (d.2 p) = p) ∧
        d.1 '' closedSquare2 1 ⊆ closedSquare2 1 ∧
        (d.1 '' closedSquare2 1) ∩ E_ext =
          d.1 '' {q ∈ closedSquare2 1 | max (|q.1|) (|q.2|) = 1} ∧
        (∀ q ∈ closedSquare2 1, max (|q.1|) (|q.2|) = 1 →
          1 / 8 < δ_fn (d.1 q) ∧ δ_fn (d.1 q) < 1 / 4)) ∧
      closedSquare2 1 = E_ext ∪ {p : ℝ × ℝ | ∃ d ∈ disks, p ∈ d.1 '' closedSquare2 1}

noncomputable def fc1sMu (K : ZHCombMan3) (X₀ : Finset (Fin K.n)) (w : Fin K.n → ℝ) : ℝ :=
  ∑ x ∈ X₀, w x


def fc1sWalkCocycle {n : ℕ} (X₀ : Finset (Fin n)) (σ_side : Fin n → ℤ)
    (u v : Fin n) : ZMod 2 :=
  if (u ∈ X₀ ∧ σ_side v = 1) ∨ (σ_side u = 1 ∧ v ∈ X₀) then 1 else 0


def FC1SBdryStarIsolated (W₁₁ : ZHCombMan3)
    (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
    (K₁ : ZHCombMan3)
    (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ)) : Prop :=
  ∀ t ∈ K₁.tets,
    (∃ v ∈ zhTetFinset t, ∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ v ∈ f) →
    ι₁ '' zhSimplexCarrier K₁.n (zhTetFinset t) ⊆
      zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (11 / 32)


def FC1SDirectSplitSpec (K₁ : ZHCombMan3) (X₀₁ : Finset (Fin K₁.n)) (σ₁ : Fin K₁.n → ℤ)
    (M_split : ZHCombMan3)
    (π_split : (Fin M_split.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ))
    (emb_neg emb_pos : Fin K₁.n → Fin M_split.n) : Prop :=
  let X_neg := X₀₁.image emb_neg
  let X_pos := X₀₁.image emb_pos
  let tris_neg := (fc1SurfTris K₁ X₀₁).map (fun f => f.image emb_neg)
  let tris_pos := (fc1SurfTris K₁ X₀₁).map (fun f => f.image emb_pos)
  let S_neg_all := surf2Carrier M_split.n tris_neg
  let S_pos_all := surf2Carrier M_split.n tris_pos
  let S_all := surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁)
  IsFC1CombMan3 M_split ∧
  Set.InjOn emb_neg (X₀₁ : Set (Fin K₁.n)) ∧
  Set.InjOn emb_pos (X₀₁ : Set (Fin K₁.n)) ∧
  Disjoint X_neg X_pos ∧
  (∀ x ∈ X₀₁,
    π_split (Pi.single (emb_neg x) 1) = Pi.single x 1 ∧
    π_split (Pi.single (emb_pos x) 1) = Pi.single x 1) ∧
  (∀ z : Fin M_split.n → ℝ,
    fc1sMu K₁ X₀₁ (π_split z) = (∑ x ∈ X₀₁, z (emb_neg x)) + (∑ x ∈ X₀₁, z (emb_pos x))) ∧
  π_split '' M_split.carrier = K₁.carrier ∧
  π_split '' M_split.bdryCarrier = K₁.bdryCarrier ∪ S_all ∧
  π_split '' S_neg_all = S_all ∧
  π_split '' S_pos_all = S_all ∧
  Set.InjOn π_split S_neg_all ∧
  Set.InjOn π_split S_pos_all ∧
  Set.InjOn π_split (M_split.carrier \ (S_neg_all ∪ S_pos_all)) ∧
  π_split '' (M_split.carrier \ (S_neg_all ∪ S_pos_all)) = K₁.carrier \ S_all ∧
  (∀ t' ∈ M_split.tets,
    ∃ t ∈ K₁.tets,
      π_split '' zhSimplexCarrier M_split.n (zhTetFinset t') =
        zhSimplexCarrier K₁.n (zhTetFinset t) ∧
      (zhTetFinset t' ∩ X_neg = ∅ ∨
       zhTetFinset t' ∩ X_neg = (zhTetFinset t ∩ X₀₁).image emb_neg) ∧
      (zhTetFinset t' ∩ X_pos = ∅ ∨
       zhTetFinset t' ∩ X_pos = (zhTetFinset t ∩ X₀₁).image emb_pos)) ∧
  (∀ f' : Finset (Fin M_split.n),
    M_split.isBdryFace f' ↔
      (f' ∈ tris_neg ∨ f' ∈ tris_pos ∨
       (Disjoint f' (X_neg ∪ X_pos) ∧
        ∃ f_b : Finset (Fin K₁.n), K₁.isBdryFace f_b ∧
          π_split '' zhSimplexCarrier M_split.n f' = zhSimplexCarrier K₁.n f_b))) ∧
  (∀ z ∈ M_split.carrier, π_split z ∉ S_all → ∀ x ∈ X₀₁,
    (0 < z (emb_neg x) → ∀ t ∈ K₁.tets, π_split z ∈ zhSimplexCarrier K₁.n (zhTetFinset t) →
      ∀ v ∈ zhTetFinset t \ X₀₁, σ₁ v = -1) ∧
    (0 < z (emb_pos x) → ∀ t ∈ K₁.tets, π_split z ∈ zhSimplexCarrier K₁.n (zhTetFinset t) →
      ∀ v ∈ zhTetFinset t \ X₀₁, σ₁ v = 1))


def FC1SSafe2HandleSpec (W₁₁ : ZHCombMan3)
    (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
    (K₁ : ZHCombMan3)
    (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
    (X₀₁ : Finset (Fin K₁.n))
    (σ₁ : Fin K₁.n → ℤ)
    (C_star : Finset (Fin K₁.n))
    (ε_star : ℤ)
    (α₁ η_col δ_sep : ℝ)
    (E_safe : R3 → (Fin K₁.n → ℝ))
    (cells_E : List PolyCell3)
    (t_of_cell : PolyCell3 → (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n)) : Prop :=
  let S_all := surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁)
  let S_Cstar := surf2Carrier K₁.n ((fc1SurfTris K₁ X₀₁).filter (fun f => decide (f ⊆ C_star)))
  let K_neck := E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ |q 2| ≤ 1 / 2}
  let U_34 := E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ |q 2| < 3 / 4}
  C_star ∈ fc1SurfComps K₁ X₀₁ ∧
  (ε_star = -1 ∨ ε_star = 1) ∧
  3 / 8 < α₁ ∧ α₁ < 1 / 2 ∧
  η_col ∈ Set.Ioo (0 : ℝ) (1 / 4) ∧
  0 < δ_sep ∧
  ContinuousOn E_safe (closedCube3 1) ∧
  Set.InjOn E_safe (closedCube3 1) ∧
  E_safe '' closedCube3 1 ⊆ K₁.carrier \ K₁.bdryCarrier ∧
  Disjoint (ι₁ '' (E_safe '' closedCube3 1))
    (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α₁) ∧
  IsPolyCellPartition (closedCube3 1) cells_E ∧
  (∀ H ∈ cells_E,
    t_of_cell H ∈ K₁.tets ∧
    (∀ v ∈ zhTetFinset (t_of_cell H), ∀ f : Finset (Fin K₁.n), K₁.isBdryFace f → v ∉ f) ∧
    E_safe '' polyCellSet H ⊆ zhSimplexCarrier K₁.n (zhTetFinset (t_of_cell H)) ∧
    ∃ A_H : R3 →ᵃ[ℝ] (Fin K₁.n → ℝ), Set.EqOn E_safe A_H (polyCellSet H)) ∧
  (∀ q ∈ closedCube3 1, E_safe q ∈ S_all ↔ max (|q 0|) (|q 1|) = 1) ∧
  (∀ q ∈ closedCube3 1, max (|q 0|) (|q 1|) = 1 → E_safe q ∈ S_Cstar) ∧
  ¬ IsZHNullhomotopicLoopIn S_Cstar (fun s => E_safe (zhSqRim s)) ∧
  (∀ q ∈ closedCube3 1, max (|q 0|) (|q 1|) < 1 →
    1 - 2 * η_col ≤ fc1sMu K₁ X₀₁ (E_safe q) →
    ∀ t ∈ K₁.tets, (zhTetFinset t ∩ X₀₁).Nonempty →
      E_safe q ∈ zhSimplexCarrier K₁.n (zhTetFinset t) →
      ∀ v ∈ zhTetFinset t \ X₀₁, σ₁ v = ε_star) ∧
  (∀ w_n ∈ K_neck, ∀ w ∈ K₁.carrier,
    dist w w_n < δ_sep →
    w ∈ U_34 ∨
    (w ∉ S_all ∧ 1 - η_col < fc1sMu K₁ X₀₁ w ∧
     ∀ t ∈ K₁.tets, w ∈ zhSimplexCarrier K₁.n (zhTetFinset t) →
       ∀ v ∈ zhTetFinset t \ X₀₁, σ₁ v = -ε_star))


def IsFC1SContractiblePatch (N : ℕ) (tris : List (Finset (Fin N))) : Prop :=
  tris ≠ [] ∧
  tris.Nodup ∧
  (∀ f ∈ tris, f.card = 3) ∧
  (∀ e ∈ surf2Edges N tris,
    (tris.filter (fun f => decide (e ⊆ f))).length = 1 ∨
    (tris.filter (fun f => decide (e ⊆ f))).length = 2) ∧
  (surf2BdryEdges N tris).Nonempty ∧
  IsSimpleGraphConn (surf2Verts N tris) tris ∧
  (∀ f₁ ∈ tris, ∀ f₂ ∈ tris,
    Relation.ReflTransGen (fun a b => a ∈ tris ∧ b ∈ tris ∧ (a ∩ b).card = 2) f₁ f₂) ∧
  ∃ (φ : (Fin N → ℝ) → ℝ × ℝ) (ψ : ℝ × ℝ → (Fin N → ℝ)),
    ContinuousOn φ (surf2Carrier N tris) ∧
    ContinuousOn ψ (closedSquare2 1) ∧
    Set.MapsTo φ (surf2Carrier N tris) (closedSquare2 1) ∧
    Set.MapsTo ψ (closedSquare2 1) (surf2Carrier N tris) ∧
    (∀ w ∈ surf2Carrier N tris, ψ (φ w) = w) ∧
    (∀ p ∈ closedSquare2 1, φ (ψ p) = p)


open Classical in
def FC1SSurgeredSurfaceDecomp (K₁ : ZHCombMan3) (X₀₁ C_star : Finset (Fin K₁.n))
    (K' : ZHCombMan3) (X₀' : Finset (Fin K'.n))
    (ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ)) : Prop :=
  C_star ∈ fc1SurfComps K₁ X₀₁ ∧
  Set.InjOn ι_ref K'.carrier ∧
  ι_ref '' K'.carrier = K₁.carrier ∧
  ∃ (X₀_ref : Finset (Fin K'.n))
    (tris_rem tris_A_left tris_A_right tris_D_neg tris_D_pos : List (Finset (Fin K'.n)))
    (R_neg R_pos I₁ I₂ : Finset (Finset (Fin K'.n)))
    (γ_neg γ_pos : ℝ → (Fin K'.n → ℝ)),
    IsClosedCombSurf2 K'.n (fc1SurfTris K' X₀_ref) ∧
    surf2Verts K'.n (fc1SurfTris K' X₀_ref) = X₀_ref ∧
    (∀ v_old ∈ X₀₁, ∃! v_new ∈ X₀_ref, ι_ref (Pi.single v_new 1) = Pi.single v_old 1) ∧
    (∀ e_old ∈ surf2Edges K₁.n (fc1SurfTris K₁ X₀₁),
      let E_sub := (surf2Edges K'.n (fc1SurfTris K' X₀_ref)).filter
        (fun e' => ι_ref '' zhSimplexCarrier K'.n e' ⊆ zhSimplexCarrier K₁.n e_old)
      let V_sub := X₀_ref.filter
        (fun v' => ι_ref (Pi.single v' 1) ∈ zhSimplexCarrier K₁.n e_old)
      E_sub.Nonempty ∧ V_sub.card = E_sub.card + 1) ∧
    (∀ f_old ∈ fc1SurfTris K₁ X₀₁,
      let tris_f := (fc1SurfTris K' X₀_ref).filter
        (fun f' => decide (ι_ref '' zhSimplexCarrier K'.n f' ⊆ zhSimplexCarrier K₁.n f_old))
      IsFC1SContractiblePatch K'.n tris_f ∧
      surf2Verts K'.n tris_f = X₀_ref.filter
        (fun v' => ι_ref (Pi.single v' 1) ∈ zhSimplexCarrier K₁.n f_old) ∧
      surf2Edges K'.n tris_f = (surf2Edges K'.n (fc1SurfTris K' X₀_ref)).filter
        (fun e' => ι_ref '' zhSimplexCarrier K'.n e' ⊆ zhSimplexCarrier K₁.n f_old)) ∧
    (∀ f' ∈ fc1SurfTris K' X₀_ref,
      ∃! f_old ∈ fc1SurfTris K₁ X₀₁,
        ι_ref '' zhSimplexCarrier K'.n f' ⊆ zhSimplexCarrier K₁.n f_old) ∧
    (∀ e' ∈ surf2Edges K'.n (fc1SurfTris K' X₀_ref),
      (∃! e_old ∈ surf2Edges K₁.n (fc1SurfTris K₁ X₀₁),
        ι_ref '' zhSimplexCarrier K'.n e' ⊆ zhSimplexCarrier K₁.n e_old) ∨
      ((¬ ∃ e_old ∈ surf2Edges K₁.n (fc1SurfTris K₁ X₀₁),
          ι_ref '' zhSimplexCarrier K'.n e' ⊆ zhSimplexCarrier K₁.n e_old) ∧
        ∃! f_old ∈ fc1SurfTris K₁ X₀₁,
          ι_ref '' zhSimplexCarrier K'.n e' ⊆ zhSimplexCarrier K₁.n f_old)) ∧
    (∀ v' ∈ X₀_ref,
      (∃ e_old ∈ surf2Edges K₁.n (fc1SurfTris K₁ X₀₁),
        ι_ref (Pi.single v' 1) ∈ zhSimplexCarrier K₁.n e_old) ∨
      (∃! f_old ∈ fc1SurfTris K₁ X₀₁,
        ι_ref (Pi.single v' 1) ∈ zhSimplexCarrier K₁.n f_old)) ∧
    ∃ C_star_ref ∈ fc1SurfComps K' X₀_ref,
      ι_ref '' surf2Carrier K'.n
          ((fc1SurfTris K' X₀_ref).filter (fun f => decide (f ⊆ C_star_ref))) =
        surf2Carrier K₁.n ((fc1SurfTris K₁ X₀₁).filter (fun f => decide (f ⊆ C_star))) ∧
      (∀ C_r ∈ fc1SurfComps K' X₀_ref, C_r ≠ C_star_ref →
        C_r ∈ fc1SurfComps K' X₀' ∧
        (fc1SurfTris K' X₀').filter (fun f => decide (f ⊆ C_r)) =
          (fc1SurfTris K' X₀_ref).filter (fun f => decide (f ⊆ C_r))) ∧
      (let postComps := (fc1SurfComps K' X₀').filter
        (fun C' => C' ∉ (fc1SurfComps K' X₀_ref).erase C_star_ref)
       let tris_pre := (fc1SurfTris K' X₀_ref).filter (fun f => decide (f ⊆ C_star_ref))
       let tris_post := (fc1SurfTris K' X₀').filter
        (fun f => decide (∃ C' ∈ postComps, f ⊆ C'))
       tris_rem ≠ [] ∧
       IsFC1SContractiblePatch K'.n tris_D_neg ∧
       IsFC1SContractiblePatch K'.n tris_D_pos ∧
       IsFC1SContractiblePatch K'.n tris_A_left ∧
       IsFC1SContractiblePatch K'.n tris_A_right ∧
       List.Perm tris_pre (tris_rem ++ (tris_A_left ++ tris_A_right)) ∧
       List.Perm tris_post (tris_rem ++ (tris_D_neg ++ tris_D_pos)) ∧
       Disjoint (surf2Verts K'.n tris_D_neg) (surf2Verts K'.n tris_D_pos) ∧
       R_neg.Nonempty ∧ R_pos.Nonempty ∧ Disjoint R_neg R_pos ∧
       (Finset.biUnion R_neg id).card = R_neg.card ∧
       (Finset.biUnion R_pos id).card = R_pos.card ∧
       Disjoint (Finset.biUnion R_neg id) (Finset.biUnion R_pos id) ∧
       surf2Verts K'.n tris_rem ∩ surf2Verts K'.n (tris_A_left ++ tris_A_right) =
         Finset.biUnion (R_neg ∪ R_pos) id ∧
       surf2Verts K'.n tris_rem ∩ surf2Verts K'.n (tris_D_neg ++ tris_D_pos) =
         Finset.biUnion (R_neg ∪ R_pos) id ∧
       surf2Edges K'.n tris_rem ∩ surf2Edges K'.n (tris_A_left ++ tris_A_right) =
         R_neg ∪ R_pos ∧
       surf2Edges K'.n tris_rem ∩ surf2Edges K'.n (tris_D_neg ++ tris_D_pos) =
         R_neg ∪ R_pos ∧
       (∀ e ∈ R_neg, e ∈ surf2Edges K'.n tris_D_neg) ∧
       (∀ e ∈ R_pos, e ∈ surf2Edges K'.n tris_D_pos) ∧
       I₁.Nonempty ∧ I₂.Nonempty ∧ Disjoint I₁ I₂ ∧
       Disjoint (Finset.biUnion I₁ id) (Finset.biUnion I₂ id) ∧
       (Finset.biUnion I₁ id).card = I₁.card + 1 ∧
       (Finset.biUnion I₂ id).card = I₂.card + 1 ∧
       surf2Verts K'.n tris_A_left ∩ surf2Verts K'.n tris_A_right =
         Finset.biUnion (I₁ ∪ I₂) id ∧
       surf2Edges K'.n tris_A_left ∩ surf2Edges K'.n tris_A_right = I₁ ∪ I₂ ∧
       Disjoint tris_A_left.toFinset tris_A_right.toFinset ∧
       ContinuousOn γ_neg (Set.Icc (0 : ℝ) 1) ∧ γ_neg 0 = γ_neg 1 ∧
       Set.MapsTo γ_neg (Set.Icc (0 : ℝ) 1)
         (surf2Carrier K'.n tris_rem ∩ surf2Carrier K'.n tris_D_neg) ∧
       ¬ IsZHNullhomotopicLoopIn (surf2Carrier K'.n tris_rem) γ_neg ∧
       ContinuousOn γ_pos (Set.Icc (0 : ℝ) 1) ∧ γ_pos 0 = γ_pos 1 ∧
       Set.MapsTo γ_pos (Set.Icc (0 : ℝ) 1)
         (surf2Carrier K'.n tris_rem ∩ surf2Carrier K'.n tris_D_pos) ∧
       ¬ IsZHNullhomotopicLoopIn (surf2Carrier K'.n tris_rem) γ_pos ∧
       (∃ p_neg ∈ surf2Carrier K'.n tris_D_neg \ surf2Carrier K'.n tris_rem,
         ∃ r_neg : (Fin K'.n → ℝ) → (Fin K'.n → ℝ),
           ContinuousOn r_neg (surf2Carrier K'.n tris_D_neg \ {p_neg}) ∧
           Set.MapsTo r_neg (surf2Carrier K'.n tris_D_neg \ {p_neg})
             (surf2Carrier K'.n tris_rem ∩ surf2Carrier K'.n tris_D_neg) ∧
           (∀ w ∈ surf2Carrier K'.n tris_rem ∩ surf2Carrier K'.n tris_D_neg, r_neg w = w)) ∧
       (∃ p_pos ∈ surf2Carrier K'.n tris_D_pos \ surf2Carrier K'.n tris_rem,
         ∃ r_pos : (Fin K'.n → ℝ) → (Fin K'.n → ℝ),
           ContinuousOn r_pos (surf2Carrier K'.n tris_D_pos \ {p_pos}) ∧
           Set.MapsTo r_pos (surf2Carrier K'.n tris_D_pos \ {p_pos})
             (surf2Carrier K'.n tris_rem ∩ surf2Carrier K'.n tris_D_pos) ∧
           (∀ w ∈ surf2Carrier K'.n tris_rem ∩ surf2Carrier K'.n tris_D_pos, r_pos w = w)))

noncomputable def fc1tEmbedSub {n : ℕ} (S : Finset (Fin n)) :
    (Fin S.card → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun w := ∑ i : Fin S.card, w i • Pi.single ((S.equivFin.symm i).1) (1 : ℝ)
  map_add' u v := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r u := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]


def IsFC1TSelectedTorus (W₁₁ K : ZHCombMan3)
    (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
    (X₀ : Finset (Fin K.n)) (σ_side : Fin K.n → ℤ) (W_loop : List (Fin K.n))
    (C₁ : Finset (Fin K.n)) (tris_ori : List (CombTri C₁.card)) : Prop :=
  let F₁ := (fc1SurfTris K X₀).filter (fun f => decide (f ⊆ C₁))
  let vOf : Fin C₁.card → Fin K.n := fun i => (C₁.equivFin.symm i).1
  C₁ ∈ fc1SurfComps K X₀ ∧
  C₁ ⊆ X₀ ∧
  IsClosedCombSurf2 K.n F₁ ∧
  surf2Verts K.n F₁ = C₁ ∧
  IsSimpleGraphConn C₁ F₁ ∧
  IsClosedOriSurf2 C₁.card tris_ori ∧
  (tris_ori.map dTriFinset).Nodup ∧
  (∀ f : Finset (Fin K.n),
    f ∈ F₁ ↔ ∃ τ ∈ tris_ori, f = {vOf τ.1, vOf τ.2.1, vOf τ.2.2}) ∧
  (∀ τ ∈ tris_ori,
    ∃ t_pos ∈ K.tets,
      ({vOf τ.1, vOf τ.2.1, vOf τ.2.2} : Finset (Fin K.n)) ⊆ zhTetFinset t_pos ∧
      (∀ u ∈ zhTetFinset t_pos \ {vOf τ.1, vOf τ.2.1, vOf τ.2.2}, σ_side u = 1) ∧
      zhTetHasOrientedFace t_pos (vOf τ.1) (vOf τ.2.1) (vOf τ.2.2) = true) ∧
  (C₁.card : ℤ) - ((combUndirEdges C₁.card tris_ori).card : ℤ) + (tris_ori.length : ℤ) = 0 ∧
  (∀ t ∈ K.tets, (zhTetFinset t ∩ C₁).Nonempty →
    zhTetFinset t ∩ X₀ = zhTetFinset t ∩ C₁) ∧
  (∀ e : Finset (Fin K.n), e.card = 2 → e ⊆ C₁ →
    (∃ t ∈ K.tets, e ⊆ zhTetFinset t) → e ∈ surf2Edges K.n F₁) ∧
  (∀ f : Finset (Fin K.n), f.card = 3 → f ⊆ C₁ →
    (∃ t ∈ K.tets, f ⊆ zhTetFinset t) → f ∈ F₁) ∧
  fc1WalkCrossMod2 C₁ σ_side W_loop = 1 ∧
  (∀ γ : ℝ → (Fin K.n → ℝ),
    ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
    γ 0 = γ 1 →
    Set.MapsTo γ (Set.Icc (0 : ℝ) 1) (surf2Carrier K.n F₁) →
    IsZHNullhomotopicLoopIn W₁₁.carrier (ι_K ∘ γ) →
    IsZHNullhomotopicLoopIn (surf2Carrier K.n F₁) γ)


noncomputable def fc1tAddZ2 (p : ℝ × ℝ) (m : ℤ × ℤ) : ℝ × ℝ :=
  (p.1 + (m.1 : ℝ), p.2 + (m.2 : ℝ))


noncomputable def fc1tLiftTri2D {N₂ : ℕ} (pFund : Fin N₂ → ℝ × ℝ)
    (sh₁ sh₂ : CombTri N₂ → ℤ × ℤ) (τ : CombTri N₂) (m : ℤ × ℤ) :
    (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) :=
  (fc1tAddZ2 (pFund τ.1) m,
   fc1tAddZ2 (pFund τ.2.1) ((sh₁ τ).1 + m.1, (sh₁ τ).2 + m.2),
   fc1tAddZ2 (pFund τ.2.2) ((sh₂ τ).1 + m.1, (sh₂ τ).2 + m.2))


def IsFC1TPeriodicSqGeom {N₂ : ℕ} (tris₂ : List (CombTri N₂))
    (pFund : Fin N₂ → ℝ × ℝ) (sh₁ sh₂ : CombTri N₂ → ℤ × ℤ) : Prop :=
  IsClosedOriSurf2 N₂ tris₂ ∧
  (tris₂.map dTriFinset).Nodup ∧
  Function.Injective pFund ∧
  (∀ u : Fin N₂,
    -(1 / 2 : ℝ) < (pFund u).1 ∧ (pFund u).1 ≤ 1 / 2 ∧
    -(1 / 2 : ℝ) < (pFund u).2 ∧ (pFund u).2 ≤ 1 / 2) ∧
  (∀ τ ∈ tris₂,
    let T := fc1tLiftTri2D pFund sh₁ sh₂ τ (0, 0)
    |(T.2.1 - T.1).1| < 1 / 3 ∧ |(T.2.1 - T.1).2| < 1 / 3 ∧
    |(T.2.2 - T.1).1| < 1 / 3 ∧ |(T.2.2 - T.1).2| < 1 / 3 ∧
    |(T.2.2 - T.2.1).1| < 1 / 3 ∧ |(T.2.2 - T.2.1).2| < 1 / 3 ∧
    0 < det2D (T.2.1 - T.1) (T.2.2 - T.1)) ∧
  (∀ τ₁ ∈ tris₂, ∀ m₁ : ℤ × ℤ, ∀ τ₂ ∈ tris₂, ∀ m₂ : ℤ × ℤ,
    let T₁ := fc1tLiftTri2D pFund sh₁ sh₂ τ₁ m₁
    let T₂ := fc1tLiftTri2D pFund sh₁ sh₂ τ₂ m₂
    ((τ₁, m₁) ≠ (τ₂, m₂) → Disjoint (interior (triHull2D T₁)) (interior (triHull2D T₂))) ∧
    triHull2D T₁ ∩ triHull2D T₂ = convexHull ℝ (tri2Verts T₁ ∩ tri2Verts T₂)) ∧
  (∀ q : ℝ × ℝ, ∃ τ ∈ tris₂, ∃ m : ℤ × ℤ,
    q ∈ triHull2D (fc1tLiftTri2D pFund sh₁ sh₂ τ m))


def IsFC1TSurfRefinement {N₁ : ℕ} (tris_ori : List (CombTri N₁))
    (N₂ : ℕ) (tris₂ : List (CombTri N₂))
    (ι_surf : (Fin N₂ → ℝ) →ₗ[ℝ] (Fin N₁ → ℝ)) : Prop :=
  let F₁_std := tris_ori.map dTriFinset
  let F₂_std := tris₂.map dTriFinset
  IsClosedOriSurf2 N₂ tris₂ ∧
  (tris₂.map dTriFinset).Nodup ∧
  Set.InjOn ι_surf (surf2Carrier N₂ F₂_std) ∧
  ι_surf '' (surf2Carrier N₂ F₂_std) = surf2Carrier N₁ F₁_std ∧
  (∀ v : Fin N₁, ∃! u : Fin N₂, ι_surf (Pi.single u 1) = Pi.single v 1) ∧
  (∀ τ ∈ tris₂, ∃ σ ∈ tris_ori,
    (∀ u ∈ dTriFinset τ, ι_surf (Pi.single u 1) ∈ simplexCarrier N₁ (dTriFinset σ)) ∧
    let p0 := ι_surf (Pi.single τ.1 1)
    let p1 := ι_surf (Pi.single τ.2.1 1)
    let p2 := ι_surf (Pi.single τ.2.2 1)
    0 < det2D (p1 σ.2.1 - p0 σ.2.1, p1 σ.2.2 - p0 σ.2.2)
              (p2 σ.2.1 - p0 σ.2.1, p2 σ.2.2 - p0 σ.2.2)) ∧
  (∀ a b : Fin N₁, (a, b) ∈ combDirEdges tris_ori →
    ∃ ch : List (Fin N₂),
      2 ≤ ch.length ∧
      ch.Nodup ∧
      (∀ h0 : 0 < ch.length, ι_surf (Pi.single (ch[0]'h0) 1) = Pi.single a 1) ∧
      (∀ hL : ch.length - 1 < ch.length,
        ι_surf (Pi.single (ch[ch.length - 1]'hL) 1) = Pi.single b 1) ∧
      (∀ k : ℕ, ∀ hk : k + 1 < ch.length,
        let u₀ := ch[k]'(Nat.lt_of_succ_lt hk)
        let u₁ := ch[k + 1]'hk
        ι_surf (Pi.single u₀ 1) b < ι_surf (Pi.single u₁ 1) b ∧
        (u₀, u₁) ∈ combDirEdges tris₂) ∧
      (∀ u : Fin N₂, ι_surf (Pi.single u 1) ∈ simplexCarrier N₁ {a, b} ↔ u ∈ ch) ∧
      (∀ e ∈ surf2Edges N₂ F₂_std,
        (∀ u ∈ e, ι_surf (Pi.single u 1) ∈ simplexCarrier N₁ {a, b}) →
        ∃ k : ℕ, ∃ hk : k + 1 < ch.length,
          e = {ch[k]'(Nat.lt_of_succ_lt hk), ch[k + 1]'hk}))


def IsFC1TTwoSidedTorusInMan3 {n_amb : ℕ} (K' : ZHCombMan3)
    (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin n_amb → ℝ))
    (σ'_side : Fin K'.n → ℤ)
    (N₂ : ℕ) (tris₂ : List (CombTri N₂)) (vMap : Fin N₂ → Fin K'.n) : Prop :=
  let C'₁ : Finset (Fin K'.n) := Finset.univ.image vMap
  IsFC1CombMan3 K' ∧
  Set.InjOn ι_K' K'.carrier ∧
  Function.Injective vMap ∧
  (∀ t ∈ K'.tets, ¬ (zhTetFinset t ⊆ C'₁)) ∧
  (∀ e : Finset (Fin K'.n), e.card = 2 → e ⊆ C'₁ →
    (∃ t ∈ K'.tets, e ⊆ zhTetFinset t) →
    ∃ τ ∈ tris₂, e ⊆ {vMap τ.1, vMap τ.2.1, vMap τ.2.2}) ∧
  (∀ f : Finset (Fin K'.n), f.card = 3 → f ⊆ C'₁ →
    (∃ t ∈ K'.tets, f ⊆ zhTetFinset t) →
    ∃ τ ∈ tris₂, f = {vMap τ.1, vMap τ.2.1, vMap τ.2.2}) ∧
  (∀ τ ∈ tris₂,
    let f := ({vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset (Fin K'.n))
    (∃ t_neg ∈ K'.tets, f ⊆ zhTetFinset t_neg ∧
      ∀ w ∈ zhTetFinset t_neg \ f, σ'_side w = -1) ∧
    (∃ t_pos ∈ K'.tets, f ⊆ zhTetFinset t_pos ∧
      (∀ w ∈ zhTetFinset t_pos \ f, σ'_side w = 1) ∧
      zhTetHasOrientedFace t_pos (vMap τ.1) (vMap τ.2.1) (vMap τ.2.2) = true)) ∧
  (∀ t ∈ K'.tets, (zhTetFinset t ∩ C'₁).Nonempty →
    ∀ v ∈ zhTetFinset t, ∀ f : Finset (Fin K'.n), K'.isBdryFace f → v ∉ f) ∧
  (∀ v : Fin K'.n, σ'_side v = 0 ↔ v ∈ C'₁) ∧
  (∀ t ∈ K'.tets, (zhTetFinset t ∩ C'₁).Nonempty →
    ∀ v ∈ zhTetFinset t, v ∉ C'₁ → (σ'_side v = -1 ∨ σ'_side v = 1)) ∧
  (∀ t ∈ K'.tets, (zhTetFinset t ∩ C'₁).Nonempty →
    ¬ ((∃ u ∈ zhTetFinset t, σ'_side u = -1) ∧ (∃ w ∈ zhTetFinset t, σ'_side w = 1)))


def fc1tDualBicollarSet {n_amb : ℕ} (K' : ZHCombMan3)
    (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin n_amb → ℝ))
    {N₂ : ℕ} (vMap : Fin N₂ → Fin K'.n) : Set (Fin n_amb → ℝ) :=
  {x : Fin n_amb → ℝ | ∃ (u : Fin N₂) (s₁ s₂ : Finset (Fin K'.n))
    (t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n),
    t ∈ K'.tets ∧
    ({vMap u} : Finset (Fin K'.n)) ⊂ s₁ ∧ s₁ ⊂ s₂ ∧ s₂ ⊂ zhTetFinset t ∧
    x ∈ ι_K' '' convexHull ℝ ({simpBarycenter K'.n {vMap u},
      simpBarycenter K'.n s₁, simpBarycenter K'.n s₂,
      simpBarycenter K'.n (zhTetFinset t)} : Set (Fin K'.n → ℝ))}


def fc1tDualLidSet {n_amb : ℕ} (K' : ZHCombMan3)
    (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin n_amb → ℝ))
    (σ'_side : Fin K'.n → ℤ) {N₂ : ℕ} (vMap : Fin N₂ → Fin K'.n)
    (posSide : Bool) : Set (Fin n_amb → ℝ) :=
  let sgn : ℤ := if posSide then 1 else -1
  {x : Fin n_amb → ℝ | ∃ (u : Fin N₂) (w : Fin K'.n) (s₂ : Finset (Fin K'.n))
    (t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n),
    t ∈ K'.tets ∧ σ'_side w = sgn ∧
    ({vMap u, w} : Finset (Fin K'.n)) ⊂ s₂ ∧ s₂ ⊂ zhTetFinset t ∧
    x ∈ ι_K' '' convexHull ℝ ({simpBarycenter K'.n {vMap u, w},
      simpBarycenter K'.n s₂,
      simpBarycenter K'.n (zhTetFinset t)} : Set (Fin K'.n → ℝ))}

noncomputable abbrev cut2SurfTris (K : ZHCombMan3) (X₀ : Finset (Fin K.n)) :
    List (Finset (Fin K.n)) :=
  fc1SurfTris K X₀


noncomputable abbrev cut2SurfComps (K : ZHCombMan3) (X₀ : Finset (Fin K.n)) :
    Finset (Finset (Fin K.n)) :=
  fc1SurfComps K X₀


noncomputable def cut2CompWeight (K : ZHCombMan3) (X₀ C : Finset (Fin K.n)) : ℕ :=
  let trisC := (cut2SurfTris K X₀).filter (fun f => decide (f ⊆ C))
  let chiC : ℤ := (C.card : ℤ) - ((surf2Edges K.n trisC).card : ℤ) + (trisC.length : ℤ)
  @ite _ (surf2BdryEdges K.n trisC).Nonempty (Classical.propDecidable _)
    (-chiC).toNat (1 - chiC).toNat


noncomputable def cut2CompMeasure (K : ZHCombMan3) (X₀ : Finset (Fin K.n)) : ℕ :=
  ∑ C ∈ cut2SurfComps K X₀, cut2CompWeight K X₀ C


def hsIsLidBdryEdge (R M₀ M_s : ℕ) (ownerK : Fin M_s → Fin M₀)
    (firstIdx lastIdx : Fin M₀ → Fin M_s)
    (e : HSTopKey M₀ M_s × HSTopKey M₀ M_s) : Prop :=
  (∃ m : Fin M_s,
    let mp1 : Fin M_s := ⟨(m.val + 1) % M_s, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
    ownerK m = ownerK mp1 ∧ e = (HSTopKey.wedge m, HSTopKey.wedge mp1)) ∨
  (∃ k : Fin M₀,
    let kp1 : Fin M₀ := ⟨(k.val + 1) % M₀, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
    e = (HSTopKey.wedge (lastIdx k), HSTopKey.edgeD (R + k.val) (R + kp1.val)) ∨
    e = (HSTopKey.edgeD (R + k.val) (R + kp1.val), HSTopKey.edgeD (R + kp1.val) (R + k.val)) ∨
    e = (HSTopKey.edgeD (R + kp1.val) (R + k.val), HSTopKey.wedge (firstIdx kp1)))


def hsIsSliceBdry011 (R M₀ M_s : ℕ) (ownerK : Fin M_s → Fin M₀)
    (firstIdx lastIdx : Fin M₀ → Fin M_s)
    (g : ℕ × HSTopKey M₀ M_s × HSTopKey M₀ M_s) : Prop :=
  (∃ m : Fin M_s,
    let mp1 : Fin M_s := ⟨(m.val + 1) % M_s, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
    let k := ownerK m
    ownerK m = ownerK mp1 ∧
    g = (R + k.val, HSTopKey.wedge m, HSTopKey.wedge mp1)) ∨
  (∃ k : Fin M₀,
    let kp1 : Fin M₀ := ⟨(k.val + 1) % M₀, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
    g = (R + k.val, HSTopKey.wedge (lastIdx k),
         HSTopKey.edgeD (R + k.val) (R + kp1.val)) ∨
    g = (R + kp1.val, HSTopKey.edgeD (R + k.val) (R + kp1.val),
         HSTopKey.edgeD (R + kp1.val) (R + k.val)) ∨
    g = (R + kp1.val, HSTopKey.edgeD (R + kp1.val) (R + k.val),
         HSTopKey.wedge (firstIdx kp1)))


def hsPkKeySpec (R M₀ M_s : ℕ) (idxTris : List (ℕ × ℕ × ℕ))
    (ownerK : Fin M_s → Fin M₀) (firstIdx lastIdx : Fin M₀ → Fin M_s)
    (fanBdryV fanBdryC : Fin M₀ → List ℕ) (R_pk : Fin M₀ → ℕ) : Prop :=
  ∀ k : Fin M₀,
    let pkBdry := hsPkBdryKeys R M₀ M_s firstIdx lastIdx fanBdryV fanBdryC k
    let M_pk := pkBdry.length
    let mp := hsMapPkKey R M₀ M_s firstIdx lastIdx fanBdryV fanBdryC R_pk k
    let bdry_pk := (List.range M_pk).map (fun r => (R_pk k + r, R_pk k + (r + 1) % M_pk))
    let kp1 : Fin M₀ := ⟨(k.val + 1) % M₀, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
    let km1 : Fin M₀ := ⟨(k.val + M₀ - 1) % M₀, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
    (∀ i₁ i₂ : ℕ, i₁ < R_pk k + M_pk → i₂ < R_pk k + M_pk → mp i₁ = mp i₂ → i₁ = i₂) ∧
    (∀ i : ℕ, i < R_pk k + M_pk →
      (∃ r < R_pk k, mp i = HSTopKey.pkInt k r) ∨
      (∃ m : Fin M_s, ownerK m = k ∧ mp i = HSTopKey.wedge m) ∨
      (∃ x : ℕ, mp i = HSTopKey.edgeD (R + k.val) x) ∨
      (∃ c : ℕ, mp i = HSTopKey.mid c (R + k.val))) ∧
    (∀ e₁ e₂ : HSTopKey M₀ M_s,
      (∃ p ∈ bdry_pk, (mp p.1, mp p.2) = (e₁, e₂)) ↔
        (∃ m : Fin M_s,
          let mp1 : Fin M_s := ⟨(m.val + 1) % M_s, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
          ownerK m = k ∧ ownerK m = ownerK mp1 ∧
          (e₁, e₂) = (HSTopKey.wedge m, HSTopKey.wedge mp1)) ∨
        (e₁, e₂) = (HSTopKey.wedge (lastIdx k), HSTopKey.edgeD (R + k.val) (R + kp1.val)) ∨
        (e₁, e₂) = (HSTopKey.edgeD (R + k.val) (R + km1.val), HSTopKey.wedge (firstIdx k)) ∨
        (∃ c v : ℕ, (c, R + k.val, v) ∈ idxTris ∧
          (e₁, e₂) = (HSTopKey.edgeD (R + k.val) v, HSTopKey.mid c (R + k.val))) ∨
        (∃ c u : ℕ, (c, u, R + k.val) ∈ idxTris ∧
          (e₁, e₂) = (HSTopKey.mid c (R + k.val), HSTopKey.edgeD (R + k.val) u)))

def fc1tCast0 {n₀ m : ℕ} (u : Fin n₀) : Fin (n₀ + m) :=
  ⟨u.val, Nat.lt_of_lt_of_le u.isLt (Nat.le_add_right n₀ m)⟩


def fc1tMidVert (n₀ : ℕ) {m : ℕ} (j : Fin m) : Fin (n₀ + m) :=
  ⟨n₀ + j.val, Nat.add_lt_add_left j.isLt n₀⟩


def fc1tPairFinset {α : Type} [DecidableEq α] (p : α × α) : Finset α :=
  {p.1, p.2}


def fc1tBisectTets {n : ℕ} (tets : List (Fin n × Fin n × Fin n × Fin n))
    (a b : Fin n) : List (Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1)) :=
  tets.flatMap (fun t =>
    if a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t then
      [fc1iMapTet4 (fc1iRepVert b) t, fc1iMapTet4 (fc1iRepVert a) t]
    else
      [fc1iMapTet4 Fin.castSucc t])


def fc1tIterTets {n₀ : ℕ} : ∀ (m : ℕ),
    List (Fin n₀ × Fin n₀ × Fin n₀ × Fin n₀) →
    (Fin m → Fin n₀ × Fin n₀) →
    List (Fin (n₀ + m) × Fin (n₀ + m) × Fin (n₀ + m) × Fin (n₀ + m))
  | 0, tets₀, _ => tets₀
  | r + 1, tets₀, e_fn =>
      let prev := fc1tIterTets r tets₀ (fun j => e_fn j.castSucc)
      let p := e_fn (Fin.last r)
      fc1tBisectTets prev (fc1tCast0 p.1) (fc1tCast0 p.2)


abbrev fc1tIterMan (K₀ : ZHCombMan3) (m : ℕ) (e_fn : Fin m → Fin K₀.n × Fin K₀.n) :
    ZHCombMan3 where
  n := K₀.n + m
  tets := fc1tIterTets m K₀.tets e_fn


noncomputable def fc1tIterIncl {n₀ N_W : ℕ} : ∀ (m : ℕ),
    ((Fin n₀ → ℝ) →ₗ[ℝ] (Fin N_W → ℝ)) →
    (Fin m → Fin n₀ × Fin n₀) →
    ((Fin (n₀ + m) → ℝ) →ₗ[ℝ] (Fin N_W → ℝ))
  | 0, ι₀, _ => ι₀
  | r + 1, ι₀, e_fn =>
      let prev := fc1tIterIncl r ι₀ (fun j => e_fn j.castSucc)
      let p := e_fn (Fin.last r)
      fc1iMidIncl prev (fc1tCast0 p.1) (fc1tCast0 p.2)


def fc1tSliceVerts (n₀ m : ℕ) : Finset (Fin (n₀ + m)) :=
  Finset.univ.filter (fun v => n₀ ≤ v.val)


def fc1tSideSign {n₀ : ℕ} (m : ℕ) (σ₀ : Fin n₀ → ℤ) (v : Fin (n₀ + m)) : ℤ :=
  if h : v.val < n₀ then σ₀ ⟨v.val, h⟩ else 0


def fc1tSubdivWalk {n₀ m : ℕ} (W₀ : List (Fin n₀)) (e_fn : Fin m → Fin n₀ × Fin n₀) :
    List (Fin (n₀ + m)) :=
  (List.finRange W₀.length).flatMap (fun k =>
    let u := W₀[k.val]'k.isLt
    let v := W₀[(k.val + 1) % W₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
    match (List.finRange m).find? (fun j => decide (fc1tPairFinset (e_fn j) = {u, v})) with
    | some j => [fc1tCast0 u, fc1tMidVert n₀ j]
    | none   => [fc1tCast0 u])


def IsFC1tValidCrossData (W₁₁ K₀ : ZHCombMan3)
    (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
    (ι_K₀ : (Fin K₀.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
    (σ₀ : Fin K₀.n → ℤ)
    (m : ℕ)
    (e_fn : Fin m → Fin K₀.n × Fin K₀.n) : Prop :=
  0 < m ∧
  (∀ v : Fin K₀.n, σ₀ v = -1 ∨ σ₀ v = 1) ∧
  (∀ i j : Fin m, fc1tPairFinset (e_fn i) = fc1tPairFinset (e_fn j) → i = j) ∧
  (∀ j : Fin m,
    (e_fn j).1 ≠ (e_fn j).2 ∧
    σ₀ (e_fn j).1 ≠ σ₀ (e_fn j).2 ∧
    ∃ t ∈ K₀.tets, (e_fn j).1 ∈ zhTetFinset t ∧ (e_fn j).2 ∈ zhTetFinset t) ∧
  (∀ t ∈ K₀.tets,
    (∃ j : Fin m, fc1tPairFinset (e_fn j) ⊆ zhTetFinset t) →
    (∀ u ∈ zhTetFinset t, ∀ v ∈ zhTetFinset t,
      (∃ j : Fin m, fc1tPairFinset (e_fn j) = {u, v}) ↔ σ₀ u ≠ σ₀ v) ∧
    Disjoint (ι_K₀ '' zhSimplexCarrier K₀.n (zhTetFinset t))
      (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (3 / 8)) ∧
    (∀ v ∈ zhTetFinset t, ∀ f : Finset (Fin K₀.n), K₀.isBdryFace f → v ∉ f))

def fc1HalfCubePlusSet : Set R3 :=
  {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2}


def fc1FlatPyrPlusSet : Set R3 :=
  {y : R3 | 0 ≤ y 2 ∧ y 2 ≤ 1 ∧ max (|y 0|) (|y 1|) ≤ y 2}


noncomputable def fc1HalfCubeToPyr (x : R3) : R3 :=
  BraidClosure.mkR3 (pbtcHCP_Theta (x 0) (x 2)) (pbtcHCP_Theta (x 1) (x 2))
    (max (max (|x 0|) (|x 1|)) (x 2))


noncomputable def fc1PyrToHalfCube (y : R3) : R3 :=
  let x₂ := min (y 2) (2 * (y 2 - max (|y 0|) (|y 1|)))
  BraidClosure.mkR3 (pbtcHCP_ThetaInv (y 0) x₂) (pbtcHCP_ThetaInv (y 1) x₂) x₂


noncomputable def fc1PyrConePsi {N : ℕ} (v : Fin N) (Φ : ℝ × ℝ → (Fin N → ℝ))
    (y : R3) : Fin N → ℝ :=
  if y 2 ≤ 0 then Pi.single v 1
  else (1 - y 2) • Pi.single v 1 + y 2 • Φ ((y 2)⁻¹ * y 0, (y 2)⁻¹ * y 1)


noncomputable def fc1PyrConePhi {N : ℕ} (v : Fin N) (Φ_inv : (Fin N → ℝ) → ℝ × ℝ)
    (w : Fin N → ℝ) : R3 :=
  let s := 1 - w v
  if s ≤ 0 then 0
  else
    let p := Φ_inv (s⁻¹ • (w - w v • Pi.single v 1))
    BraidClosure.mkR3 (s * p.1) (s * p.2) s

def IsSSBCRescaledSurgeredCollarSys (N : ZHCombMan3)
    (_B_in _B_out : Set (Fin N.n → ℝ))
    (m : ℕ)
    (S_fam : Fin m → PBTCCombSurf2)
    (ι_fam : (j : Fin m) → Fin (S_fam j).n → Fin N.n)
    (bic_fam : (j : Fin m) → (Fin (S_fam j).n → ℝ) × ℝ → (Fin N.n → ℝ))
    (U_pos U_neg : Set (Fin N.n → ℝ))
    (u_N : Fin N.n → ℝ)
    (c_in c_out : ℝ)
    (j_a : Fin m)
    (E_N E_hat : R3 → (Fin N.n → ℝ))
    (X_0 S_all U_pos_new U_neg_new : Set (Fin N.n → ℝ))
    (B_all : (Fin N.n → ℝ) × ℝ → (Fin N.n → ℝ))
    (π_surf : (Fin N.n → ℝ) → (Fin N.n → ℝ))
    (τ_B : (Fin N.n → ℝ) → ℝ)
    (Λ : List (Fin N.n → ℝ)) : Prop :=
  let S_orig : Fin m → Set (Fin N.n → ℝ) :=
    fun j => pbtcPushLinear (ι_fam j) '' (S_fam j).carrier
  let X_rem : Set (Fin N.n → ℝ) :=
    S_orig j_a \ E_hat '' {x ∈ ssbcPlugBox | |x 2| < 1 / 2}
  IsZHChartPAOn ssbcPlugBox E_hat ∧
  Set.InjOn E_hat ssbcPlugBox ∧
  (∀ x ∈ closedCube3 1, E_hat x = E_N x) ∧
  Set.MapsTo E_hat ssbcPlugBox
    {w ∈ N.carrier \ N.bdryCarrier | pecsLinEval u_N w ∈ Set.Ioo c_in c_out} ∧
  (∀ x ∈ ssbcPlugBox, 1 ≤ max (|x 0|) (|x 1|) →
    E_hat x ∈ bic_fam j_a '' ((S_fam j_a).carrier ×ˢ Set.Icc (-1 : ℝ) 1)) ∧
  (∀ j : Fin m, j ≠ j_a →
    Disjoint (E_hat '' ssbcPlugBox) (bic_fam j '' ((S_fam j).carrier ×ˢ Set.Icc (-1 : ℝ) 1))) ∧
  (∀ x ∈ ssbcPlugBox, max (|x 0|) (|x 1|) = 3 / 2 → E_hat x ∈ S_orig j_a) ∧
  (∀ w ∈ S_orig j_a ∩ E_hat '' ssbcPlugBox,
    ∃ x ∈ ssbcPlugBox, max (|x 0|) (|x 1|) = 3 / 2 ∧ E_hat x = w) ∧
  IsCompact X_0 ∧
  IsCompact S_all ∧
  X_0 = (X_rem ∪ E_hat '' ssbcLidPos ∪ E_hat '' ssbcLidNeg) ∧
  (∀ w ∈ X_0,
    ∃ γ : ℝ → (Fin N.n → ℝ), ContinuousOn γ (Set.Icc (0 : ℝ) 1) ∧
      Set.MapsTo γ (Set.Icc (0 : ℝ) 1) X_0 ∧ γ 0 = w ∧
      (γ 1 ∈ E_hat '' ssbcLidPos ∨ γ 1 ∈ E_hat '' ssbcLidNeg)) ∧
  S_all = X_0 ∪ ⋃ j ∈ (Finset.univ.erase j_a), S_orig j ∧
  Disjoint X_0 (⋃ j ∈ (Finset.univ.erase j_a), S_orig j) ∧
  ContinuousOn B_all (S_all ×ˢ Set.Icc (-2 : ℝ) 2) ∧
  Set.InjOn B_all (S_all ×ˢ Set.Icc (-2 : ℝ) 2) ∧
  Set.MapsTo B_all (S_all ×ˢ Set.Icc (-2 : ℝ) 2)
    {w ∈ N.carrier \ N.bdryCarrier | pecsLinEval u_N w ∈ Set.Ioo c_in c_out} ∧
  (∀ p ∈ S_all, B_all (p, 0) = p) ∧
  ContinuousOn π_surf (B_all '' (S_all ×ˢ Set.Icc (-2 : ℝ) 2)) ∧
  ContinuousOn τ_B (B_all '' (S_all ×ˢ Set.Icc (-2 : ℝ) 2)) ∧
  (∀ q ∈ S_all ×ˢ Set.Icc (-2 : ℝ) 2, π_surf (B_all q) = q.1 ∧ τ_B (B_all q) = q.2) ∧
  (∀ C : Set (Fin N.n → ℝ), C ⊆ S_all → IsClosed C → IsClosed (S_all \ C) →
    (∃ O₁ : Set (Fin N.n → ℝ), IsOpen O₁ ∧ O₁ ∩ N.carrier = B_all '' (C ×ˢ Set.Ioo (-1 : ℝ) 1)) ∧
    (∃ O₂ : Set (Fin N.n → ℝ), IsOpen O₂ ∧ O₂ ∩ N.carrier = B_all '' (C ×ˢ Set.Ioo (-2 : ℝ) 2))) ∧
  (∃ O_pos O_neg : Set (Fin N.n → ℝ),
    IsOpen O_pos ∧ IsOpen O_neg ∧ U_pos_new = O_pos ∩ N.carrier ∧ U_neg_new = O_neg ∩ N.carrier) ∧
  Disjoint U_pos_new U_neg_new ∧
  N.carrier \ S_all = U_pos_new ∪ U_neg_new ∧
  N.bdryCarrier ∩ U_pos_new = N.bdryCarrier ∩ U_pos ∧
  N.bdryCarrier ∩ U_neg_new = N.bdryCarrier ∩ U_neg ∧
  (∀ p ∈ X_0,
    (∀ s ∈ Set.Ico (-2 : ℝ) 0, B_all (p, s) ∈ U_neg_new) ∧
    (∀ s ∈ Set.Ioc (0 : ℝ) 2, B_all (p, s) ∈ U_pos_new)) ∧
  (∀ j : Fin m, j ≠ j_a →
    ((∀ p ∈ S_orig j,
        (∀ s ∈ Set.Ico (-2 : ℝ) 0, B_all (p, s) ∈ U_neg_new) ∧
        (∀ s ∈ Set.Ioc (0 : ℝ) 2, B_all (p, s) ∈ U_pos_new)) ∨
     (∀ p ∈ S_orig j,
        (∀ s ∈ Set.Ico (-2 : ℝ) 0, B_all (p, s) ∈ U_pos_new) ∧
        (∀ s ∈ Set.Ioc (0 : ℝ) 2, B_all (p, s) ∈ U_neg_new)))) ∧
  (∀ t ∈ N.tets, ∀ P ⊆ zhSimplexCarrier N.n (zhTetFinset t),
    Convex ℝ P →
    (∀ ℓ ∈ Λ, (∀ w ∈ P, pecsLinEval ℓ w < 0) ∨ (∀ w ∈ P, pecsLinEval ℓ w = 0) ∨
      (∀ w ∈ P, 0 < pecsLinEval ℓ w)) →
    ((∀ S₀ ∈ ({S_all, S_orig j_a, X_rem, E_hat '' ssbcMidWall, E_hat '' ssbcLidPos, E_hat '' ssbcLidNeg,
          B_all '' (S_all ×ˢ {(-2 : ℝ)}), B_all '' (S_all ×ˢ {(-1 : ℝ)}),
          B_all '' (S_all ×ˢ {(1 : ℝ)}), B_all '' (S_all ×ˢ {(2 : ℝ)}),
          B_all '' (S_all ×ˢ Set.Icc (-2 : ℝ) (-1)),
          B_all '' (S_all ×ˢ Set.Icc (-1 : ℝ) 0),
          B_all '' (S_all ×ˢ Set.Icc (0 : ℝ) 1),
          B_all '' (S_all ×ˢ Set.Icc (1 : ℝ) 2)} : Set (Set (Fin N.n → ℝ))),
        P ⊆ S₀ ∨ Disjoint P S₀) ∧
     (∀ j : Fin m, ∀ f ∈ (S_fam j).tris,
        P ⊆ pbtcPushLinear (ι_fam j) '' zhSimplexCarrier (S_fam j).n (pbtcTriFinset f) ∨
        Disjoint P (pbtcPushLinear (ι_fam j) '' zhSimplexCarrier (S_fam j).n (pbtcTriFinset f))) ∧
     (∀ k : Fin 2, ∀ sgn ∈ ({(-1 : ℝ), 1} : Set ℝ),
        let wallFace := {x ∈ ssbcMidWall | x k.castSucc = sgn * (3 / 2 : ℝ)}
        P ⊆ E_hat '' wallFace ∨ Disjoint P (E_hat '' wallFace)) ∧
     ((interior ((zhStdTetEmbed N.n t) ⁻¹' P)).Nonempty →
        Disjoint P (B_all '' (S_all ×ˢ ({-2, -1, 0, 1, 2} : Set ℝ))) ∧
        Disjoint P (S_orig j_a)))) ∧
  (∀ v_pt ∈ S_all, ∀ s₀ ∈ ({(-1 : ℝ), 0, 1} : Set ℝ),
    ∃ (χ_loc : (Fin N.n → ℝ) → ℝ × ℝ) (V_loc : Set (Fin N.n → ℝ)),
      χ_loc v_pt = (0, 0) ∧
      IsOpen V_loc ∧
      B_all (v_pt, s₀) ∈ V_loc ∧
      V_loc ∩ N.carrier ⊆ B_all '' (S_all ×ˢ Set.Icc (s₀ - 1) (s₀ + 1)) ∧
      (∀ t ∈ N.tets, ∀ C ⊆ zhSimplexCarrier N.n (zhTetFinset t),
        Convex ℝ C → B_all (v_pt, s₀) ∈ C →
        (∀ ℓ ∈ Λ, (∀ w ∈ C, pecsLinEval ℓ w ≤ 0) ∨ (∀ w ∈ C, 0 ≤ pecsLinEval ℓ w)) →
        C ⊆ closure (V_loc ∩ N.carrier) ∩ B_all '' (S_all ×ˢ Set.Icc (s₀ - 1) (s₀ + 1)) ∧
        ∃ A_loc : (Fin N.n → ℝ) →ᵃ[ℝ] R3,
          ∀ w ∈ C, A_loc w =
            BraidClosure.mkR3 (χ_loc (π_surf w)).1 (χ_loc (π_surf w)).2 (τ_B w - s₀)) ∧
      Set.InjOn (fun w => BraidClosure.mkR3 (χ_loc (π_surf w)).1 (χ_loc (π_surf w)).2 (τ_B w - s₀))
        (closure (V_loc ∩ N.carrier) ∩ B_all '' (S_all ×ˢ Set.Icc (s₀ - 1) (s₀ + 1))) ∧
      (∀ r > 0, ∃ δ > 0,
        Metric.ball (0 : R3) δ ⊆
          (fun w => BraidClosure.mkR3 (χ_loc (π_surf w)).1 (χ_loc (π_surf w)).2 (τ_B w - s₀)) ''
            (Metric.ball (B_all (v_pt, s₀)) r ∩ N.carrier ∩
              B_all '' (S_all ×ˢ Set.Icc (s₀ - 1) (s₀ + 1))))) ∧
  (∀ p₀ p₁ p₂ : Fin N.n → ℝ,
    (∃ t ∈ N.tets, ∃ C ⊆ zhSimplexCarrier N.n (zhTetFinset t),
      Convex ℝ C ∧ C ⊆ S_all ∧ p₀ ∈ C ∧ p₁ ∈ C ∧ p₂ ∈ C ∧
      (∀ ℓ ∈ Λ, (∀ w ∈ C, pecsLinEval ℓ w ≤ 0) ∨ (∀ w ∈ C, 0 ≤ pecsLinEval ℓ w))) →
    IsZHChartPAOn (pecsStdTriPrism3 (-2) 2)
      (fun x => B_all ((1 - x 0 - x 1) • p₀ + x 0 • p₁ + x 1 • p₂, x 2))) ∧
  (∀ x₁ ∈ ssbcPlugBox, ∀ x₂ ∈ ssbcPlugBox,
    (∃ t ∈ N.tets, ∃ C ⊆ zhSimplexCarrier N.n (zhTetFinset t),
      Convex ℝ C ∧ E_hat x₁ ∈ C ∧ E_hat x₂ ∈ C ∧
      (∀ ℓ ∈ Λ, (∀ w ∈ C, pecsLinEval ℓ w ≤ 0) ∨ (∀ w ∈ C, 0 ≤ pecsLinEval ℓ w))) →
    ∀ α ∈ Set.Icc (0 : ℝ) 1,
      E_hat ((1 - α) • x₁ + α • x₂) = (1 - α) • E_hat x₁ + α • E_hat x₂)

noncomputable def nobsCapCutHeight (Φ₂₁ : R3 → R3) (σ ρ₀ s_star ε σ_side κ : ℝ) (x : R3) : ℝ :=
  σ_side * (Φ₂₁ (nobsCollarShear3 σ ρ₀ s_star ε x)) 2 - κ * (s_star + ε * x 2)


def nobsCapDomPoly (σ_side_sel : Bool) (qs : List (ℝ × ℝ)) : List (ℝ × ℝ) :=
  if σ_side_sel then
    qs ++ [(-1, 1), (-1, -1)]
  else
    qs.reverse ++ [(1, -1), (1, 1)]


def nobsCapTgtPoly (σ_side_sel : Bool) (σ_ori : ℝ) (ps : List (ℝ × ℝ)) : List (ℝ × ℝ) :=
  if σ_side_sel then
    ps ++ [(1, σ_ori), (1, -σ_ori)]
  else
    ps.reverse ++ [(1, -σ_ori), (1, σ_ori)]


def nobsCapDomVel (σ_side_sel : Bool) (vDom : List (ℝ × ℝ)) : List (ℝ × ℝ) :=
  if σ_side_sel then
    vDom ++ [(0, 0), (0, 0)]
  else
    vDom.reverse ++ [(0, 0), (0, 0)]


def nobsCapTgtVel (σ_side_sel : Bool) (vTgt : List (ℝ × ℝ)) : List (ℝ × ℝ) :=
  if σ_side_sel then
    vTgt ++ [(0, 0), (0, 0)]
  else
    vTgt.reverse ++ [(0, 0), (0, 0)]


def spcbVertV (j : Fin 4) : Fin 12 :=
  ⟨j.val, by omega⟩


def spcbVertM (j : Fin 4) : Fin 12 :=
  ⟨4 + j.val, by omega⟩


def spcbVertI (j : Fin 4) : Fin 12 :=
  ⟨8 + j.val, by omega⟩


def spcbModelShell24 : List (Fin 12 × Fin 12 × Fin 12 × Fin 12) :=
  pssLayer12 spcbVertV spcbVertM ++ pssLayer12 spcbVertM spcbVertI


def spcbInnerFace12 (j : Fin 4) : Finset (Fin 12) :=
  ({spcbVertI 0, spcbVertI 1, spcbVertI 2, spcbVertI 3} : Finset (Fin 12)).erase (spcbVertI j)


def spcbInTet {m : ℕ} (τ : Fin m × Fin m × Fin m × Fin m) (x : Fin m) : Bool :=
  (x == τ.1) || (x == τ.2.1) || (x == τ.2.2.1) || (x == τ.2.2.2)


def spcbAllDistinct4 {m : ℕ} (τ : Fin m × Fin m × Fin m × Fin m) : Bool :=
  (τ.1 != τ.2.1) && (τ.1 != τ.2.2.1) && (τ.1 != τ.2.2.2) &&
  (τ.2.1 != τ.2.2.1) && (τ.2.1 != τ.2.2.2) && (τ.2.2.1 != τ.2.2.2)


def spcbSameTetSet12 (τ₁ τ₂ : Fin 12 × Fin 12 × Fin 12 × Fin 12) : Bool :=
  spcbInTet τ₂ τ₁.1 && spcbInTet τ₂ τ₁.2.1 && spcbInTet τ₂ τ₁.2.2.1 && spcbInTet τ₂ τ₁.2.2.2 &&
  spcbInTet τ₁ τ₂.1 && spcbInTet τ₁ τ₂.2.1 && spcbInTet τ₁ τ₂.2.2.1 && spcbInTet τ₁ τ₂.2.2.2


def spcbEmb12 (n : ℕ) (t₀ : Fin n × Fin n × Fin n × Fin n) (v : Fin 12) : Fin (n + 8) :=
  if h4 : v.val < 4 then
    (![pssVertOld n t₀.1, pssVertOld n t₀.2.1,
       pssVertOld n t₀.2.2.1, pssVertOld n t₀.2.2.2] : Fin 4 → Fin (n + 8)) ⟨v.val, h4⟩
  else if h8 : v.val < 8 then
    pssVertMid n ⟨v.val - 4, by omega⟩
  else
    pssVertIn n ⟨v.val - 8, by omega⟩


noncomputable def spcbPos12 (v : Fin 12) : R3 :=
  if h4 : v.val < 4 then
    pssStdVert3 ⟨v.val, h4⟩
  else if h8 : v.val < 8 then
    pssMidPt3 ⟨v.val - 4, by omega⟩
  else
    wtInnerTetVert ⟨v.val - 8, by omega⟩


noncomputable def spcbGeom12 : (Fin 12 → ℝ) →ₗ[ℝ] R3 where
  toFun z := ∑ v : Fin 12, z v • spcbPos12 v
  map_add' x y := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r x := by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]


def spcbShellCarrier12 : Set (Fin 12 → ℝ) :=
  {z : Fin 12 → ℝ | ∃ τ ∈ spcbModelShell24, z ∈ zhSimplexCarrier 12 (zhTetFinset τ)}


def spcbInnerBdryCarrier12 : Set (Fin 12 → ℝ) :=
  {z : Fin 12 → ℝ | ∃ j : Fin 4, z ∈ zhSimplexCarrier 12 (spcbInnerFace12 j)}


noncomputable def spcbBary4 (u : R3) : Fin 4 → ℝ :=
  ![1 - u 0 - u 1 - u 2, u 0, u 1, u 2]


noncomputable def spcbBaryMin (u : R3) : ℝ :=
  min (min (1 - u 0 - u 1 - u 2) (u 0)) (min (u 1) (u 2))


noncomputable def spcbPref (u : R3) : Fin 5 → ℝ :=
  let μ := spcbBaryMin u
  let d0 := (1 - u 0 - u 1 - u 2) - μ
  let d1 := u 0 - μ
  let d2 := u 1 - μ
  let d3 := u 2 - μ
  ![0, d0, d0 + d1, d0 + d1 + d2, d0 + d1 + d2 + d3]


noncomputable def spcbPsi12 (u : R3) (v : Fin 12) : ℝ :=
  let P := spcbPref u
  let r := P 4
  let C1 := max (0 : ℝ) (2 * r - 1)
  let C2 := min r (max (0 : ℝ) (2 * r - 1 / 2))
  if h4 : v.val < 4 then
    let k : Fin 4 := ⟨v.val, h4⟩
    max (0 : ℝ) (min C1 (P k.succ) - max (0 : ℝ) (P k.castSucc))
  else if h8 : v.val < 8 then
    let k : Fin 4 := ⟨v.val - 4, by omega⟩
    2 * max (0 : ℝ) (min C2 (P k.succ) - max C1 (P k.castSucc))
  else
    let k : Fin 4 := ⟨v.val - 8, by omega⟩
    4 * max (0 : ℝ) (min r (P k.succ) - max C2 (P k.castSucc))

def flagTriVerts {n : ℕ} (T : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {T.1, T.2.1, T.2.2}


def flagTriHull {n : ℕ} (T : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  convexHull ℝ (flagTriVerts T)


def flagHasUndirEdge {α : Type*} (T : α × α × α) (x y : α) : Prop :=
  ({x, y} : Set α) = {T.1, T.2.1} ∨
  ({x, y} : Set α) = {T.2.1, T.2.2} ∨
  ({x, y} : Set α) = {T.2.2, T.1}


abbrev ResFlagItem (K₁ : CombMan3) : Type :=
  Fin K₁.n × Finset (Fin K₁.n) × (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) ×
    ((Fin K₁.n → ℝ) × (Fin K₁.n → ℝ) × (Fin K₁.n → ℝ))


def ResidualCapComplexData (K₁ : CombMan3)
    (DVerts : Finset (Fin K₁.n))
    (qPos : Fin K₁.n → ℝ × ℝ)
    (sideOfTet : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Bool)
    (puncData : Fin K₁.n → Bool → R3 × Fin 3 × ℝ × ℝ × ℝ)
    (rimSegs : Fin K₁.n → Bool →
      List ((ℝ × ℝ) × (ℝ × ℝ) × Finset (Fin K₁.n) × Finset (Fin K₁.n)))
    (u : Fin K₁.n) (b : Bool)
    (items : List (ResFlagItem K₁))
    (bdryChain : List (Finset (Fin K₁.n) × Finset (Fin K₁.n))) : Prop :=
  let q_c := (puncData u b).1
  let i₀ := (puncData u b).2.1
  let σ₀ := (puncData u b).2.2.1
  let ρ := (puncData u b).2.2.2.1
  let η := (puncData u b).2.2.2.2
  let S_dom := plCubeBdry ρ \ cubeFacePatchOpen ρ i₀ σ₀ q_c η
  let rimPairs := (rimSegs u b).map (fun s => (s.2.2.1, s.2.2.2))
  let fullBdry := rimPairs ++ bdryChain
  let R_car : Set (Fin K₁.n → ℝ) := ⋃ r ∈ items, flagTriHull r.2.2.2
  0 < ρ ∧ (σ₀ = 1 ∨ σ₀ = -1) ∧ q_c ∈ plCubeBdry ρ ∧ q_c i₀ = σ₀ * ρ ∧ 0 < η ∧
  (∀ j : Fin 3, j ≠ i₀ → |q_c j| + η < ρ) ∧
  items ≠ [] ∧
  (∀ r ∈ items,
    let w := r.1; let s₂ := r.2.1; let t₁ := r.2.2.1; let fTri := r.2.2.2
    w ∉ DVerts ∧ w ≠ u ∧ t₁ ∈ K₁.tets ∧ sideOfTet t₁ = b ∧
    ({u, w} : Finset (Fin K₁.n)) ⊂ s₂ ∧ s₂ ⊂ tetFinset t₁ ∧
    flagTriVerts fTri =
      ({simpBarycenter K₁.n {u, w}, simpBarycenter K₁.n s₂,
        simpBarycenter K₁.n (tetFinset t₁)} : Set (Fin K₁.n → ℝ)) ∧
    0 < det3Vec (K₁.geomMap fTri.1 - K₁.pos u)
                (K₁.geomMap fTri.2.1 - K₁.pos u)
                (K₁.geomMap fTri.2.2 - K₁.pos u) ∧
    (∀ z ∈ flagTriHull fTri,
      z u = z w ∧
      0 < cubeNorm3 (K₁.geomMap z - K₁.pos u) ∧
      cubeSphereProj ρ (K₁.geomMap z - K₁.pos u) ∈ S_dom)) ∧
  Set.InjOn (fun z => cubeSphereProj ρ (K₁.geomMap z - K₁.pos u)) R_car ∧
  (∀ i j : Fin items.length,
    let T₁ := (items[i.val]'i.isLt).2.2.2
    let T₂ := (items[j.val]'j.isLt).2.2.2
    (i = j → T₁ = T₂) ∧
    flagTriHull T₁ ∩ flagTriHull T₂ = convexHull ℝ (flagTriVerts T₁ ∩ flagTriVerts T₂) ∧
    (i ≠ j → flagTriVerts T₁ ≠ flagTriVerts T₂)) ∧
  3 ≤ fullBdry.length ∧
  ((fullBdry.map (fun e => simpBarycenter K₁.n e.1)).Nodup) ∧
  (∀ k : Fin fullBdry.length,
    (fullBdry[k.val]'k.isLt).1 ≠ (fullBdry[k.val]'k.isLt).2 ∧
    (fullBdry[k.val]'k.isLt).2 =
      (fullBdry[(k.val + 1) % fullBdry.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))).1) ∧
  (max (|(qPos u).1|) (|(qPos u).2|) < 1 → bdryChain = []) ∧
  (max (|(qPos u).1|) (|(qPos u).2|) = 1 → 2 ≤ bdryChain.length) ∧
  (∀ k : Fin fullBdry.length,
    let e := fullBdry[k.val]'k.isLt
    ∃! idx : Fin items.length,
      flagHasUndirEdge ((items[idx.val]'idx.isLt).2.2.2)
        (simpBarycenter K₁.n e.1) (simpBarycenter K₁.n e.2)) ∧
  (∀ idx : Fin items.length, ∀ x y : Fin K₁.n → ℝ,
    x ≠ y →
    flagHasUndirEdge ((items[idx.val]'idx.isLt).2.2.2) x y →
    (¬ ∃ k : Fin fullBdry.length,
      let e := fullBdry[k.val]'k.isLt
      ({x, y} : Set (Fin K₁.n → ℝ)) = {simpBarycenter K₁.n e.1, simpBarycenter K₁.n e.2}) →
    ∃! idx₂ : Fin items.length,
      idx₂ ≠ idx ∧ flagHasUndirEdge ((items[idx₂.val]'idx₂.isLt).2.2.2) x y) ∧
  (∀ z ∈ R_car,
    z ∈ K₁.bdryCarrier ↔
      ∃ e ∈ bdryChain, z ∈ segment ℝ (simpBarycenter K₁.n e.1) (simpBarycenter K₁.n e.2))


noncomputable def subdivSegPts {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a b : E) (ts : List ℝ) : List E :=
  ts.map (fun t => (1 - t) • a + t • b)


def ConeSlicedChartData (K₁ : CombMan3)
    (rimSegs : Fin K₁.n → Bool →
      List ((ℝ × ℝ) × (ℝ × ℝ) × Finset (Fin K₁.n) × Finset (Fin K₁.n)))
    (u : Fin K₁.n) (b : Bool)
    (items : List (ResFlagItem K₁))
    (bdryChain : List (Finset (Fin K₁.n) × Finset (Fin K₁.n)))
    (alphas : List (List ℝ))
    (Q_hat : List (ℝ × ℝ))
    (P_list : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
    (Θ_inv : ℝ × ℝ → (Fin K₁.n → ℝ)) : Prop :=
  let fullBdry := (rimSegs u b).map (fun s => (s.2.2.1, s.2.2.2)) ++ bdryChain
  let R_car : Set (Fin K₁.n → ℝ) := ⋃ r ∈ items, flagTriHull r.2.2.2
  let P_car : Set (ℝ × ℝ) := ⋃ P ∈ P_list, triHull2D P
  alphas.length = fullBdry.length ∧
  (∀ ts ∈ alphas,
    ts ≠ [] ∧
    (∀ h0 : 0 < ts.length, ts[0]'h0 = 0) ∧
    (∀ m : ℕ, ∀ hm : m + 1 < ts.length, ts[m]'(Nat.lt_of_succ_lt hm) < ts[m + 1]'hm) ∧
    (∀ t ∈ ts, 0 ≤ t ∧ t < 1)) ∧
  IsSimplePoly2D Q_hat ∧
  Q_hat.length = (alphas.map List.length).sum ∧
  P_list ≠ [] ∧
  (∀ P ∈ P_list, 0 < det2D (P.2.1 - P.1) (P.2.2 - P.1)) ∧
  List.Pairwise (fun P₁ P₂ => Disjoint (triInt2D P₁) (triInt2D P₂)) P_list ∧
  (∀ i : Fin Q_hat.length,
    let a := Q_hat[i.val]'i.isLt
    let c := Q_hat[(i.val + 1) % Q_hat.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
    ∃! idx : Fin P_list.length, flagHasUndirEdge (P_list[idx.val]'idx.isLt) a c) ∧
  (∀ idx : Fin P_list.length, ∀ x y : ℝ × ℝ,
    x ≠ y →
    flagHasUndirEdge (P_list[idx.val]'idx.isLt) x y →
    (¬ ∃ i : Fin Q_hat.length,
      ({x, y} : Set (ℝ × ℝ)) =
        {Q_hat[i.val]'i.isLt,
         Q_hat[(i.val + 1) % Q_hat.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))}) →
    ∃! idx₂ : Fin P_list.length,
      idx₂ ≠ idx ∧ flagHasUndirEdge (P_list[idx₂.val]'idx₂.isLt) x y) ∧
  ContinuousOn Θ_inv P_car ∧
  Set.BijOn Θ_inv P_car R_car ∧
  (∀ P ∈ P_list,
    (∃ A : (ℝ × ℝ) →ᵃ[ℝ] (Fin K₁.n → ℝ), Set.EqOn Θ_inv A (triHull2D P)) ∧
    (∃ r ∈ items, Θ_inv '' (triHull2D P) ⊆ flagTriHull r.2.2.2)) ∧
  (∀ j : Fin fullBdry.length, ∀ hj : j.val < alphas.length,
    let e := fullBdry[j.val]'j.isLt
    let ts := alphas[j.val]'hj
    let off := ((alphas.take j.val).map List.length).sum
    ∀ m : Fin ts.length,
      let t_lo := ts[m.val]'m.isLt
      let t_hi := if hm : m.val + 1 < ts.length then ts[m.val + 1]'hm else 1
      ∀ h_idx : off + m.val < Q_hat.length,
        let q₀ := Q_hat[off + m.val]'h_idx
        let q₁ := Q_hat[(off + m.val + 1) % Q_hat.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt h_idx))
        ∀ β ∈ Set.Icc (0 : ℝ) 1,
          let α := (1 - β) * t_lo + β * t_hi
          Θ_inv ((1 - β) • q₀ + β • q₁) =
            (1 - α) • simpBarycenter K₁.n e.1 + α • simpBarycenter K₁.n e.2)


def PlanarOverlayEngineProp : Prop :=
  WindingEngineSpec ∧
  (∀ (Q_base : List (ℝ × ℝ)) (alphas : List (List ℝ)),
    IsPosOrientedSimplePoly2D Q_base →
    alphas.length = Q_base.length →
    (∀ ts ∈ alphas,
      ts ≠ [] ∧
      (∀ h0 : 0 < ts.length, ts[0]'h0 = 0) ∧
      (∀ m : ℕ, ∀ hm : m + 1 < ts.length, ts[m]'(Nat.lt_of_succ_lt hm) < ts[m + 1]'hm) ∧
      (∀ t ∈ ts, 0 ≤ t ∧ t < 1)) →
    let Q_sub := (List.finRange Q_base.length).flatMap (fun j =>
      let a := Q_base[j.val]'j.isLt
      let b := Q_base[(j.val + 1) % Q_base.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))
      subdivSegPts a b (alphas.getD j.val [0]))
    IsPosOrientedSimplePoly2D Q_sub ∧
    Q_sub.length = (alphas.map List.length).sum ∧
    polyEdgeSet2D Q_sub = polyEdgeSet2D Q_base ∧
    (∀ x : ℝ × ℝ, wRay Q_sub x = wRay Q_base x)) ∧
  (∀ (Q : List (ℝ × ℝ)) (u : ℕ),
    u < Q.length → IsPosOrientedSimplePoly2D Q → IsPosOrientedSimplePoly2D (rotList2D Q u)) ∧
  (∀ (Q_dom Q_hat : List (ℝ × ℝ))
     (domFan P_list : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
    IsPosOrientedSimplePoly2D Q_dom →
    IsSimplePoly2D Q_hat →
    Q_dom.length = Q_hat.length →
    domFan ≠ [] →
    (∀ T ∈ domFan, 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1)) →
    List.Pairwise (fun T₁ T₂ => Disjoint (triInt2D T₁) (triInt2D T₂)) domFan →
    polyEdgeSet2D Q_dom ⊆ (⋃ T ∈ domFan, triHull2D T) →
    (∀ x : ℝ × ℝ, ((domFan.map (fun T => wRay [T.1, T.2.1, T.2.2] x)).sum) = wRay Q_dom x) →
    P_list ≠ [] →
    (∀ P ∈ P_list, 0 < det2D (P.2.1 - P.1) (P.2.2 - P.1)) →
    List.Pairwise (fun P₁ P₂ => Disjoint (triInt2D P₁) (triInt2D P₂)) P_list →
    (∀ i : Fin Q_hat.length,
      let a := Q_hat[i.val]'i.isLt
      let c := Q_hat[(i.val + 1) % Q_hat.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
      ∃! idx : Fin P_list.length, flagHasUndirEdge (P_list[idx.val]'idx.isLt) a c) →
    (∀ idx : Fin P_list.length, ∀ x y : ℝ × ℝ,
      x ≠ y →
      flagHasUndirEdge (P_list[idx.val]'idx.isLt) x y →
      (¬ ∃ i : Fin Q_hat.length,
        ({x, y} : Set (ℝ × ℝ)) =
          {Q_hat[i.val]'i.isLt,
           Q_hat[(i.val + 1) % Q_hat.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))}) →
      ∃! idx₂ : Fin P_list.length,
        idx₂ ≠ idx ∧ flagHasUndirEdge (P_list[idx₂.val]'idx₂.isLt) x y) →
    ∃ (domTris2D : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
      (ψ_2d : ℝ × ℝ → ℝ × ℝ),
      let D_dom : Set (ℝ × ℝ) := ⋃ T ∈ domFan, triHull2D T
      let P_car : Set (ℝ × ℝ) := ⋃ P ∈ P_list, triHull2D P
      domTris2D ≠ [] ∧
      (⋃ d ∈ domTris2D, triHull2D d) = D_dom ∧
      (∀ d ∈ domTris2D, 0 < det2D (d.2.1 - d.1) (d.2.2 - d.1)) ∧
      List.Pairwise (fun d₁ d₂ => Disjoint (triInt2D d₁) (triInt2D d₂)) domTris2D ∧
      ContinuousOn ψ_2d D_dom ∧
      Set.BijOn ψ_2d D_dom P_car ∧
      (∀ d ∈ domTris2D,
        (∃ A : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ), Set.EqOn ψ_2d A (triHull2D d)) ∧
        (∃ P ∈ P_list, ψ_2d '' (triHull2D d) ⊆ triHull2D P)) ∧
      (∀ i : Fin Q_dom.length, ∀ hi : i.val < Q_hat.length,
        ∀ hj : (i.val + 1) % Q_dom.length < Q_hat.length,
        ∀ β ∈ Set.Icc (0 : ℝ) 1,
          ψ_2d ((1 - β) • (Q_dom[i.val]'i.isLt) +
                β • (Q_dom[(i.val + 1) % Q_dom.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) =
            (1 - β) • (Q_hat[i.val]'hi) + β • (Q_hat[(i.val + 1) % Q_dom.length]'hj)))


def DualStar2DLidData (K₁ : CombMan3)
    (qPos : Fin K₁.n → ℝ × ℝ)
    (dTris : List (Fin K₁.n × Fin K₁.n × Fin K₁.n))
    (g₁ : ℝ × ℝ → (Fin K₁.n → ℝ))
    (rimSegs : Fin K₁.n → Bool →
      List ((ℝ × ℝ) × (ℝ × ℝ) × Finset (Fin K₁.n) × Finset (Fin K₁.n)))
    (u : Fin K₁.n) (b : Bool)
    (items : List (ResFlagItem K₁))
    (domTris2D : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
    (Φ_lid2D : ℝ × ℝ → (Fin K₁.n → ℝ)) : Prop :=
  let R_car : Set (Fin K₁.n → ℝ) := ⋃ r ∈ items, flagTriHull r.2.2.2
  domTris2D ≠ [] ∧
  (⋃ d ∈ domTris2D, triHull2D d) = dualStar2D qPos dTris u ∧
  (∀ d ∈ domTris2D, 0 < det2D (d.2.1 - d.1) (d.2.2 - d.1) ∧
    ∀ p ∈ triInt2D d, ∀ i : Fin K₁.n, i ≠ u → g₁ p i < g₁ p u) ∧
  List.Pairwise (fun d₁ d₂ => Disjoint (triInt2D d₁) (triInt2D d₂)) domTris2D ∧
  ContinuousOn Φ_lid2D (dualStar2D qPos dTris u) ∧
  Set.BijOn Φ_lid2D (dualStar2D qPos dTris u) R_car ∧
  (∀ d ∈ domTris2D,
    (∃ A₂ : (ℝ × ℝ) →ᵃ[ℝ] (Fin K₁.n → ℝ), Set.EqOn Φ_lid2D A₂ (triHull2D d)) ∧
    (∃ r ∈ items, Φ_lid2D '' (triHull2D d) ⊆ flagTriHull r.2.2.2)) ∧
  (∀ seg ∈ rimSegs u b, ∀ α ∈ Set.Icc (0 : ℝ) 1,
    Φ_lid2D ((1 - α) • seg.1 + α • seg.2.1) =
      (1 - α) • simpBarycenter K₁.n seg.2.2.1 + α • simpBarycenter K₁.n seg.2.2.2) ∧
  (∀ p ∈ dualStar2D qPos dTris u,
    Φ_lid2D p ∈ K₁.bdryCarrier ↔ max (|p.1|) (|p.2|) = 1)

def fc1edSurfChi (N : ℕ) (tris : List (Finset (Fin N))) : ℤ :=
  ((surf2Verts N tris).card : ℤ) - ((surf2Edges N tris).card : ℤ) + (tris.length : ℤ)


noncomputable def fc1edCompChi (K : ZHCombMan3) (X₀ C : Finset (Fin K.n)) : ℤ :=
  let trisC := (fc1SurfTris K X₀).filter (fun f => decide (f ⊆ C))
  (C.card : ℤ) - ((surf2Edges K.n trisC).card : ℤ) + (trisC.length : ℤ)


def fc1edTriHasDirEdge {N : ℕ} (q : Fin N × Fin N × Fin N) (u v : Fin N) : Bool :=
  decide ((u = q.1 ∧ v = q.2.1) ∨ (u = q.2.1 ∧ v = q.2.2) ∨ (u = q.2.2 ∧ v = q.1))


def FC1EDCoherentOriSurf2 (N : ℕ) (C : Finset (Fin N)) (trisC : List (Finset (Fin N))) : Prop :=
  C.Nonempty ∧
  IsClosedCombSurf2 N trisC ∧
  surf2Verts N trisC = C ∧
  IsSimpleGraphConn C trisC ∧
  ∃ oriTris : List (Fin N × Fin N × Fin N),
    oriTris.map (fun q => ({q.1, q.2.1, q.2.2} : Finset (Fin N))) = trisC ∧
    ∀ q₁ ∈ oriTris, ∀ q₂ ∈ oriTris, q₁ ≠ q₂ →
      ∀ u v : Fin N, ¬ (fc1edTriHasDirEdge q₁ u v = true ∧ fc1edTriHasDirEdge q₂ u v = true)
