import ChallengeDeps
import Mathlib
import Submission.Defs.Shared.Part

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

noncomputable def planarizeConwayVertex (v : R3) : R3 :=
  let X := v 0
  let Y := -v 2
  let Z := v 1
  if Z = 100 then
    if Y = 11 then BraidClosure.mkR3 (10 - X) (16 - X) 0
    else BraidClosure.mkR3 (10 - X) (X - 5) 0
  else
    BraidClosure.mkR3 X Y Z


noncomputable def planarConwayKnot : PLKnot where
  vertices := conwayKnot.vertices.map planarizeConwayVertex
  three_le := by
    simp only [List.length_map]
    exact conwayKnot.three_le


noncomputable def inscribedVertices (K : Knot) (N : ℕ) : List R3 :=
  List.ofFn (fun m : Fin N => K.curve (2 * Real.pi * (m.val : ℝ) / (N : ℝ)))


noncomputable def q4ToR3 (q : ℤ × ℤ × ℤ) : R3 :=
  BraidClosure.mkR3 ((q.1 : ℝ) / 4) ((q.2.1 : ℝ) / 4) ((q.2.2 : ℝ) / 4)


def applyCrossingQ4 (state : StateQ4) (w : ℤ) (k : ℕ) : StateQ4 :=
  let i : ℕ := w.natAbs
  let p : ℕ := state.pos
  let zTop4 : ℤ := -4 * (k : ℤ)
  let zBot4 : ℤ := -4 * ((k : ℤ) + 1)
  let zMidHi4 : ℤ := zTop4 - 1
  let zMidLo4 : ℤ := zBot4 + 1
  if p = i then
    if 0 < w then
      { pos := i + 1
        vertices := state.vertices ++
          [ (4 * (i : ℤ), 4, zMidHi4),
            (4 * ((i + 1 : ℕ) : ℤ), 4, zMidLo4),
            (4 * ((i + 1 : ℕ) : ℤ), 0, zBot4) ] }
    else
      { pos := i + 1
        vertices := state.vertices ++ [ (4 * ((i + 1 : ℕ) : ℤ), 0, zBot4) ] }
  else if p = i + 1 then
    if 0 < w then
      { pos := i
        vertices := state.vertices ++ [ (4 * (i : ℤ), 0, zBot4) ] }
    else
      { pos := i
        vertices := state.vertices ++
          [ (4 * ((i + 1 : ℕ) : ℤ), 4, zMidHi4),
            (4 * (i : ℤ), 4, zMidLo4),
            (4 * (i : ℤ), 0, zBot4) ] }
  else
    { state with vertices := state.vertices ++ [ (4 * (p : ℤ), 0, zBot4) ] }


def applyWordQ4 : StateQ4 → List ℤ → ℕ → StateQ4
  | state, [], _ => state
  | state, w :: ws, k => applyWordQ4 (applyCrossingQ4 state w k) ws (k + 1)


def onePassQ4 (word : List ℤ) (state : StateQ4) : StateQ4 :=
  let afterBraid := applyWordQ4 state word 0
  let m4 : ℤ := 4 * (word.length : ℤ)
  let p : ℕ := afterBraid.pos
  let arc : List (ℤ × ℤ × ℤ) :=
    if p = 1 then
      [ (4 * (p : ℤ), 400, -m4), (4 * (p : ℤ), 400, 0) ]
    else
      [ (4 * (p : ℤ), 400, -m4), (4 * (p : ℤ), 400, 0), (4 * (p : ℤ), 0, 0) ]
  { pos := p, vertices := afterBraid.vertices ++ arc }


def iterateQ4 (word : List ℤ) : ℕ → StateQ4 → StateQ4
  | 0, state => state
  | f + 1, state =>
      let s' := onePassQ4 word state
      if s'.pos = 1 then s' else iterateQ4 word f s'


def braidClosureQ4 (n : ℕ) (word : List ℤ) : List (ℤ × ℤ × ℤ) :=
  if word.length = 0 then
    [(0, 0, 0), (4, 0, 0), (0, 4, 0)]
  else
    (iterateQ4 word n { pos := 1, vertices := [(4, 0, 0)] }).vertices


def conwayQ4 : List (ℤ × ℤ × ℤ) :=
  braidClosureQ4 4 conwayBraidWord


def planarizeQ4 (q : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  let X4 := q.1
  let Y4 := -q.2.2
  let Z4 := q.2.1
  if Z4 == 400 then
    if Y4 == 44 then (40 - X4, 64 - X4, 0)
    else (40 - X4, X4 - 20, 0)
  else
    (X4, Y4, Z4)


def planarConwayQ4 : List (ℤ × ℤ × ℤ) :=
  conwayQ4.map planarizeQ4


def IsSmoothRoundedPlanarModel (Ctilde : Knot) : Prop :=
  Ctilde.curve = smoothCornerRound planarConwayKnot.vertices (1 / 16 : ℝ) ∧
  (∀ t : ℝ, deriv (projXY ∘ Ctilde.curve) t ≠ 0) ∧
  (∀ k : ℤ, ∀ t : ℝ,
    (k : ℝ) + 1 / 16 ≤ 78 * t / (2 * Real.pi) →
    78 * t / (2 * Real.pi) ≤ (k : ℝ) + 15 / 16 →
    Ctilde.curve t = plCurve planarConwayKnot.vertices (78 * t / (2 * Real.pi))) ∧
  (∀ k : ℤ, ∀ t : ℝ,
    (k : ℝ) - 1 / 16 ≤ 78 * t / (2 * Real.pi) →
    78 * t / (2 * Real.pi) ≤ (k : ℝ) + 1 / 16 →
    ∃ idx : Fin planarConwayKnot.vertices.length,
      idx.val = (k % 78).toNat ∧
      Ctilde.curve t ∈ cornerTri planarConwayKnot.vertices (1 / 16 : ℝ) idx) ∧
  (∀ k : ℤ, Set.InjOn (projXY ∘ Ctilde.curve)
    {t : ℝ | (k : ℝ) - 15 / 16 ≤ 78 * t / (2 * Real.pi) ∧
             78 * t / (2 * Real.pi) ≤ (k : ℝ) + 15 / 16})

noncomputable def inscribedCoreCirclePt (θ : ℝ) : R3 :=
  BraidClosure.mkR3 (Real.cos θ) (Real.sin θ) 0


noncomputable def inscribedCoreTangentVec (θ : ℝ) : R3 :=
  BraidClosure.mkR3 (-Real.sin θ) (Real.cos θ) 0


noncomputable def inscribedLiftedAngle (u : ℝ → R3) (t : ℝ) : ℝ :=
  t + Real.arctan ((-u t 0 * Real.sin t + u t 1 * Real.cos t) /
                   (u t 0 * Real.cos t + u t 1 * Real.sin t))

abbrev PolyCell3 : Type := List (R3 × ℝ)


def polyCellSet (H : PolyCell3) : Set R3 :=
  {x : R3 | ∀ p ∈ H, inner ℝ p.1 x ≤ p.2}


def IsPolyCellPartition (X : Set R3) (cells : List PolyCell3) : Prop :=
  (∀ H ∈ cells, (interior (polyCellSet H)).Nonempty) ∧
  (∀ i j : Fin cells.length, i ≠ j →
    Disjoint (interior (polyCellSet cells[i])) (interior (polyCellSet cells[j]))) ∧
  X = {x : R3 | ∃ H ∈ cells, x ∈ polyCellSet H}


def IsPiecewiseAffineMapOn (X : Set R3) (F : R3 → R3) : Prop :=
  ContinuousOn F X ∧
  ∃ cells : List PolyCell3,
    IsPolyCellPartition X cells ∧
    ∀ H ∈ cells, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn F A (polyCellSet H)


def IsPLHomeoOn (X Y : Set R3) (F G : R3 → R3) : Prop :=
  IsPiecewiseAffineMapOn X F ∧
  IsPiecewiseAffineMapOn Y G ∧
  Set.MapsTo F X Y ∧
  Set.MapsTo G Y X ∧
  (∀ x ∈ X, G (F x) = x) ∧
  (∀ y ∈ Y, F (G y) = y)


def plCoreSquare : Set R3 :=
  {x : R3 | max (|x 0|) (|x 1|) = 2 ∧ x 2 = 0}


def plTorusDist (x : R3) : ℝ :=
  max (|max (|x 0|) (|x 1|) - 2|) (|x 2|)


def plSolidTorus (r : ℝ) : Set R3 :=
  {x : R3 | plTorusDist x ≤ r}


def plOpenSolidTorus (r : ℝ) : Set R3 :=
  {x : R3 | plTorusDist x < r}


def plTorusBdry (r : ℝ) : Set R3 :=
  {x : R3 | plTorusDist x = r}


def plTorusShell (r₁ r₂ : ℝ) : Set R3 :=
  {x : R3 | r₁ ≤ plTorusDist x ∧ plTorusDist x ≤ r₂}


noncomputable def sqPerimParam (r s : ℝ) : ℝ × ℝ :=
  if r ≤ 0 then (0, 0)
  else
    let p : ℝ := 8 * r
    let u : ℝ := s - p * (Int.floor (s / p) : ℝ)
    if u < 2 * r then (r, -r + u)
    else if u < 4 * r then (3 * r - u, r)
    else if u < 6 * r then (-r, 5 * r - u)
    else (-7 * r + u, -r)


noncomputable def sqPerimCoord (w₁ w₂ : ℝ) : ℝ × ℝ :=
  let r : ℝ := max (|w₁|) (|w₂|)
  if r = 0 then (0, 0)
  else if w₁ = r ∧ w₂ < r then (r, r + w₂)
  else if w₂ = r ∧ -r < w₁ then (r, 3 * r - w₁)
  else if w₁ = -r ∧ -r < w₂ then (r, 5 * r - w₂)
  else (r, 7 * r + w₁)


noncomputable def twist90SubBox (sgn : ℝ) (t w₁ w₂ : ℝ) : ℝ × ℝ :=
  let rs := sqPerimCoord w₁ w₂
  let r := rs.1
  let s := rs.2
  let delta := max (0 : ℝ) (min (2 * r) (2 * t + r - 1))
  sqPerimParam r (s + sgn * delta)


noncomputable def plEastDehnTwistStep (sgn : ℝ) (x : R3) : R3 :=
  if 7 / 4 ≤ x 0 ∧ x 0 ≤ 9 / 4 ∧ -1 ≤ x 1 ∧ x 1 ≤ 1 ∧ |x 2| ≤ 1 / 4 then
    let w₁ : ℝ := 4 * (x 0 - 2)
    let w₂ : ℝ := 4 * x 2
    let u : ℝ := 2 * (x 1 + 1)
    let k : ℕ := min 3 (Int.floor u).toNat
    let t : ℝ := u - (k : ℝ)
    let rotIdx : ℕ := k
    let stepFn : ℝ × ℝ → ℝ × ℝ := fun p =>
      if sgn ≥ 0 then (-p.2, p.1) else (p.2, -p.1)
    let base : ℝ × ℝ := (stepFn^[rotIdx]) (w₁, w₂)
    let out : ℝ × ℝ := twist90SubBox sgn t base.1 base.2
    BraidClosure.mkR3 (2 + out.1 / 4) (x 1) (out.2 / 4)
  else x


noncomputable def modelTorusTwist (ε₁ ε₂ m : ℤ) (x : R3) : R3 :=
  let x_sign : R3 :=
    BraidClosure.mkR3 (x 0)
      ((if ε₁ < 0 then (-1 : ℝ) else 1) * x 1)
      ((if ε₂ < 0 then (-1 : ℝ) else 1) * x 2)
  if 0 ≤ m then
    ((plEastDehnTwistStep 1)^[m.natAbs]) x_sign
  else
    ((plEastDehnTwistStep (-1))^[m.natAbs]) x_sign

abbrev Tet3 : Type := R3 × R3 × R3 × R3


noncomputable def tetDet (T : Tet3) : ℝ :=
  det3Vec (T.2.1 - T.1) (T.2.2.1 - T.1) (T.2.2.2 - T.1)


noncomputable def tetNormal1 (T : Tet3) : R3 :=
  crossR3 (T.2.2.1 - T.1) (T.2.2.2 - T.1)


noncomputable def tetNormal2 (T : Tet3) : R3 :=
  crossR3 (T.2.2.2 - T.1) (T.2.1 - T.1)


noncomputable def tetNormal3 (T : Tet3) : R3 :=
  crossR3 (T.2.1 - T.1) (T.2.2.1 - T.1)


noncomputable def tetNormal0 (T : Tet3) : R3 :=
  tetNormal1 T + tetNormal2 T + tetNormal3 T


noncomputable def tetBary1 (T : Tet3) (x : R3) : ℝ :=
  inner ℝ (tetNormal1 T) (x - T.1) / tetDet T


noncomputable def tetBary2 (T : Tet3) (x : R3) : ℝ :=
  inner ℝ (tetNormal2 T) (x - T.1) / tetDet T


noncomputable def tetBary3 (T : Tet3) (x : R3) : ℝ :=
  inner ℝ (tetNormal3 T) (x - T.1) / tetDet T


noncomputable def tetBary0 (T : Tet3) (x : R3) : ℝ :=
  1 - tetBary1 T x - tetBary2 T x - tetBary3 T x


noncomputable def tetLinearPart (T S : Tet3) : R3 →ₗ[ℝ] R3 where
  toFun x :=
    (inner ℝ (tetNormal1 T) x / tetDet T) • (S.2.1 - S.1) +
    (inner ℝ (tetNormal2 T) x / tetDet T) • (S.2.2.1 - S.1) +
    (inner ℝ (tetNormal3 T) x / tetDet T) • (S.2.2.2 - S.1)
  map_add' x y := by
    simp only [inner_add_right, add_div, add_smul]
    abel
  map_smul' r x := by
    simp only [inner_smul_right, RingHom.id_apply, mul_div_assoc, mul_smul, smul_add]


noncomputable def tetAffineMap (T S : Tet3) : R3 →ᵃ[ℝ] R3 :=
  (tetLinearPart T S).toAffineMap + AffineMap.const ℝ R3 (S.1 - tetLinearPart T S T.1)


noncomputable def tetCell (T : Tet3) : PolyCell3 :=
  [(-tetNormal1 T, inner ℝ (-tetNormal1 T) T.1),
   (-tetNormal2 T, inner ℝ (-tetNormal2 T) T.1),
   (-tetNormal3 T, inner ℝ (-tetNormal3 T) T.1),
   (tetNormal0 T, inner ℝ (tetNormal0 T) T.1 + tetDet T)]


noncomputable def truncTetCell (T : Tet3) (m : Fin 3) (ratio : ℝ) : PolyCell3 :=
  let n_cut : R3 := if m.val = 2 then tetNormal2 T + tetNormal3 T else tetNormal0 T
  tetCell T ++ [(n_cut, inner ℝ n_cut T.1 + ratio * tetDet T)]


def stdCorner2 (j : Fin 4) : ℝ × ℝ :=
  match j.val with
  | 0 => (1, -1)
  | 1 => (1, 1)
  | 2 => (-1, 1)
  | _ => (-1, -1)


def nextCornerIdx (j : Fin 4) : Fin 4 :=
  ⟨(j.val + 1) % 4, Nat.mod_lt _ (by decide)⟩


def prism12Tet (P₀ : R3) (Pc : Fin 4 → R3) (Q₀ : R3) (Qc : Fin 4 → R3)
    (j : Fin 4) (m : Fin 3) : Tet3 :=
  let j1 := nextCornerIdx j
  let P1 := Pc j
  let P2 := Pc j1
  let Q1 := Qc j
  let Q2 := Qc j1
  if m.val = 0 then (P₀, Q2, P1, P2)
  else if m.val = 1 then (P₀, Q1, P1, Q2)
  else (P₀, Q₀, Q1, Q2)


noncomputable def rotZ90 (u : R3) : R3 :=
  BraidClosure.mkR3 (-u 1) (u 0) (u 2)


noncomputable def domSliceParams (M k : ℕ) : ℕ × ℝ × ℝ :=
  let n_east : ℕ := M - 3
  if k < n_east then
    (0, -1 + 2 * (k : ℝ) / (n_east : ℝ), -1 + 2 * ((k + 1 : ℕ) : ℝ) / (n_east : ℝ))
  else
    (k - n_east + 1, -1, 1)


noncomputable def domCorePt (M k : ℕ) : R3 :=
  let (rot_m, a, _) := domSliceParams M k
  ((rotZ90)^[rot_m]) (BraidClosure.mkR3 2 (2 * a) 0)


noncomputable def domCoreNextPt (M k : ℕ) : R3 :=
  let (rot_m, _, b) := domSliceParams M k
  ((rotZ90)^[rot_m]) (BraidClosure.mkR3 2 (2 * b) 0)


noncomputable def domCornerPt (M k : ℕ) (r_max : ℝ) (j : Fin 4) : R3 :=
  let (rot_m, a, _) := domSliceParams M k
  let c := stdCorner2 j
  let x₀ := 2 + r_max * c.1
  ((rotZ90)^[rot_m]) (BraidClosure.mkR3 x₀ (a * x₀) (-r_max * c.2))


noncomputable def domCornerNextPt (M k : ℕ) (r_max : ℝ) (j : Fin 4) : R3 :=
  let (rot_m, _, b) := domSliceParams M k
  let c := stdCorner2 j
  let x₀ := 2 + r_max * c.1
  ((rotZ90)^[rot_m]) (BraidClosure.mkR3 x₀ (b * x₀) (-r_max * c.2))


noncomputable def domTet (M k : ℕ) (j : Fin 4) (m : Fin 3) : Tet3 :=
  prism12Tet (domCorePt M k) (domCornerPt M k (3 / 2))
    (domCoreNextPt M k) (domCornerNextPt M k (3 / 2)) j m


noncomputable def subdivEdge0Vertices (V : List R3) : List R3 :=
  match V with
  | v₀ :: v₁ :: rest =>
      ((List.range 8).map (fun j => v₀ + ((j : ℝ) / 8) • (v₁ - v₀))) ++ (v₁ :: rest)
  | _ => V


noncomputable def rationalHolonomyStep (p : ℝ × ℝ) : ℝ × ℝ :=
  if (4 / 5 : ℝ) ≤ p.1 then (1, 0)
  else if 0 ≤ p.2 then ((4 / 5) * p.1 + (3 / 5) * p.2, -(3 / 5) * p.1 + (4 / 5) * p.2)
  else ((4 / 5) * p.1 - (3 / 5) * p.2, (3 / 5) * p.1 + (4 / 5) * p.2)


noncomputable def miterPoint (W_k u_dir b_k f₁ f₂ : R3) (scale w₁ w₂ : ℝ) : R3 :=
  let v : R3 := (scale * w₁) • f₁ + (scale * w₂) • f₂
  W_k + v - (inner ℝ v b_k / inner ℝ u_dir b_k) • u_dir


def allPrismIndices (M : ℕ) : List (ℕ × Fin 4 × Fin 3) :=
  (List.range M).flatMap (fun k =>
    (List.finRange 4).flatMap (fun j =>
      (List.finRange 3).map (fun m => (k, j, m))))

def plCubeBdry (r : ℝ) : Set R3 :=
  closedCube3 r \ openCube3 r


def shellPieceAnn : Set R3 :=
  {u : R3 | u ∈ plTorusShell (1 / 4) (1 / 2) ∧ 0 ≤ u 0 ∧ |u 1| ≤ 1 / 4}


def shellPieceTube : Set R3 :=
  {u : R3 | u ∈ plTorusShell (1 / 4) (1 / 2) ∧ (u 0 ≤ 0 ∨ 1 / 4 ≤ |u 1|)}


def shellPieceDisk : Set R3 :=
  {u : R3 | u ∈ shellPieceTube ∧ |max (|u 0|) (|u 1|) - 2| ≤ 1 / 8 ∧ 0 ≤ u 2}


def shellPieceBall : Set R3 :=
  {u : R3 | u ∈ shellPieceTube ∧ (1 / 8 ≤ |max (|u 0|) (|u 1|) - 2| ∨ u 2 ≤ 0)}


def IsNullhomotopicLoopIn (X : Set R3) (γ : ℝ → R3) : Prop :=
  ∃ H : ℝ × ℝ → R3,
    ContinuousOn H (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, H (s, t) ∈ X) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, H (0, t) = γ t ∧ H (1, t) = γ 0) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, H (s, 0) = H (s, 1))

abbrev Torus2 : Type := AddCircle (1 : ℝ) × AddCircle (1 : ℝ)


noncomputable def sqCircleMap : AddCircle (1 : ℝ) → ℝ × ℝ :=
  letI : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  AddCircle.liftIco (1 : ℝ) 0 (fun s : ℝ => sqPerimParam 1 (8 * s))


noncomputable def sqCircleInv (w : ℝ × ℝ) : AddCircle (1 : ℝ) :=
  QuotientAddGroup.mk ((sqPerimCoord w.1 w.2).2 / 8)


noncomputable def modelTorusParam (r : ℝ) (z : Torus2) : R3 :=
  let p := sqCircleMap z.1
  let q := sqCircleMap z.2
  BraidClosure.mkR3 ((2 + r * q.1) * p.1) ((2 + r * q.1) * p.2) (r * q.2)


noncomputable def modelLonProj (u : R3) : AddCircle (1 : ℝ) :=
  let M := max (|u 0|) (|u 1|)
  sqCircleInv (u 0 / M, u 1 / M)


noncomputable def modelTorusProj (u : R3) : Torus2 :=
  let M := max (|u 0|) (|u 1|)
  let r := plTorusDist u
  (modelLonProj u, sqCircleInv ((M - 2) / r, u 2 / r))


noncomputable def modelTorusTwistInv (ε₁ ε₂ m : ℤ) (y : R3) : R3 :=
  let z : R3 :=
    if 0 ≤ m then ((plEastDehnTwistStep (-1))^[m.natAbs]) y
    else ((plEastDehnTwistStep 1)^[m.natAbs]) y
  BraidClosure.mkR3 (z 0)
    ((if ε₁ < 0 then (-1 : ℝ) else 1) * z 1)
    ((if ε₂ < 0 then (-1 : ℝ) else 1) * z 2)


def HasTorusDeg (g : Torus2 → Torus2) (b₁₁ b₁₂ b₂₁ b₂₂ : ℤ) : Prop :=
  ∃ g_tilde : ℝ × ℝ → ℝ × ℝ,
    Continuous g_tilde ∧
    (∀ x y : ℝ,
      (QuotientAddGroup.mk (g_tilde (x, y)).1, QuotientAddGroup.mk (g_tilde (x, y)).2) =
        g (QuotientAddGroup.mk x, QuotientAddGroup.mk y)) ∧
    (∀ x y : ℝ,
      g_tilde (x + 1, y) = ((g_tilde (x, y)).1 + (b₁₁ : ℝ), (g_tilde (x, y)).2 + (b₂₁ : ℝ))) ∧
    (∀ x y : ℝ,
      g_tilde (x, y + 1) = ((g_tilde (x, y)).1 + (b₁₂ : ℝ), (g_tilde (x, y)).2 + (b₂₂ : ℝ)))

def IsRightHandedONFrame (u f₁ f₂ : R3) : Prop :=
  ‖u‖ = 1 ∧ ‖f₁‖ = 1 ∧ ‖f₂‖ = 1 ∧
  inner ℝ u f₁ = 0 ∧ inner ℝ u f₂ = 0 ∧ inner ℝ f₁ f₂ = 0 ∧
  det3Vec u f₁ f₂ = 1


noncomputable def stdBotCorner (j : Fin 4) : R3 :=
  BraidClosure.mkR3 (stdCorner2 j).1 (stdCorner2 j).2 0


noncomputable def stdTopCorner (j : Fin 4) : R3 :=
  BraidClosure.mkR3 (stdCorner2 j).1 (stdCorner2 j).2 1


noncomputable def stdPrismTet (j : Fin 4) (m : Fin 3) : Tet3 :=
  prism12Tet (BraidClosure.mkR3 0 0 0) stdBotCorner (BraidClosure.mkR3 0 0 1) stdTopCorner j m


noncomputable def twistPrismTet (W_k u₀ f₁ f₂ : R3) (L₀ r_star c_d s_d : ℝ)
    (j : Fin 4) (m : Fin 3) : Tet3 :=
  let g₁ : R3 := c_d • f₁ + s_d • f₂
  let g₂ : R3 := (-s_d) • f₁ + c_d • f₂
  let Pc : Fin 4 → R3 := fun r =>
    W_k + (r_star * (stdCorner2 r).1) • f₁ + (r_star * (stdCorner2 r).2) • f₂
  let Q₀ : R3 := W_k + L₀ • u₀
  let Qc : Fin 4 → R3 := fun r =>
    Q₀ + (r_star * (stdCorner2 r).1) • g₁ + (r_star * (stdCorner2 r).2) • g₂
  prism12Tet W_k Pc Q₀ Qc j m

def shellPieceAnnWide : Set R3 :=
  {u : R3 | u ∈ plTorusShell (1 / 4) (1 / 2) ∧ 0 ≤ u 0 ∧ |u 1| ≤ 5 / 16}


def HasOrientedPAOn (σ : ℝ) (X : Set R3) (F : R3 → R3) : Prop :=
  ContinuousOn F X ∧
  ∃ cells : List PolyCell3,
    IsPolyCellPartition X cells ∧
    ∀ H ∈ cells, ∃ A : R3 →ᵃ[ℝ] R3,
      0 < σ * LinearMap.det A.linear ∧ Set.EqOn F A (polyCellSet H)


def IsPLManifoldWithBdry3 (M : Set R3) : Prop :=
  ∀ y ∈ M \ interior M,
    ∃ (U : Set R3) (φ φ_inv : R3 → R3),
      y ∈ interior U ∧
      IsPLHomeoOn (closedCube3 1) U φ φ_inv ∧
      U ∩ M = φ '' {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2}


noncomputable def cubeRimLoop (E : R3 → R3) (t : ℝ) : R3 :=
  let p := sqPerimParam 1 (8 * t)
  E (BraidClosure.mkR3 p.1 p.2 0)


def StallingsLoopDiskProp : Prop :=
  ∀ (M : Set R3) (cells_M : List PolyCell3) (O_B : Set R3) (γ₀ : ℝ → R3),
    IsCompact M →
    IsPolyCellPartition M cells_M →
    IsPLManifoldWithBdry3 M →
    IsOpen O_B →
    ContinuousOn γ₀ (Set.Icc (0 : ℝ) 1) →
    γ₀ 0 = γ₀ 1 →
    Set.MapsTo γ₀ (Set.Icc (0 : ℝ) 1) (O_B ∩ (M \ interior M)) →
    IsNullhomotopicLoopIn M γ₀ →
    ¬ IsNullhomotopicLoopIn (O_B ∩ (M \ interior M)) γ₀ →
    ∃ E_Δ : R3 → R3,
      IsPiecewiseAffineMapOn (closedCube3 1) E_Δ ∧
      Set.InjOn E_Δ (closedCube3 1) ∧
      E_Δ '' closedCube3 1 ⊆ M ∧
      (∀ x ∈ closedCube3 1, E_Δ x ∈ M \ interior M ↔ max (|x 0|) (|x 1|) = 1) ∧
      (∀ x ∈ closedCube3 1, max (|x 0|) (|x 1|) = 1 → E_Δ x ∈ O_B ∩ (M \ interior M)) ∧
      ¬ IsNullhomotopicLoopIn (O_B ∩ (M \ interior M)) (cubeRimLoop E_Δ)

noncomputable def householderReflR3 (w x : R3) : R3 :=
  x - ((2 * inner ℝ x w) / inner ℝ w w) • w


noncomputable def so3CornerTransport (u u_next x : R3) : R3 :=
  householderReflR3 u_next (householderReflR3 (u + u_next) x)


noncomputable def so3TransportChain (u_tan : ℕ → R3) (e₁₀ e₂₀ : R3) : ℕ → R3 × R3
  | 0 => (e₁₀, e₂₀)
  | n + 1 =>
      let prev := so3TransportChain u_tan e₁₀ e₂₀ n
      (so3CornerTransport (u_tan (7 + n)) (u_tan (7 + n + 1)) prev.1,
       so3CornerTransport (u_tan (7 + n)) (u_tan (7 + n + 1)) prev.2)

def surfTriVertList (t : R3 × R3 × R3) : List R3 :=
  [t.1, t.2.1, t.2.2]


def surfTriVerts (t : R3 × R3 × R3) : Set R3 :=
  {t.1, t.2.1, t.2.2}


def surfTriHull (t : R3 × R3 × R3) : Set R3 :=
  convexHull ℝ (surfTriVerts t)


def surfTriEdges (t : R3 × R3 × R3) : Set R3 :=
  segment ℝ t.1 t.2.1 ∪ segment ℝ t.2.1 t.2.2 ∪ segment ℝ t.2.2 t.1


def surfTriOpen (t : R3 × R3 × R3) : Set R3 :=
  surfTriHull t \ surfTriEdges t


def surfCarrier (K : List (R3 × R3 × R3)) : Set R3 :=
  ⋃ t ∈ K, surfTriHull t


def IsConformingTriList (K : List (R3 × R3 × R3)) : Prop :=
  K ≠ [] ∧
  (∀ t ∈ K, ¬ Collinear ℝ (surfTriVerts t)) ∧
  List.Pairwise (fun t₁ t₂ => Disjoint (surfTriOpen t₁) (surfTriOpen t₂)) K ∧
  (∀ t₁ ∈ K, ∀ t₂ ∈ K,
    surfTriHull t₁ ∩ surfTriHull t₂ = convexHull ℝ (surfTriVerts t₁ ∩ surfTriVerts t₂))


def IsPoly2Sphere (K : List (R3 × R3 × R3)) : Prop :=
  IsConformingTriList K ∧
  ∃ (domTris : List (R3 × R3 × R3)) (f : R3 → R3),
    IsConformingTriList domTris ∧
    surfCarrier domTris = plCubeBdry 1 ∧
    ContinuousOn f (plCubeBdry 1) ∧
    Set.InjOn f (plCubeBdry 1) ∧
    (∀ d ∈ domTris, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn f A (surfTriHull d)) ∧
    f '' plCubeBdry 1 = surfCarrier K


noncomputable def surfVertFinset (K : List (R3 × R3 × R3)) : Finset R3 :=
  letI := Classical.decEq R3
  (K.flatMap surfTriVertList).toFinset


def IsGenericHeightDir (K : List (R3 × R3 × R3)) (e_dir : R3) : Prop :=
  ‖e_dir‖ = 1 ∧
  ∀ u ∈ K.flatMap surfTriVertList, ∀ v ∈ K.flatMap surfTriVertList,
    inner ℝ e_dir u = inner ℝ e_dir v → u = v


noncomputable def surfMidTriCount (K : List (R3 × R3 × R3)) (e_dir v : R3) : ℕ :=
  (K.filter (fun t =>
    @decide (v ∈ surfTriVertList t ∧
      (∃ u ∈ surfTriVertList t, inner ℝ e_dir u < inner ℝ e_dir v) ∧
      (∃ w ∈ surfTriVertList t, inner ℝ e_dir v < inner ℝ e_dir w))
      (Classical.propDecidable _))).length


noncomputable def surfSaddleFinset (K : List (R3 × R3 × R3)) (e_dir : R3) : Finset R3 :=
  (surfVertFinset K).filter (fun v => 4 ≤ surfMidTriCount K e_dir v)


noncomputable def sphereSaddleMult (K : List (R3 × R3 × R3)) (e_dir : R3) : ℕ :=
  ∑ v ∈ surfSaddleFinset K e_dir, (surfMidTriCount K e_dir v / 2 - 1)


noncomputable def lowestSaddleStraddles (K : List (R3 × R3 × R3)) (e_dir : R3) : ℕ :=
  letI := Classical.decEq ℝ
  if h : (surfSaddleFinset K e_dir).Nonempty then
    let c_min : ℝ := ((surfSaddleFinset K e_dir).image (fun v => inner ℝ e_dir v)).min'
      (h.image _)
    (K.filter (fun t =>
      @decide ((∃ u ∈ surfTriVertList t, inner ℝ e_dir u < c_min) ∧
               (∃ w ∈ surfTriVertList t, c_min < inner ℝ e_dir w))
        (Classical.propDecidable _))).length
  else 0


noncomputable def sphereComplexity (K : List (R3 × R3 × R3)) (e_dir : R3) : ℕ × ℕ :=
  (sphereSaddleMult K e_dir, lowestSaddleStraddles K e_dir)


def IsGlobalPLHomeoR3 (Ψ Ψ_inv : R3 → R3) : Prop :=
  Continuous Ψ ∧
  Continuous Ψ_inv ∧
  (∀ x : R3, Ψ_inv (Ψ x) = x) ∧
  (∀ y : R3, Ψ (Ψ_inv y) = y) ∧
  (∀ R : ℝ, 0 < R →
    IsPiecewiseAffineMapOn (closedCube3 R) Ψ ∧
    IsPiecewiseAffineMapOn (closedCube3 R) Ψ_inv)

def IsGlobalPA (f : R3 → ℝ) : Prop :=
  Continuous f ∧
  ∃ cells : List PolyCell3,
    IsPolyCellPartition Set.univ cells ∧
    ∀ H ∈ cells, ∃ (w : R3) (c : ℝ), ∀ x ∈ polyCellSet H, f x = inner ℝ w x + c


noncomputable def cellDist (H : PolyCell3) (x : R3) : ℝ :=
  H.foldr (fun p acc => max (inner ℝ p.1 x - p.2) acc) 0


noncomputable def plScaleCoord (M M' t : ℝ) : ℝ :=
  let tp := max (0 : ℝ) t
  let tm := max (0 : ℝ) (-t)
  max (0 : ℝ) (min (4 * tp) (tp + M' - M)) - max (0 : ℝ) (min (4 * tm) (tm + M' - M))


noncomputable def snapShell (u : R3) (r : ℝ) : R3 :=
  let M := max (|u 0|) (|u 1|)
  let w₁ := M - 2
  let w₂ := u 2
  let d := max (|w₁|) (|w₂|)
  let w₁' := plScaleCoord d r w₁
  let w₂' := plScaleCoord d r w₂
  let M' := 2 + w₁'
  BraidClosure.mkR3 (plScaleCoord M M' (u 0)) (plScaleCoord M M' (u 1)) w₂'

def IsSquareTri2 (tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) : Prop :=
  (∀ T ∈ tris, 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1)) ∧
  (∀ i j : Fin tris.length, i ≠ j →
    Disjoint (interior (triHull2D tris[i])) (interior (triHull2D tris[j]))) ∧
  closedSquare2 1 = {p : ℝ × ℝ | ∃ T ∈ tris, p ∈ triHull2D T}


abbrev GridVert (m : ℕ) : Type := Fin (2 * m + 1) × Fin (2 * m + 1)


def isGridBdryVert (m : ℕ) (u : GridVert m) : Prop :=
  u.1.val = 0 ∨ u.1.val = 2 * m ∨ u.2.val = 0 ∨ u.2.val = 2 * m


def gridSingComplexity (m : ℕ) {α : Type} [DecidableEq α]
    (f : GridVert m → α) : ℕ :=
  ((Finset.univ : Finset (GridVert m × GridVert m)).filter
    (fun p => p.1 ≠ p.2 ∧ f p.1 = f p.2)).card


def tetFinset {n : ℕ} (t : Fin n × Fin n × Fin n × Fin n) : Finset (Fin n) :=
  {t.1, t.2.1, t.2.2.1, t.2.2.2}


def simplexCarrier (n : ℕ) (s : Finset (Fin n)) : Set (Fin n → ℝ) :=
  {w : Fin n → ℝ | (∀ i : Fin n, 0 ≤ w i) ∧ (∑ i : Fin n, w i = 1) ∧
    (∀ i : Fin n, i ∉ s → w i = 0)}


def CombMan3.isSimplexOf (K : CombMan3) (s : Finset (Fin K.n)) : Prop :=
  s.Nonempty ∧ ∃ t ∈ K.tets, s ⊆ tetFinset t


def CombMan3.carrier (K : CombMan3) : Set (Fin K.n → ℝ) :=
  {w : Fin K.n → ℝ | ∃ t ∈ K.tets, w ∈ simplexCarrier K.n (tetFinset t)}


def CombMan3.closedStar (K : CombMan3) (v : Fin K.n) : Set (Fin K.n → ℝ) :=
  {w : Fin K.n → ℝ | ∃ t ∈ K.tets, v ∈ tetFinset t ∧ w ∈ simplexCarrier K.n (tetFinset t)}


def CombMan3.isBdryFace (K : CombMan3) (f : Finset (Fin K.n)) : Prop :=
  f.card = 3 ∧ (K.tets.filter (fun t => decide (f ⊆ tetFinset t))).length = 1


def CombMan3.bdryCarrier (K : CombMan3) : Set (Fin K.n → ℝ) :=
  {w : Fin K.n → ℝ | ∃ f : Finset (Fin K.n), K.isBdryFace f ∧ w ∈ simplexCarrier K.n f}


def CombMan3.newBdryCarrier (K : CombMan3) : Set (Fin K.n → ℝ) :=
  {w : Fin K.n → ℝ | ∃ f : Finset (Fin K.n),
    K.isBdryFace f ∧ f ∉ K.oldBdry ∧ w ∈ simplexCarrier K.n f}


noncomputable def CombMan3.geomMap (K : CombMan3) (w : Fin K.n → ℝ) : R3 :=
  ∑ i : Fin K.n, (w i) • K.pos i


noncomputable def pushBary {n₁ n₂ : ℕ} (φ : Fin n₁ → Fin n₂)
    (w : Fin n₁ → ℝ) : Fin n₂ → ℝ :=
  fun j => ∑ i ∈ Finset.univ.filter (fun i => φ i = j), w i


def IsSimpleGraphConn {n : ℕ} (verts : Finset (Fin n))
    (cells : List (Finset (Fin n))) : Prop :=
  verts.Nonempty ∧
  ∀ u ∈ verts, ∀ v ∈ verts,
    Relation.ReflTransGen (fun a b => ∃ c ∈ cells, a ∈ c ∧ b ∈ c) u v


def IsValidCombMan3 (M : Set R3) (K : CombMan3) : Prop :=
  K.tets ≠ [] ∧
  (K.tets.map tetFinset).Nodup ∧
  (∀ v : Fin K.n, ∃ t ∈ K.tets, v ∈ tetFinset t) ∧
  (∀ t ∈ K.tets,
    0 < det3Vec (K.pos t.2.1 - K.pos t.1)
      (K.pos t.2.2.1 - K.pos t.1) (K.pos t.2.2.2 - K.pos t.1)) ∧
  (∀ v : Fin K.n, Set.InjOn K.geomMap (K.closedStar v)) ∧
  (∀ f : Finset (Fin K.n), f.card = 3 → K.isSimplexOf f →
    (K.tets.filter (fun t => decide (f ⊆ tetFinset t))).length = 1 ∨
    (K.tets.filter (fun t => decide (f ⊆ tetFinset t))).length = 2) ∧
  (∀ e : Finset (Fin K.n), e.card = 2 → K.isSimplexOf e →
    let lkEdges := (K.tets.filter (fun t => decide (e ⊆ tetFinset t))).map (fun t => tetFinset t \ e)
    let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
    IsSimpleGraphConn lkVerts lkEdges ∧
    ((∃ f : Finset (Fin K.n), K.isBdryFace f ∧ e ⊆ f) →
      (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
      ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
        (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
    ((¬ ∃ f : Finset (Fin K.n), K.isBdryFace f ∧ e ⊆ f) →
      ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2)) ∧
  (∀ v : Fin K.n,
    let lkTris := (K.tets.filter (fun t => decide (v ∈ tetFinset t))).map (fun t => tetFinset t \ {v})
    let lkEdgesSet := (Finset.univ : Finset (Finset (Fin K.n))).filter
      (fun s => s.card = 2 ∧ ∃ f ∈ lkTris, s ⊆ f)
    let lkVerts := Finset.univ.filter (fun u => ∃ f ∈ lkTris, u ∈ f)
    IsSimpleGraphConn lkVerts lkTris ∧
    ((∃ f : Finset (Fin K.n), K.isBdryFace f ∧ v ∈ f) →
      (lkVerts.card : ℤ) - (lkEdgesSet.card : ℤ) + (lkTris.length : ℤ) = 1) ∧
    ((¬ ∃ f : Finset (Fin K.n), K.isBdryFace f ∧ v ∈ f) →
      (lkVerts.card : ℤ) - (lkEdgesSet.card : ℤ) + (lkTris.length : ℤ) = 2)) ∧
  IsPreconnected K.carrier ∧
  Set.MapsTo K.geomMap K.carrier M ∧
  (∀ f ∈ K.oldBdry, K.isBdryFace f ∧ K.geomMap '' (simplexCarrier K.n f) ⊆ M \ interior M)


noncomputable def gridDiskBary (m : ℕ) {n : ℕ} (f : GridVert m → Fin n)
    (p : ℝ × ℝ) : Fin n → ℝ :=
  if hm : 1 ≤ m then
    let ux : ℝ := (m : ℝ) * (p.1 + 1)
    let uy : ℝ := (m : ℝ) * (p.2 + 1)
    let ix : ℕ := min (2 * m - 1) (Int.floor ux).toNat
    let iy : ℕ := min (2 * m - 1) (Int.floor uy).toNat
    let tx : ℝ := ux - (ix : ℝ)
    let ty : ℝ := uy - (iy : ℝ)
    have hix0 : ix < 2 * m + 1 := by omega
    have hix1 : ix + 1 < 2 * m + 1 := by omega
    have hiy0 : iy < 2 * m + 1 := by omega
    have hiy1 : iy + 1 < 2 * m + 1 := by omega
    let v00 : GridVert m := (⟨ix, hix0⟩, ⟨iy, hiy0⟩)
    let v10 : GridVert m := (⟨ix + 1, hix1⟩, ⟨iy, hiy0⟩)
    let v01 : GridVert m := (⟨ix, hix0⟩, ⟨iy + 1, hiy1⟩)
    let v11 : GridVert m := (⟨ix + 1, hix1⟩, ⟨iy + 1, hiy1⟩)
    if ty ≤ tx then
      fun k : Fin n =>
        (if k = f v00 then 1 - tx else 0) +
        (if k = f v10 then tx - ty else 0) +
        (if k = f v11 then ty else 0)
    else
      fun k : Fin n =>
        (if k = f v00 then 1 - ty else 0) +
        (if k = f v01 then ty - tx else 0) +
        (if k = f v11 then tx else 0)
  else 0


def IsValidGridDiskMap (M O_B : Set R3) (m : ℕ) (K : CombMan3)
    (f : GridVert m → Fin K.n) : Prop :=
  1 ≤ m ∧
  (∀ (ix iy : ℕ) (hix1 : ix + 1 < 2 * m + 1) (hiy1 : iy + 1 < 2 * m + 1),
    let v00 : GridVert m := (⟨ix, by omega⟩, ⟨iy, by omega⟩)
    let v10 : GridVert m := (⟨ix + 1, hix1⟩, ⟨iy, by omega⟩)
    let v01 : GridVert m := (⟨ix, by omega⟩, ⟨iy + 1, hiy1⟩)
    let v11 : GridVert m := (⟨ix + 1, hix1⟩, ⟨iy + 1, hiy1⟩)
    (∃ t ∈ K.tets, ({f v00, f v10, f v11} : Finset (Fin K.n)) ⊆ tetFinset t) ∧
    (∃ t ∈ K.tets, ({f v00, f v01, f v11} : Finset (Fin K.n)) ⊆ tetFinset t)) ∧
  (∀ u : GridVert m, isGridBdryVert m u →
    ∃ f_b ∈ K.oldBdry, f u ∈ f_b) ∧
  (∀ (ix : ℕ) (hix1 : ix + 1 < 2 * m + 1),
    (∃ f_b ∈ K.oldBdry, ({f (⟨ix, by omega⟩, ⟨0, by omega⟩),
      f (⟨ix + 1, hix1⟩, ⟨0, by omega⟩)} : Finset (Fin K.n)) ⊆ f_b) ∧
    (∃ f_b ∈ K.oldBdry, ({f (⟨ix, by omega⟩, ⟨2 * m, by omega⟩),
      f (⟨ix + 1, hix1⟩, ⟨2 * m, by omega⟩)} : Finset (Fin K.n)) ⊆ f_b)) ∧
  (∀ (iy : ℕ) (hiy1 : iy + 1 < 2 * m + 1),
    (∃ f_b ∈ K.oldBdry, ({f (⟨0, by omega⟩, ⟨iy, by omega⟩),
      f (⟨0, by omega⟩, ⟨iy + 1, hiy1⟩)} : Finset (Fin K.n)) ⊆ f_b) ∧
    (∃ f_b ∈ K.oldBdry, ({f (⟨2 * m, by omega⟩, ⟨iy, by omega⟩),
      f (⟨2 * m, by omega⟩, ⟨iy + 1, hiy1⟩)} : Finset (Fin K.n)) ⊆ f_b)) ∧
  (∀ f_b : Finset (Fin K.n), K.isBdryFace f_b →
    (∃ u : GridVert m, isGridBdryVert m u ∧ f u ∈ f_b) →
    f_b ∈ K.oldBdry ∧ K.geomMap '' (simplexCarrier K.n f_b) ⊆ O_B) ∧
  ¬ IsNullhomotopicLoopIn (O_B ∩ (M \ interior M))
    (fun t => K.geomMap (gridDiskBary m f (sqPerimParam 1 (8 * t))))


def IsZMod2Cocycle1 (V : CombMan3) (ε : Fin V.n → Fin V.n → ZMod 2) : Prop :=
  (∀ u : Fin V.n, ε u u = 0) ∧
  (∀ u v : Fin V.n, ε u v = ε v u) ∧
  (∀ t ∈ V.tets, ∀ u ∈ tetFinset t, ∀ v ∈ tetFinset t, ∀ w ∈ tetFinset t,
    ε u v + ε v w + ε u w = 0)


def HasTrivialZMod2H1 (V : CombMan3) : Prop :=
  ∀ ε : Fin V.n → Fin V.n → ZMod 2, IsZMod2Cocycle1 V ε →
    ∃ φ : Fin V.n → ZMod 2,
      ∀ t ∈ V.tets, ∀ u ∈ tetFinset t, ∀ v ∈ tetFinset t, ε u v = φ v - φ u


def IsSubmanifoldInclusion (V K : CombMan3)
    (ι : (Fin V.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ)) : Prop :=
  Set.MapsTo ι V.carrier K.carrier ∧
  Set.InjOn ι V.carrier ∧
  (∀ w : Fin V.n → ℝ, K.geomMap (ι w) = V.geomMap w) ∧
  (∀ t_V ∈ V.tets, ∃ t_K ∈ K.tets,
    ι '' (simplexCarrier V.n (tetFinset t_V)) ⊆ simplexCarrier K.n (tetFinset t_K)) ∧
  (∀ w ∈ V.carrier, ι w ∈ K.bdryCarrier → w ∈ V.bdryCarrier) ∧
  (∀ w ∈ V.bdryCarrier, w ∉ V.newBdryCarrier →
    ι w ∈ K.bdryCarrier ∧ ι w ∉ K.newBdryCarrier)


def IsZMod2DoubleCover (V V_tilde : CombMan3)
    (p_cov : Fin V_tilde.n → Fin V.n)
    (τ_cov : Fin V_tilde.n → Fin V_tilde.n) : Prop :=
  (∀ w : Fin V_tilde.n, τ_cov (τ_cov w) = w ∧ τ_cov w ≠ w ∧ p_cov (τ_cov w) = p_cov w) ∧
  (∀ u : Fin V.n, ∃ w : Fin V_tilde.n, p_cov w = u ∧
    ∀ w' : Fin V_tilde.n, p_cov w' = u ↔ (w' = w ∨ w' = τ_cov w)) ∧
  (∀ w : Fin V_tilde.n, V_tilde.pos w = V.pos (p_cov w)) ∧
  (∀ t_til ∈ V_tilde.tets,
    (tetFinset t_til).image p_cov ∈ V.tets.map tetFinset ∧
    (tetFinset t_til).image τ_cov ∈ V_tilde.tets.map tetFinset) ∧
  (∀ t ∈ V.tets, ∃ t_til ∈ V_tilde.tets, (tetFinset t_til).image p_cov = tetFinset t) ∧
  (∀ w : Fin V_tilde.n, Set.BijOn (pushBary p_cov)
    (V_tilde.closedStar w) (V.closedStar (p_cov w))) ∧
  (∀ f : Finset (Fin V_tilde.n),
    f ∈ V_tilde.oldBdry ↔ (V_tilde.isBdryFace f ∧ f.image p_cov ∈ V.oldBdry))


def ProperEmbeddedDisk (M O_B : Set R3) (K : CombMan3) : Prop :=
  ∃ (tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (g : ℝ × ℝ → (Fin K.n → ℝ)),
    IsSquareTri2 tris ∧
    ContinuousOn g (closedSquare2 1) ∧
    Set.InjOn g (closedSquare2 1) ∧
    Set.MapsTo g (closedSquare2 1) K.carrier ∧
    (∀ T ∈ tris,
      (∃ A : (ℝ × ℝ) →ᵃ[ℝ] (Fin K.n → ℝ), Set.EqOn g A (triHull2D T)) ∧
      (∃ t ∈ K.tets, g '' (triHull2D T) ⊆ simplexCarrier K.n (tetFinset t))) ∧
    (∀ p ∈ closedSquare2 1, g p ∈ K.bdryCarrier ↔ max (|p.1|) (|p.2|) = 1) ∧
    (∀ p ∈ closedSquare2 1, max (|p.1|) (|p.2|) = 1 →
      g p ∉ K.newBdryCarrier ∧ K.geomMap (g p) ∈ O_B) ∧
    ¬ IsNullhomotopicLoopIn (O_B ∩ (M \ interior M))
      (fun t => K.geomMap (g (sqPerimParam 1 (8 * t))))


def ProperDiskBicollarProp : Prop :=
  ∀ (M O_B : Set R3) (K : CombMan3),
    IsValidCombMan3 M K →
    IsOpen O_B →
    ProperEmbeddedDisk M O_B K →
    ∃ (cells : List PolyCell3) (B : R3 → (Fin K.n → ℝ)),
      ContinuousOn B (closedCube3 1) ∧
      Set.InjOn B (closedCube3 1) ∧
      Set.MapsTo B (closedCube3 1) K.carrier ∧
      IsPolyCellPartition (closedCube3 1) cells ∧
      (∀ H ∈ cells,
        (∃ A : R3 →ᵃ[ℝ] (Fin K.n → ℝ), Set.EqOn B A (polyCellSet H)) ∧
        (∃ t ∈ K.tets, B '' (polyCellSet H) ⊆ simplexCarrier K.n (tetFinset t))) ∧
      (∀ x ∈ closedCube3 1, B x ∈ K.bdryCarrier ↔ max (|x 0|) (|x 1|) = 1) ∧
      (∀ x ∈ closedCube3 1, max (|x 0|) (|x 1|) = 1 →
        B x ∉ K.newBdryCarrier ∧ K.geomMap (B x) ∈ O_B) ∧
      ¬ IsNullhomotopicLoopIn (O_B ∩ (M \ interior M))
        (fun t => K.geomMap (B (let p := sqPerimParam 1 (8 * t); BraidClosure.mkR3 p.1 p.2 0)))

noncomputable def dom12_rotZ90Inv (u : R3) : R3 :=
  BraidClosure.mkR3 (u 1) (-u 0) (u 2)


noncomputable def dom12_rotTet (n : ℕ) (T : Tet3) : Tet3 :=
  (((rotZ90)^[n]) T.1, ((rotZ90)^[n]) T.2.1, ((rotZ90)^[n]) T.2.2.1, ((rotZ90)^[n]) T.2.2.2)


noncomputable def dom12_eastCore (s : ℝ) : R3 :=
  BraidClosure.mkR3 2 (2 * s) 0


noncomputable def dom12_eastCorner (s : ℝ) (j : Fin 4) : R3 :=
  let c := stdCorner2 j
  let x₀ := 2 + (3 / 2 : ℝ) * c.1
  BraidClosure.mkR3 x₀ (s * x₀) (-(3 / 2 : ℝ) * c.2)


noncomputable def dom12_eastTet (a b : ℝ) (j : Fin 4) (m : Fin 3) : Tet3 :=
  prism12Tet (dom12_eastCore a) (dom12_eastCorner a)
    (dom12_eastCore b) (dom12_eastCorner b) j m


def dom12_eastFrustum (a b : ℝ) : Set R3 :=
  {q : R3 | (1 / 2 : ℝ) ≤ q 0 ∧ q 0 ≤ 7 / 2 ∧ |q 2| ≤ 3 / 2 ∧
            a * q 0 ≤ q 1 ∧ q 1 ≤ b * q 0}


noncomputable def dom12_crossW1 (u : R3) : ℝ :=
  (2 / 3 : ℝ) * (max (|u 0|) (|u 1|) - 2)


noncomputable def dom12_crossW2 (u : R3) : ℝ :=
  -(2 / 3 : ℝ) * (u 2)


noncomputable def dom12_crossR (u : R3) : ℝ :=
  max (|dom12_crossW1 u|) (|dom12_crossW2 u|)


noncomputable def dom12_crossMu (u : R3) (r : Fin 4) : ℝ :=
  let w₁ := dom12_crossW1 u
  let w₂ := dom12_crossW2 u
  let R := dom12_crossR u
  let c := stdCorner2 r
  (1 / 2 : ℝ) * min (R + c.1 * w₁) (R + c.2 * w₂)


noncomputable def dom12_clamp (x lo hi : ℝ) : ℝ :=
  max lo (min hi x)


noncomputable def dom12_xCor (r : Fin 4) : ℝ :=
  2 + (3 / 2 : ℝ) * (stdCorner2 r).1


noncomputable def dom12_eastSliceWeight (a b : ℝ) (q : R3) (v : Bool × Option (Fin 4)) : ℝ :=
  let i0 : Fin 4 := ⟨0, by decide⟩
  let i1 : Fin 4 := ⟨1, by decide⟩
  let i2 : Fin 4 := ⟨2, by decide⟩
  let i3 : Fin 4 := ⟨3, by decide⟩
  let R := dom12_crossR q
  let muCore := 1 - R
  let sig := (q 1 - a * q 0) / (b - a)
  let totalCor :=
    dom12_xCor i0 * dom12_crossMu q i0 + dom12_xCor i1 * dom12_crossMu q i1 +
    dom12_xCor i2 * dom12_crossMu q i2 + dom12_xCor i3 * dom12_crossMu q i3
  let betaCore := dom12_clamp (sig - totalCor) 0 (2 * muCore) / 2
  match v with
  | (false, none) => muCore - betaCore
  | (true, none) => betaCore
  | (false, some r) =>
      let r1 := nextCornerIdx r
      let betaR := dom12_clamp (sig - dom12_xCor r1 * dom12_crossMu q r1) 0
        (dom12_xCor r * dom12_crossMu q r) / dom12_xCor r
      dom12_crossMu q r - betaR
  | (true, some r) =>
      let r1 := nextCornerIdx r
      dom12_clamp (sig - dom12_xCor r1 * dom12_crossMu q r1) 0
        (dom12_xCor r * dom12_crossMu q r) / dom12_xCor r


def dom12_prismVtx (j : Fin 4) (m : Fin 3) :
    (Bool × Option (Fin 4)) × (Bool × Option (Fin 4)) ×
    (Bool × Option (Fin 4)) × (Bool × Option (Fin 4)) :=
  let j1 := nextCornerIdx j
  if m.val = 0 then ((false, none), (true, some j1), (false, some j), (false, some j1))
  else if m.val = 1 then ((false, none), (true, some j), (false, some j), (true, some j1))
  else ((false, none), (true, none), (true, some j), (true, some j1))


noncomputable def dom12_baryPrismWeight (j : Fin 4) (m : Fin 3) (b₀ b₁ b₂ b₃ : ℝ)
    (v : Bool × Option (Fin 4)) : ℝ :=
  let vs := dom12_prismVtx j m
  (if v = vs.1 then b₀ else 0) +
  (if v = vs.2.1 then b₁ else 0) +
  (if v = vs.2.2.1 then b₂ else 0) +
  (if v = vs.2.2.2 then b₃ else 0)


noncomputable def dom12_evalPrismWeights (w : Bool × Option (Fin 4) → ℝ)
    (P₀ : R3) (Pc : Fin 4 → R3) (Q₀ : R3) (Qc : Fin 4 → R3) : R3 :=
  let i0 : Fin 4 := ⟨0, by decide⟩
  let i1 : Fin 4 := ⟨1, by decide⟩
  let i2 : Fin 4 := ⟨2, by decide⟩
  let i3 : Fin 4 := ⟨3, by decide⟩
  w (false, none) • P₀ +
  w (false, some i0) • Pc i0 + w (false, some i1) • Pc i1 +
  w (false, some i2) • Pc i2 + w (false, some i3) • Pc i3 +
  w (true, none) • Q₀ +
  w (true, some i0) • Qc i0 + w (true, some i1) • Qc i1 +
  w (true, some i2) • Qc i2 + w (true, some i3) • Qc i3

def HasSmallCubeBdryChartsOn (M O_sup T : Set R3) : Prop :=
  ∀ y₀ ∈ T, ∀ R₀ : ℝ, 0 < R₀ →
    ∃ (ρ : ℝ) (φ φ_inv : R3 → R3),
      0 < ρ ∧ ρ < R₀ ∧
      let U : Set R3 := {y : R3 | ∀ i : Fin 3, |y i - y₀ i| ≤ ρ}
      U ⊆ O_sup ∧
      IsPLHomeoOn (closedCube3 1) U φ φ_inv ∧
      φ 0 = y₀ ∧
      φ '' openCube3 1 = {y : R3 | ∀ i : Fin 3, |y i - y₀ i| < ρ} ∧
      U ∩ M = φ '' {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2}


def OrientedPAShellToolkitProp : Prop :=
  (∀ {σ₁ σ₂ : ℝ} {X Y : Set R3} {F G : R3 → R3},
    HasOrientedPAOn σ₁ X F →
    HasOrientedPAOn σ₂ Y G →
    Set.MapsTo F X Y →
    HasOrientedPAOn (σ₁ * σ₂) X (fun x => G (F x))) ∧
  (∀ {σ : ℝ} {X : Set R3} {F : R3 → R3},
    (σ = 1 ∨ σ = -1) →
    IsCompact X →
    HasOrientedPAOn σ X F →
    Set.InjOn F X →
    ∃ F_inv : R3 → R3,
      HasOrientedPAOn σ (F '' X) F_inv ∧
      Set.MapsTo F_inv (F '' X) X ∧
      (∀ x ∈ X, F_inv (F x) = x) ∧
      (∀ y ∈ F '' X, F (F_inv y) = y)) ∧
  (∀ {σ : ℝ} {X₁ X₂ : Set R3} {F F₁ F₂ : R3 → R3},
    IsClosed X₁ →
    IsClosed X₂ →
    Disjoint (interior X₁) (interior X₂) →
    HasOrientedPAOn σ X₁ F₁ →
    HasOrientedPAOn σ X₂ F₂ →
    Set.EqOn F F₁ X₁ →
    Set.EqOn F F₂ X₂ →
    HasOrientedPAOn σ (X₁ ∪ X₂) F) ∧
  (∀ {σ r₁ r₂ r₁' r₂' : ℝ} {F : R3 → R3},
    0 < r₁ → r₁ ≤ r₁' → r₁' < r₂' → r₂' ≤ r₂ → r₂ < 1 →
    HasOrientedPAOn σ (plTorusShell r₁ r₂) F →
    HasOrientedPAOn σ (plTorusShell r₁' r₂') F) ∧
  (∀ {σ : ℝ} {F : R3 → R3},
    HasOrientedPAOn σ (plSolidTorus (1 / 4)) F →
    HasOrientedPAOn σ (plTorusShell (1 / 8) (1 / 4)) F) ∧
  (∀ {r₁ r₂ : ℝ} (b : R3 → R3),
    0 < r₁ → r₁ < r₂ → r₂ < 1 →
    IsPiecewiseAffineMapOn (plTorusShell r₁ r₂) b →
    Set.InjOn b (plTorusShell r₁ r₂) →
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ HasOrientedPAOn σ (plTorusShell r₁ r₂) b) ∧
  (∀ b : R3 → R3,
    IsPiecewiseAffineMapOn (plSolidTorus (1 / 4)) b →
    Set.InjOn b (plSolidTorus (1 / 4)) →
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ HasOrientedPAOn σ (plSolidTorus (1 / 4)) b) ∧
  (∃ ρ_bdry : ℝ → ℝ → R3 → R3,
    (∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ u ∈ plTorusBdry r, ρ_bdry r r u = u) ∧
    (∀ r₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ r₂ ∈ Set.Ioo (0 : ℝ) 1, ∀ r₃ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ u ∈ plTorusBdry r₁, ρ_bdry r₂ r₃ (ρ_bdry r₁ r₂ u) = ρ_bdry r₁ r₃ u) ∧
    (∀ r₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ r₂ ∈ Set.Ioo (0 : ℝ) 1,
      Set.MapsTo (ρ_bdry r₁ r₂) (plTorusBdry r₁) (plTorusBdry r₂)) ∧
    (∀ r₁ r₂ r₁' r₂' : ℝ,
      0 < r₁ → r₁ < r₂ → r₂ < 1 → 0 < r₁' → r₁' < r₂' → r₂' < 1 →
      ∃ Ψ Ψ_inv : R3 → R3,
        HasOrientedPAOn 1 (plTorusShell r₁ r₂) Ψ ∧
        HasOrientedPAOn 1 (plTorusShell r₁' r₂') Ψ_inv ∧
        IsPLHomeoOn (plTorusShell r₁ r₂) (plTorusShell r₁' r₂') Ψ Ψ_inv ∧
        (∀ u ∈ plTorusShell r₁ r₂,
          plTorusDist (Ψ u) = r₁' + (r₂' - r₁') / (r₂ - r₁) * (plTorusDist u - r₁)) ∧
        (∀ u ∈ plTorusBdry r₁, Ψ u = ρ_bdry r₁ r₁' u) ∧
        (∀ u ∈ plTorusBdry r₂, Ψ u = ρ_bdry r₂ r₂' u) ∧
        (∀ u ∈ plTorusShell r₁ r₂, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          (1 - t) • u + t • Ψ u ∈ plTorusShell (min r₁ r₁') (max r₂ r₂'))) ∧
    (∀ r₁ r₂ r₁' r₂' : ℝ,
      0 < r₁ → r₁ < r₂ → r₂ < 1 → 0 < r₁' → r₁' < r₂' → r₂' < 1 →
      ∃ ℱ ℱ_inv : R3 → R3,
        HasOrientedPAOn (-1) (plTorusShell r₁ r₂) ℱ ∧
        HasOrientedPAOn (-1) (plTorusShell r₁' r₂') ℱ_inv ∧
        IsPLHomeoOn (plTorusShell r₁ r₂) (plTorusShell r₁' r₂') ℱ ℱ_inv ∧
        (∀ u ∈ plTorusShell r₁ r₂,
          plTorusDist (ℱ u) = r₂' - (r₂' - r₁') / (r₂ - r₁) * (plTorusDist u - r₁)) ∧
        (∀ u ∈ plTorusBdry r₁, ℱ u = ρ_bdry r₁ r₂' u) ∧
        (∀ u ∈ plTorusBdry r₂, ℱ u = ρ_bdry r₂ r₁' u)) ∧
    (∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ → r₂ < 1 →
      ∃ π_lo π_hi : R3 → R3,
        IsPiecewiseAffineMapOn (plTorusShell r₁ r₂) π_lo ∧
        IsPiecewiseAffineMapOn (plTorusShell r₁ r₂) π_hi ∧
        Set.MapsTo π_lo (plTorusShell r₁ r₂) (plTorusBdry r₁) ∧
        Set.MapsTo π_hi (plTorusShell r₁ r₂) (plTorusBdry r₂) ∧
        (∀ u ∈ plTorusBdry r₁, π_lo u = u) ∧
        (∀ u ∈ plTorusBdry r₂, π_hi u = u) ∧
        (∀ u ∈ plTorusBdry r₂, π_lo u = ρ_bdry r₂ r₁ u) ∧
        (∀ u ∈ plTorusBdry r₁, π_hi u = ρ_bdry r₁ r₂ u) ∧
        (∀ u ∈ plTorusShell r₁ r₂, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          (1 - t) • u + t • π_lo u ∈ plTorusShell r₁ r₂ ∧
          (1 - t) • u + t • π_hi u ∈ plTorusShell r₁ r₂)) ∧
    (∃ (π_base : R3 → R3) (η_ht : R3 → ℝ) (P_ext : R3 × ℝ → R3),
      IsPiecewiseAffineMapOn (plTorusShell (1 / 2) (5 / 8)) π_base ∧
      IsPiecewiseAffineMapOn (plTorusShell (1 / 2) (5 / 8))
        (fun w => BraidClosure.mkR3 (η_ht w) 0 0) ∧
      Set.MapsTo π_base (plTorusShell (1 / 2) (5 / 8)) (plTorusBdry (1 / 2)) ∧
      Set.MapsTo η_ht (plTorusShell (1 / 2) (5 / 8)) (Set.Icc (0 : ℝ) (1 / 2)) ∧
      (∀ w ∈ plTorusShell (1 / 2) (5 / 8),
        (η_ht w = 0 ↔ w ∈ plTorusBdry (1 / 2)) ∧
        (η_ht w = 1 / 2 ↔ w ∈ plTorusBdry (5 / 8))) ∧
      (∀ u ∈ plTorusBdry (1 / 2), ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2),
        P_ext (u, s) ∈ plTorusShell (1 / 2) (5 / 8) ∧
        π_base (P_ext (u, s)) = u ∧
        η_ht (P_ext (u, s)) = s) ∧
      (∀ w ∈ plTorusShell (1 / 2) (5 / 8), P_ext (π_base w, η_ht w) = w) ∧
      (∀ u ∈ plTorusBdry (1 / 2),
        P_ext (u, 0) = u ∧ P_ext (u, 1 / 2) = ρ_bdry (1 / 2) (5 / 8) u) ∧
      (∀ α : R3 → R3,
        (∀ i : Fin 3, IsGlobalPA (fun x => α x i)) →
        Set.MapsTo α {x : R3 | x ∈ closedCube3 1 ∧ x 2 = 0} (plTorusBdry (1 / 2)) →
        IsPiecewiseAffineMapOn
          {z : R3 | |z 0| ≤ 1 ∧ |z 1| ≤ 1 ∧ 0 ≤ z 2 ∧ z 2 ≤ 1 / 2}
          (fun z => P_ext (α (BraidClosure.mkR3 (z 0) (z 1) 0), z 2)))))

def plCubeEquator : Set R3 :=
  {x : R3 | max (|x 0|) (|x 1|) = 1 ∧ x 2 = 0}


def plCubeUpper : Set R3 :=
  {x : R3 | x ∈ plCubeBdry 1 ∧ 0 ≤ x 2}


def plCubeLower : Set R3 :=
  {x : R3 | x ∈ plCubeBdry 1 ∧ x 2 ≤ 0}


def plCubeBotPatch : Set R3 :=
  {x : R3 | x 2 = -1 ∧ |x 0| ≤ 1 / 2 ∧ |x 1| ≤ 1 / 2}


def plBipyramid : Set R3 :=
  {x : R3 | max (|x 0|) (|x 1|) + |x 2| ≤ 1}


def plBipyramidUpper : Set R3 :=
  {x : R3 | max (|x 0|) (|x 1|) + x 2 = 1 ∧ 0 ≤ x 2}


def plBipyramidLower : Set R3 :=
  {x : R3 | max (|x 0|) (|x 1|) - x 2 = 1 ∧ x 2 ≤ 0}


def IsAffine2DOn (S : Set (ℝ × ℝ)) (Φ : ℝ × ℝ → ℝ × ℝ) : Prop :=
  ∃ m00 m01 m10 m11 b0 b1 : ℝ,
    ∀ p ∈ S, Φ p = (m00 * p.1 + m01 * p.2 + b0, m10 * p.1 + m11 * p.2 + b1)


def IsPAHomeoSq4 (Φ Φ_inv : ℝ × ℝ → ℝ × ℝ) : Prop :=
  ContinuousOn Φ (closedSquare2 4) ∧
  ContinuousOn Φ_inv (closedSquare2 4) ∧
  Set.MapsTo Φ (closedSquare2 4) (closedSquare2 4) ∧
  Set.MapsTo Φ_inv (closedSquare2 4) (closedSquare2 4) ∧
  (∀ p ∈ closedSquare2 4, Φ_inv (Φ p) = p) ∧
  (∀ q ∈ closedSquare2 4, Φ (Φ_inv q) = q) ∧
  (∀ p ∈ closedSquare2 4, max (|p.1|) (|p.2|) = 4 → Φ p = p) ∧
  (∃ lines : List ((ℝ × ℝ) × ℝ),
    ∀ C : Set (ℝ × ℝ), C ⊆ closedSquare2 4 → Convex ℝ C →
      (∀ l ∈ lines, (∀ p ∈ C, dot2D l.1 p ≤ l.2) ∨ (∀ p ∈ C, l.2 ≤ dot2D l.1 p)) →
      IsAffine2DOn C Φ) ∧
  (∃ lines_inv : List ((ℝ × ℝ) × ℝ),
    ∀ C : Set (ℝ × ℝ), C ⊆ closedSquare2 4 → Convex ℝ C →
      (∀ l ∈ lines_inv, (∀ p ∈ C, dot2D l.1 p ≤ l.2) ∨ (∀ p ∈ C, l.2 ≤ dot2D l.1 p)) →
      IsAffine2DOn C Φ_inv)

abbrev AnnTri3 : Type := R3 × R3 × R3


def annTriSet (t : AnnTri3) : Set R3 :=
  convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3)


def annSurfCarrier (K : List AnnTri3) : Set R3 :=
  {y : R3 | ∃ t ∈ K, y ∈ annTriSet t}


noncomputable def annSurfVerts (K : List AnnTri3) : List R3 :=
  letI : DecidableEq R3 := Classical.decEq R3
  (K.flatMap fun t => [t.1, t.2.1, t.2.2]).dedup


def annDirEdges (K : List AnnTri3) : List (R3 × R3) :=
  K.flatMap fun t => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]


noncomputable def annBdryEdges (K : List AnnTri3) : List (R3 × R3) :=
  (annDirEdges K).filter fun e =>
    @decide ((e.2, e.1) ∉ annDirEdges K) (Classical.propDecidable _)


def annBdryCarrier (K : List AnnTri3) : Set R3 :=
  {y : R3 | ∃ e ∈ annBdryEdges K, y ∈ segment ℝ e.1 e.2}


noncomputable def annLinkArrows (K : List AnnTri3) (v : R3) : List (R3 × R3) :=
  K.filterMap fun t =>
    if @decide (v = t.1) (Classical.propDecidable _) then some (t.2.1, t.2.2)
    else if @decide (v = t.2.1) (Classical.propDecidable _) then some (t.2.2, t.1)
    else if @decide (v = t.2.2) (Classical.propDecidable _) then some (t.1, t.2.1)
    else none


def IsValidVertexFan (arrows : List (R3 × R3)) (v : R3) : Prop :=
  ∃ us : List R3, us.Nodup ∧ v ∉ us ∧
    ((3 ≤ us.length ∧
        arrows.Perm ((List.finRange us.length).map fun i =>
          (us[i.val]'i.isLt,
           us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))))) ∨
     (2 ≤ us.length ∧
        arrows.Perm ((List.finRange (us.length - 1)).map fun i =>
          (us[i.val]'(by omega), us[i.val + 1]'(by omega)))))


def IsOrientedTriSurf2 (K : List AnnTri3) : Prop :=
  K.Nodup ∧
  (annDirEdges K).Nodup ∧
  (∀ t ∈ K, ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3)) ∧
  (∀ t₁ ∈ K, ∀ t₂ ∈ K,
    annTriSet t₁ ∩ annTriSet t₂ =
      convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3))) ∧
  (∀ v ∈ annSurfVerts K, IsValidVertexFan (annLinkArrows K v) v)


def IsPAOnTriSurf (domTris : List AnnTri3) (X : Set R3) (f : R3 → R3) : Prop :=
  IsOrientedTriSurf2 domTris ∧
  annSurfCarrier domTris = X ∧
  ContinuousOn f X ∧
  (∀ d ∈ domTris, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn f A (annTriSet d))


noncomputable def annNegTwoChi (K : List AnnTri3) : ℤ :=
  (K.length : ℤ) + ((annBdryEdges K).length : ℤ) - 2 * ((annSurfVerts K).length : ℤ)


def annSubShell (V_out O_sub : Set R3) (Φ_col : R3 → R3) : Set R3 :=
  {y : R3 | y ∈ V_out \ O_sub ∧ 19 / 64 ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ 29 / 64}


def annSurfCoreInt (Φ_col : R3 → R3) (K : List AnnTri3) : Set R3 :=
  {y : R3 | y ∈ annSurfCarrier K ∧ 39 / 128 < plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) < 57 / 128}


def annModelMid : Set R3 :=
  {u : R3 | u ∈ shellPieceAnn ∧ 19 / 64 ≤ plTorusDist u ∧ plTorusDist u ≤ 29 / 64 ∧ u 1 = 0}


def IsCollarAlignedSurf (W_mid : Set R3) (β_out β_in Φ_col : R3 → R3) (c : ℝ) (K : List AnnTri3) : Prop :=
  c ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64) ∧
  K ≠ [] ∧
  IsOrientedTriSurf2 K ∧
  IsPreconnected (annSurfCarrier K) ∧
  annSurfCarrier K ⊆ W_mid ∧
  annBdryCarrier K =
    (β_out '' {u : R3 | u ∈ plTorusBdry (29 / 64) ∧ 0 ≤ u 0 ∧ u 1 = c}) ∪
    (β_in '' {v : R3 | v ∈ plTorusBdry (19 / 64) ∧ 0 ≤ v 0 ∧ v 1 = c}) ∧
  (∃ δ_col : ℝ, 0 < δ_col ∧ δ_col ≤ 1 / 256 ∧
    {y : R3 | y ∈ annSurfCarrier K ∧ 57 / 128 - δ_col ≤ plTorusDist (Φ_col y)} =
      β_out '' {u : R3 | u ∈ plTorusShell (57 / 128 - δ_col) (29 / 64) ∧ 0 ≤ u 0 ∧ u 1 = c} ∧
    {y : R3 | y ∈ annSurfCarrier K ∧ plTorusDist (Φ_col y) ≤ 39 / 128 + δ_col} =
      β_in '' {v : R3 | v ∈ plTorusShell (19 / 64) (39 / 128 + δ_col) ∧ 0 ≤ v 0 ∧ v 1 = c}) ∧
  (∀ t ∈ K,
    (∀ y ∈ annTriSet t, 57 / 128 ≤ plTorusDist (Φ_col y)) ∨
    (∀ y ∈ annTriSet t, plTorusDist (Φ_col y) ≤ 39 / 128) →
    0 < ((Φ_col t.2.1) 0 - (Φ_col t.1) 0) * ((Φ_col t.2.2) 2 - (Φ_col t.1) 2) -
        ((Φ_col t.2.1) 2 - (Φ_col t.1) 2) * ((Φ_col t.2.2) 0 - (Φ_col t.1) 0))

def PAOpenAndSubPartitionProp : Prop :=
  (∀ (X : Set R3) (F : R3 → R3),
    IsCompact X → IsPiecewiseAffineMapOn X F → Set.InjOn F X →
    IsOpen (F '' interior X) ∧
    ∃ F_inv : R3 → R3, IsPLHomeoOn X (F '' X) F F_inv) ∧
  (∀ (X Y : Set R3) (F G : R3 → R3),
    IsCompact X → IsCompact Y → Set.MapsTo F X Y →
    IsPiecewiseAffineMapOn X F → IsPiecewiseAffineMapOn Y G →
    IsPiecewiseAffineMapOn X (fun x => G (F x))) ∧
  (∀ (X Y : Set R3) (cells_Y : List PolyCell3) (F : R3 → R3),
    IsPiecewiseAffineMapOn X F → Y ⊆ X → IsPolyCellPartition Y cells_Y →
    IsPiecewiseAffineMapOn Y F) ∧
  (∀ (M X K₀ : Set R3) (cells_M cells_K₀ : List PolyCell3) (F : R3 → R3),
    IsCompact M → IsPolyCellPartition M cells_M →
    IsCompact X → IsPiecewiseAffineMapOn X F → Set.InjOn F X →
    IsCompact K₀ → K₀ ⊆ X → IsPolyCellPartition K₀ cells_K₀ →
    M \ (F '' interior K₀) ⊆ closure (interior (M \ (F '' interior K₀))) →
    IsCompact (M \ (F '' interior K₀)) ∧
    ∃ cells_sub : List PolyCell3, IsPolyCellPartition (M \ (F '' interior K₀)) cells_sub)


noncomputable def meridionalModelLoop (t : ℝ) : R3 :=
  if t ≤ 1 / 4 then
    let p := sqPerimParam 2 (9 / 4 + 62 * t)
    BraidClosure.mkR3 p.1 p.2 (1 / 2)
  else if t ≤ 1 / 2 then
    BraidClosure.mkR3 2 (-(1 / 4)) (3 / 4 - t)
  else if t ≤ 3 / 4 then
    let p := sqPerimParam 2 (71 / 4 - 62 * (t - 1 / 2))
    BraidClosure.mkR3 p.1 p.2 (1 / 4)
  else
    BraidClosure.mkR3 2 (1 / 4) (t - 1 / 2)


noncomputable def meridionalLoop2 (b_out b_in G_ann : R3 → R3) (t : ℝ) : R3 :=
  if t ≤ 1 / 4 then b_out (meridionalModelLoop t)
  else if t ≤ 1 / 2 then G_ann (meridionalModelLoop t)
  else if t ≤ 3 / 4 then b_in (meridionalModelLoop t)
  else G_ann (meridionalModelLoop t)


def shellPieceDiskWide : Set R3 :=
  {u : R3 | u ∈ shellPieceTube ∧ |max (|u 0|) (|u 1|) - 2| ≤ 5 / 32 ∧ 0 ≤ u 2}


def shellPieceDiskWide316 : Set R3 :=
  {u : R3 | u ∈ shellPieceTube ∧ |max (|u 0|) (|u 1|) - 2| ≤ 3 / 16 ∧ 0 ≤ u 2}


def cubeBox316 : Set R3 :=
  {w : R3 | max (|w 0|) (|w 1|) ≤ 1 ∧ |w 2| ≤ 3 / 16}


def cubeBox532 : Set R3 :=
  {w : R3 | max (|w 0|) (|w 1|) ≤ 1 ∧ |w 2| ≤ 5 / 32}


def cubeFrame316 : Set R3 :=
  {w : R3 | 1 / 2 ≤ max (|w 0|) (|w 1|) ∧ max (|w 0|) (|w 1|) ≤ 1 ∧ |w 2| ≤ 3 / 16}


def cubeRim : Set R3 :=
  {x : R3 | x ∈ closedCube3 1 ∧ max (|x 0|) (|x 1|) = 1}


def cubeRimShell (η : ℝ) : Set R3 :=
  {x : R3 | x ∈ closedCube3 1 ∧ 1 - η ≤ max (|x 0|) (|x 1|)}


def cylStrip116 : Set R3 :=
  {z : R3 | max (|z 0|) (|z 1|) = 1 ∧ |z 2| < 1 / 16}

def coneSet3D (apex : R3) (B : Set R3) : Set R3 :=
  ⋃ b ∈ B, segment ℝ apex b


def lerpChain2D (P Q : List (ℝ × ℝ)) (θ : ℝ) : List (ℝ × ℝ) :=
  List.zipWith (fun a b => (1 - θ) • a + θ • b) P Q


noncomputable def polyChainSet2D (C : List (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  ⋃ i : Fin (C.length - 1),
    segment ℝ (C[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)))
      (C[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt))


def box3D (R₀ z_a z_b : ℝ) : Set R3 :=
  {x : R3 | |x 0| ≤ R₀ ∧ |x 1| ≤ R₀ ∧ z_a ≤ x 2 ∧ x 2 ≤ z_b}


def openBox3D (R₀ z_a z_b : ℝ) : Set R3 :=
  {x : R3 | |x 0| < R₀ ∧ |x 1| < R₀ ∧ z_a < x 2 ∧ x 2 < z_b}


def rotRect2D (c d n : ℝ × ℝ) (ρ_d ρ_n : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ |
    |(p.1 - c.1) * d.1 + (p.2 - c.2) * d.2| ≤ ρ_d ∧
    |(p.1 - c.1) * n.1 + (p.2 - c.2) * n.2| ≤ ρ_n}


def openRotRect2D (c d n : ℝ × ℝ) (ρ_d ρ_n : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ |
    |(p.1 - c.1) * d.1 + (p.2 - c.2) * d.2| < ρ_d ∧
    |(p.1 - c.1) * n.1 + (p.2 - c.2) * n.2| < ρ_n}


noncomputable def hybridSweepSurf (S : Set R3) (Q : List (ℝ × ℝ))
    (t z_hi : ℝ) (v_top : R3) : Set R3 :=
  {y ∈ S | y 2 ≤ t} ∪
  {y : R3 | t ≤ y 2 ∧ y 2 ≤ z_hi ∧ (y 0, y 1) ∈ polyEdgeSet2D Q} ∪
  coneSet3D v_top (liftPt2D z_hi '' polyEdgeSet2D Q)


noncomputable def extrudedBiconeSurf (Q : List (ℝ × ℝ))
    (z_lo z_hi : ℝ) (v_bot v_top : R3) : Set R3 :=
  coneSet3D v_bot (liftPt2D z_lo '' polyEdgeSet2D Q) ∪
  {y : R3 | z_lo ≤ y 2 ∧ y 2 ≤ z_hi ∧ (y 0, y 1) ∈ polyEdgeSet2D Q} ∪
  coneSet3D v_top (liftPt2D z_hi '' polyEdgeSet2D Q)


def BoxTetExtensionSpec : Prop :=
  ∀ (R₀ z_a z_b : ℝ) (L : List (Tet3 × Tet3)),
    0 < R₀ → z_a < z_b → L ≠ [] →
    (∀ p ∈ L, 0 < tetDet p.1 ∧ 0 < tetDet p.2) →
    IsPolyCellPartition (box3D R₀ z_a z_b) (L.map (fun p => tetCell p.1)) →
    IsPolyCellPartition (box3D R₀ z_a z_b) (L.map (fun p => tetCell p.2)) →
    (∀ p ∈ L, ∀ q ∈ L, ∀ x : R3,
      x ∈ polyCellSet (tetCell p.1) → x ∈ polyCellSet (tetCell q.1) →
      tetAffineMap p.1 p.2 x = tetAffineMap q.1 q.2 x) →
    (∀ p ∈ L, ∀ q ∈ L, ∀ y : R3,
      y ∈ polyCellSet (tetCell p.2) → y ∈ polyCellSet (tetCell q.2) →
      tetAffineMap p.2 p.1 y = tetAffineMap q.2 q.1 y) →
    (∀ p ∈ L, ∀ x ∈ polyCellSet (tetCell p.1) ∩ (box3D R₀ z_a z_b \ openBox3D R₀ z_a z_b),
      tetAffineMap p.1 p.2 x = x) →
    ∃ Ψ Ψ_inv : R3 → R3,
      IsGlobalPLHomeoR3 Ψ Ψ_inv ∧
      (∀ p ∈ L, Set.EqOn Ψ (tetAffineMap p.1 p.2) (polyCellSet (tetCell p.1))) ∧
      (∀ p ∈ L, Set.EqOn Ψ_inv (tetAffineMap p.2 p.1) (polyCellSet (tetCell p.2))) ∧
      (∀ x : R3, x ∉ openBox3D R₀ z_a z_b → Ψ x = x ∧ Ψ_inv x = x)


def RelPolyHomeo2DSpec : Prop :=
  (∀ Q : List (ℝ × ℝ), IsSimplePoly2D Q →
    ∃ (ε : ℤ) (tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
      PolyTriangulationData Q ε tris ∧
      tris ≠ [] ∧
      (∀ t₁ ∈ tris, ∀ t₂ ∈ tris,
        triHull2D t₁ ∩ triHull2D t₂ =
          convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set (ℝ × ℝ)) ∩ {t₂.1, t₂.2.1, t₂.2.2})) ∧
      (∀ t ∈ tris, ∀ q ∈ Q, q ∈ triHull2D t → q ∈ ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ))) ∧
      (∀ i : Fin Q.length, ∃ t ∈ tris,
        segment ℝ (Q[i.val]'i.isLt)
          (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ∈
          ({segment ℝ t.1 t.2.1, segment ℝ t.2.1 t.2.2, segment ℝ t.2.2 t.1} :
            Set (Set (ℝ × ℝ))))) ∧
  (∀ (P₁ P₂ : List (ℝ × ℝ))
      (tris₁ tris₂ : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
    IsSimplePoly2D P₁ → IsSimplePoly2D P₂ →
    P₁.length = P₂.length →
    PolyTriangulationData P₁ 1 tris₁ →
    PolyTriangulationData P₂ 1 tris₂ →
    ∃ (domTris tgtTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
      (φ φ_inv : ℝ × ℝ → ℝ × ℝ),
      domTris ≠ [] ∧
      domTris.length = tgtTris.length ∧
      (∀ t ∈ domTris, 0 < det2D (t.2.1 - t.1) (t.2.2 - t.1)) ∧
      (∀ u ∈ tgtTris, 0 < det2D (u.2.1 - u.1) (u.2.2 - u.1)) ∧
      List.Pairwise (fun t₁ t₂ => Disjoint (triInt2D t₁) (triInt2D t₂)) domTris ∧
      List.Pairwise (fun u₁ u₂ => Disjoint (triInt2D u₁) (triInt2D u₂)) tgtTris ∧
      (∀ d₁ ∈ domTris, ∀ d₂ ∈ domTris,
        triHull2D d₁ ∩ triHull2D d₂ =
          convexHull ℝ (({d₁.1, d₁.2.1, d₁.2.2} : Set (ℝ × ℝ)) ∩ {d₂.1, d₂.2.1, d₂.2.2})) ∧
      (∀ u₁ ∈ tgtTris, ∀ u₂ ∈ tgtTris,
        triHull2D u₁ ∩ triHull2D u₂ =
          convexHull ℝ (({u₁.1, u₁.2.1, u₁.2.2} : Set (ℝ × ℝ)) ∩ {u₂.1, u₂.2.1, u₂.2.2})) ∧
      (∀ d ∈ domTris, ∀ p ∈ ({d.1, d.2.1, d.2.2} : Set (ℝ × ℝ)),
        p ∈ polyEdgeSet2D P₁ → p ∈ P₁) ∧
      (∀ u ∈ tgtTris, ∀ q ∈ ({u.1, u.2.1, u.2.2} : Set (ℝ × ℝ)),
        q ∈ polyEdgeSet2D P₂ → q ∈ P₂) ∧
      (∀ i : Fin P₁.length, ∃ d ∈ domTris,
        segment ℝ (P₁[i.val]'i.isLt)
          (P₁[(i.val + 1) % P₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ∈
          ({segment ℝ d.1 d.2.1, segment ℝ d.2.1 d.2.2, segment ℝ d.2.2 d.1} :
            Set (Set (ℝ × ℝ)))) ∧
      (∀ i : Fin P₂.length, ∃ u ∈ tgtTris,
        segment ℝ (P₂[i.val]'i.isLt)
          (P₂[(i.val + 1) % P₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ∈
          ({segment ℝ u.1 u.2.1, segment ℝ u.2.1 u.2.2, segment ℝ u.2.2 u.1} :
            Set (Set (ℝ × ℝ)))) ∧
      (⋃ t ∈ domTris, triHull2D t) = (⋃ t ∈ tris₁, triHull2D t) ∧
      (⋃ u ∈ tgtTris, triHull2D u) = (⋃ u ∈ tris₂, triHull2D u) ∧
      ContinuousOn φ (⋃ t ∈ domTris, triHull2D t) ∧
      ContinuousOn φ_inv (⋃ u ∈ tgtTris, triHull2D u) ∧
      Set.MapsTo φ (⋃ t ∈ domTris, triHull2D t) (⋃ u ∈ tgtTris, triHull2D u) ∧
      Set.MapsTo φ_inv (⋃ u ∈ tgtTris, triHull2D u) (⋃ t ∈ domTris, triHull2D t) ∧
      (∀ p ∈ ⋃ t ∈ domTris, triHull2D t, φ_inv (φ p) = p) ∧
      (∀ q ∈ ⋃ u ∈ tgtTris, triHull2D u, φ (φ_inv q) = q) ∧
      (∀ k : Fin domTris.length, ∀ hk : k.val < tgtTris.length,
        let d := domTris[k.val]'k.isLt
        let u := tgtTris[k.val]'hk
        φ d.1 = u.1 ∧ φ d.2.1 = u.2.1 ∧ φ d.2.2 = u.2.2 ∧
        ∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
          φ (α • d.1 + β • d.2.1 + γ • d.2.2) = α • u.1 + β • u.2.1 + γ • u.2.2) ∧
      (∀ i : Fin P₁.length, ∀ hi₂ : i.val < P₂.length,
        ∀ hj₂ : (i.val + 1) % P₁.length < P₂.length,
        ∀ α ∈ Set.Icc (0 : ℝ) 1,
          φ ((1 - α) • (P₁[i.val]'i.isLt) +
              α • (P₁[(i.val + 1) % P₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) =
            (1 - α) • (P₂[i.val]'hi₂) + α • (P₂[(i.val + 1) % P₁.length]'hj₂)))


def ValidSlabPolygonFlow (S : Set R3) (R₀ a b : ℝ) (P_a P_b : List (ℝ × ℝ)) : Prop :=
  2 < R₀ ∧ a < b ∧
  P_a.length = P_b.length ∧
  3 ≤ P_a.length ∧
  (∀ p ∈ P_a, |p.1| < R₀ / 2 ∧ |p.2| < R₀ / 2) ∧
  (∀ p ∈ P_b, |p.1| < R₀ / 2 ∧ |p.2| < R₀ / 2) ∧
  (∀ i : Fin P_a.length, ∀ hi_b : i.val < P_b.length,
    ∀ hj_b : (i.val + 1) % P_a.length < P_b.length,
    ∃ κ : ℝ, 0 < κ ∧
      (P_b[(i.val + 1) % P_a.length]'hj_b - P_b[i.val]'hi_b) =
        κ • (P_a[(i.val + 1) % P_a.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) -
             P_a[i.val]'i.isLt)) ∧
  ∀ θ ∈ Set.Icc (0 : ℝ) 1,
    let z := (1 - θ) * a + θ * b
    let Q_θ := lerpChain2D P_a P_b θ
    IsSimplePoly2D Q_θ ∧
    S ∩ {y : R3 | y 2 = z} = liftPt2D z '' polyEdgeSet2D Q_θ


def ValidVertexBoxSliceAt (S : Set R3) (v_k : R3) (d_k : ℝ × ℝ) (ρ_d ρ_n : ℝ)
    (β_lo β_hi : List (ℝ × ℝ)) (ε ε₁ : ℝ)
    (γ_lo₁ γ_hi₁ Q_lo₁ Q_hi₁ : List (ℝ × ℝ)) : Prop :=
  let c_k : ℝ × ℝ := (v_k 0, v_k 1)
  let n_k : ℝ × ℝ := (-d_k.2, d_k.1)
  let B_k : Set (ℝ × ℝ) := rotRect2D c_k d_k n_k ρ_d ρ_n
  let B_k_open : Set (ℝ × ℝ) := openRotRect2D c_k d_k n_k ρ_d ρ_n
  let C_k₁ : Set R3 :=
    {y : R3 | (y 0, y 1) ∈ B_k ∧ v_k 2 - ε₁ ≤ y 2 ∧ y 2 ≤ v_k 2 + ε₁}
  let θ_lo : ℝ := (ε - ε₁) / (2 * ε)
  let θ_hi : ℝ := (ε + ε₁) / (2 * ε)
  let β_lo₁ : List (ℝ × ℝ) := lerpChain2D β_lo β_hi θ_lo
  let β_hi₁ : List (ℝ × ℝ) := lerpChain2D β_lo β_hi θ_hi
  IsSimplePoly2D Q_lo₁ ∧ IsSimplePoly2D Q_hi₁ ∧
  2 ≤ γ_lo₁.length ∧ 2 ≤ γ_hi₁.length ∧
  (∀ hlo0 : 0 < γ_lo₁.length, ∀ hloL : γ_lo₁.length - 1 < γ_lo₁.length,
   ∀ hhi0 : 0 < γ_hi₁.length, ∀ hhiL : γ_hi₁.length - 1 < γ_hi₁.length,
   ∀ hblo0 : 0 < β_lo₁.length, ∀ hbloL : β_lo₁.length - 1 < β_lo₁.length,
   ∀ hbhi0 : 0 < β_hi₁.length, ∀ hbhiL : β_hi₁.length - 1 < β_hi₁.length,
    let aL_lo := γ_lo₁[0]'hlo0
    let aR_lo := γ_lo₁[γ_lo₁.length - 1]'hloL
    let aL_hi := γ_hi₁[0]'hhi0
    let aR_hi := γ_hi₁[γ_hi₁.length - 1]'hhiL
    β_lo₁[0]'hblo0 = aR_lo ∧
    β_lo₁[β_lo₁.length - 1]'hbloL = aL_lo ∧
    β_hi₁[0]'hbhi0 = aR_hi ∧
    β_hi₁[β_hi₁.length - 1]'hbhiL = aL_hi ∧
    Q_lo₁ = γ_lo₁.dropLast ++ β_lo₁.dropLast ∧
    Q_hi₁ = γ_hi₁.dropLast ++ β_hi₁.dropLast ∧
    ((aL_lo.1 - c_k.1) * d_k.1 + (aL_lo.2 - c_k.2) * d_k.2 = -ρ_d ∧
      |(aL_lo.1 - c_k.1) * n_k.1 + (aL_lo.2 - c_k.2) * n_k.2| < ρ_n) ∧
    ((aL_hi.1 - c_k.1) * d_k.1 + (aL_hi.2 - c_k.2) * d_k.2 = -ρ_d ∧
      |(aL_hi.1 - c_k.1) * n_k.1 + (aL_hi.2 - c_k.2) * n_k.2| < ρ_n) ∧
    ((aR_lo.1 - c_k.1) * d_k.1 + (aR_lo.2 - c_k.2) * d_k.2 = ρ_d ∧
      |(aR_lo.1 - c_k.1) * n_k.1 + (aR_lo.2 - c_k.2) * n_k.2| < ρ_n) ∧
    ((aR_hi.1 - c_k.1) * d_k.1 + (aR_hi.2 - c_k.2) * d_k.2 = ρ_d ∧
      |(aR_hi.1 - c_k.1) * n_k.1 + (aR_hi.2 - c_k.2) * n_k.2| < ρ_n) ∧
    polyChainSet2D γ_lo₁ \ {aL_lo, aR_lo} ⊆ B_k_open ∧
    polyChainSet2D γ_hi₁ \ {aL_hi, aR_hi} ⊆ B_k_open ∧
    (∀ i j : Fin (γ_lo₁.length - 1),
      let s_i := segment ℝ (γ_lo₁[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)))
        (γ_lo₁[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt))
      let s_j := segment ℝ (γ_lo₁[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)))
        (γ_lo₁[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt))
      γ_lo₁[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)) ≠
        γ_lo₁[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt) ∧
      (i.val + 1 = j.val →
        s_i ∩ s_j = {γ_lo₁[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _))}) ∧
      (i.val + 1 < j.val → Disjoint s_i s_j)) ∧
    (∀ i j : Fin (γ_hi₁.length - 1),
      let s_i := segment ℝ (γ_hi₁[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)))
        (γ_hi₁[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt))
      let s_j := segment ℝ (γ_hi₁[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)))
        (γ_hi₁[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt))
      γ_hi₁[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)) ≠
        γ_hi₁[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt) ∧
      (i.val + 1 = j.val →
        s_i ∩ s_j = {γ_hi₁[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _))}) ∧
      (i.val + 1 < j.val → Disjoint s_i s_j)) ∧
    S ∩ C_k₁ = coneSet3D v_k
      ((liftPt2D (v_k 2 - ε₁) '' polyChainSet2D γ_lo₁) ∪
       (liftPt2D (v_k 2 + ε₁) '' polyChainSet2D γ_hi₁) ∪
       segment ℝ (liftPt2D (v_k 2 - ε₁) aL_lo) (liftPt2D (v_k 2 + ε₁) aL_hi) ∪
       segment ℝ (liftPt2D (v_k 2 - ε₁) aR_lo) (liftPt2D (v_k 2 + ε₁) aR_hi)))


def ValidVertexBoxCone (S : Set R3) (R₀ : ℝ) (v_k : R3) (ε : ℝ)
    (Q_lo Q_hi : List (ℝ × ℝ)) : Prop :=
  2 < R₀ ∧ 0 < ε ∧
  IsSimplePoly2D Q_lo ∧ IsSimplePoly2D Q_hi ∧
  ∃ (d_k : ℝ × ℝ) (ρ_d ρ_n : ℝ) (β_lo β_hi : List (ℝ × ℝ)),
    let c_k : ℝ × ℝ := (v_k 0, v_k 1)
    let n_k : ℝ × ℝ := (-d_k.2, d_k.1)
    let B_k : Set (ℝ × ℝ) := rotRect2D c_k d_k n_k ρ_d ρ_n
    let B_k_open : Set (ℝ × ℝ) := openRotRect2D c_k d_k n_k ρ_d ρ_n
    d_k.1 ^ 2 + d_k.2 ^ 2 = 1 ∧
    0 < ρ_d ∧ 0 < ρ_n ∧
    (∀ p ∈ B_k, |p.1| < R₀ / 2 ∧ |p.2| < R₀ / 2) ∧
    3 ≤ β_lo.length ∧ β_lo.length = β_hi.length ∧
    (∀ i : Fin (β_lo.length - 1),
      ∀ hi0 : i.val < β_hi.length, ∀ hi1 : i.val + 1 < β_hi.length,
      ∃ κ : ℝ, 0 < κ ∧
        (β_hi[i.val + 1]'hi1 - β_hi[i.val]'hi0) =
          κ • (β_lo[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt) -
               β_lo[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)))) ∧
    (∃ γ_lo γ_hi : List (ℝ × ℝ),
      ValidVertexBoxSliceAt S v_k d_k ρ_d ρ_n β_lo β_hi ε ε γ_lo γ_hi Q_lo Q_hi) ∧
    (∀ ε₁ ∈ Set.Ioo (0 : ℝ) ε,
      ∃ γ_lo₁ γ_hi₁ Q_lo₁ Q_hi₁ : List (ℝ × ℝ),
        ValidSlabPolygonFlow S R₀ (v_k 2 - ε) (v_k 2 - ε₁) Q_lo Q_lo₁ ∧
        ValidSlabPolygonFlow S R₀ (v_k 2 + ε₁) (v_k 2 + ε) Q_hi₁ Q_hi ∧
        ValidVertexBoxSliceAt S v_k d_k ρ_d ρ_n β_lo β_hi ε ε₁ γ_lo₁ γ_hi₁ Q_lo₁ Q_hi₁) ∧
    (∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ∀ hblo0 : 0 < β_lo.length, ∀ hbloL : β_lo.length - 1 < β_lo.length,
      ∀ hbhi0 : 0 < β_hi.length, ∀ hbhiL : β_hi.length - 1 < β_hi.length,
      let z := (1 - θ) * (v_k 2 - ε) + θ * (v_k 2 + ε)
      let β_θ := lerpChain2D β_lo β_hi θ
      let aR_θ := (1 - θ) • (β_lo[0]'hblo0) + θ • (β_hi[0]'hbhi0)
      let aL_θ := (1 - θ) • (β_lo[β_lo.length - 1]'hbloL) +
                  θ • (β_hi[β_hi.length - 1]'hbhiL)
      IsSimplePoly2D β_θ ∧
      (∀ p ∈ polyChainSet2D β_θ \ {aR_θ, aL_θ},
        |p.1| < R₀ / 2 ∧ |p.2| < R₀ / 2 ∧ p ∉ B_k) ∧
      S ∩ {y : R3 | y 2 = z ∧ (y 0, y 1) ∉ B_k_open} =
        liftPt2D z '' polyChainSet2D β_θ)

def IsGridEdge {m n : ℕ} (f : GridVert m → Fin n) (a b : Fin n) : Prop :=
  ∃ (ix iy : ℕ) (hix1 : ix + 1 < 2 * m + 1) (hiy1 : iy + 1 < 2 * m + 1),
    let v00 : GridVert m := (⟨ix, by omega⟩, ⟨iy, by omega⟩)
    let v10 : GridVert m := (⟨ix + 1, hix1⟩, ⟨iy, by omega⟩)
    let v01 : GridVert m := (⟨ix, by omega⟩, ⟨iy + 1, hiy1⟩)
    let v11 : GridVert m := (⟨ix + 1, hix1⟩, ⟨iy + 1, hiy1⟩)
    ({a, b} : Finset (Fin n)) ⊆ {f v00, f v10, f v11} ∨
    ({a, b} : Finset (Fin n)) ⊆ {f v00, f v01, f v11}

noncomputable def puncClampSym (t m : ℝ) : ℝ :=
  max (-m) (min m t)


noncomputable def puncDeadzone (s m : ℝ) : ℝ :=
  s - puncClampSym s m


noncomputable def puncConeFwd (z : R3) : R3 :=
  let r_xy : ℝ := max (|z 0|) (|z 1|)
  let r : ℝ := max r_xy (|z 2|)
  let m0 : ℝ := r - z 2
  let b1 : ℝ := max 0 (min (1 / 2 * r) (-z 2 - r_xy))
  let b2 : ℝ := max 0 (min (1 / 4 * r) (-(1 / 2) * z 2 - r_xy))
  let w0 : ℝ := z 0 + puncClampSym (2 * z 0) m0 + puncClampSym (5 * z 0) (5 * b1) +
    puncClampSym (8 * z 0) (8 * b2)
  let w1 : ℝ := z 1 + puncClampSym (2 * z 1) m0 + puncClampSym (5 * z 1) (5 * b1) +
    puncClampSym (8 * z 1) (8 * b2)
  let w2 : ℝ := 4 * r - 32 * b2
  BraidClosure.mkR3 w0 w1 w2


noncomputable def puncConeInv (w : R3) : R3 :=
  let W_xy : ℝ := max (|w 0|) (|w 1|)
  let W : ℝ := max W_xy (|w 2|)
  let r : ℝ := 1 / 4 * W
  let t0 : ℝ := 1 / 32 * (W - w 2)
  let d : ℝ := max 0 (w 2 - W_xy)
  let d1 : ℝ := min r d
  let d2 : ℝ := max 0 (min (2 * r) (d - r))
  let T1 : ℝ := 5 / 6 * (r - d1)
  let T2 : ℝ := 2 * r - d2
  let z0 : ℝ := 1 / 16 * w 0 + puncDeadzone (1 / 16 * w 0) t0 +
    puncDeadzone (5 / 24 * w 0) T1 + puncDeadzone (2 / 3 * puncClampSym (w 0) (3 * r)) T2
  let z1 : ℝ := 1 / 16 * w 1 + puncDeadzone (1 / 16 * w 1) t0 +
    puncDeadzone (5 / 24 * w 1) T1 + puncDeadzone (2 / 3 * puncClampSym (w 1) (3 * r)) T2
  let z2 : ℝ := d2 - r
  BraidClosure.mkR3 z0 z1 z2


noncomputable def puncLiftSq4 (p : ℝ × ℝ) : R3 :=
  BraidClosure.mkR3 p.1 p.2 4


noncomputable def puncTopPyrLift (Φ : ℝ × ℝ → ℝ × ℝ) (w : R3) : R3 :=
  if 0 < w 2 ∧ |w 0| ≤ w 2 ∧ |w 1| ≤ w 2 then
    let q := Φ (4 * w 0 / w 2, 4 * w 1 / w 2)
    BraidClosure.mkR3 (w 2 / 4 * q.1) (w 2 / 4 * q.2) (w 2)
  else
    w

def Simplicial2EulerLeOneProp : Prop :=
  ∀ {n : ℕ} (verts : Finset (Fin n)) (tris : List (Finset (Fin n))),
    tris.Nodup →
    (∀ f ∈ tris, f.card = 3 ∧ f ⊆ verts) →
    IsSimpleGraphConn verts tris →
    (∀ f₁ ∈ tris, ∀ f₂ ∈ tris,
      Relation.ReflTransGen (fun a b => a ∈ tris ∧ b ∈ tris ∧ (a ∩ b).card = 2) f₁ f₂) →
    (∀ e : Finset (Fin n), e.card = 2 → (∃ f ∈ tris, e ⊆ f) →
      (tris.filter (fun f => decide (e ⊆ f))).length ≤ 2) →
    (∃ e₀ : Finset (Fin n), e₀.card = 2 ∧
      (tris.filter (fun f => decide (e₀ ⊆ f))).length = 1) →
    let edgesSet := (Finset.univ : Finset (Finset (Fin n))).filter
      (fun e => e.card = 2 ∧ ∃ f ∈ tris, e ⊆ f)
    (verts.card : ℤ) - (edgesSet.card : ℤ) + (tris.length : ℤ) ≤ 1

noncomputable def cbdt_det (t : R3 × R3 × R3) : ℝ :=
  det3Vec t.1 t.2.1 t.2.2


noncomputable def cbdt_bary1 (t : R3 × R3 × R3) (x : R3) : ℝ :=
  det3Vec x t.2.1 t.2.2 / cbdt_det t


noncomputable def cbdt_bary2 (t : R3 × R3 × R3) (x : R3) : ℝ :=
  det3Vec t.1 x t.2.2 / cbdt_det t


noncomputable def cbdt_bary3 (t : R3 × R3 × R3) (x : R3) : ℝ :=
  det3Vec t.1 t.2.1 x / cbdt_det t


noncomputable def cbdt_facePt (k : Fin 3) (σ u v : ℝ) : R3 :=
  if k = 0 then BraidClosure.mkR3 σ u v
  else if k = 1 then BraidClosure.mkR3 u σ v
  else BraidClosure.mkR3 u v σ


def cbdt_otherCoords (k : Fin 3) (x : R3) : ℝ × ℝ :=
  if k = 0 then (x 1, x 2)
  else if k = 1 then (x 0, x 2)
  else (x 0, x 1)


noncomputable def cbdt_faceTri (idx : Fin 3 × Bool × Bool) : R3 × R3 × R3 :=
  let k := idx.1
  let σ : ℝ := if idx.2.1 then 1 else -1
  let c00 := cbdt_facePt k σ (-1) (-1)
  let c10 := cbdt_facePt k σ 1 (-1)
  let c11 := cbdt_facePt k σ 1 1
  let c01 := cbdt_facePt k σ (-1) 1
  if idx.2.2 then (c00, c11, c01) else (c00, c10, c11)


def cbdt_baseIdxs : List (Fin 3 × Bool × Bool) :=
  (List.finRange 3).flatMap (fun k =>
    ([false, true] : List Bool).flatMap (fun s =>
      ([false, true] : List Bool).map (fun b => (k, s, b))))


noncomputable def cbdt_baseTris : List (R3 × R3 × R3) :=
  cbdt_baseIdxs.map cbdt_faceTri


noncomputable def cbdt_planeEval (n : R3) (c : ℝ) (x : R3) : ℝ :=
  inner ℝ n x - c


noncomputable def cbdt_edgeCutPt (n : R3) (c : ℝ) (x y : R3) : R3 :=
  let lx := cbdt_planeEval n c x
  let ly := cbdt_planeEval n c y
  (ly / (ly - lx)) • x + ((-lx) / (ly - lx)) • y


def cbdt_rotTri3 (t : R3 × R3 × R3) : R3 × R3 × R3 :=
  (t.2.1, t.2.2, t.1)


noncomputable def cbdt_cutCase1 (n : R3) (c : ℝ) (t : R3 × R3 × R3) :
    List (R3 × R3 × R3) :=
  let p := cbdt_edgeCutPt n c t.2.1 t.2.2
  [(t.1, t.2.1, p), (t.1, p, t.2.2)]


noncomputable def cbdt_cutCase2 (n : R3) (c : ℝ) (t : R3 × R3 × R3) :
    List (R3 × R3 × R3) :=
  let pab := cbdt_edgeCutPt n c t.1 t.2.1
  let pac := cbdt_edgeCutPt n c t.1 t.2.2
  [(t.1, pab, pac), (pab, t.2.1, pac), (t.2.1, t.2.2, pac)]


noncomputable def cbdt_cutSingleTri (n : R3) (c : ℝ) (t : R3 × R3 × R3) :
    List (R3 × R3 × R3) :=
  by classical exact
    let lA := cbdt_planeEval n c t.1
    let lB := cbdt_planeEval n c t.2.1
    let lC := cbdt_planeEval n c t.2.2
    if (lA ≤ 0 ∧ lB ≤ 0 ∧ lC ≤ 0) ∨ (0 ≤ lA ∧ 0 ≤ lB ∧ 0 ≤ lC) then
      [t]
    else if lA = 0 then
      cbdt_cutCase1 n c t
    else if lB = 0 then
      cbdt_cutCase1 n c (cbdt_rotTri3 t)
    else if lC = 0 then
      cbdt_cutCase1 n c (cbdt_rotTri3 (cbdt_rotTri3 t))
    else if (0 < lB ∧ 0 < lC) ∨ (lB < 0 ∧ lC < 0) then
      cbdt_cutCase2 n c t
    else if (0 < lC ∧ 0 < lA) ∨ (lC < 0 ∧ lA < 0) then
      cbdt_cutCase2 n c (cbdt_rotTri3 t)
    else
      cbdt_cutCase2 n c (cbdt_rotTri3 (cbdt_rotTri3 t))

def IsPosOrientedSimplePoly2D (Q : List (ℝ × ℝ)) : Prop :=
  IsSimplePoly2D Q ∧
  ∃ i₀ : Fin Q.length,
    (∀ j : Fin Q.length, j ≠ i₀ → LexLt2D (Q[j.val]'j.isLt) (Q[i₀.val]'i₀.isLt)) ∧
    let ip := (i₀.val + Q.length - 1) % Q.length
    let inext := (i₀.val + 1) % Q.length
    0 < det2D (Q[i₀.val]'i₀.isLt - Q[ip]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₀.isLt)))
              (Q[inext]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₀.isLt)) -
                Q[ip]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₀.isLt)))


def PlanarSubdivPolyHomeoProp : Prop :=
  WindingEngineSpec ∧
  ∀ Q : List (ℝ × ℝ), IsPosOrientedSimplePoly2D Q →
    ∃ (tris uTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (Φ : ℝ × ℝ → ℝ × ℝ),
      PolyTriangulationData Q 1 tris ∧
      ParabolaHomeoData Q tris uTris Φ


noncomputable def simpBarycenter (n : ℕ) (s : Finset (Fin n)) : Fin n → ℝ :=
  fun i => if i ∈ s then (1 : ℝ) / (s.card : ℝ) else 0


def dTriFinset {n : ℕ} (τ : Fin n × Fin n × Fin n) : Finset (Fin n) :=
  {τ.1, τ.2.1, τ.2.2}


noncomputable def dTriCentroid2D {n : ℕ} (qPos : Fin n → ℝ × ℝ)
    (τ : Fin n × Fin n × Fin n) : ℝ × ℝ :=
  (1 / 3 : ℝ) • qPos τ.1 + (1 / 3 : ℝ) • qPos τ.2.1 + (1 / 3 : ℝ) • qPos τ.2.2


def dualStar2D {n : ℕ} (qPos : Fin n → ℝ × ℝ)
    (dTris : List (Fin n × Fin n × Fin n)) (u : Fin n) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | ∃ τ ∈ dTris, u ∈ dTriFinset τ ∧
    ∃ v ∈ dTriFinset τ \ {u},
      p ∈ triHull2D (qPos u, (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v, dTriCentroid2D qPos τ)}


def dualGammaInt2D {n : ℕ} (qPos : Fin n → ℝ × ℝ)
    (dTris : List (Fin n × Fin n × Fin n)) (u : Fin n) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | ∃ τ ∈ dTris, u ∈ dTriFinset τ ∧
    ∃ v ∈ dTriFinset τ \ {u},
      p ∈ segment ℝ ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v) (dTriCentroid2D qPos τ)}


def dualHalfPrism3D {n : ℕ} (qPos : Fin n → ℝ × ℝ)
    (dTris : List (Fin n × Fin n × Fin n)) (u : Fin n) (posSide : Bool) : Set R3 :=
  {x : R3 | (x 0, x 1) ∈ dualStar2D qPos dTris u ∧
    (if posSide then 0 ≤ x 2 ∧ x 2 ≤ 1 else -1 ≤ x 2 ∧ x 2 ≤ 0)}


def dualCup3D {n : ℕ} (qPos : Fin n → ℝ × ℝ)
    (dTris : List (Fin n × Fin n × Fin n)) (u : Fin n) (posSide : Bool) : Set R3 :=
  {x : R3 |
    ((x 0, x 1) ∈ dualStar2D qPos dTris u ∧ x 2 = (if posSide then (1 : ℝ) else -1)) ∨
    ((x 0, x 1) ∈ dualGammaInt2D qPos dTris u ∧
      (if posSide then 0 ≤ x 2 ∧ x 2 ≤ 1 else -1 ≤ x 2 ∧ x 2 ≤ 0))}


def dualStarCarrier3D (K₁ : CombMan3) (u : Fin K₁.n) : Set (Fin K₁.n → ℝ) :=
  {w : Fin K₁.n → ℝ | w ∈ K₁.carrier ∧ ∀ i : Fin K₁.n, w i ≤ w u}


def IsConformedFullDisk (O_B : Set R3) (K K₁ : CombMan3)
    (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
    (g : ℝ × ℝ → (Fin K.n → ℝ))
    (DVerts : Finset (Fin K₁.n))
    (qPos : Fin K₁.n → ℝ × ℝ)
    (dTris : List (Fin K₁.n × Fin K₁.n × Fin K₁.n))
    (g₁ : ℝ × ℝ → (Fin K₁.n → ℝ)) : Prop :=
  Set.MapsTo ι₁ K₁.carrier K.carrier ∧
  Set.InjOn ι₁ K₁.carrier ∧
  (∀ w : Fin K₁.n → ℝ, K.geomMap (ι₁ w) = K₁.geomMap w) ∧
  (∀ t₁ ∈ K₁.tets, ∃ t ∈ K.tets,
    ι₁ '' (simplexCarrier K₁.n (tetFinset t₁)) ⊆ simplexCarrier K.n (tetFinset t)) ∧
  (∀ w ∈ K₁.carrier, ι₁ w ∈ K.bdryCarrier ↔ w ∈ K₁.bdryCarrier) ∧
  K₁.tets ≠ [] ∧
  (K₁.tets.map tetFinset).Nodup ∧
  (∀ t₁ ∈ K₁.tets,
    0 < det3Vec (K₁.pos t₁.2.1 - K₁.pos t₁.1)
      (K₁.pos t₁.2.2.1 - K₁.pos t₁.1) (K₁.pos t₁.2.2.2 - K₁.pos t₁.1)) ∧
  (∀ u : Fin K₁.n, Set.InjOn K₁.geomMap (K₁.closedStar u)) ∧
  (∀ f : Finset (Fin K₁.n), f.card = 3 → K₁.isSimplexOf f →
    (K₁.tets.filter (fun t => decide (f ⊆ tetFinset t))).length = 1 ∨
    (K₁.tets.filter (fun t => decide (f ⊆ tetFinset t))).length = 2) ∧
  (∀ e : Finset (Fin K₁.n), e.card = 2 → K₁.isSimplexOf e →
    let lkEdges := (K₁.tets.filter (fun t => decide (e ⊆ tetFinset t))).map (fun t => tetFinset t \ e)
    let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
    IsSimpleGraphConn lkVerts lkEdges ∧
    ((∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ e ⊆ f) →
      (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
      ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
        (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
    ((¬ ∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ e ⊆ f) →
      ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2)) ∧
  IsSquareTri2 (dTris.map (fun τ => (qPos τ.1, qPos τ.2.1, qPos τ.2.2))) ∧
  Set.InjOn qPos DVerts ∧
  (∀ u : Fin K₁.n, u ∈ DVerts ↔ ∃ τ ∈ dTris, u ∈ dTriFinset τ) ∧
  (∀ τ ∈ dTris, K₁.isSimplexOf (dTriFinset τ) ∧ ¬ K₁.isBdryFace (dTriFinset τ) ∧
    ∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
      g₁ (α • qPos τ.1 + β • qPos τ.2.1 + γ • qPos τ.2.2) =
        α • simpBarycenter K₁.n {τ.1} + β • simpBarycenter K₁.n {τ.2.1} +
          γ • simpBarycenter K₁.n {τ.2.2}) ∧
  (∀ p ∈ closedSquare2 1, ι₁ (g₁ p) = g p) ∧
  (∀ u ∈ DVerts, ∀ v ∈ DVerts, u ≠ v → K₁.isSimplexOf {u, v} →
    ∃ τ ∈ dTris, ({u, v} : Finset (Fin K₁.n)) ⊆ dTriFinset τ) ∧
  (∀ s : Finset (Fin K₁.n), s.card = 3 → s ⊆ DVerts → K₁.isSimplexOf s →
    ∃ τ ∈ dTris, s = dTriFinset τ) ∧
  (∀ t₁ ∈ K₁.tets, ¬ (tetFinset t₁ ⊆ DVerts)) ∧
  (∀ u ∈ DVerts, (∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ u ∈ f) ↔
    max (|(qPos u).1|) (|(qPos u).2|) = 1) ∧
  (∀ u ∈ DVerts, ∀ v ∈ DVerts, u ≠ v →
    (∃ τ ∈ dTris, ({u, v} : Finset (Fin K₁.n)) ⊆ dTriFinset τ) →
    ((∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ ({u, v} : Finset (Fin K₁.n)) ⊆ f) ↔
      segment ℝ (qPos u) (qPos v) ⊆ {p : ℝ × ℝ | p ∈ closedSquare2 1 ∧ max (|p.1|) (|p.2|) = 1})) ∧
  (∀ u ∈ DVerts, max (|(qPos u).1|) (|(qPos u).2|) = 1 →
    ∀ w ∈ K₁.closedStar u, ι₁ w ∉ K.newBdryCarrier ∧ K.geomMap (ι₁ w) ∈ O_B) ∧
  (∀ u ∈ DVerts,
    let lkTris := (K₁.tets.filter (fun t => decide (u ∈ tetFinset t))).map (fun t => tetFinset t \ {u})
    let lkVerts := Finset.univ.filter (fun w => ∃ f ∈ lkTris, w ∈ f)
    IsSimpleGraphConn lkVerts lkTris ∧
    ∃ ρ : ℝ, 0 < ρ ∧
      (∀ t₁ ∈ K₁.tets, u ∈ tetFinset t₁ →
        Disjoint {y : R3 | y - K₁.pos u ∈ closedCube3 ρ}
          (K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁ \ {u}))) ∧
      (max (|(qPos u).1|) (|(qPos u).2|) < 1 →
        {y : R3 | y - K₁.pos u ∈ closedCube3 ρ} ⊆ K₁.geomMap '' (K₁.closedStar u)) ∧
      (max (|(qPos u).1|) (|(qPos u).2|) = 1 →
        let bdryLkEdgesSet := (Finset.univ : Finset (Finset (Fin K₁.n))).filter
          (fun e' => e'.card = 2 ∧ u ∉ e' ∧
            ((e' ∪ {u}).card = 3 ∧
              (K₁.tets.filter (fun t => decide (e' ∪ {u} ⊆ tetFinset t))).length = 1))
        let bdryLkVerts := Finset.univ.filter (fun w => ∃ e' ∈ bdryLkEdgesSet, w ∈ e')
        bdryLkVerts.Nonempty ∧
        (∀ w₁ ∈ bdryLkVerts, ∀ w₂ ∈ bdryLkVerts,
          Relation.ReflTransGen (fun a b => ∃ e' ∈ bdryLkEdgesSet, a ∈ e' ∧ b ∈ e') w₁ w₂) ∧
        (∀ w ∈ bdryLkVerts, (bdryLkEdgesSet.filter (fun e' => w ∈ e')).card = 2) ∧
        ∃ (q_out : R3) (i₀ : Fin 3),
          q_out - K₁.pos u ∈ plCubeBdry ρ ∧
          |q_out i₀ - K₁.pos u i₀| = ρ ∧
          (∀ j : Fin 3, j ≠ i₀ → |q_out j - K₁.pos u j| < ρ) ∧
          q_out ∉ K₁.geomMap '' (K₁.closedStar u)))


def ValidDualCupFamily (K₁ : CombMan3)
    (DVerts : Finset (Fin K₁.n))
    (qPos : Fin K₁.n → ℝ × ℝ)
    (dTris : List (Fin K₁.n × Fin K₁.n × Fin K₁.n))
    (g₁ : ℝ × ℝ → (Fin K₁.n → ℝ))
    (cupTris : Fin K₁.n → Bool → List (R3 × R3 × R3))
    (Ψ_cup : Fin K₁.n → Bool → R3 → (Fin K₁.n → ℝ)) : Prop :=
  ∀ u ∈ DVerts, ∀ b : Bool,
    let O_u : R3 := BraidClosure.mkR3 (qPos u).1 (qPos u).2 0
    dualCup3D qPos dTris u b = (⋃ F ∈ cupTris u b, surfTriHull F) ∧
    (∀ F ∈ cupTris u b, 0 < tetDet (O_u, F.1, F.2.1, F.2.2)) ∧
    (∀ i j : Fin (cupTris u b).length, i ≠ j →
      let F₁ := (cupTris u b)[i.val]'i.isLt
      let F₂ := (cupTris u b)[j.val]'j.isLt
      Disjoint (interior (polyCellSet (tetCell (O_u, F₁.1, F₁.2.1, F₁.2.2))))
               (interior (polyCellSet (tetCell (O_u, F₂.1, F₂.2.1, F₂.2.2))))) ∧
    ContinuousOn (Ψ_cup u b) (dualCup3D qPos dTris u b) ∧
    Set.InjOn (Ψ_cup u b) (dualCup3D qPos dTris u b) ∧
    (∀ F ∈ cupTris u b,
      (∃ A : R3 →ᵃ[ℝ] (Fin K₁.n → ℝ), Set.EqOn (Ψ_cup u b) A (surfTriHull F)) ∧
      (∃ (s₁ s₂ : Finset (Fin K₁.n)) (t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
        t₁ ∈ K₁.tets ∧ ({u} : Finset (Fin K₁.n)) ⊂ s₁ ∧ s₁ ⊂ s₂ ∧ s₂ ⊂ tetFinset t₁ ∧
        Ψ_cup u b '' (surfTriHull F) ⊆
          convexHull ℝ ({simpBarycenter K₁.n s₁, simpBarycenter K₁.n s₂,
            simpBarycenter K₁.n (tetFinset t₁)} : Set (Fin K₁.n → ℝ)))) ∧
    (∀ p ∈ dualGammaInt2D qPos dTris u,
      Ψ_cup u b (BraidClosure.mkR3 p.1 p.2 0) = g₁ p) ∧
    (∀ y₁ ∈ dualCup3D qPos dTris u true, ∀ y₂ ∈ dualCup3D qPos dTris u false,
      Ψ_cup u true y₁ = Ψ_cup u false y₂ → y₁ 2 = 0 ∧ y₂ 2 = 0) ∧
    (∀ v ∈ DVerts, v ≠ u →
      (∀ y ∈ dualCup3D qPos dTris u b,
        Ψ_cup u b y ∈ dualStarCarrier3D K₁ v →
          (y 0, y 1) ∈ dualGammaInt2D qPos dTris u ∩ dualGammaInt2D qPos dTris v) ∧
      (∀ y ∈ dualCup3D qPos dTris u b ∩ dualCup3D qPos dTris v b,
        Ψ_cup u b y = Ψ_cup v b y)) ∧
    (∀ y ∈ dualCup3D qPos dTris u b,
      Ψ_cup u b y ∈ K₁.bdryCarrier ↔ max (|y 0|) (|y 1|) = 1)

noncomputable def mkCubePt (p : ℝ × ℝ) (z : ℝ) : R3 :=
  BraidClosure.mkR3 p.1 p.2 z


def diskSingSet {n : ℕ} (F : R3 → (Fin n → ℝ)) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p ∈ closedSquare2 1 ∧
    ∃ q ∈ closedSquare2 1, q ≠ p ∧ F (mkCubePt p 0) = F (mkCubePt q 0)}


noncomputable def polyArcSet2D (A : List (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  ⋃ i : Fin (A.length - 1),
    segment ℝ (A[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)))
      (A[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt))


def IsProperSimpleArc2D (A : List (ℝ × ℝ)) : Prop :=
  2 ≤ A.length ∧
  A.Nodup ∧
  (∀ i : Fin (A.length - 2),
    segment ℝ (A[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)))
        (A[i.val + 1]'(Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub i.isLt : i.val + 2 < A.length))) ∩
      segment ℝ (A[i.val + 1]'(Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub i.isLt : i.val + 2 < A.length)))
        (A[i.val + 2]'(Nat.add_lt_of_lt_sub i.isLt)) ⊆
      {A[i.val + 1]'(Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub i.isLt : i.val + 2 < A.length))}) ∧
  (∀ i j : Fin (A.length - 1),
    i.val ≠ j.val → i.val + 1 ≠ j.val → j.val + 1 ≠ i.val →
    Disjoint
      (segment ℝ (A[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)))
        (A[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt)))
      (segment ℝ (A[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)))
        (A[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt)))) ∧
  polyArcSet2D A ⊆ closedSquare2 1 ∧
  (∀ p ∈ polyArcSet2D A,
    max (|p.1|) (|p.2|) = 1 ↔
      (∃ h0 : 0 < A.length, p = A[0]'h0 ∨
        p = A[A.length - 1]'(Nat.sub_lt h0 Nat.zero_lt_one)))


def ImmersedDiskBicollar (M O_B : Set R3) (V : CombMan3)
    (F : R3 → (Fin V.n → ℝ))
    (cirPairs arcPairs : List (List (ℝ × ℝ) × List (ℝ × ℝ))) : Prop :=
  ContinuousOn F (closedCube3 1) ∧
  Set.MapsTo F (closedCube3 1) V.carrier ∧
  (∃ cells : List PolyCell3,
    IsPolyCellPartition (closedCube3 1) cells ∧
    ∀ H ∈ cells,
      (∃ A : R3 →ᵃ[ℝ] (Fin V.n → ℝ), Set.EqOn F A (polyCellSet H)) ∧
      (∃ t ∈ V.tets, F '' (polyCellSet H) ⊆ simplexCarrier V.n (tetFinset t))) ∧
  (∀ x ∈ closedCube3 1, F x ∈ V.bdryCarrier ↔ max (|x 0|) (|x 1|) = 1) ∧
  (∀ x ∈ closedCube3 1, max (|x 0|) (|x 1|) = 1 →
    F x ∉ V.newBdryCarrier ∧ V.geomMap (F x) ∈ O_B) ∧
  ¬ IsNullhomotopicLoopIn (O_B ∩ (M \ interior M))
    (fun t => V.geomMap (F (let p := sqPerimParam 1 (8 * t); BraidClosure.mkR3 p.1 p.2 0))) ∧
  (∃ r_loc : ℝ, 0 < r_loc ∧
    (∀ x₁ ∈ closedCube3 1, ∀ x₂ ∈ closedCube3 1, ‖x₁ - x₂‖ < r_loc → F x₁ = F x₂ → x₁ = x₂) ∧
    (∀ p ∈ diskSingSet F, ∀ q ∈ closedSquare2 1, q ≠ p →
      F (mkCubePt p 0) = F (mkCubePt q 0) →
      2 * r_loc ≤ ‖mkCubePt p 0 - mkCubePt q 0‖ ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ q' ∈ closedSquare2 1, ∀ s : ℝ,
        |s| ≤ 1 → ‖mkCubePt q' s - mkCubePt q 0‖ < δ →
        ∃ x₁ ∈ closedCube3 1, ‖x₁ - mkCubePt p 0‖ < r_loc ∧ F (mkCubePt q' s) = F x₁)) ∧
  (∀ p₁ ∈ closedSquare2 1, ∀ p₂ ∈ closedSquare2 1, ∀ p₃ ∈ closedSquare2 1,
    F (mkCubePt p₁ 0) = F (mkCubePt p₂ 0) →
    F (mkCubePt p₁ 0) = F (mkCubePt p₃ 0) →
    (p₁ = p₂ ∨ p₁ = p₃ ∨ p₂ = p₃)) ∧
  (let allCurves : List (Set (ℝ × ℝ)) :=
    (cirPairs.flatMap (fun P => [polyEdgeSet2D P.1, polyEdgeSet2D P.2])) ++
    (arcPairs.flatMap (fun P => [polyArcSet2D P.1, polyArcSet2D P.2]))
   (∀ P ∈ cirPairs,
     IsSimplePoly2D P.1 ∧ P.1.Nodup ∧
     polyEdgeSet2D P.1 ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} ∧
     IsSimplePoly2D P.2 ∧ P.2.Nodup ∧
     polyEdgeSet2D P.2 ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} ∧
     (∀ p ∈ polyEdgeSet2D P.1, ∃ q ∈ polyEdgeSet2D P.2, F (mkCubePt p 0) = F (mkCubePt q 0)) ∧
     (∀ q ∈ polyEdgeSet2D P.2, ∃ p ∈ polyEdgeSet2D P.1, F (mkCubePt p 0) = F (mkCubePt q 0))) ∧
   (∀ P ∈ arcPairs,
     IsProperSimpleArc2D P.1 ∧ IsProperSimpleArc2D P.2 ∧
     (∀ p ∈ polyArcSet2D P.1, ∃ q ∈ polyArcSet2D P.2, F (mkCubePt p 0) = F (mkCubePt q 0)) ∧
     (∀ q ∈ polyArcSet2D P.2, ∃ p ∈ polyArcSet2D P.1, F (mkCubePt p 0) = F (mkCubePt q 0))) ∧
   List.Pairwise Disjoint allCurves ∧
   diskSingSet F = ⋃ S ∈ allCurves, S)

def surf2Verts (N : ℕ) (tris : List (Finset (Fin N))) : Finset (Fin N) :=
  Finset.univ.filter (fun v => ∃ f ∈ tris, v ∈ f)


def surf2Edges (N : ℕ) (tris : List (Finset (Fin N))) : Finset (Finset (Fin N)) :=
  (Finset.univ : Finset (Finset (Fin N))).filter
    (fun e => e.card = 2 ∧ ∃ f ∈ tris, e ⊆ f)


def surf2BdryEdges (N : ℕ) (tris : List (Finset (Fin N))) : Finset (Finset (Fin N)) :=
  (surf2Edges N tris).filter
    (fun e => (tris.filter (fun f => decide (e ⊆ f))).length = 1)


def surf2Carrier (N : ℕ) (tris : List (Finset (Fin N))) : Set (Fin N → ℝ) :=
  {w : Fin N → ℝ | ∃ f ∈ tris, w ∈ simplexCarrier N f}


def surf2BdryCarrier (N : ℕ) (tris : List (Finset (Fin N))) : Set (Fin N → ℝ) :=
  {w : Fin N → ℝ | ∃ e ∈ surf2BdryEdges N tris, w ∈ simplexCarrier N e}


def IsClosedCombSurf2 (N : ℕ) (tris : List (Finset (Fin N))) : Prop :=
  tris ≠ [] ∧
  tris.Nodup ∧
  (∀ f ∈ tris, f.card = 3) ∧
  (∀ e ∈ surf2Edges N tris, (tris.filter (fun f => decide (e ⊆ f))).length = 2) ∧
  (∀ v ∈ surf2Verts N tris,
    let lkEdges := (tris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
    let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
    IsSimpleGraphConn lkVerts lkEdges ∧
    ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2)


def HasTrivialSurf2ZMod2H1 (N : ℕ) (tris : List (Finset (Fin N))) : Prop :=
  ∀ ε : Fin N → Fin N → ZMod 2,
    (∀ u : Fin N, ε u u = 0) →
    (∀ u v : Fin N, ε u v = ε v u) →
    (∀ f ∈ tris, ∀ u ∈ f, ∀ v ∈ f, ∀ w ∈ f, ε u v + ε v w + ε u w = 0) →
    ∃ φ : Fin N → ZMod 2,
      ∀ f ∈ tris, ∀ u ∈ f, ∀ v ∈ f, ε u v = φ v - φ u


def IsCombDisk2 (N : ℕ) (tris : List (Finset (Fin N))) : Prop :=
  tris ≠ [] ∧
  tris.Nodup ∧
  (∀ f ∈ tris, f.card = 3) ∧
  (∀ e ∈ surf2Edges N tris,
    (tris.filter (fun f => decide (e ⊆ f))).length = 1 ∨
    (tris.filter (fun f => decide (e ⊆ f))).length = 2) ∧
  (∀ v ∈ surf2Verts N tris,
    let lkEdges := (tris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
    let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
    IsSimpleGraphConn lkVerts lkEdges ∧
    ((∃ e ∈ surf2BdryEdges N tris, v ∈ e) →
      (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
      ∀ u ∈ lkVerts,
        (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
        (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
    ((¬ ∃ e ∈ surf2BdryEdges N tris, v ∈ e) →
      ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2)) ∧
  IsSimpleGraphConn (surf2Verts N tris) tris ∧
  (surf2BdryEdges N tris).Nonempty ∧
  (∀ u : Fin N, (∃ e ∈ surf2BdryEdges N tris, u ∈ e) →
    ∀ v : Fin N, (∃ e ∈ surf2BdryEdges N tris, v ∈ e) →
      Relation.ReflTransGen (fun a b => ∃ e ∈ surf2BdryEdges N tris, a ∈ e ∧ b ∈ e) u v) ∧
  ((surf2Verts N tris).card : ℤ) - ((surf2Edges N tris).card : ℤ) + (tris.length : ℤ) = 1


def IsBdryCycleWalk2 (N : ℕ) (tris : List (Finset (Fin N))) (cyc : List (Fin N)) : Prop :=
  3 ≤ cyc.length ∧
  cyc.Nodup ∧
  (∀ v : Fin N, v ∈ cyc ↔ ∃ e ∈ surf2BdryEdges N tris, v ∈ e) ∧
  (∀ k : Fin cyc.length,
    ({cyc[k.val]'k.isLt,
      cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
        Finset (Fin N)) ∈ surf2BdryEdges N tris)


noncomputable def polyCycleLoop {N : ℕ} (cyc : List (Fin N)) (t : ℝ) : Fin N → ℝ :=
  if h : cyc.length = 0 then 0
  else
    let M : ℕ := cyc.length
    let s : ℝ := (M : ℝ) * (t - (Int.floor t : ℝ))
    let k : ℕ := min (M - 1) (Int.floor s).toNat
    let α : ℝ := s - (k : ℝ)
    have hk0 : k < M := by omega
    have hk1 : (k + 1) % M < M := Nat.mod_lt _ (Nat.pos_of_ne_zero h)
    fun j : Fin N =>
      (if j = cyc[k]'hk0 then 1 - α else 0) +
      (if j = cyc[(k + 1) % M]'hk1 then α else 0)


def CombDisk2SquareParamProp : Prop :=
  ∀ (N : ℕ) (tris : List (Finset (Fin N))) (cyc : List (Fin N)),
    IsCombDisk2 N tris →
    IsBdryCycleWalk2 N tris cyc →
    ∃ (sqTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
      (Φ : ℝ × ℝ → (Fin N → ℝ))
      (θ : ℝ → ℝ),
      IsSquareTri2 sqTris ∧
      ContinuousOn Φ (closedSquare2 1) ∧
      Set.InjOn Φ (closedSquare2 1) ∧
      Φ '' (closedSquare2 1) = surf2Carrier N tris ∧
      (∀ T ∈ sqTris,
        (∃ A : (ℝ × ℝ) →ᵃ[ℝ] (Fin N → ℝ), Set.EqOn Φ A (triHull2D T)) ∧
        (∃ f ∈ tris, Φ '' (triHull2D T) ⊆ simplexCarrier N f)) ∧
      (∀ p ∈ closedSquare2 1, Φ p ∈ surf2BdryCarrier N tris ↔ max (|p.1|) (|p.2|) = 1) ∧
      ContinuousOn θ (Set.Icc (0 : ℝ) 1) ∧
      θ 0 = 0 ∧
      θ 1 = 1 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, θ t ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, Φ (sqPerimParam 1 (8 * t)) = polyCycleLoop cyc (θ t))

noncomputable def pullbackCubePlanes (R_box : ℝ) : List (R3 × ℝ) :=
  [(BraidClosure.mkR3 1 0 0, R_box), (BraidClosure.mkR3 (-1) 0 0, R_box),
   (BraidClosure.mkR3 0 1 0, R_box), (BraidClosure.mkR3 0 (-1) 0, R_box),
   (BraidClosure.mkR3 0 0 1, R_box), (BraidClosure.mkR3 0 0 (-1), R_box)]


noncomputable def pullbackSignChamber (R_box : ℝ) (planes : List (R3 × ℝ)) (σ : List Bool) :
    PolyCell3 :=
  pullbackCubePlanes R_box ++
    List.zipWith (fun p (b : Bool) => if b then p else (-p.1, -p.2)) planes σ


noncomputable def pullbackSolve3 (p₁ p₂ p₃ : R3 × ℝ) : R3 :=
  let D := det3Vec p₁.1 p₂.1 p₃.1
  (p₁.2 / D) • crossR3 p₂.1 p₃.1 +
  (p₂.2 / D) • crossR3 p₃.1 p₁.1 +
  (p₃.2 / D) • crossR3 p₁.1 p₂.1


noncomputable def pullbackArrVerts (R_box : ℝ) (planes : List (R3 × ℝ)) : List R3 :=
  let allP := pullbackCubePlanes R_box ++ planes
  allP.flatMap fun p₁ =>
    allP.flatMap fun p₂ =>
      allP.filterMap fun p₃ =>
        if @decide (det3Vec p₁.1 p₂.1 p₃.1 ≠ 0) (Classical.propDecidable _) then
          some (pullbackSolve3 p₁ p₂ p₃)
        else none


def pullbackStarTris (b_H : R3) (qs : List R3) : List AnnTri3 :=
  (List.finRange qs.length).map fun j =>
    (b_H, qs[j.val]'j.isLt,
     qs[(j.val + 1) % qs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))


def IsSlicePolygonStar (H : PolyCell3) (g : R3) (d σ_ori : ℝ)
    (b_H : R3) (qs : List R3) : Prop :=
  let P_H : Set R3 := {y : R3 | y ∈ polyCellSet H ∧ inner ℝ g y = d}
  let tris : List AnnTri3 := pullbackStarTris b_H qs
  3 ≤ qs.length ∧
  qs.Nodup ∧
  b_H ∈ interior (polyCellSet H) ∧
  inner ℝ g b_H = d ∧
  (∀ q ∈ qs, q ∈ P_H ∧
    (∀ x₁ ∈ P_H, ∀ x₂ ∈ P_H, q = (1 / 2 : ℝ) • (x₁ + x₂) → x₁ = x₂) ∧
    (∃ p₁ ∈ H, ∃ p₂ ∈ H, det3Vec p₁.1 p₂.1 g ≠ 0 ∧
      inner ℝ p₁.1 q = p₁.2 ∧ inner ℝ p₂.1 q = p₂.2)) ∧
  P_H = annSurfCarrier tris ∧
  P_H \ interior (polyCellSet H) =
    (⋃ j : Fin qs.length,
      segment ℝ (qs[j.val]'j.isLt)
        (qs[(j.val + 1) % qs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))) ∧
  (∀ j : Fin qs.length, ∃ p ∈ H,
    crossR3 p.1 g ≠ 0 ∧
    ∀ y ∈ P_H, inner ℝ p.1 y = p.2 ↔
      y ∈ segment ℝ (qs[j.val]'j.isLt)
        (qs[(j.val + 1) % qs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))) ∧
  tris.Nodup ∧
  (annDirEdges tris).Nodup ∧
  (∀ t ∈ tris, ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3)) ∧
  (∀ t ∈ tris, ∀ w_pos : R3, d < inner ℝ g w_pos →
    0 < σ_ori * det3Vec (t.2.1 - t.1) (w_pos - t.1) (t.2.2 - t.1)) ∧
  (∀ t₁ ∈ tris, ∀ t₂ ∈ tris,
    annTriSet t₁ ∩ annTriSet t₂ =
      convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3)))


def SlicePolygonStarProp : Prop :=
  ∀ (R_box : ℝ) (H : PolyCell3) (g : R3) (d σ_ori : ℝ),
    0 < R_box →
    polyCellSet H ⊆ closedCube3 R_box →
    (interior (polyCellSet H)).Nonempty →
    (∀ p ∈ H, p.1 ≠ 0) →
    (σ_ori = 1 ∨ σ_ori = -1) →
    {y : R3 | y ∈ polyCellSet H ∧ inner ℝ g y = d}.Nonempty →
    (∀ p₁ ∈ H, ∀ p₂ ∈ H, ∀ p₃ ∈ H,
      det3Vec p₁.1 p₂.1 p₃.1 ≠ 0 →
      pullbackSolve3 p₁ p₂ p₃ ∈ polyCellSet H →
      inner ℝ g (pullbackSolve3 p₁ p₂ p₃) ≠ d) →
    ∃ (b_H : R3) (qs : List R3),
      IsSlicePolygonStar H g d σ_ori b_H qs


def IsAdaptedSubShellArrangement
    (V_out O_sub : Set R3) (σ_ori : ℝ) (Φ_col : R3 → R3)
    (R_box : ℝ) (planes : List (R3 × ℝ)) (sigs_W sigs_mid : List (List Bool)) : Prop :=
  let W := V_out \ O_sub
  let W_mid := annSubShell V_out O_sub Φ_col
  let ch := pullbackSignChamber R_box planes
  0 < R_box ∧
  V_out ⊆ openCube3 R_box ∧
  (∀ p ∈ planes, p.1 ≠ 0) ∧
  sigs_W.Nodup ∧
  sigs_mid.Nodup ∧
  (∀ σ ∈ sigs_mid, σ ∈ sigs_W) ∧
  (∀ σ : List Bool, σ ∈ sigs_W ↔
    σ.length = planes.length ∧
    (interior (polyCellSet (ch σ))).Nonempty ∧
    polyCellSet (ch σ) ⊆ W) ∧
  W_mid = {y : R3 | ∃ σ ∈ sigs_mid, y ∈ polyCellSet (ch σ)} ∧
  (∀ y ∈ W_mid, ∃ ρ > 0,
    Metric.ball y ρ ⊆ {x : R3 | ∃ σ ∈ sigs_W, x ∈ polyCellSet (ch σ)}) ∧
  (∀ σ ∈ sigs_W,
    (∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn Φ_col A (polyCellSet (ch σ)) ∧
      ((∃ y ∈ interior (polyCellSet (ch σ)),
          7 / 16 < plTorusDist (Φ_col y) ∨ plTorusDist (Φ_col y) < 5 / 16) →
        0 < σ_ori * LinearMap.det A.linear)) ∧
    (∃ r_aff : R3 →ᵃ[ℝ] ℝ, Set.EqOn (fun y => plTorusDist (Φ_col y)) r_aff (polyCellSet (ch σ))) ∧
    ((∀ y ∈ polyCellSet (ch σ), 0 ≤ (Φ_col y) 0) ∨ (∀ y ∈ polyCellSet (ch σ), (Φ_col y) 0 ≤ 0)) ∧
    (σ ∈ sigs_mid ↔
      ∀ y ∈ polyCellSet (ch σ), 19 / 64 ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ 29 / 64) ∧
    (σ ∈ sigs_mid →
      (∀ y ∈ interior (polyCellSet (ch σ)),
        19 / 64 < plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) < 29 / 64 ∧
        plTorusDist (Φ_col y) ≠ 39 / 128 ∧ plTorusDist (Φ_col y) ≠ 57 / 128) ∧
      ((∀ y ∈ polyCellSet (ch σ), plTorusDist (Φ_col y) ≤ 39 / 128) ∨
       (∀ y ∈ polyCellSet (ch σ), 39 / 128 ≤ plTorusDist (Φ_col y))) ∧
      ((∀ y ∈ polyCellSet (ch σ), plTorusDist (Φ_col y) ≤ 57 / 128) ∨
       (∀ y ∈ polyCellSet (ch σ), 57 / 128 ≤ plTorusDist (Φ_col y)))))

def closedBox3 (a b : R3) : Set R3 :=
  {x : R3 | ∀ i : Fin 3, a i ≤ x i ∧ x i ≤ b i}


def openBox3 (a b : R3) : Set R3 :=
  {x : R3 | ∀ i : Fin 3, a i < x i ∧ x i < b i}


def oneHandleBox (a b : ℝ) : Set R3 :=
  {x : R3 | |x 0| ≤ a ∧ |x 1| ≤ b ∧ |x 2| ≤ b}


def oneHandleOpen (a b : ℝ) : Set R3 :=
  {x : R3 | |x 0| < a ∧ |x 1| < b ∧ |x 2| < b}


def oneHandleEndCollar (η b : ℝ) : Set R3 :=
  {x : R3 | 1 - η ≤ |x 0| ∧ |x 0| ≤ 1 ∧ |x 1| ≤ b ∧ |x 2| ≤ b}


def twoHandleBox (a b : ℝ) : Set R3 :=
  {x : R3 | |x 0| ≤ a ∧ |x 1| ≤ a ∧ |x 2| ≤ b}


def twoHandleOpen (a b : ℝ) : Set R3 :=
  {x : R3 | |x 0| < a ∧ |x 1| < a ∧ |x 2| < b}


def twoHandleRimCollar (η b : ℝ) : Set R3 :=
  {x : R3 | 1 - η ≤ max (|x 0|) (|x 1|) ∧ max (|x 0|) (|x 1|) ≤ 1 ∧ |x 2| ≤ b}


noncomputable def boxPolyCell (a b : R3) : PolyCell3 :=
  [(BraidClosure.mkR3 1 0 0, b 0), (BraidClosure.mkR3 (-1) 0 0, -(a 0)),
   (BraidClosure.mkR3 0 1 0, b 1), (BraidClosure.mkR3 0 (-1) 0, -(a 1)),
   (BraidClosure.mkR3 0 0 1, b 2), (BraidClosure.mkR3 0 0 (-1), -(a 2))]

noncomputable def bdryCubeNorm (z : R3) : ℝ :=
  max (max (|z 0|) (|z 1|)) (|z 2|)


noncomputable def bdryFaceProj (k : Fin 3) (q : R3) : ℝ × ℝ :=
  match k.val with
  | 0 => (q 1, q 2)
  | 1 => (q 0, q 2)
  | _ => (q 0, q 1)


def bdryPoleSquare (k : Fin 3) (σ c₀ c₁ r_p : ℝ) : Set R3 :=
  {q : R3 | q ∈ plCubeBdry 1 ∧ q k = σ ∧
    |(bdryFaceProj k q).1 - c₀| ≤ r_p ∧ |(bdryFaceProj k q).2 - c₁| ≤ r_p}


def bdryOpenPoleSquare (k : Fin 3) (σ c₀ c₁ r_p : ℝ) : Set R3 :=
  {q : R3 | q ∈ plCubeBdry 1 ∧ q k = σ ∧
    |(bdryFaceProj k q).1 - c₀| < r_p ∧ |(bdryFaceProj k q).2 - c₁| < r_p}


noncomputable def bdryLoopSet3D (L : List R3) : Set R3 :=
  ⋃ i : Fin L.length,
    segment ℝ (L[i.val]'i.isLt)
      (L[(i.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))


def bdryIsFaceSimpleLoop3D (L : List R3) : Prop :=
  3 ≤ L.length ∧
  (∀ i : Fin L.length,
    L[i.val]'i.isLt ≠
      L[(i.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ∧
  (∀ i : Fin L.length,
    segment ℝ (L[i.val]'i.isLt)
        (L[(i.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ∩
      segment ℝ (L[(i.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
        (L[(i.val + 2) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ⊆
      {L[(i.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))}) ∧
  (∀ i j : Fin L.length,
    i.val ≠ j.val →
    (i.val + 1) % L.length ≠ j.val →
    (j.val + 1) % L.length ≠ i.val →
    Disjoint
      (segment ℝ (L[i.val]'i.isLt)
        (L[(i.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))))
      (segment ℝ (L[j.val]'j.isLt)
        (L[(j.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))))) ∧
  (∀ i : Fin L.length,
    ∃ (k : Fin 3) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧
      ∀ q ∈ segment ℝ (L[i.val]'i.isLt)
          (L[(i.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))),
        q ∈ closedCube3 1 ∧ q k = σ)


noncomputable def bdryLiftTop3 (p : ℝ × ℝ) : R3 :=
  BraidClosure.mkR3 p.1 p.2 3

def IsGlobalPAVec (F : R3 → R3) : Prop :=
  ∀ i : Fin 3, IsGlobalPA (fun x => F x i)


def GlobalPAExtAndClampProp : Prop :=
  (∀ (K : Set R3) (F : R3 → R3),
    IsCompact K → K.Nonempty → IsPiecewiseAffineMapOn K F →
    ∃ F_ext : R3 → R3,
      Set.EqOn F_ext F K ∧
      (∀ G : R3 → R3, IsGlobalPAVec G → IsGlobalPAVec (fun x => F_ext (G x)))) ∧
  (∀ (X : Set R3) (F₁ F₂ : R3 → R3),
    IsCompact X → IsGlobalPAVec F₁ → IsGlobalPAVec F₂ →
    ∃ F_comp : R3 → R3,
      IsGlobalPAVec F_comp ∧
      ∀ x ∈ X, F_comp x = F₂ (F₁ x)) ∧
  (∀ (K₁ F₂ : Set R3) (F_raw : R3 → R3),
    IsCompact K₁ → IsClosed F₂ → Disjoint K₁ F₂ → IsGlobalPAVec F_raw →
    ∃ F_clamp : R3 → R3,
      IsGlobalPAVec F_clamp ∧
      (∀ y ∈ K₁, F_clamp y = F_raw y) ∧
      (∀ y : R3, F_raw y = y → F_clamp y = y) ∧
      (∀ y ∈ F₂, F_clamp y = y)) ∧
  (∀ (K₁ F₂ : Set R3) (f_raw : R3 → ℝ),
    IsCompact K₁ → IsClosed F₂ → Disjoint K₁ F₂ → IsGlobalPA f_raw →
    ∃ f_clamp : R3 → ℝ,
      IsGlobalPA f_clamp ∧
      (∀ y ∈ K₁, f_clamp y = f_raw y) ∧
      (∀ y : R3, f_raw y = 0 → f_clamp y = 0) ∧
      (∀ y ∈ F₂, f_clamp y = 0) ∧
      (∀ a b : ℝ, a ≤ 0 → 0 ≤ b →
        (∀ y : R3, a ≤ f_raw y ∧ f_raw y ≤ b) →
        ∀ y : R3, a ≤ f_clamp y ∧ f_clamp y ≤ b))


def collarColBox : Set R3 :=
  {z : R3 | |z 0| ≤ 1 ∧ |z 1| ≤ 1 ∧ -1 ≤ z 2 ∧ z 2 ≤ 1 / 2}


def collarColOpen : Set R3 :=
  {z : R3 | |z 0| < 1 ∧ |z 1| < 1 ∧ -1 < z 2 ∧ z 2 ≤ 1 / 2}


def ValidCollarColumnChart (M O_sup C_ext T : Set R3)
    (b_ext b_ext_inv : R3 → R3) (P_ext : R3 × ℝ → R3)
    (ch : CollarColumnChart) : Prop :=
  IsPiecewiseAffineMapOn (closedCube3 1) ch.φ ∧
  Set.InjOn ch.φ (closedCube3 1) ∧
  IsPLHomeoOn collarColBox (ch.P '' collarColBox) ch.P ch.P_inv ∧
  IsGlobalPA ch.hat ∧
  (∀ y : R3, 0 ≤ ch.hat y ∧ ch.hat y ≤ 1 / 2) ∧
  (∀ b ∈ T, 0 < ch.hat b →
    ∃ x₀ x₁ : ℝ, |x₀| < 3 / 4 ∧ |x₁| < 3 / 4 ∧ ch.φ (BraidClosure.mkR3 x₀ x₁ 0) = b) ∧
  (∀ z ∈ collarColBox, z 2 ≤ 0 → ch.P z ∈ M ∩ O_sup) ∧
  (∀ z ∈ collarColOpen, z 2 < 0 → ch.P z ∈ interior M) ∧
  (∀ z ∈ collarColBox, 0 ≤ z 2 →
    ch.P z = b_ext (P_ext (b_ext_inv (ch.φ (BraidClosure.mkR3 (z 0) (z 1) 0)), z 2)) ∧
    ch.φ (BraidClosure.mkR3 (z 0) (z 1) 0) ∈ T) ∧
  Disjoint (ch.P '' collarColBox) (M \ O_sup) ∧
  IsClosed ((M ∪ C_ext) \ (ch.P '' collarColOpen))


def collarBlisterSet (M : Set R3) (b_ext π_base : R3 → R3) (η_ht Φ : R3 → ℝ) : Set R3 :=
  M ∪ {y : R3 | ∃ w ∈ plTorusShell (1 / 2) (5 / 8), η_ht w ≤ Φ (b_ext (π_base w)) ∧ b_ext w = y}

def IsPAScalarSq4 (f : ℝ × ℝ → ℝ) : Prop :=
  ContinuousOn f (closedSquare2 4) ∧
  ∃ lines : List ((ℝ × ℝ) × ℝ),
    ∀ C : Set (ℝ × ℝ), C ⊆ closedSquare2 4 → Convex ℝ C →
      (∀ l ∈ lines, (∀ p ∈ C, dot2D l.1 p ≤ l.2) ∨ (∀ p ∈ C, l.2 ≤ dot2D l.1 p)) →
      ∃ a b c : ℝ, ∀ p ∈ C, f p = a * p.1 + b * p.2 + c


def PASq4LatticeToolkit : Prop :=
  (∀ a b c : ℝ, IsPAScalarSq4 (fun p => a * p.1 + b * p.2 + c)) ∧
  (∀ (k : ℝ) (f : ℝ × ℝ → ℝ), IsPAScalarSq4 f → IsPAScalarSq4 (fun p => k * f p)) ∧
  (∀ f g : ℝ × ℝ → ℝ, IsPAScalarSq4 f → IsPAScalarSq4 g →
    IsPAScalarSq4 (fun p => f p + g p) ∧
    IsPAScalarSq4 (fun p => f p - g p) ∧
    IsPAScalarSq4 (fun p => max (f p) (g p)) ∧
    IsPAScalarSq4 (fun p => min (f p) (g p))) ∧
  (∀ (Φ Φ_inv : ℝ × ℝ → ℝ × ℝ),
    IsPAScalarSq4 (fun p => (Φ p).1) →
    IsPAScalarSq4 (fun p => (Φ p).2) →
    IsPAScalarSq4 (fun q => (Φ_inv q).1) →
    IsPAScalarSq4 (fun q => (Φ_inv q).2) →
    Set.MapsTo Φ (closedSquare2 4) (closedSquare2 4) →
    Set.MapsTo Φ_inv (closedSquare2 4) (closedSquare2 4) →
    (∀ p ∈ closedSquare2 4, Φ_inv (Φ p) = p) →
    (∀ q ∈ closedSquare2 4, Φ (Φ_inv q) = q) →
    (∀ p ∈ closedSquare2 4, max (|p.1|) (|p.2|) = 4 → Φ p = p) →
    IsPAHomeoSq4 Φ Φ_inv) ∧
  (∀ Φ₁ Φ₁_inv Φ₂ Φ₂_inv : ℝ × ℝ → ℝ × ℝ,
    IsPAHomeoSq4 Φ₁ Φ₁_inv →
    IsPAHomeoSq4 Φ₂ Φ₂_inv →
    IsPAHomeoSq4 (Φ₂ ∘ Φ₁) (Φ₁_inv ∘ Φ₂_inv))


def IsStrictEmptyEarSq4 (Q : List (ℝ × ℝ)) (i : Fin Q.length) : Prop :=
  let n := Q.length
  let hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  let a := Q[(i.val + n - 1) % n]'(Nat.mod_lt _ hn)
  let b := Q[i.val]'i.isLt
  let c := Q[(i.val + 1) % n]'(Nat.mod_lt _ hn)
  det2D (b - a) (c - a) ≠ 0 ∧
  triHull2D (a, b, c) ∩ polyEdgeSet2D Q = segment ℝ a b ∪ segment ℝ b c

def annModelIn : Set R3 :=
  {v : R3 | v ∈ annModelMid ∧ plTorusDist v ≤ 39 / 128}


def annModelCore : Set R3 :=
  {u : R3 | u ∈ annModelMid ∧ 39 / 128 ≤ plTorusDist u ∧ plTorusDist u ≤ 57 / 128}


def annModelOut : Set R3 :=
  {u : R3 | u ∈ annModelMid ∧ 57 / 128 ≤ plTorusDist u}

noncomputable def eVertical : R3 := BraidClosure.mkR3 0 0 1


noncomputable def embedXYAtZ (z : ℝ) (p : ℝ × ℝ) : R3 :=
  BraidClosure.mkR3 p.1 p.2 z


def IsConforming2DTriList (tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) : Prop :=
  tris ≠ [] ∧
  (∀ t ∈ tris, 0 < det2D (t.2.1 - t.1) (t.2.2 - t.1)) ∧
  List.Pairwise (fun t₁ t₂ => Disjoint (triInt2D t₁) (triInt2D t₂)) tris ∧
  (∀ t₁ ∈ tris, ∀ t₂ ∈ tris,
    triHull2D t₁ ∩ triHull2D t₂ =
      convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set (ℝ × ℝ)) ∩ {t₂.1, t₂.2.1, t₂.2.2}))


def eval2DTri (V : List (ℝ × ℝ)) (t : Fin V.length × Fin V.length × Fin V.length) :
    (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) :=
  (V[t.1.val]'t.1.isLt, V[t.2.1.val]'t.2.1.isLt, V[t.2.2.val]'t.2.2.isLt)


def castTriIdx {m n : ℕ} (h : m ≤ n) (t : Fin m × Fin m × Fin m) :
    Fin n × Fin n × Fin n :=
  (⟨t.1.val, Nat.lt_of_lt_of_le t.1.isLt h⟩,
   ⟨t.2.1.val, Nat.lt_of_lt_of_le t.2.1.isLt h⟩,
   ⟨t.2.2.val, Nat.lt_of_lt_of_le t.2.2.isLt h⟩)


noncomputable def liftPtAtZ (c_min : ℝ) (V_2d : List (ℝ × ℝ))
    (M_act : Finset (Fin V_2d.length)) (slopes : Fin V_2d.length → ℝ × ℝ)
    (i : Fin V_2d.length) (z : ℝ) : R3 :=
  let p := V_2d[i.val]'i.isLt
  if i ∈ M_act then
    BraidClosure.mkR3 (p.1 + (z - c_min) * (slopes i).1) (p.2 + (z - c_min) * (slopes i).2) z
  else
    embedXYAtZ c_min p


noncomputable def collarWallSet (c_min : ℝ) (V_2d : List (ℝ × ℝ))
    (M_act : Finset (Fin V_2d.length)) (slopes : Fin V_2d.length → ℝ × ℝ)
    (z_bot z_top : Fin V_2d.length → ℝ) (a b : Fin V_2d.length) : Set R3 :=
  let L := liftPtAtZ c_min V_2d M_act slopes
  if a ∈ M_act then
    if b ∈ M_act then
      let i₀ := if a.val < b.val then a else b
      let i₁ := if a.val < b.val then b else a
      surfTriHull (L i₀ (z_bot i₀), L i₁ (z_bot i₁), L i₁ (z_top i₁)) ∪
        surfTriHull (L i₀ (z_bot i₀), L i₁ (z_top i₁), L i₀ (z_top i₀))
    else
      surfTriHull (L b c_min, L a (z_bot a), L a (z_top a))
  else
    if b ∈ M_act then
      surfTriHull (L a c_min, L b (z_bot b), L b (z_top b))
    else
      ∅


noncomputable def nonSliceTris (K : List (R3 × R3 × R3)) (W_γ : List R3) :
    List (R3 × R3 × R3) :=
  K.filter (fun t =>
    @decide (∀ k : Fin W_γ.length,
      let next := (k.val + 1) % W_γ.length
      have hn : next < W_γ.length := Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)
      ¬ (segment ℝ (W_γ[k.val]'k.isLt) (W_γ[next]'hn) ⊆ surfTriHull t))
      (Classical.propDecidable _))


noncomputable def wLiftAtZ (Q : R3) (W_γ : List R3) (u_lo u_hi : Fin W_γ.length → R3)
    (k : Fin W_γ.length) (z : ℝ) : R3 :=
  let w := W_γ[k.val]'k.isLt
  if @decide (w = Q) (Classical.propDecidable _) then Q
  else
    let lo := u_lo k
    let hi := u_hi k
    ((hi 2 - z) / (hi 2 - lo 2)) • lo + ((z - lo 2) / (hi 2 - lo 2)) • hi


noncomputable def wCollarWallSet (Q : R3) (W_γ : List R3) (u_lo u_hi : Fin W_γ.length → R3)
    (z_bot z_top : Fin W_γ.length → ℝ) (a b : Fin W_γ.length) : Set R3 :=
  let wL := wLiftAtZ Q W_γ u_lo u_hi
  if @decide (W_γ[a.val]'a.isLt ≠ Q) (Classical.propDecidable _) then
    if @decide (W_γ[b.val]'b.isLt ≠ Q) (Classical.propDecidable _) then
      let i₀ := if a.val < b.val then a else b
      let i₁ := if a.val < b.val then b else a
      surfTriHull (wL i₀ (z_bot i₀), wL i₁ (z_bot i₁), wL i₁ (z_top i₁)) ∪
        surfTriHull (wL i₀ (z_bot i₀), wL i₁ (z_top i₁), wL i₀ (z_top i₀))
    else
      surfTriHull (Q, wL a (z_bot a), wL a (z_top a))
  else
    if @decide (W_γ[b.val]'b.isLt ≠ Q) (Classical.propDecidable _) then
      surfTriHull (Q, wL b (z_bot b), wL b (z_top b))
    else
      ∅


def Has2DCapParam (V_bdry : List R3) (D_cap : List (R3 × R3 × R3)) : Prop :=
  IsSimplePoly2D (V_bdry.map projXY) ∧
  ∃ (P_cap : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (L_cap : ℝ × ℝ → R3),
    IsConforming2DTriList P_cap ∧
    PolyTriangulationData (V_bdry.map projXY) 1 P_cap ∧
    ContinuousOn L_cap (⋃ t ∈ P_cap, triHull2D t) ∧
    Set.InjOn L_cap (⋃ t ∈ P_cap, triHull2D t) ∧
    (∀ t ∈ P_cap, ∃ A : (ℝ × ℝ) →ᵃ[ℝ] R3, Set.EqOn L_cap A (triHull2D t)) ∧
    (∀ k : Fin V_bdry.length, ∀ α ∈ Set.Icc (0 : ℝ) 1,
      let next := (k.val + 1) % V_bdry.length
      have hn : next < V_bdry.length := Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)
      L_cap ((1 - α) • projXY (V_bdry[k.val]'k.isLt) + α • projXY (V_bdry[next]'hn)) =
        (1 - α) • (V_bdry[k.val]'k.isLt) + α • (V_bdry[next]'hn)) ∧
    L_cap '' (⋃ t ∈ P_cap, triHull2D t) = surfCarrier D_cap


def SaddleSliceSpec (K : List (R3 × R3 × R3)) (Q : R3)
    (W_γ : List R3) (S₁_open S₂_open : Set R3) : Prop :=
  Q ∈ surfSaddleFinset K eVertical ∧
  (∀ v ∈ surfSaddleFinset K eVertical, Q 2 ≤ v 2) ∧
  3 ≤ W_γ.length ∧
  IsSimplePoly2D (W_γ.map projXY) ∧
  0 < ((List.finRange W_γ.length).map (fun i =>
    let next := (i.val + 1) % W_γ.length
    have hn : next < W_γ.length := Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)
    det2D (projXY (W_γ[i.val]'i.isLt)) (projXY (W_γ[next]'hn)))).sum ∧
  (∀ x : ℝ × ℝ, x ∉ polyEdgeSet2D (W_γ.map projXY) →
    wRay (W_γ.map projXY) x = 1 → embedXYAtZ (Q 2) x ∉ surfCarrier K) ∧
  ((W_γ[0]? = some Q ∧ ∀ k : Fin W_γ.length, 0 < k.val → W_γ[k.val]'k.isLt ≠ Q) ∨
   (∀ k : Fin W_γ.length, W_γ[k.val]'k.isLt ≠ Q)) ∧
  (∀ k : Fin W_γ.length,
    (W_γ[k.val]'k.isLt) 2 = Q 2 ∧
    (W_γ[k.val]'k.isLt ≠ Q →
      ∃ u_lo ∈ surfVertFinset K, ∃ u_hi ∈ surfVertFinset K,
        u_lo 2 < Q 2 ∧ Q 2 < u_hi 2 ∧
        W_γ[k.val]'k.isLt ∈ openSegment ℝ u_lo u_hi ∧
        ∀ t ∈ K, W_γ[k.val]'k.isLt ∈ surfTriHull t ↔
          u_lo ∈ surfTriVerts t ∧ u_hi ∈ surfTriVerts t)) ∧
  (∀ k : Fin W_γ.length,
    let next := (k.val + 1) % W_γ.length
    have hn : next < W_γ.length := Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)
    ∃ t : R3 × R3 × R3, t ∈ K ∧
      (∀ t' ∈ K, segment ℝ (W_γ[k.val]'k.isLt) (W_γ[next]'hn) ⊆ surfTriHull t' → t' = t) ∧
      surfTriHull t ∩ {y : R3 | y 2 = Q 2} = segment ℝ (W_γ[k.val]'k.isLt) (W_γ[next]'hn) ∧
      (∃ u ∈ surfTriVertList t, u 2 < Q 2) ∧
      (∃ w ∈ surfTriVertList t, Q 2 < w 2) ∧
      ((surfTriHull t \ segment ℝ (W_γ[k.val]'k.isLt) (W_γ[next]'hn)) ∩ {y : R3 | Q 2 < y 2} ⊆ S₁_open) ∧
      ((surfTriHull t \ segment ℝ (W_γ[k.val]'k.isLt) (W_γ[next]'hn)) ∩ {y : R3 | y 2 < Q 2} ⊆ S₂_open)) ∧
  (∀ t ∈ K,
    (∀ k : Fin W_γ.length,
      let next := (k.val + 1) % W_γ.length
      have hn : next < W_γ.length := Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)
      ¬ (segment ℝ (W_γ[k.val]'k.isLt) (W_γ[next]'hn) ⊆ surfTriHull t)) →
    surfTriHull t ∩ plEdgeUnion W_γ ⊆ {Q}) ∧
  Disjoint S₁_open S₂_open ∧
  surfCarrier K \ plEdgeUnion W_γ = S₁_open ∪ S₂_open ∧
  S₁_open.Nonempty ∧ IsPreconnected S₁_open ∧
  S₂_open.Nonempty ∧ IsPreconnected S₂_open ∧
  IsClosed (S₁_open ∪ plEdgeUnion W_γ) ∧
  IsClosed (S₂_open ∪ plEdgeUnion W_γ)


def EarShellSpec (P : List (ℝ × ℝ))
    (ear_idx : List (Fin P.length × Fin P.length × Fin P.length))
    (rk : Fin P.length → ℕ) : Prop :=
  ear_idx.length + 2 = P.length ∧
  PolyTriangulationData P 1 (ear_idx.map (eval2DTri P)) ∧
  IsConforming2DTriList (ear_idx.map (eval2DTri P)) ∧
  (∀ h0 : 0 < P.length, rk ⟨0, h0⟩ = 0) ∧
  Set.BijOn (fun i : Fin P.length => rk i) {i : Fin P.length | 0 < i.val} (Set.Icc 1 (P.length - 1)) ∧
  (∀ i : Fin P.length, 0 < i.val →
    ∃ fan : List (Fin P.length),
      2 ≤ fan.length ∧
      fan.Nodup ∧
      (∀ u ∈ fan, u ≠ i) ∧
      fan[0]? = some ⟨(i.val + 1) % P.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ ∧
      fan[fan.length - 1]? = some ⟨(i.val + P.length - 1) % P.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ ∧
      (∀ t ∈ ear_idx, (i = t.1 ∨ i = t.2.1 ∨ i = t.2.2) ↔
        ∃ r : ℕ, ∃ hr : r + 1 < fan.length,
          let u := fan[r]'(Nat.lt_of_succ_lt hr)
          let v := fan[r + 1]'hr
          t = (i, u, v) ∨ t = (u, v, i) ∨ t = (v, i, u)) ∧
      (∃ a b : ℕ, a ≤ b ∧ b < fan.length ∧
        ∀ r : Fin fan.length, rk (fan[r.val]'r.isLt) < rk i ↔ a ≤ r.val ∧ r.val ≤ b))


def SlantedCollarSpec (K : List (R3 × R3 × R3)) (Q : R3) (W_γ : List R3)
    (u_lo u_hi : Fin W_γ.length → R3)
    (ear_w : List (Fin W_γ.length × Fin W_γ.length × Fin W_γ.length))
    (δ : ℝ)
    (U₁_plus U₂_plus U₁_trim U₂_trim D_elev D_dep : List (R3 × R3 × R3))
    (V_γ_hi V_γ_lo : List R3)
    (z_dep z_elev : Fin W_γ.length → ℝ) : Prop :=
  let wL := wLiftAtZ Q W_γ u_lo u_hi
  IsConformingTriList (U₁_trim ++ D_elev) ∧
  IsGenericHeightDir (U₁_trim ++ D_elev) eVertical ∧
  Prod.Lex (· < ·) (· < ·) (sphereComplexity (U₁_trim ++ D_elev) eVertical)
    (sphereComplexity K eVertical) ∧
  IsConformingTriList (U₂_trim ++ D_dep) ∧
  IsGenericHeightDir (U₂_trim ++ D_dep) eVertical ∧
  Prod.Lex (· < ·) (· < ·) (sphereComplexity (U₂_trim ++ D_dep) eVertical)
    (sphereComplexity K eVertical) ∧
  surfCarrier K = surfCarrier U₁_plus ∪ surfCarrier U₂_trim ∧
  surfCarrier K = surfCarrier U₂_plus ∪ surfCarrier U₁_trim ∧
  IsConformingTriList (U₁_plus ++ U₂_trim) ∧
  IsConformingTriList (U₁_plus ++ D_dep) ∧
  IsConformingTriList (U₂_plus ++ U₁_trim) ∧
  IsConformingTriList (U₂_plus ++ D_elev) ∧
  SegmentSimple V_γ_lo ∧
  SegmentSimple V_γ_hi ∧
  Has2DCapParam V_γ_lo D_dep ∧
  Has2DCapParam V_γ_hi D_elev ∧
  surfCarrier U₁_plus ∩ surfCarrier U₂_trim = plEdgeUnion V_γ_lo ∧
  surfCarrier D_dep ∩ surfCarrier K = plEdgeUnion V_γ_lo ∧
  surfCarrier U₂_plus ∩ surfCarrier U₁_trim = plEdgeUnion V_γ_hi ∧
  surfCarrier D_elev ∩ surfCarrier K = plEdgeUnion V_γ_hi ∧
  (surfCarrier U₁_plus \ plEdgeUnion V_γ_lo).Nonempty ∧
  IsPreconnected (surfCarrier U₁_plus \ plEdgeUnion V_γ_lo) ∧
  (surfCarrier U₂_trim \ plEdgeUnion V_γ_lo).Nonempty ∧
  IsPreconnected (surfCarrier U₂_trim \ plEdgeUnion V_γ_lo) ∧
  (surfCarrier D_dep \ plEdgeUnion V_γ_lo).Nonempty ∧
  IsPreconnected (surfCarrier D_dep \ plEdgeUnion V_γ_lo) ∧
  (surfCarrier U₂_plus \ plEdgeUnion V_γ_hi).Nonempty ∧
  IsPreconnected (surfCarrier U₂_plus \ plEdgeUnion V_γ_hi) ∧
  (surfCarrier U₁_trim \ plEdgeUnion V_γ_hi).Nonempty ∧
  IsPreconnected (surfCarrier U₁_trim \ plEdgeUnion V_γ_hi) ∧
  (surfCarrier D_elev \ plEdgeUnion V_γ_hi).Nonempty ∧
  IsPreconnected (surfCarrier D_elev \ plEdgeUnion V_γ_hi) ∧
  (∀ y ∈ (surfCarrier K \ ((surfCarrier U₁_trim \ plEdgeUnion V_γ_hi) ∪
      (surfCarrier U₂_trim \ plEdgeUnion V_γ_lo))) ∪
      surfCarrier D_elev ∪ surfCarrier D_dep,
    y = Q ∨ ∃ z ∈ (surfCarrier U₁_trim \ plEdgeUnion V_γ_hi) ∪
      (surfCarrier U₂_trim \ plEdgeUnion V_γ_lo), ‖y - Q‖ < ‖z - Q‖) ∧
  (∀ k : Fin W_γ.length, W_γ[k.val]'k.isLt = Q → z_dep k = Q 2 ∧ z_elev k = Q 2) ∧
  (∀ k : Fin W_γ.length, W_γ[k.val]'k.isLt ≠ Q →
    z_dep k ∈ Set.Ioo (Q 2 - δ) (Q 2) ∧
    z_elev k ∈ Set.Ioo (Q 2) (Q 2 + δ) ∧
    (u_lo k) 2 ≤ Q 2 - 2 * δ ∧
    Q 2 + 2 * δ ≤ (u_hi k) 2) ∧
  surfCarrier D_elev =
    (⋃ t ∈ ear_w, surfTriHull (wL t.1 (z_elev t.1), wL t.2.1 (z_elev t.2.1), wL t.2.2 (z_elev t.2.2))) ∧
  surfCarrier D_dep =
    (⋃ t ∈ ear_w, surfTriHull (wL t.1 (z_dep t.1), wL t.2.1 (z_dep t.2.1), wL t.2.2 (z_dep t.2.2))) ∧
  (∃ S₁_fixed S₂_fixed : Set R3,
    (∀ x ∈ S₁_fixed,
      x ∈ surfCarrier (nonSliceTris K W_γ) ∨
      2 * δ ≤ |x 2 - Q 2| ∨
      ∃ a b : Fin W_γ.length,
        W_γ[a.val]'a.isLt = Q ∧
        W_γ[b.val]'b.isLt ≠ Q ∧
        (b.val = (a.val + 1) % W_γ.length ∨ a.val = (b.val + 1) % W_γ.length) ∧
        x ∈ convexHull ℝ ({Q, wL b (Q 2 + 2 * δ), u_hi b} : Set R3)) ∧
    (∀ x ∈ S₂_fixed,
      x ∈ surfCarrier (nonSliceTris K W_γ) ∨
      2 * δ ≤ |x 2 - Q 2| ∨
      ∃ a b : Fin W_γ.length,
        W_γ[a.val]'a.isLt = Q ∧
        W_γ[b.val]'b.isLt ≠ Q ∧
        (b.val = (a.val + 1) % W_γ.length ∨ a.val = (b.val + 1) % W_γ.length) ∧
        x ∈ convexHull ℝ ({Q, u_lo b, wL b (Q 2 - 2 * δ)} : Set R3)) ∧
    surfCarrier U₁_trim =
      S₁_fixed ∪
        (⋃ k : Fin W_γ.length,
          let kn : Fin W_γ.length := ⟨(k.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
          wCollarWallSet Q W_γ u_lo u_hi z_elev (fun _ => Q 2 + 2 * δ) k kn) ∧
    surfCarrier U₁_plus =
      S₁_fixed ∪
        (⋃ k : Fin W_γ.length,
          let kn : Fin W_γ.length := ⟨(k.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
          wCollarWallSet Q W_γ u_lo u_hi z_dep (fun _ => Q 2 + 2 * δ) k kn) ∧
    surfCarrier U₂_plus =
      S₂_fixed ∪
        (⋃ k : Fin W_γ.length,
          let kn : Fin W_γ.length := ⟨(k.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
          wCollarWallSet Q W_γ u_lo u_hi (fun _ => Q 2 - 2 * δ) z_elev k kn) ∧
    surfCarrier U₂_trim =
      S₂_fixed ∪
        (⋃ k : Fin W_γ.length,
          let kn : Fin W_γ.length := ⟨(k.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
          wCollarWallSet Q W_γ u_lo u_hi (fun _ => Q 2 - 2 * δ) z_dep k kn))

def rotEdgeList (L : List (R3 × R3)) (u : ℕ) : List (R3 × R3) :=
  L.drop u ++ L.take u


noncomputable def sliceEdgePt3D (z : ℝ) (e : R3 × R3) : R3 :=
  e.1 + ((z - e.1 2) / (e.2 2 - e.1 2)) • (e.2 - e.1)


noncomputable def sliceEdgePt2D (z : ℝ) (e : R3 × R3) : ℝ × ℝ :=
  ((sliceEdgePt3D z e) 0, (sliceEdgePt3D z e) 1)


def PolySphereManifoldSpec (K : List (R3 × R3 × R3)) : Prop :=
  IsPreconnected (surfCarrier K) ∧
  K.Nodup ∧
  4 ≤ (surfVertFinset K).card ∧
  (∀ t₁ ∈ K, ∀ t₂ ∈ K, surfTriVerts t₁ = surfTriVerts t₂ → t₁ = t₂) ∧
  (∀ t₀ ∈ K, ∀ a ∈ surfTriVerts t₀, ∀ b ∈ surfTriVerts t₀, a ≠ b →
    ∃! t' : R3 × R3 × R3,
      t' ∈ K ∧ t' ≠ t₀ ∧ a ∈ surfTriVerts t' ∧ b ∈ surfTriVerts t') ∧
  (∀ v ∈ surfVertFinset K,
    ∃ lk : List R3,
      3 ≤ lk.length ∧
      lk.Nodup ∧
      (∀ u ∈ lk, u ∈ surfVertFinset K ∧ u ≠ v) ∧
      ∀ t ∈ K,
        (v ∈ surfTriVerts t ↔
          ∃ i : Fin lk.length,
            surfTriVerts t =
              {v, lk[i.val]'i.isLt,
               lk[(i.val + 1) % lk.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))}))


def StradEdgeCycleAt (K : List (R3 × R3 × R3)) (z_lo z_hi : ℝ)
    (C : List (R3 × R3)) : Prop :=
  z_lo < z_hi ∧
  3 ≤ C.length ∧
  C.Nodup ∧
  (∀ t ∈ K, ∀ v ∈ surfTriVerts t, v 2 ≤ z_lo ∨ z_hi ≤ v 2) ∧
  (∀ e ∈ C,
    e.1 ∈ surfVertFinset K ∧ e.2 ∈ surfVertFinset K ∧
    e.1 2 ≤ z_lo ∧ z_hi ≤ e.2 2) ∧
  (∀ i : Fin C.length,
    let e₀ := C[i.val]'i.isLt
    let e₁ := C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
    (e₀.1 = e₁.1 ∨ e₀.2 = e₁.2) ∧
    ∃ t ∈ K, surfTriVerts t = {e₀.1, e₀.2} ∪ {e₁.1, e₁.2}) ∧
  (∀ t ∈ K,
    ((∃ u ∈ surfTriVerts t, u 2 ≤ z_lo) ∧ (∃ w ∈ surfTriVerts t, z_hi ≤ w 2)) →
      ∃ i : Fin C.length,
        let e₀ := C[i.val]'i.isLt
        let e₁ := C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
        surfTriVerts t = {e₀.1, e₀.2} ∪ {e₁.1, e₁.2}) ∧
  (∀ t ∈ K, ∀ u ∈ surfTriVerts t, ∀ w ∈ surfTriVerts t,
    u 2 ≤ z_lo → z_hi ≤ w 2 → (u, w) ∈ C) ∧
  (∀ i j : Fin C.length,
    let e_i0 := C[i.val]'i.isLt
    let e_i1 := C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
    let e_j0 := C[j.val]'j.isLt
    let e_j1 := C[(j.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))
    let V_i : Set R3 := ({e_i0.1, e_i0.2} : Set R3) ∪ {e_i1.1, e_i1.2}
    let V_j : Set R3 := ({e_j0.1, e_j0.2} : Set R3) ∪ {e_j1.1, e_j1.2}
    ∀ u ∈ V_i ∩ V_j, ∀ w ∈ V_i ∩ V_j,
      u 2 ≤ z_lo → z_hi ≤ w 2 →
        i = j ∨ ((i.val + 1) % C.length = j.val ∧ (u, w) = e_i1) ∨
                ((j.val + 1) % C.length = i.val ∧ (u, w) = e_j1))


def VertexLinkSplitAt (v_k : R3) (C_lo C_hi : List (R3 × R3)) : Prop :=
  ∃ (u_lo u_hi : ℕ) (e_L e_R : R3 × R3)
    (down_u up_w : List R3) (ext_rest : List (R3 × R3)),
    u_lo < C_lo.length ∧
    u_hi < C_hi.length ∧
    e_L ≠ e_R ∧
    e_L.1 2 < v_k 2 ∧ v_k 2 < e_L.2 2 ∧
    e_R.1 2 < v_k 2 ∧ v_k 2 < e_R.2 2 ∧
    1 ≤ down_u.length ∧ (∀ u ∈ down_u, u 2 < v_k 2) ∧
    1 ≤ up_w.length ∧ (∀ w ∈ up_w, v_k 2 < w 2) ∧
    (∀ e ∈ ext_rest, e.1 2 < v_k 2 ∧ v_k 2 < e.2 2) ∧
    rotEdgeList C_lo u_lo =
      [e_L] ++ down_u.map (fun u => (u, v_k)) ++ [e_R] ++ ext_rest ∧
    rotEdgeList C_hi u_hi =
      [e_L] ++ up_w.map (fun w => (v_k, w)) ++ [e_R] ++ ext_rest

def tubeCollarOut (r_out : ℝ) : Set R3 :=
  {u : R3 | u ∈ shellPieceTube ∧ r_out ≤ plTorusDist u}


def tubeCollarIn (r_in : ℝ) : Set R3 :=
  {u : R3 | u ∈ shellPieceTube ∧ plTorusDist u ≤ r_in}


def tubeCollarLatMid (r_in r_out : ℝ) : Set R3 :=
  {u : R3 | u ∈ shellPieceAnnWide ∧ u ∈ shellPieceTube ∧
    r_in ≤ plTorusDist u ∧ plTorusDist u ≤ r_out}


def tubeCollarSet (r_in r_out : ℝ) : Set R3 :=
  (tubeCollarOut r_out ∪ tubeCollarIn r_in) ∪ tubeCollarLatMid r_in r_out


def tubeModelCore (r_in' r_out' : ℝ) : Set R3 :=
  {u : R3 | r_in' ≤ plTorusDist u ∧ plTorusDist u ≤ r_out' ∧
    (u 0 ≤ 0 ∨ 9 / 32 ≤ |u 1|)}


def tubeModelCoreRelBdry (r_in' r_out' : ℝ) : Set R3 :=
  {u : R3 | u ∈ tubeModelCore r_in' r_out' ∧
    (plTorusDist u = r_in' ∨ plTorusDist u = r_out' ∨ (0 < u 0 ∧ |u 1| = 9 / 32))}


def tubePeelExtDom (r_in r_out : ℝ) : Set R3 :=
  ((tubeCollarSet r_in r_out ∪ plTorusShell (1 / 2) (9 / 16)) ∪
    plTorusShell (3 / 16) (1 / 4)) ∪ shellPieceAnn


def tubePeelBlock (r_in' r_out' : ℝ) : Set R3 :=
  {u : R3 | u ∈ plTorusShell (3 / 16) (9 / 16) ∧
    (plTorusDist u ≤ r_in' ∨ r_out' ≤ plTorusDist u ∨ (0 ≤ u 0 ∧ |u 1| ≤ 9 / 32))}


def diskCutFatBox : Set R3 :=
  {u : R3 | |max (|u 0|) (|u 1|) - 2| ≤ 5 / 32 ∧ 3 / 16 ≤ u 2 ∧ u 2 ≤ 9 / 16}


def diskCutSlab0 : Set R3 :=
  {u : R3 | |max (|u 0|) (|u 1|) - 2| ≤ 1 / 8 ∧ 7 / 32 ≤ u 2 ∧ u 2 ≤ 17 / 32}


def ModelPeelGeometryProp : Prop :=
  ∀ (r_in r_out : ℝ),
    r_in ∈ Set.Ioo (1 / 4 : ℝ) (9 / 32) →
    r_out ∈ Set.Ioo (15 / 32 : ℝ) (1 / 2) →
    let r_in' : ℝ := (1 / 4 + r_in) / 2
    let r_out' : ℝ := (r_out + 1 / 2) / 2
    let C_col := tubeCollarSet r_in r_out
    let T_core := tubeModelCore r_in' r_out'
    IsCompact C_col ∧
    IsCompact (tubePeelExtDom r_in r_out) ∧
    IsCompact (tubePeelBlock r_in' r_out') ∧
    tubePeelBlock r_in' r_out' ⊆ tubePeelExtDom r_in r_out ∧
    shellPieceTube \ T_core ⊆ C_col ∧
    interior (tubePeelBlock r_in' r_out') ∩ shellPieceTube = shellPieceTube \ T_core ∧
    (∀ u ∈ interior (tubePeelBlock r_in' r_out'),
      u ∉ shellPieceTube →
      1 / 2 < plTorusDist u ∨ plTorusDist u < 1 / 4 ∨
        (u ∈ shellPieceAnn ∧ |u 1| < 1 / 4)) ∧
    Disjoint (interior (tubeCollarOut r_out)) (interior (tubeCollarIn r_in)) ∧
    Disjoint (interior (tubeCollarOut r_out ∪ tubeCollarIn r_in))
      (interior (tubeCollarLatMid r_in r_out)) ∧
    Disjoint (interior C_col) (interior (plTorusShell (1 / 2) (9 / 16))) ∧
    Disjoint (interior (C_col ∪ plTorusShell (1 / 2) (9 / 16)))
      (interior (plTorusShell (3 / 16) (1 / 4))) ∧
    Disjoint
      (interior ((C_col ∪ plTorusShell (1 / 2) (9 / 16)) ∪ plTorusShell (3 / 16) (1 / 4)))
      (interior shellPieceAnn) ∧
    (∃ L_out : List PolyCell3, IsPolyCellPartition (tubeCollarOut r_out) L_out) ∧
    (∃ L_in : List PolyCell3, IsPolyCellPartition (tubeCollarIn r_in) L_in) ∧
    (∃ L_lat : List PolyCell3, IsPolyCellPartition (tubeCollarLatMid r_in r_out) L_lat) ∧
    (∃ L_sh_out : List PolyCell3, IsPolyCellPartition (plTorusShell (1 / 2) (9 / 16)) L_sh_out) ∧
    (∃ L_sh_in : List PolyCell3, IsPolyCellPartition (plTorusShell (3 / 16) (1 / 4)) L_sh_in) ∧
    (∃ L_peel : List PolyCell3, IsPolyCellPartition (tubePeelBlock r_in' r_out') L_peel) ∧
    (∀ u_star ∈ tubeModelCoreRelBdry r_in' r_out',
      ∃ (K : Set R3) (ψ ψ_inv : R3 → R3),
        IsCompact K ∧
        K ⊆ interior C_col ∧
        u_star ∈ interior K ∧
        IsPLHomeoOn (closedCube3 1) K ψ ψ_inv ∧
        K ∩ T_core = ψ '' {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2})


def StaticDiskCutPolyProp : Prop :=
  let Ω_out : Set R3 := {u : R3 | u ∈ diskCutFatBox ∧ 1 / 2 ≤ u 2}
  let Ω_in : Set R3 := {u : R3 | u ∈ diskCutFatBox ∧ u 2 ≤ 1 / 4}
  let Ω_ann : Set R3 := {u : R3 | u ∈ diskCutFatBox ∧ 1 / 4 ≤ u 2 ∧ u 2 ≤ 1 / 2 ∧
    0 ≤ u 0 ∧ |u 1| ≤ 1 / 4}
  IsCompact diskCutFatBox ∧
  IsCompact diskCutSlab0 ∧
  diskCutSlab0 ⊆ diskCutFatBox ∧
  diskCutFatBox = ((Ω_out ∪ Ω_in) ∪ Ω_ann) ∪ shellPieceDiskWide ∧
  Disjoint (interior Ω_out) (interior Ω_in) ∧
  Disjoint (interior (Ω_out ∪ Ω_in)) (interior Ω_ann) ∧
  Disjoint (interior ((Ω_out ∪ Ω_in) ∪ Ω_ann)) (interior shellPieceDiskWide) ∧
  (∃ L_out : List PolyCell3, IsPolyCellPartition Ω_out L_out) ∧
  (∃ L_in : List PolyCell3, IsPolyCellPartition Ω_in L_in) ∧
  (∃ L_ann : List PolyCell3, IsPolyCellPartition Ω_ann L_ann) ∧
  (∃ L_disk : List PolyCell3, IsPolyCellPartition shellPieceDisk L_disk) ∧
  (∃ L_wide : List PolyCell3, IsPolyCellPartition shellPieceDiskWide L_wide) ∧
  (∃ L_slab0 : List PolyCell3, IsPolyCellPartition diskCutSlab0 L_slab0) ∧
  (∀ η ∈ Set.Ioo (0 : ℝ) (1 / 2),
    ∃ cells_rim : List PolyCell3, IsPolyCellPartition (cubeRimShell η) cells_rim) ∧
  (∃ cells_in532 : List PolyCell3,
    IsPolyCellPartition {w : R3 | w ∈ cubeBox532 ∧ max (|w 0|) (|w 1|) ≤ 1 / 2} cells_in532) ∧
  (∃ cells_fr38 : List PolyCell3,
    IsPolyCellPartition {w : R3 | w ∈ cubeBox316 ∧ 3 / 8 ≤ max (|w 0|) (|w 1|)} cells_fr38)

def annModelWideMid : Set R3 :=
  {u : R3 | u ∈ shellPieceAnnWide ∧ 19 / 64 ≤ plTorusDist u ∧ plTorusDist u ≤ 29 / 64}


def PAOrientedToolkitProp : Prop :=
  (∀ (X Y : Set R3) (F G : R3 → R3),
    IsPiecewiseAffineMapOn X F →
    Set.MapsTo F X Y →
    IsPiecewiseAffineMapOn Y G →
    IsPiecewiseAffineMapOn X (fun x => G (F x))) ∧
  (∀ (X₁ X₂ : Set R3) (F F₁ F₂ : R3 → R3),
    IsClosed X₁ → IsClosed X₂ →
    Disjoint (interior X₁) (interior X₂) →
    IsPiecewiseAffineMapOn X₁ F₁ →
    IsPiecewiseAffineMapOn X₂ F₂ →
    Set.EqOn F F₁ X₁ →
    Set.EqOn F F₂ X₂ →
    IsPiecewiseAffineMapOn (X₁ ∪ X₂) F) ∧
  (∀ (X U : Set R3) (F : R3 → R3),
    IsCompact X →
    IsPiecewiseAffineMapOn X F →
    Set.InjOn F X →
    IsOpen U →
    U ⊆ interior X →
    IsOpen (F '' U)) ∧
  (∀ (σ : ℝ) (X : Set R3) (F : R3 → R3),
    (σ = 1 ∨ σ = -1) →
    IsPiecewiseAffineMapOn X F →
    Set.InjOn F X →
    IsPreconnected (interior X) →
    (∃ x₀ : R3, ∃ r₀ : ℝ, 0 < r₀ ∧
      Metric.ball x₀ r₀ ⊆ interior X ∧
      ∃ A₀ : R3 →ᵃ[ℝ] R3,
        0 < σ * LinearMap.det A₀.linear ∧ Set.EqOn F A₀ (Metric.ball x₀ r₀)) →
    HasOrientedPAOn σ X F) ∧
  (∀ (M : Set R3) (R_box : ℝ) (seedCells : List PolyCell3),
    0 < R_box →
    IsClosed M →
    M ⊆ closedCube3 R_box →
    closure (interior M) = M →
    (∀ Q : PolyCell3,
      (interior (polyCellSet Q)).Nonempty →
      polyCellSet Q ⊆ closedCube3 R_box →
      (∀ H ∈ seedCells, ∀ p ∈ H, p.1 ≠ 0 →
        (∀ x ∈ polyCellSet Q, inner ℝ p.1 x ≤ p.2) ∨
        (∀ x ∈ polyCellSet Q, p.2 ≤ inner ℝ p.1 x)) →
      (interior (polyCellSet Q) ∩ interior M).Nonempty →
      interior (polyCellSet Q) ⊆ interior M) →
    ∃ cells_M : List PolyCell3, IsPolyCellPartition M cells_M)


def HasAlignedSurfCubeCharts (σ_ori : ℝ) (domTris : List AnnTri3) (f_ann : R3 → R3) : Prop :=
  ∀ u₀ ∈ annModelMid,
    19 / 64 < plTorusDist u₀ → plTorusDist u₀ < 29 / 64 →
    ∀ O_amb : Set R3, IsOpen O_amb → f_ann u₀ ∈ O_amb →
    ∃ (U : Set R3) (Ψ Ψ_inv : R3 → R3),
      U ⊆ O_amb ∧
      Ψ 0 = f_ann u₀ ∧
      IsPLHomeoOn (closedCube3 1) U Ψ Ψ_inv ∧
      U ∩ (f_ann '' annModelMid) = Ψ '' {x : R3 | x ∈ closedCube3 1 ∧ x 1 = 0} ∧
      Ψ '' {x : R3 | x ∈ closedCube3 1 ∧ x 1 = 0} ⊆
        f_ann '' {u : R3 | u ∈ annModelMid ∧ 19 / 64 < plTorusDist u ∧ plTorusDist u < 29 / 64} ∧
      ∀ d ∈ domTris, ∀ u_star ∈ surfTriOpen d,
        f_ann u_star ∈ Ψ '' openCube3 1 →
        ∀ A_d : R3 →ᵃ[ℝ] R3, Set.EqOn f_ann A_d (annTriSet d) →
        let w₀ := A_d.linear (BraidClosure.mkR3 1 0 0)
        let w₂ := A_d.linear (BraidClosure.mkR3 0 0 1)
        let ν := σ_ori • crossR3 w₂ w₀
        ∃ δ_n : ℝ, 0 < δ_n ∧ ∀ s ∈ Set.Ioo (0 : ℝ) δ_n,
          f_ann u_star + s • ν ∈ Ψ '' {x : R3 | x ∈ openCube3 1 ∧ 0 < x 1} ∧
          f_ann u_star - s • ν ∈ Ψ '' {x : R3 | x ∈ openCube3 1 ∧ x 1 < 0}

noncomputable def slabMeshVerts2D (R₀ y_L y_R : ℝ) (Q : List (ℝ × ℝ)) : List (ℝ × ℝ) :=
  Q ++ [(-R₀, -R₀), (R₀, -R₀), (R₀, R₀), (-R₀, R₀), (-R₀, y_L), (R₀, y_R)]


noncomputable def idxTri2D (V : List (ℝ × ℝ)) (e : ℕ × ℕ × ℕ × ℤ) :
    (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) :=
  let a := V.getD e.1 (0, 0)
  let b := V.getD e.2.1 (0, 0)
  let c := V.getD e.2.2.1 (0, 0)
  if 0 < e.2.2.2 then (a, b, c) else (a, c, b)


def IsIndexedSquareMesh2D (R₀ y_L y_R : ℝ) (Q : List (ℝ × ℝ))
    (idxTris : List (ℕ × ℕ × ℕ × ℤ)) : Prop :=
  let V := slabMeshVerts2D R₀ y_L y_R Q
  |y_L| < R₀ / 2 ∧ |y_R| < R₀ / 2 ∧
  V.Nodup ∧
  idxTris ≠ [] ∧
  (∀ e ∈ idxTris,
    e.1 < e.2.1 ∧ e.2.1 < e.2.2.1 ∧ e.2.2.1 < V.length ∧
    (e.2.2.2 = 1 ∨ e.2.2.2 = -1) ∧
    0 < det2D ((idxTri2D V e).2.1 - (idxTri2D V e).1)
              ((idxTri2D V e).2.2 - (idxTri2D V e).1)) ∧
  List.Pairwise (fun e₁ e₂ =>
    Disjoint (triInt2D (idxTri2D V e₁)) (triInt2D (idxTri2D V e₂))) idxTris ∧
  (⋃ e ∈ idxTris, triHull2D (idxTri2D V e)) = closedSquare2 R₀ ∧
  (∀ e₁ ∈ idxTris, ∀ e₂ ∈ idxTris,
    triHull2D (idxTri2D V e₁) ∩ triHull2D (idxTri2D V e₂) =
      convexHull ℝ
        (({V.getD e₁.1 (0, 0), V.getD e₁.2.1 (0, 0), V.getD e₁.2.2.1 (0, 0)} : Set (ℝ × ℝ)) ∩
         {V.getD e₂.1 (0, 0), V.getD e₂.2.1 (0, 0), V.getD e₂.2.2.1 (0, 0)})) ∧
  (∀ m : Fin Q.length, ∃ e ∈ idxTris,
    ({m.val, (m.val + 1) % Q.length} : Set ℕ) ⊆ ({e.1, e.2.1, e.2.2.1} : Set ℕ))


noncomputable def kfLayerPairList (V_dom_lo V_dom_hi V_tgt_lo V_tgt_hi : List (ℝ × ℝ))
    (idxTris : List (ℕ × ℕ × ℕ × ℤ)) (z_lo z_hi : ℝ) : List (Tet3 × Tet3) :=
  idxTris.flatMap (fun e =>
    let i := e.1; let j := e.2.1; let k := e.2.2.1; let σ := e.2.2.2
    let A₀ := liftPt2D z_lo (V_dom_lo.getD i (0, 0))
    let B₀ := liftPt2D z_lo (V_dom_lo.getD j (0, 0))
    let C₀ := liftPt2D z_lo (V_dom_lo.getD k (0, 0))
    let A₁ := liftPt2D z_hi (V_dom_hi.getD i (0, 0))
    let B₁ := liftPt2D z_hi (V_dom_hi.getD j (0, 0))
    let C₁ := liftPt2D z_hi (V_dom_hi.getD k (0, 0))
    let A₀' := liftPt2D z_lo (V_tgt_lo.getD i (0, 0))
    let B₀' := liftPt2D z_lo (V_tgt_lo.getD j (0, 0))
    let C₀' := liftPt2D z_lo (V_tgt_lo.getD k (0, 0))
    let A₁' := liftPt2D z_hi (V_tgt_hi.getD i (0, 0))
    let B₁' := liftPt2D z_hi (V_tgt_hi.getD j (0, 0))
    let C₁' := liftPt2D z_hi (V_tgt_hi.getD k (0, 0))
    if 0 < σ then
      [((A₀, B₀, C₀, C₁), (A₀', B₀', C₀', C₁')),
       ((A₀, B₀, C₁, B₁), (A₀', B₀', C₁', B₁')),
       ((A₀, A₁, B₁, C₁), (A₀', A₁', B₁', C₁'))]
    else
      [((A₀, B₀, C₁, C₀), (A₀', B₀', C₁', C₀')),
       ((A₀, B₀, B₁, C₁), (A₀', B₀', B₁', C₁')),
       ((A₀, A₁, C₁, B₁), (A₀', A₁', C₁', B₁'))])


noncomputable def coneBdryTets3D (R₀ y_L y_R z_hi : ℝ) (v_top : R3) : List Tet3 :=
  let z_top : ℝ := v_top 2 + 1
  let W_mid : R3 := BraidClosure.mkR3 (-R₀) y_L z_hi
  let E_mid : R3 := BraidClosure.mkR3 R₀ y_R z_hi
  [(v_top, BraidClosure.mkR3 (-R₀) (-R₀) z_top, BraidClosure.mkR3 R₀ (-R₀) z_top,
      BraidClosure.mkR3 R₀ R₀ z_top),
   (v_top, BraidClosure.mkR3 (-R₀) (-R₀) z_top, BraidClosure.mkR3 R₀ R₀ z_top,
      BraidClosure.mkR3 (-R₀) R₀ z_top),
   (v_top, BraidClosure.mkR3 (-R₀) (-R₀) z_hi, BraidClosure.mkR3 R₀ (-R₀) z_hi,
      BraidClosure.mkR3 R₀ (-R₀) z_top),
   (v_top, BraidClosure.mkR3 (-R₀) (-R₀) z_hi, BraidClosure.mkR3 R₀ (-R₀) z_top,
      BraidClosure.mkR3 (-R₀) (-R₀) z_top),
   (v_top, BraidClosure.mkR3 R₀ R₀ z_hi, BraidClosure.mkR3 (-R₀) R₀ z_hi,
      BraidClosure.mkR3 (-R₀) R₀ z_top),
   (v_top, BraidClosure.mkR3 R₀ R₀ z_hi, BraidClosure.mkR3 (-R₀) R₀ z_top,
      BraidClosure.mkR3 R₀ R₀ z_top),
   (v_top, BraidClosure.mkR3 (-R₀) R₀ z_hi, W_mid, BraidClosure.mkR3 (-R₀) R₀ z_top),
   (v_top, W_mid, BraidClosure.mkR3 (-R₀) (-R₀) z_hi, BraidClosure.mkR3 (-R₀) (-R₀) z_top),
   (v_top, W_mid, BraidClosure.mkR3 (-R₀) (-R₀) z_top, BraidClosure.mkR3 (-R₀) R₀ z_top),
   (v_top, BraidClosure.mkR3 R₀ (-R₀) z_hi, E_mid, BraidClosure.mkR3 R₀ (-R₀) z_top),
   (v_top, E_mid, BraidClosure.mkR3 R₀ R₀ z_hi, BraidClosure.mkR3 R₀ R₀ z_top),
   (v_top, E_mid, BraidClosure.mkR3 R₀ R₀ z_top, BraidClosure.mkR3 R₀ (-R₀) z_top)]


noncomputable def coneLayerPairList (R₀ y_L y_R : ℝ) (V_dom V_tgt : List (ℝ × ℝ))
    (idxTris : List (ℕ × ℕ × ℕ × ℤ)) (z_hi : ℝ) (v_top : R3) : List (Tet3 × Tet3) :=
  (idxTris.map (fun e =>
    let d := idxTri2D V_dom e
    let t := idxTri2D V_tgt e
    ((v_top, liftPt2D z_hi d.1, liftPt2D z_hi d.2.2, liftPt2D z_hi d.2.1),
     (v_top, liftPt2D z_hi t.1, liftPt2D z_hi t.2.2, liftPt2D z_hi t.2.1)))) ++
  (coneBdryTets3D R₀ y_L y_R z_hi v_top).map (fun cT => (cT, cT))


noncomputable def subslabFullPairList (R₀ y_L y_R : ℝ) (V₁ V₂ : List (ℝ × ℝ))
    (idxTris : List (ℕ × ℕ × ℕ × ℤ)) (t₁ t₂ z_hi : ℝ) (v_top : R3) :
    List (Tet3 × Tet3) :=
  let layer2 :=
    if @decide (t₂ < z_hi) (Classical.propDecidable _) then
      kfLayerPairList V₂ V₂ V₁ V₁ idxTris t₂ z_hi
    else []
  kfLayerPairList V₁ V₂ V₁ V₁ idxTris t₁ t₂ ++ layer2 ++
    coneLayerPairList R₀ y_L y_R V₂ V₁ idxTris z_hi v_top

def truncNhdX0 (m : ℕ) (K' : CombMan3) (f' : GridVert m → Fin K'.n) : Finset (Fin K'.n) :=
  Finset.univ.image f'


def truncNhdVertFinset (m : ℕ) (K' : CombMan3) (f' : GridVert m → Fin K'.n) :
    Finset (Finset (Fin K'.n)) :=
  let X₀ := truncNhdX0 m K' f'
  (X₀.image (fun a => ({a} : Finset (Fin K'.n)))) ∪
  (((X₀ ×ˢ (Finset.univ \ X₀)).filter (fun p =>
    decide (∃ t ∈ K'.tets, p.1 ∈ tetFinset t ∧ p.2 ∈ tetFinset t))).image
    (fun p => ({p.1, p.2} : Finset (Fin K'.n))))


def truncNhdVertCard (m : ℕ) (K' : CombMan3) (f' : GridVert m → Fin K'.n) : ℕ :=
  Fintype.card ↥(truncNhdVertFinset m K' f')


noncomputable def truncNhdVertEquiv (m : ℕ) (K' : CombMan3) (f' : GridVert m → Fin K'.n) :
    ↥(truncNhdVertFinset m K' f') ≃ Fin (truncNhdVertCard m K' f') :=
  Fintype.equivFin ↥(truncNhdVertFinset m K' f')


noncomputable def truncNhdVertSupp (m : ℕ) (K' : CombMan3) (f' : GridVert m → Fin K'.n)
    (u : Fin (truncNhdVertCard m K' f')) : Finset (Fin K'.n) :=
  ((truncNhdVertEquiv m K' f').symm u).1


noncomputable def truncNhdMkVert (m : ℕ) (K' : CombMan3) (f' : GridVert m → Fin K'.n)
    (s : Finset (Fin K'.n)) : Fin (truncNhdVertCard m K' f') :=
  if hs : s ∈ truncNhdVertFinset m K' f' then
    truncNhdVertEquiv m K' f' ⟨s, hs⟩
  else
    let u₀ : GridVert m := (⟨0, Nat.zero_lt_succ (2 * m)⟩, ⟨0, Nat.zero_lt_succ (2 * m)⟩)
    have hu₀ : ({f' u₀} : Finset (Fin K'.n)) ∈ truncNhdVertFinset m K' f' :=
      Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem f' (Finset.mem_univ u₀)))
    truncNhdVertEquiv m K' f' ⟨{f' u₀}, hu₀⟩


noncomputable def truncNhdPos (m : ℕ) (K' : CombMan3) (f' : GridVert m → Fin K'.n)
    (u : Fin (truncNhdVertCard m K' f')) : R3 :=
  let s := truncNhdVertSupp m K' f' u
  ((s.card : ℝ))⁻¹ • ∑ i ∈ s, K'.pos i


noncomputable def truncNhdOrientTet {n : ℕ} (pos : Fin n → R3)
    (q : Fin n × Fin n × Fin n × Fin n) : Fin n × Fin n × Fin n × Fin n :=
  if 0 < det3Vec (pos q.2.1 - pos q.1) (pos q.2.2.1 - pos q.1) (pos q.2.2.2 - pos q.1) then
    q
  else
    (q.1, q.2.2.1, q.2.1, q.2.2.2)


noncomputable def truncNhdTetEmit (m : ℕ) (K' : CombMan3) (f' : GridVert m → Fin K'.n)
    (t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) :
    List (Fin (truncNhdVertCard m K' f') × Fin (truncNhdVertCard m K' f') ×
      Fin (truncNhdVertCard m K' f') × Fin (truncNhdVertCard m K' f')) :=
  let X₀ := truncNhdX0 m K' f'
  let posV := truncNhdPos m K' f'
  let mk := truncNhdMkVert m K' f'
  let L_A := (List.finRange K'.n).filter (fun v => decide (v ∈ tetFinset t ∧ v ∈ X₀))
  let L_B := (List.finRange K'.n).filter (fun v => decide (v ∈ tetFinset t ∧ v ∉ X₀))
  let raw :=
    match L_A, L_B with
    | [a₀, a₁, a₂, a₃], [] =>
        [(mk {a₀}, mk {a₁}, mk {a₂}, mk {a₃})]
    | [a₀], [b₀, b₁, b₂] =>
        [(mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₀, b₂})]
    | [a₀, a₁, a₂], [b₀] =>
        let m₀ := mk {a₀, b₀}
        let m₁ := mk {a₁, b₀}
        let m₂ := mk {a₂, b₀}
        [(mk {a₀}, mk {a₁}, mk {a₂}, m₂),
         (mk {a₀}, mk {a₁}, m₁, m₂),
         (mk {a₀}, m₀, m₁, m₂)]
    | [a₀, a₁], [b₀, b₁] =>
        let m₀₀ := mk {a₀, b₀}
        let m₀₁ := mk {a₀, b₁}
        let m₁₀ := mk {a₁, b₀}
        let m₁₁ := mk {a₁, b₁}
        [(mk {a₀}, m₀₀, m₀₁, m₁₁),
         (mk {a₀}, m₀₀, m₁₀, m₁₁),
         (mk {a₀}, mk {a₁}, m₁₀, m₁₁)]
    | _, _ => []
  raw.map (truncNhdOrientTet posV)


noncomputable def truncNhdTets (m : ℕ) (K' : CombMan3) (f' : GridVert m → Fin K'.n) :
    List (Fin (truncNhdVertCard m K' f') × Fin (truncNhdVertCard m K' f') ×
      Fin (truncNhdVertCard m K' f') × Fin (truncNhdVertCard m K' f')) :=
  K'.tets.flatMap (truncNhdTetEmit m K' f')


noncomputable def truncNhdOldBdry (m : ℕ) (K' : CombMan3) (f' : GridVert m → Fin K'.n) :
    List (Finset (Fin (truncNhdVertCard m K' f'))) :=
  let nV := truncNhdVertCard m K' f'
  let tetsV := truncNhdTets m K' f'
  ((Finset.univ : Finset (Finset (Fin nV))).filter (fun fb =>
    fb.card = 3 ∧
    (tetsV.filter (fun t => decide (fb ⊆ tetFinset t))).length = 1 ∧
    fb.biUnion (truncNhdVertSupp m K' f') ∈ K'.oldBdry)).toList


noncomputable def truncNhdCombMan (m : ℕ) (K' : CombMan3) (f' : GridVert m → Fin K'.n) :
    CombMan3 where
  n := truncNhdVertCard m K' f'
  pos := truncNhdPos m K' f'
  tets := truncNhdTets m K' f'
  oldBdry := truncNhdOldBdry m K' f'


noncomputable def truncNhdInclusion (m : ℕ) (K' : CombMan3) (f' : GridVert m → Fin K'.n) :
    (Fin (truncNhdCombMan m K' f').n → ℝ) →ₗ[ℝ] (Fin K'.n → ℝ) where
  toFun := fun w i =>
    ∑ u : Fin (truncNhdCombMan m K' f').n,
      w u * (if i ∈ truncNhdVertSupp m K' f' u then
        ((truncNhdVertSupp m K' f' u).card : ℝ)⁻¹ else 0)
  map_add' := fun w₁ w₂ => by
    funext i
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' := fun r w => by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum]


noncomputable def truncNhdDiskMap (m : ℕ) (K' : CombMan3) (f' : GridVert m → Fin K'.n)
    (u : GridVert m) : Fin (truncNhdCombMan m K' f').n :=
  truncNhdMkVert m K' f' {f' u}

def prevIdx4 (i : Fin 4) : Fin 4 :=
  ⟨(i.val + 3) % 4, Nat.mod_lt _ (by decide)⟩


def lonSign4 (k : Fin 4) : ℝ × ℝ :=
  match k.val with
  | 0 => (1, 1)
  | 1 => (-1, 1)
  | 2 => (-1, -1)
  | _ => (1, -1)


noncomputable def shellVert (r : ℝ) (k j : Fin 4) : R3 :=
  let c := stdCorner2 j
  ((rotZ90)^[k.val]) (BraidClosure.mkR3 (2 + r * c.1) (2 + r * c.1) (r * c.2))


noncomputable def shellRayVal (u : R3) (k : Fin 4) : ℝ :=
  let M := max (|u 0|) (|u 1|)
  let d := lonSign4 k
  max (0 : ℝ) (min (M + d.1 * u 0) (M + d.2 * u 1)) / 2


noncomputable def shellMerMu (r : ℝ) (u : R3) (j : Fin 4) : ℝ :=
  let M := max (|u 0|) (|u 1|)
  let w₁ := M - 2
  let w₂ := u 2
  let c := stdCorner2 j
  max (0 : ℝ) (min (r + c.1 * w₁) (r + c.2 * w₂)) / (2 * r)


noncomputable def shellLambda (r : ℝ) (u : R3) (k j : Fin 4) : ℝ :=
  let km1 := prevIdx4 k
  let kp1 := nextCornerIdx k
  let jm1 := prevIdx4 j
  let jp1 := nextCornerIdx j
  let Mj   := 2 + r * (stdCorner2 j).1
  let Mjm1 := 2 + r * (stdCorner2 jm1).1
  let Mjp1 := 2 + r * (stdCorner2 jp1).1
  let loss_prev := max (0 : ℝ) (shellRayVal u km1 - Mjm1 * shellMerMu r u jm1)
  let loss_next := max (0 : ℝ) (shellRayVal u kp1 - Mjp1 * shellMerMu r u jp1)
  max (0 : ℝ) (min (shellRayVal u k) (Mj * shellMerMu r u j - loss_prev - loss_next)) / Mj


noncomputable def modelBdryRescale (r₁ r₂ : ℝ) (u : R3) : R3 :=
  ∑ k : Fin 4, ∑ j : Fin 4, shellLambda r₁ u k j • shellVert r₂ k j


abbrev ShellIdx : Type := Fin 4 × Fin 4 × Fin 2 × Fin 3


abbrev ShellVertLay : Type := (Fin 4 × Fin 4) × Fin 2


def allShellIndices : List ShellIdx :=
  (List.finRange 4).flatMap (fun k =>
    (List.finRange 4).flatMap (fun j =>
      (List.finRange 2).flatMap (fun h =>
        (List.finRange 3).map (fun m => (k, j, h, m)))))


def shellTriVerts (k j : Fin 4) (h : Fin 2) :
    (Fin 4 × Fin 4) × (Fin 4 × Fin 4) × (Fin 4 × Fin 4) :=
  let k1 := nextCornerIdx k
  let j1 := nextCornerIdx j
  if h.val = 0 then ((k, j), (k, j1), (k1, j1))
  else ((k, j), (k1, j), (k1, j1))


def shellTetVerts (idx : ShellIdx) :
    ShellVertLay × ShellVertLay × ShellVertLay × ShellVertLay :=
  let (k, j, h, m) := idx
  let (u₀, u₁, u₂) := shellTriVerts k j h
  let z0 : Fin 2 := ⟨0, by decide⟩
  let z1 : Fin 2 := ⟨1, by decide⟩
  if h.val = 0 then
    if m.val = 0 then ((u₀, z0), (u₁, z0), (u₂, z1), (u₂, z0))
    else if m.val = 1 then ((u₀, z0), (u₁, z0), (u₁, z1), (u₂, z1))
    else ((u₀, z0), (u₀, z1), (u₂, z1), (u₁, z1))
  else
    if m.val = 0 then ((u₀, z0), (u₁, z0), (u₂, z0), (u₂, z1))
    else if m.val = 1 then ((u₀, z0), (u₁, z0), (u₂, z1), (u₁, z1))
    else ((u₀, z0), (u₀, z1), (u₁, z1), (u₂, z1))


def evalShellTet (Q : ShellVertLay → R3) (idx : ShellIdx) : Tet3 :=
  let (v₀, v₁, v₂, v₃) := shellTetVerts idx
  (Q v₀, Q v₁, Q v₂, Q v₃)


noncomputable def shellTet (r_a r_b : ℝ) (idx : ShellIdx) : Tet3 :=
  evalShellTet (fun vl => shellVert (if vl.2.val = 0 then r_a else r_b) vl.1.1 vl.1.2) idx


noncomputable def shellSimplicialMap (r₁ r₂ : ℝ) (Q : ShellVertLay → R3) (x : R3) : R3 :=
  match allShellIndices.find? (fun idx =>
    @decide (x ∈ polyCellSet (tetCell (shellTet r₁ r₂ idx))) (Classical.propDecidable _)) with
  | some idx => tetAffineMap (shellTet r₁ r₂ idx) (evalShellTet Q idx) x
  | none => x


noncomputable def modelCollarBaseProj (w : R3) : R3 :=
  shellSimplicialMap (1 / 2) (5 / 8) (fun vl => shellVert (1 / 2) vl.1.1 vl.1.2) w


noncomputable def modelCollarHeight (w : R3) : ℝ :=
  4 * (plTorusDist w - 1 / 2)


noncomputable def modelCollarPrismExt (p : R3 × ℝ) : R3 :=
  let u := p.1
  let s := p.2
  u + ∑ k : Fin 4, ∑ j : Fin 4,
    let k1 := nextCornerIdx k
    let j1 := nextCornerIdx j
    let before := shellLambda (1 / 2) u k j1 + shellLambda (1 / 2) u k1 j +
      shellLambda (1 / 2) u k1 j1
    let mu1 := max (0 : ℝ) (min (2 * s - before) (shellLambda (1 / 2) u k j))
    mu1 • (shellVert (5 / 8) k j - shellVert (1 / 2) k j)

def MeistersParabolaProp : Prop :=
  ∀ (Q : List (ℝ × ℝ)), IsSimplePoly2D Q →
    ∃ (ε : ℤ) (tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
      PolyTriangulationData Q ε tris ∧
      (ε = 1 →
        ∃ (uTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (Φ : ℝ × ℝ → ℝ × ℝ),
          ParabolaHomeoData Q tris uTris Φ)


noncomputable def trapCoord (u r : ℝ) : ℝ :=
  let d : ℝ := r - 1 / 2
  max (u / 2 - d) (min u (u / 2 + d))


noncomputable def trapCoordInv (y r : ℝ) : ℝ :=
  let d : ℝ := r - 1 / 2
  min (2 * (y + d)) (max y (2 * (y - d)))


noncomputable def omega2D (qz : ℝ × ℝ) : ℝ × ℝ :=
  let ρ : ℝ := 3 / 2 + (8 / 3) * qz.2
  let t : ℝ := qz.1 - (Int.floor qz.1 : ℝ)
  if t < 1 / 4 then
    (ρ, 2 * trapCoord (-1 + 8 * t) (ρ / 2))
  else if t < 1 / 2 then
    (2 * trapCoord (3 - 8 * t) (ρ / 2), ρ)
  else if t < 3 / 4 then
    (-ρ, 2 * trapCoord (5 - 8 * t) (ρ / 2))
  else
    (2 * trapCoord (-7 + 8 * t) (ρ / 2), -ρ)


def stripSlab3 (a b : ℝ) : Set R3 :=
  {p : R3 | a ≤ p 0 ∧ p 0 ≤ b ∧ |p 1| ≤ 3 / 16 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1}


noncomputable def liftStrip2D (φ : ℝ × ℝ → ℝ × ℝ) (p : R3) : R3 :=
  let q := φ (p 0, p 1)
  BraidClosure.mkR3 q.1 q.2 (p 2)


def IsAlignedWaistBand (f_band : ℝ × ℝ → ℝ × ℝ) : Prop :=
  Set.InjOn f_band {q : ℝ × ℝ | |q.2| ≤ 5 / 32} ∧
  (∀ θ z : ℝ, |z| ≤ 5 / 32 → |(f_band (θ, z)).2| < 1 / 16) ∧
  (∀ θ z : ℝ, f_band (θ + 1, z) = ((f_band (θ, z)).1 + 1, (f_band (θ, z)).2)) ∧
  IsPiecewiseAffineMapOn
    {p : R3 | 0 ≤ p 0 ∧ p 0 ≤ 1 ∧ |p 1| ≤ 5 / 32 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1}
    (liftStrip2D f_band) ∧
  ∃ ts : List ℝ,
    3 ≤ ts.length ∧
    (∀ h0 : 0 < ts.length, ts[0]'h0 = 0) ∧
    (∀ i : ℕ, ∀ hi : i + 1 < ts.length,
      ts[i]'(Nat.lt_of_succ_lt hi) < ts[i + 1]'hi) ∧
    (∀ t ∈ ts, t < 1) ∧
    let P_lo : List (ℝ × ℝ) := ts.map (fun t => omega2D (f_band (t, -(5 / 32))))
    let P_hi : List (ℝ × ℝ) := ts.map (fun t => omega2D (f_band (t, 5 / 32)))
    IsSimplePoly2D P_lo ∧
    IsSimplePoly2D P_hi ∧
    (∀ i : Fin ts.length, ∀ α ∈ Set.Icc (0 : ℝ) 1,
      let t₀ := ts[i.val]'i.isLt
      let t₁ := if h : i.val + 1 < ts.length then ts[i.val + 1]'h else 1
      let a_lo := omega2D (f_band (t₀, -(5 / 32)))
      let b_lo := omega2D (f_band (t₁, -(5 / 32)))
      let a_hi := omega2D (f_band (t₀, 5 / 32))
      let b_hi := omega2D (f_band (t₁, 5 / 32))
      omega2D (f_band ((1 - α) * t₀ + α * t₁, -(5 / 32))) = (1 - α) • a_lo + α • b_lo ∧
      omega2D (f_band ((1 - α) * t₀ + α * t₁, 5 / 32)) = (1 - α) • a_hi + α • b_hi) ∧
    wRay P_lo (0, 0) = 1 ∧
    wRay P_hi (0, 0) = 1 ∧
    (∀ x ∈ polyEdgeSet2D P_lo, wRay P_hi x = 1) ∧
    (∀ x ∈ polyEdgeSet2D P_hi, wRay P_lo x = 0) ∧
    (∀ θ : ℝ, ∀ z ∈ Set.Ioo (-(5 / 32) : ℝ) (5 / 32),
      omega2D (f_band (θ, z)) ∉ polyEdgeSet2D P_lo ∧
      omega2D (f_band (θ, z)) ∉ polyEdgeSet2D P_hi ∧
      wRay P_lo (omega2D (f_band (θ, z))) = 0 ∧
      wRay P_hi (omega2D (f_band (θ, z))) = 1)


def IsZEquivStripPL2D (φ φ_inv : ℝ × ℝ → ℝ × ℝ) : Prop :=
  (∀ θ z : ℝ, |z| ≤ 3 / 16 → |(φ (θ, z)).2| ≤ 3 / 16) ∧
  (∀ θ z : ℝ, |z| ≤ 3 / 16 → |(φ_inv (θ, z)).2| ≤ 3 / 16) ∧
  (∀ θ z : ℝ, |z| ≤ 3 / 16 → φ_inv (φ (θ, z)) = (θ, z)) ∧
  (∀ θ z : ℝ, |z| ≤ 3 / 16 → φ (φ_inv (θ, z)) = (θ, z)) ∧
  (∀ θ z : ℝ, φ (θ + 1, z) = ((φ (θ, z)).1 + 1, (φ (θ, z)).2)) ∧
  (∀ θ z : ℝ, φ_inv (θ + 1, z) = ((φ_inv (θ, z)).1 + 1, (φ_inv (θ, z)).2)) ∧
  (∀ θ : ℝ, φ (θ, -(3 / 16)) = (θ, -(3 / 16)) ∧ φ (θ, 3 / 16) = (θ, 3 / 16)) ∧
  IsPiecewiseAffineMapOn (stripSlab3 0 1) (liftStrip2D φ) ∧
  IsPiecewiseAffineMapOn (stripSlab3 0 1) (liftStrip2D φ_inv)


def IsZEquivStripConcordant (φ _φ_inv : ℝ × ℝ → ℝ × ℝ) : Prop :=
  ∃ H H_inv : R3 → R3,
    (∀ a b : ℝ, a < b →
      IsPiecewiseAffineMapOn (stripSlab3 a b) H ∧
      IsPiecewiseAffineMapOn (stripSlab3 a b) H_inv) ∧
    (∀ p : R3, |p 1| ≤ 3 / 16 → p 2 ∈ Set.Icc (0 : ℝ) 1 →
      |(H p) 1| ≤ 3 / 16 ∧ (H p) 2 = p 2 ∧
      |(H_inv p) 1| ≤ 3 / 16 ∧ (H_inv p) 2 = p 2 ∧
      H_inv (H p) = p ∧ H (H_inv p) = p) ∧
    (∀ p : R3,
      H (p + BraidClosure.mkR3 1 0 0) = H p + BraidClosure.mkR3 1 0 0 ∧
      H_inv (p + BraidClosure.mkR3 1 0 0) = H_inv p + BraidClosure.mkR3 1 0 0) ∧
    (∀ θ : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      H (BraidClosure.mkR3 θ (-(3 / 16)) s) = BraidClosure.mkR3 θ (-(3 / 16)) s ∧
      H (BraidClosure.mkR3 θ (3 / 16) s) = BraidClosure.mkR3 θ (3 / 16) s) ∧
    (∀ θ z : ℝ, |z| ≤ 3 / 16 →
      H (BraidClosure.mkR3 θ z 0) = liftStrip2D φ (BraidClosure.mkR3 θ z 0) ∧
      H (BraidClosure.mkR3 θ z 1) = BraidClosure.mkR3 θ z 1)

def compCoreShell (V_out O_sub : Set R3) (Φ_col : R3 → R3) (r₁ r₂ : ℝ) : Set R3 :=
  {y : R3 | y ∈ V_out \ O_sub ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂}


noncomputable def compPolyLoop (P : List R3) (t : ℝ) : R3 :=
  plCurve P ((P.length : ℝ) * t)


noncomputable def compCycEdges (P : List R3) : List (R3 × R3) :=
  (List.finRange P.length).map fun i =>
    (P[i.val]'i.isLt,
     P[(i.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))


noncomputable def compRevCycEdges (P : List R3) : List (R3 × R3) :=
  (compCycEdges P).map fun e => (e.2, e.1)


def IsSurgeredSurfSplit (W_mid : Set R3) (Φ_col : R3 → R3) (r₀ r₃ : ℝ)
    (K_pre S K_rem D_pos D_neg : List AnnTri3) (P_pos P_neg : List R3) : Prop :=
  let K_surg := K_rem ++ D_pos ++ D_neg
  IsOrientedTriSurf2 K_surg ∧
  IsOrientedTriSurf2 K_rem ∧
  IsOrientedTriSurf2 D_pos ∧
  IsOrientedTriSurf2 D_neg ∧
  annNegTwoChi K_surg + 4 = annNegTwoChi K_pre ∧
  annNegTwoChi D_pos = -2 ∧
  annNegTwoChi D_neg = -2 ∧
  D_pos ≠ [] ∧
  D_neg ≠ [] ∧
  IsPreconnected (annSurfCarrier D_pos) ∧
  IsPreconnected (annSurfCarrier D_neg) ∧
  3 ≤ P_pos.length ∧ P_pos.Nodup ∧ (annBdryEdges D_pos).Perm (compCycEdges P_pos) ∧
  3 ≤ P_neg.length ∧ P_neg.Nodup ∧ (annBdryEdges D_neg).Perm (compCycEdges P_neg) ∧
  (annBdryEdges K_rem).Perm
    (annBdryEdges K_pre ++ compRevCycEdges P_pos ++ compRevCycEdges P_neg) ∧
  Disjoint (annSurfCarrier D_pos) (annSurfCarrier D_neg) ∧
  (annSurfCarrier D_pos) ∩ (annSurfCarrier K_rem) = annBdryCarrier D_pos ∧
  (annSurfCarrier D_neg) ∩ (annSurfCarrier K_rem) = annBdryCarrier D_neg ∧
  (∀ v ∈ annSurfVerts D_pos, v ∈ annSurfVerts K_rem ↔ v ∈ P_pos) ∧
  (∀ v ∈ annSurfVerts D_neg, v ∈ annSurfVerts K_rem ↔ v ∈ P_neg) ∧
  (∀ v ∈ annSurfVerts D_pos, v ∉ annSurfVerts D_neg) ∧
  (∀ C : Set R3, C.Nonempty → C ⊆ annSurfCarrier K_rem →
    IsClosed C → IsClosed (annSurfCarrier K_rem \ C) →
    (C ∩ (annBdryCarrier D_pos ∪ annBdryCarrier D_neg)).Nonempty) ∧
  (∀ C : Set R3, C ⊆ annSurfCarrier K_rem →
    IsClosed C → IsClosed (annSurfCarrier K_rem \ C) →
    Disjoint C (annBdryCarrier K_pre) → C ⊆ annSurfCarrier S) ∧
  annSurfCarrier K_surg ⊆ W_mid ∧
  annBdryCarrier K_surg = annBdryCarrier K_pre ∧
  {y : R3 | y ∈ annSurfCarrier K_surg ∧
      (plTorusDist (Φ_col y) ≤ r₀ ∨ r₃ ≤ plTorusDist (Φ_col y))} =
    {y : R3 | y ∈ annSurfCarrier K_pre ∧
      (plTorusDist (Φ_col y) ≤ r₀ ∨ r₃ ≤ plTorusDist (Φ_col y))} ∧
  (∀ y ∈ annSurfCarrier D_pos ∪ annSurfCarrier D_neg,
    r₀ < plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) < r₃) ∧
  (∀ t ∈ K_surg,
    ((∀ y ∈ annTriSet t, 57 / 128 ≤ plTorusDist (Φ_col y)) ∨
     (∀ y ∈ annTriSet t, plTorusDist (Φ_col y) ≤ 39 / 128)) → t ∈ K_pre) ∧
  ¬ IsNullhomotopicLoopIn (annSurfCarrier S) (compPolyLoop P_pos) ∧
  ¬ IsNullhomotopicLoopIn (annSurfCarrier S) (compPolyLoop P_neg)

def IsCarrierManifoldRefinement (M : Set R3) (K K' : CombMan3)
    (ι : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
    (Ψ : (Fin K.n → ℝ) → (Fin K'.n → ℝ)) : Prop :=
  IsValidCombMan3 M K' ∧
  Set.MapsTo ι K'.carrier K.carrier ∧
  Set.MapsTo Ψ K.carrier K'.carrier ∧
  (∀ w ∈ K'.carrier, Ψ (ι w) = w) ∧
  (∀ z ∈ K.carrier, ι (Ψ z) = z) ∧
  (∀ w : Fin K'.n → ℝ, K.geomMap (ι w) = K'.geomMap w) ∧
  (∀ t' ∈ K'.tets, ∃ t ∈ K.tets,
    ι '' (simplexCarrier K'.n (tetFinset t')) ⊆ simplexCarrier K.n (tetFinset t)) ∧
  (∀ w ∈ K'.carrier, ι w ∈ K.bdryCarrier ↔ w ∈ K'.bdryCarrier)


noncomputable def gridPlanes (n M_grid : ℕ) : List (Fin n → ℝ) :=
  (List.finRange n).flatMap (fun i : Fin n =>
    (List.range M_grid).map (fun k : ℕ =>
      fun j : Fin n => (if j = i then (M_grid : ℝ) else 0) - (k : ℝ)))


def IsSignDefiniteOnPlanes (K K' : CombMan3)
    (ι : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
    (planes : List (Fin K.n → ℝ)) : Prop :=
  ∀ α ∈ planes, ∀ t' ∈ K'.tets,
    (∀ w ∈ simplexCarrier K'.n (tetFinset t'), ∑ i : Fin K.n, α i * (ι w i) ≤ 0) ∨
    (∀ w ∈ simplexCarrier K'.n (tetFinset t'), 0 ≤ ∑ i : Fin K.n, α i * (ι w i))


def IsBarycentricFlagSubdiv (K₀ K₁ : CombMan3)
    (sdSimplex : Fin K₁.n → Finset (Fin K₀.n))
    (ι_sd : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin K₀.n → ℝ)) : Prop :=
  Function.Injective sdSimplex ∧
  (∀ u : Fin K₁.n, K₀.isSimplexOf (sdSimplex u)) ∧
  (∀ s : Finset (Fin K₀.n), K₀.isSimplexOf s → ∃ u : Fin K₁.n, sdSimplex u = s) ∧
  (∀ u : Fin K₁.n, ι_sd (simpBarycenter K₁.n {u}) = simpBarycenter K₀.n (sdSimplex u)) ∧
  (∀ σ : Finset (Fin K₁.n),
    K₁.isSimplexOf σ ↔
      (σ.Nonempty ∧ ∀ a ∈ σ, ∀ b ∈ σ, sdSimplex a ⊆ sdSimplex b ∨ sdSimplex b ⊆ sdSimplex a))

def vboxPtDN (c d : ℝ × ℝ) (u v : ℝ) : ℝ × ℝ :=
  (c.1 + u * d.1 - v * d.2, c.2 + u * d.2 + v * d.1)


def vboxBdrySegs (c d : ℝ × ℝ) (ρ_d ρ_n : ℝ) (aL aR : ℝ × ℝ) :
    List ((ℝ × ℝ) × (ℝ × ℝ)) :=
  let C_mm := vboxPtDN c d (-ρ_d) (-ρ_n)
  let C_pm := vboxPtDN c d ρ_d (-ρ_n)
  let C_pp := vboxPtDN c d ρ_d ρ_n
  let C_mp := vboxPtDN c d (-ρ_d) ρ_n
  [(C_mm, C_pm), (C_pm, aR), (aR, C_pp), (C_pp, C_mp), (C_mp, aL), (aL, C_mm)]


def vboxOuterRimSegs (R₀ y_L y_R : ℝ) : List ((ℝ × ℝ) × (ℝ × ℝ)) :=
  [((-R₀, -R₀), (R₀, -R₀)), ((R₀, -R₀), (R₀, y_R)), ((R₀, y_R), (R₀, R₀)),
   ((R₀, R₀), (-R₀, R₀)), ((-R₀, R₀), (-R₀, y_L)), ((-R₀, y_L), (-R₀, -R₀))]


noncomputable def vboxWall2Tris (z_lo z_hi : ℝ)
    (p_lo q_lo p_hi q_hi p_lo_t q_lo_t p_hi_t q_hi_t key_p key_q : ℝ × ℝ) :
    List ((R3 × R3 × R3) × (R3 × R3 × R3)) :=
  if @decide (LexLt2D key_p key_q) (Classical.propDecidable _) then
    [((liftPt2D z_lo p_lo, liftPt2D z_lo q_lo, liftPt2D z_hi q_hi),
      (liftPt2D z_lo p_lo_t, liftPt2D z_lo q_lo_t, liftPt2D z_hi q_hi_t)),
     ((liftPt2D z_lo p_lo, liftPt2D z_hi q_hi, liftPt2D z_hi p_hi),
      (liftPt2D z_lo p_lo_t, liftPt2D z_hi q_hi_t, liftPt2D z_hi p_hi_t))]
  else
    [((liftPt2D z_lo q_lo, liftPt2D z_lo p_lo, liftPt2D z_hi p_hi),
      (liftPt2D z_lo q_lo_t, liftPt2D z_lo p_lo_t, liftPt2D z_hi p_hi_t)),
     ((liftPt2D z_lo q_lo, liftPt2D z_hi p_hi, liftPt2D z_hi q_hi),
      (liftPt2D z_lo q_lo_t, liftPt2D z_hi p_hi_t, liftPt2D z_hi q_hi_t))]


def IsPairedTri2D (X : Set (ℝ × ℝ))
    (domTris tgtTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
    (φ φ_inv : ℝ × ℝ → ℝ × ℝ) : Prop :=
  domTris ≠ [] ∧
  domTris.length = tgtTris.length ∧
  (∀ t ∈ domTris, 0 < det2D (t.2.1 - t.1) (t.2.2 - t.1)) ∧
  (∀ u ∈ tgtTris, 0 < det2D (u.2.1 - u.1) (u.2.2 - u.1)) ∧
  List.Pairwise (fun t₁ t₂ => Disjoint (triInt2D t₁) (triInt2D t₂)) domTris ∧
  List.Pairwise (fun u₁ u₂ => Disjoint (triInt2D u₁) (triInt2D u₂)) tgtTris ∧
  (⋃ t ∈ domTris, triHull2D t) = X ∧
  (⋃ u ∈ tgtTris, triHull2D u) = X ∧
  Set.MapsTo φ X X ∧
  Set.MapsTo φ_inv X X ∧
  (∀ p ∈ X, φ_inv (φ p) = p) ∧
  (∀ q ∈ X, φ (φ_inv q) = q) ∧
  (∀ r : Fin domTris.length, ∀ hr : r.val < tgtTris.length,
    let d := domTris[r.val]'r.isLt
    let u := tgtTris[r.val]'hr
    ∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
      φ (α • d.1 + β • d.2.1 + γ • d.2.2) = α • u.1 + β • u.2.1 + γ • u.2.2 ∧
      φ_inv (α • u.1 + β • u.2.1 + γ • u.2.2) = α • d.1 + β • d.2.1 + γ • d.2.2)


def IsSlabTetBijection (R₀ z_a z_b : ℝ) (L : List (Tet3 × Tet3))
    (Φ_ref Φ_ref_inv : R3 → R3) : Prop :=
  L ≠ [] ∧
  (∀ p ∈ L, 0 < tetDet p.1 ∧ 0 < tetDet p.2) ∧
  IsPolyCellPartition (box3D R₀ z_a z_b) (L.map (fun p => tetCell p.1)) ∧
  IsPolyCellPartition (box3D R₀ z_a z_b) (L.map (fun p => tetCell p.2)) ∧
  (∀ p ∈ L, ∀ x ∈ polyCellSet (tetCell p.1), tetAffineMap p.1 p.2 x = Φ_ref x) ∧
  (∀ p ∈ L, ∀ y ∈ polyCellSet (tetCell p.2), tetAffineMap p.2 p.1 y = Φ_ref_inv y) ∧
  (∀ x ∈ box3D R₀ z_a z_b, max (|x 0|) (|x 1|) = R₀ → Φ_ref x = x ∧ Φ_ref_inv x = x)

def vertArc2D (x₀ : ℝ) : List (ℝ × ℝ) :=
  [(x₀, -1), (x₀, 1)]


noncomputable def bicollarRimLoop (V : CombMan3) (G : R3 → (Fin V.n → ℝ)) (t : ℝ) : R3 :=
  V.geomMap (G (let p := sqPerimParam 1 (8 * t); BraidClosure.mkR3 p.1 p.2 0))


noncomputable def candModelLoopLeft (γ_bdry : ℝ × ℝ → R3) (σ_ori : ℝ) (t : ℝ) : R3 :=
  if t ≤ 1 / 4 then
    γ_bdry (sqPerimParam 1 (15 / 2 + (3 / 2) * (σ_ori * (-1 + 8 * t) + 1)))
  else
    γ_bdry (sqPerimParam 1 (7 / 2 + 4 * (t - 1 / 4)))


noncomputable def candModelLoopRight (γ_bdry : ℝ × ℝ → R3) (σ_ori : ℝ) (t : ℝ) : R3 :=
  if t ≤ 1 / 2 then
    γ_bdry (sqPerimParam 1 (13 / 2 + (20 / 3) * (t + 1 / 4)))
  else if t ≤ 3 / 4 then
    γ_bdry (sqPerimParam 1 (15 / 2 + (3 / 2) * (σ_ori * (5 - 8 * t) + 1)))
  else
    γ_bdry (sqPerimParam 1 (13 / 2 + (20 / 3) * (t - 3 / 4)))


def IsOrientPreservingSq2PLHomeo (Φ Φ_inv : ℝ × ℝ → ℝ × ℝ) : Prop :=
  ContinuousOn Φ (closedSquare2 1) ∧
  ContinuousOn Φ_inv (closedSquare2 1) ∧
  Set.MapsTo Φ (closedSquare2 1) (closedSquare2 1) ∧
  Set.MapsTo Φ_inv (closedSquare2 1) (closedSquare2 1) ∧
  (∀ p ∈ closedSquare2 1, Φ_inv (Φ p) = p) ∧
  (∀ q ∈ closedSquare2 1, Φ (Φ_inv q) = q) ∧
  (∀ p ∈ closedSquare2 1, max (|(Φ p).1|) (|(Φ p).2|) = 1 ↔ max (|p.1|) (|p.2|) = 1) ∧
  (∃ domTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
    IsSquareTri2 domTris ∧
    ∀ T ∈ domTris, ∃ A : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ), Set.EqOn Φ A (triHull2D T)) ∧
  (∃ tgtTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
    IsSquareTri2 tgtTris ∧
    ∀ T ∈ tgtTris, ∃ B : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ), Set.EqOn Φ_inv B (triHull2D T)) ∧
  (∃ θ : ℝ → ℝ,
    ContinuousOn θ (Set.Icc (0 : ℝ) 1) ∧
    θ 1 = θ 0 + 1 ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, Φ (sqPerimParam 1 (8 * t)) = sqPerimParam 1 (8 * θ t))


def ImmersedDiskBicollarGeom (_M O_B : Set R3) (V : CombMan3)
    (F : R3 → (Fin V.n → ℝ))
    (cirPairs arcPairs : List (List (ℝ × ℝ) × List (ℝ × ℝ))) : Prop :=
  ContinuousOn F (closedCube3 1) ∧
  Set.MapsTo F (closedCube3 1) V.carrier ∧
  (∃ cells : List PolyCell3,
    IsPolyCellPartition (closedCube3 1) cells ∧
    ∀ H ∈ cells,
      (∃ A : R3 →ᵃ[ℝ] (Fin V.n → ℝ), Set.EqOn F A (polyCellSet H)) ∧
      (∃ t ∈ V.tets, F '' (polyCellSet H) ⊆ simplexCarrier V.n (tetFinset t))) ∧
  (∀ x ∈ closedCube3 1, F x ∈ V.bdryCarrier ↔ max (|x 0|) (|x 1|) = 1) ∧
  (∀ x ∈ closedCube3 1, max (|x 0|) (|x 1|) = 1 →
    F x ∉ V.newBdryCarrier ∧ V.geomMap (F x) ∈ O_B) ∧
  (∃ r_loc : ℝ, 0 < r_loc ∧
    (∀ x₁ ∈ closedCube3 1, ∀ x₂ ∈ closedCube3 1, ‖x₁ - x₂‖ < r_loc → F x₁ = F x₂ → x₁ = x₂) ∧
    (∀ p ∈ diskSingSet F, ∀ q ∈ closedSquare2 1, q ≠ p →
      F (mkCubePt p 0) = F (mkCubePt q 0) →
      2 * r_loc ≤ ‖mkCubePt p 0 - mkCubePt q 0‖ ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ q' ∈ closedSquare2 1, ∀ s : ℝ,
        |s| ≤ 1 → ‖mkCubePt q' s - mkCubePt q 0‖ < δ →
        ∃ x₁ ∈ closedCube3 1, ‖x₁ - mkCubePt p 0‖ < r_loc ∧ F (mkCubePt q' s) = F x₁)) ∧
  (∀ p₁ ∈ closedSquare2 1, ∀ p₂ ∈ closedSquare2 1, ∀ p₃ ∈ closedSquare2 1,
    F (mkCubePt p₁ 0) = F (mkCubePt p₂ 0) →
    F (mkCubePt p₁ 0) = F (mkCubePt p₃ 0) →
    (p₁ = p₂ ∨ p₁ = p₃ ∨ p₂ = p₃)) ∧
  (let allCurves : List (Set (ℝ × ℝ)) :=
    (cirPairs.flatMap (fun P => [polyEdgeSet2D P.1, polyEdgeSet2D P.2])) ++
    (arcPairs.flatMap (fun P => [polyArcSet2D P.1, polyArcSet2D P.2]))
   (∀ P ∈ cirPairs,
     IsSimplePoly2D P.1 ∧ P.1.Nodup ∧
     polyEdgeSet2D P.1 ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} ∧
     IsSimplePoly2D P.2 ∧ P.2.Nodup ∧
     polyEdgeSet2D P.2 ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} ∧
     (∀ p ∈ polyEdgeSet2D P.1, ∃ q ∈ polyEdgeSet2D P.2, F (mkCubePt p 0) = F (mkCubePt q 0)) ∧
     (∀ q ∈ polyEdgeSet2D P.2, ∃ p ∈ polyEdgeSet2D P.1, F (mkCubePt p 0) = F (mkCubePt q 0))) ∧
   (∀ P ∈ arcPairs,
     IsProperSimpleArc2D P.1 ∧ IsProperSimpleArc2D P.2 ∧
     (∀ p ∈ polyArcSet2D P.1, ∃ q ∈ polyArcSet2D P.2, F (mkCubePt p 0) = F (mkCubePt q 0)) ∧
     (∀ q ∈ polyArcSet2D P.2, ∃ p ∈ polyArcSet2D P.1, F (mkCubePt p 0) = F (mkCubePt q 0))) ∧
   List.Pairwise Disjoint allCurves ∧
   diskSingSet F = ⋃ S ∈ allCurves, S)

abbrev ArrSign (L : ℕ) : Type := Fin L → Fin 3


noncomputable def arrAxisVec (j : Fin 3) : R3 :=
  BraidClosure.mkR3
    (if j.val = 0 then 1 else 0)
    (if j.val = 1 then 1 else 0)
    (if j.val = 2 then 1 else 0)


noncomputable def arrGridPlanes (R_box : ℝ) (N_grid : ℕ) : List (R3 × ℝ) :=
  (List.finRange 3).flatMap (fun j =>
    (List.range (2 * N_grid + 1)).map (fun k =>
      (arrAxisVec j, -R_box + (k : ℝ) * (R_box / (N_grid : ℝ)))))


def HasCubeGridPlanes (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ) : Prop :=
  0 < R_box ∧
  1 ≤ N_grid ∧
  (∀ p ∈ planes, p.1 ≠ 0) ∧
  (∀ p ∈ arrGridPlanes R_box N_grid, p ∈ planes)


noncomputable def arrPtSign (planes : List (R3 × ℝ)) (x : R3) (i : Fin planes.length) : Fin 3 :=
  let p := planes[i.val]'i.isLt
  if inner ℝ p.1 x < p.2 then 0
  else if inner ℝ p.1 x = p.2 then 1
  else 2


def arrSignLe {L : ℕ} (τ₁ τ₂ : ArrSign L) : Prop :=
  ∀ i : Fin L, τ₁ i = τ₂ i ∨ τ₁ i = 1


def arrSignLt {L : ℕ} (τ₁ τ₂ : ArrSign L) : Prop :=
  arrSignLe τ₁ τ₂ ∧ τ₁ ≠ τ₂


def arrRelInt (planes : List (R3 × ℝ)) (R_box : ℝ) (τ : ArrSign planes.length) : Set R3 :=
  {x : R3 | x ∈ closedCube3 R_box ∧ arrPtSign planes x = τ}


def arrClosedFace (planes : List (R3 × ℝ)) (R_box : ℝ) (τ : ArrSign planes.length) : Set R3 :=
  {x : R3 | x ∈ closedCube3 R_box ∧ ∀ i : Fin planes.length,
    let p := planes[i.val]'i.isLt
    (τ i ≠ 2 → inner ℝ p.1 x ≤ p.2) ∧
    (τ i ≠ 0 → p.2 ≤ inner ℝ p.1 x)}


def arrDirSubmod (planes : List (R3 × ℝ)) (τ : ArrSign planes.length) : Submodule ℝ R3 where
  carrier := {v : R3 | ∀ i : Fin planes.length, τ i = 1 → inner ℝ (planes[i.val]'i.isLt).1 v = 0}
  add_mem' {a b} ha hb i hi := by rw [inner_add_right, ha i hi, hb i hi, add_zero]
  zero_mem' i _ := inner_zero_right _
  smul_mem' r {a} ha i hi := by rw [inner_smul_right, ha i hi, mul_zero]


noncomputable def arrRank (planes : List (R3 × ℝ)) (τ : ArrSign planes.length) : ℕ :=
  Module.finrank ℝ (arrDirSubmod planes τ)


noncomputable def arrRealizable (planes : List (R3 × ℝ)) (R_box : ℝ) :
    Finset (ArrSign planes.length) :=
  @Finset.filter _ (fun τ : ArrSign planes.length => (arrRelInt planes R_box τ).Nonempty)
    (Classical.decPred _) Finset.univ


noncomputable def arrRepPt (planes : List (R3 × ℝ)) (R_box : ℝ)
    (τ : ArrSign planes.length) : R3 :=
  @dite R3 (arrRelInt planes R_box τ).Nonempty (Classical.propDecidable _)
    (fun h => Classical.choose h) (fun _ => 0)


noncomputable def arrVerts0 (planes : List (R3 × ℝ)) (R_box : ℝ)
    (τ : ArrSign planes.length) : Finset (ArrSign planes.length) :=
  @Finset.filter _ (fun ν : ArrSign planes.length => arrRank planes ν = 0 ∧ arrSignLe ν τ)
    (Classical.decPred _) (arrRealizable planes R_box)


noncomputable def arrBary (planes : List (R3 × ℝ)) (R_box : ℝ)
    (τ : ArrSign planes.length) : R3 :=
  let V₀ := arrVerts0 planes R_box τ
  ((V₀.card : ℝ)⁻¹) • ∑ ν ∈ V₀, arrRepPt planes R_box ν


def IsArrFlag4 (planes : List (R3 × ℝ)) (R_box : ℝ)
    (chambers : Finset (ArrSign planes.length))
    (F : ArrSign planes.length × ArrSign planes.length ×
         ArrSign planes.length × ArrSign planes.length) : Prop :=
  F.1 ∈ arrRealizable planes R_box ∧
  F.2.1 ∈ arrRealizable planes R_box ∧
  F.2.2.1 ∈ arrRealizable planes R_box ∧
  F.2.2.2 ∈ chambers ∧
  arrRank planes F.1 = 0 ∧
  arrRank planes F.2.1 = 1 ∧
  arrRank planes F.2.2.1 = 2 ∧
  arrRank planes F.2.2.2 = 3 ∧
  arrSignLe F.1 F.2.1 ∧
  arrSignLe F.2.1 F.2.2.1 ∧
  arrSignLe F.2.2.1 F.2.2.2


noncomputable def arrFlags (planes : List (R3 × ℝ)) (R_box : ℝ)
    (chambers : Finset (ArrSign planes.length)) :
    Finset (ArrSign planes.length × ArrSign planes.length ×
            ArrSign planes.length × ArrSign planes.length) :=
  @Finset.filter _ (IsArrFlag4 planes R_box chambers) (Classical.decPred _) Finset.univ


noncomputable def arrActiveVerts (planes : List (R3 × ℝ)) (R_box : ℝ)
    (chambers : Finset (ArrSign planes.length)) : Finset (ArrSign planes.length) :=
  (arrFlags planes R_box chambers).biUnion (fun F => {F.1, F.2.1, F.2.2.1, F.2.2.2})


noncomputable def arrBuildCombMan3 (planes : List (R3 × ℝ)) (R_box : ℝ)
    (chambers : Finset (ArrSign planes.length)) : CombMan3 :=
  let V_act := arrActiveVerts planes R_box chambers
  let eV : ↥V_act ≃ Fin V_act.card := V_act.equivFin
  let pos : Fin V_act.card → R3 := fun v => arrBary planes R_box (eV.symm v).1
  let mkTet : {F // F ∈ arrFlags planes R_box chambers} →
      Fin V_act.card × Fin V_act.card × Fin V_act.card × Fin V_act.card := fun ⟨F, hF⟩ =>
    have h0 : F.1 ∈ V_act := Finset.mem_biUnion.mpr ⟨F, hF, by simp⟩
    have h1 : F.2.1 ∈ V_act := Finset.mem_biUnion.mpr ⟨F, hF, by simp⟩
    have h2 : F.2.2.1 ∈ V_act := Finset.mem_biUnion.mpr ⟨F, hF, by simp⟩
    have h3 : F.2.2.2 ∈ V_act := Finset.mem_biUnion.mpr ⟨F, hF, by simp⟩
    let v₀ := eV ⟨F.1, h0⟩
    let v₁ := eV ⟨F.2.1, h1⟩
    let v₂ := eV ⟨F.2.2.1, h2⟩
    let v₃ := eV ⟨F.2.2.2, h3⟩
    if @decide (0 < det3Vec (pos v₁ - pos v₀) (pos v₂ - pos v₀) (pos v₃ - pos v₀))
        (Classical.propDecidable _) then
      (v₀, v₁, v₂, v₃)
    else
      (v₀, v₂, v₁, v₃)
  let tets := (arrFlags planes R_box chambers).attach.toList.map mkTet
  let rawK : CombMan3 := { n := V_act.card, pos := pos, tets := tets, oldBdry := [] }
  let oldBdry := ((Finset.univ : Finset (Finset (Fin V_act.card))).filter
    (fun f => @decide (rawK.isBdryFace f) (Classical.propDecidable _))).toList
  { rawK with oldBdry := oldBdry }


noncomputable def arrVertOf (planes : List (R3 × ℝ)) (R_box : ℝ)
    (chambers : Finset (ArrSign planes.length))
    (v : Fin (arrBuildCombMan3 planes R_box chambers).n) : ArrSign planes.length :=
  ((arrActiveVerts planes R_box chambers).equivFin.symm v).1


def IsChamberGraphConn (planes : List (R3 × ℝ)) (R_box : ℝ)
    (chSet : Finset (ArrSign planes.length)) (σ : ArrSign planes.length) : Prop :=
  ∀ a ∈ chSet, ∀ b ∈ chSet, arrSignLe σ a → arrSignLe σ b →
    Relation.ReflTransGen (fun x y =>
      x ∈ chSet ∧ y ∈ chSet ∧
      ∃ τ₂ ∈ arrRealizable planes R_box,
        arrRank planes τ₂ = 2 ∧ arrSignLe σ τ₂ ∧ arrSignLe τ₂ x ∧ arrSignLe τ₂ y) a b


def ArrPosetDiamondAndCarrierSpec (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ) : Prop :=
  (∀ τ : ArrSign planes.length, arrSignLe τ τ) ∧
  (∀ τ₁ τ₂ τ₃ : ArrSign planes.length, arrSignLe τ₁ τ₂ → arrSignLe τ₂ τ₃ → arrSignLe τ₁ τ₃) ∧
  (∀ τ₁ τ₂ : ArrSign planes.length, arrSignLe τ₁ τ₂ → arrSignLe τ₂ τ₁ → τ₁ = τ₂) ∧
  (∀ x ∈ closedCube3 R_box,
    arrPtSign planes x ∈ arrRealizable planes R_box ∧
    x ∈ arrRelInt planes R_box (arrPtSign planes x)) ∧
  (∀ τ ∈ arrRealizable planes R_box, ∀ x ∈ closedCube3 R_box,
    x ∈ arrClosedFace planes R_box τ ↔ arrSignLe (arrPtSign planes x) τ) ∧
  (∀ τ₁ ∈ arrRealizable planes R_box, ∀ τ₂ ∈ arrRealizable planes R_box,
    arrClosedFace planes R_box τ₁ ⊆ arrClosedFace planes R_box τ₂ ↔ arrSignLe τ₁ τ₂) ∧
  (∀ τ ∈ arrRealizable planes R_box,
    arrRank planes τ ≤ 3 ∧
    IsCompact (arrClosedFace planes R_box τ) ∧
    Convex ℝ (arrClosedFace planes R_box τ) ∧
    Convex ℝ (arrRelInt planes R_box τ)) ∧
  (∀ σ ∈ arrRealizable planes R_box, ∀ τ ∈ arrRealizable planes R_box,
    arrSignLt σ τ → arrRank planes σ < arrRank planes τ) ∧
  (∀ τ ∈ arrRealizable planes R_box, ∀ x ∈ arrRelInt planes R_box τ,
    ∃ ε > 0,
      (∀ y ∈ Metric.ball x ε ∩ closedCube3 R_box, arrSignLe τ (arrPtSign planes y)) ∧
      (∀ v ∈ arrDirSubmod planes τ, ‖v‖ < ε → x + v ∈ arrRelInt planes R_box τ)) ∧
  (∀ τ ∈ arrRealizable planes R_box,
    (arrVerts0 planes R_box τ).Nonempty ∧
    arrClosedFace planes R_box τ =
      convexHull ℝ ((arrRepPt planes R_box) '' (arrVerts0 planes R_box τ : Set (ArrSign planes.length))) ∧
    arrBary planes R_box τ ∈ arrRelInt planes R_box τ ∧
    arrClosedFace planes R_box τ = closure (arrRelInt planes R_box τ)) ∧
  (∀ τ ∈ arrRealizable planes R_box, arrRank planes τ = 0 →
    arrRelInt planes R_box τ = {arrBary planes R_box τ} ∧
    arrClosedFace planes R_box τ = {arrBary planes R_box τ}) ∧
  (∀ τ ∈ arrRealizable planes R_box, arrRank planes τ = 3 →
    (∀ i : Fin planes.length, τ i ≠ 1) ∧
    IsOpen (arrRelInt planes R_box τ) ∧
    arrRelInt planes R_box τ = interior (arrClosedFace planes R_box τ) ∧
    arrRelInt planes R_box τ ⊆ openCube3 R_box) ∧
  (∀ σ ∈ arrRealizable planes R_box, ∀ τ ∈ arrRealizable planes R_box,
    arrSignLe σ τ → arrBary planes R_box σ ∈ openCube3 R_box →
    arrBary planes R_box τ ∈ openCube3 R_box) ∧
  (∀ τ ∈ arrRealizable planes R_box,
    ∀ x ∈ arrClosedFace planes R_box τ, ∀ y ∈ arrClosedFace planes R_box τ,
      ‖x - y‖ < 2 * (R_box / (N_grid : ℝ))) ∧
  (∀ τ ∈ arrRealizable planes R_box, 0 < arrRank planes τ →
    ∃ σ ∈ arrRealizable planes R_box, arrSignLt σ τ ∧ arrRank planes σ + 1 = arrRank planes τ) ∧
  (∀ σ ∈ arrRealizable planes R_box, ∀ τ ∈ arrRealizable planes R_box,
    arrSignLt σ τ → arrRank planes σ + 1 < arrRank planes τ →
    ∃ τ' ∈ arrRealizable planes R_box,
      arrSignLe σ τ' ∧ arrSignLt τ' τ ∧ arrRank planes τ' + 1 = arrRank planes τ) ∧
  (∀ τ₁ ∈ arrRealizable planes R_box, arrRank planes τ₁ = 1 →
    (arrVerts0 planes R_box τ₁).card = 2) ∧
  (∀ τ₀ ∈ arrRealizable planes R_box, ∀ τ₂ ∈ arrRealizable planes R_box,
    arrRank planes τ₀ = 0 → arrRank planes τ₂ = 2 → arrSignLe τ₀ τ₂ →
    (@Finset.filter _ (fun τ₁ : ArrSign planes.length =>
      arrRank planes τ₁ = 1 ∧ arrSignLe τ₀ τ₁ ∧ arrSignLe τ₁ τ₂)
      (Classical.decPred _) (arrRealizable planes R_box)).card = 2) ∧
  (∀ τ₁ ∈ arrRealizable planes R_box, ∀ τ₃ ∈ arrRealizable planes R_box,
    arrRank planes τ₁ = 1 → arrRank planes τ₃ = 3 → arrSignLe τ₁ τ₃ →
    (@Finset.filter _ (fun τ₂ : ArrSign planes.length =>
      arrRank planes τ₂ = 2 ∧ arrSignLe τ₁ τ₂ ∧ arrSignLe τ₂ τ₃)
      (Classical.decPred _) (arrRealizable planes R_box)).card = 2) ∧
  (∀ τ₂ ∈ arrRealizable planes R_box,
    arrRank planes τ₂ = 2 → arrBary planes R_box τ₂ ∈ openCube3 R_box →
    (@Finset.filter _ (fun τ₃ : ArrSign planes.length =>
      arrRank planes τ₃ = 3 ∧ arrSignLe τ₂ τ₃)
      (Classical.decPred _) (arrRealizable planes R_box)).card = 2) ∧
  (∀ chambers : Finset (ArrSign planes.length),
    chambers.Nonempty →
    (∀ τ ∈ chambers, τ ∈ arrRealizable planes R_box ∧ arrRank planes τ = 3) →
    let K := arrBuildCombMan3 planes R_box chambers
    (∀ σ : ArrSign planes.length,
      σ ∈ arrActiveVerts planes R_box chambers ↔
        (σ ∈ arrRealizable planes R_box ∧ ∃ τ₃ ∈ chambers, arrSignLe σ τ₃)) ∧
    Function.Injective (arrVertOf planes R_box chambers) ∧
    Finset.univ.image (arrVertOf planes R_box chambers) = arrActiveVerts planes R_box chambers ∧
    (∀ v : Fin K.n, arrVertOf planes R_box chambers v ∈ arrActiveVerts planes R_box chambers ∧
      K.pos v = arrBary planes R_box (arrVertOf planes R_box chambers v)) ∧
    K.tets ≠ [] ∧
    (K.tets.map tetFinset).Nodup ∧
    (∀ v : Fin K.n, ∃ t ∈ K.tets, v ∈ tetFinset t) ∧
    (∀ t ∈ K.tets,
      0 < det3Vec (K.pos t.2.1 - K.pos t.1)
        (K.pos t.2.2.1 - K.pos t.1) (K.pos t.2.2.2 - K.pos t.1)) ∧
    Set.InjOn K.geomMap K.carrier ∧
    K.geomMap '' K.carrier = (⋃ τ ∈ chambers, arrClosedFace planes R_box τ) ∧
    K.newBdryCarrier = ∅ ∧
    (∀ f : Finset (Fin K.n), f ∈ K.oldBdry ↔ K.isBdryFace f) ∧
    (∀ s : Finset (Fin K.n),
      s ∈ K.tets.map tetFinset ↔
        (s.card = 4 ∧ ∃ F ∈ arrFlags planes R_box chambers,
          s.image (arrVertOf planes R_box chambers) = {F.1, F.2.1, F.2.2.1, F.2.2.2})) ∧
    (∀ τ₂ ∈ arrActiveVerts planes R_box chambers, arrRank planes τ₂ = 2 →
      arrClosedFace planes R_box τ₂ =
        {x : R3 | ∃ f : Finset (Fin K.n), f.card = 3 ∧
          (∃ τ₀ ∈ arrActiveVerts planes R_box chambers,
           ∃ τ₁ ∈ arrActiveVerts planes R_box chambers,
            arrRank planes τ₀ = 0 ∧ arrRank planes τ₁ = 1 ∧
            arrSignLe τ₀ τ₁ ∧ arrSignLe τ₁ τ₂ ∧
            f.image (arrVertOf planes R_box chambers) = {τ₀, τ₁, τ₂}) ∧
          x ∈ K.geomMap '' (simplexCarrier K.n f)}))


def ArrPolytopeAndCentralEulerSpec (planes : List (R3 × ℝ)) (R_box : ℝ) : Prop :=
  (∀ τ₃ ∈ arrRealizable planes R_box, arrRank planes τ₃ = 3 →
    let V₀ := @Finset.filter _ (fun σ : ArrSign planes.length => arrRank planes σ = 0 ∧ arrSignLe σ τ₃)
      (Classical.decPred _) (arrRealizable planes R_box)
    let E₁ := @Finset.filter _ (fun σ : ArrSign planes.length => arrRank planes σ = 1 ∧ arrSignLe σ τ₃)
      (Classical.decPred _) (arrRealizable planes R_box)
    let F₂ := @Finset.filter _ (fun σ : ArrSign planes.length => arrRank planes σ = 2 ∧ arrSignLe σ τ₃)
      (Classical.decPred _) (arrRealizable planes R_box)
    (V₀.card : ℤ) - (E₁.card : ℤ) + (F₂.card : ℤ) = 2 ∧
    (∀ u ∈ V₀, ∀ v ∈ V₀,
      Relation.ReflTransGen (fun a b =>
        a ∈ V₀ ∧ b ∈ V₀ ∧ ∃ e ∈ E₁, arrSignLe a e ∧ arrSignLe b e) u v) ∧
    (∀ τ₀ ∈ V₀, ∀ e₁ ∈ E₁, ∀ e₂ ∈ E₁, arrSignLe τ₀ e₁ → arrSignLe τ₀ e₂ →
      Relation.ReflTransGen (fun a b =>
        a ∈ E₁ ∧ b ∈ E₁ ∧ arrSignLe τ₀ a ∧ arrSignLe τ₀ b ∧
        ∃ f ∈ F₂, arrSignLe a f ∧ arrSignLe b f) e₁ e₂)) ∧
  (∀ τ₂ ∈ arrRealizable planes R_box, arrRank planes τ₂ = 2 →
    let V₀ := @Finset.filter _ (fun σ : ArrSign planes.length => arrRank planes σ = 0 ∧ arrSignLe σ τ₂)
      (Classical.decPred _) (arrRealizable planes R_box)
    let E₁ := @Finset.filter _ (fun σ : ArrSign planes.length => arrRank planes σ = 1 ∧ arrSignLe σ τ₂)
      (Classical.decPred _) (arrRealizable planes R_box)
    V₀.card = E₁.card ∧
    (∀ u ∈ V₀, ∀ v ∈ V₀,
      Relation.ReflTransGen (fun a b =>
        a ∈ V₀ ∧ b ∈ V₀ ∧ ∃ e ∈ E₁, arrSignLe a e ∧ arrSignLe b e) u v)) ∧
  (∀ τ₀ ∈ arrRealizable planes R_box,
    arrRank planes τ₀ = 0 → arrBary planes R_box τ₀ ∈ openCube3 R_box →
    let R := @Finset.filter _ (fun σ : ArrSign planes.length => arrRank planes σ = 1 ∧ arrSignLe τ₀ σ)
      (Classical.decPred _) (arrRealizable planes R_box)
    let S := @Finset.filter _ (fun σ : ArrSign planes.length => arrRank planes σ = 2 ∧ arrSignLe τ₀ σ)
      (Classical.decPred _) (arrRealizable planes R_box)
    let C := @Finset.filter _ (fun σ : ArrSign planes.length => arrRank planes σ = 3 ∧ arrSignLe τ₀ σ)
      (Classical.decPred _) (arrRealizable planes R_box)
    (R.card : ℤ) - (S.card : ℤ) + (C.card : ℤ) = 2)


def ArrManifoldChamberSplitSpec (M₀ : Set R3) (planes : List (R3 × ℝ)) (R_box : ℝ)
    (chambers_in chambers_out : Finset (ArrSign planes.length)) : Prop :=
  let chambers_box := @Finset.filter _ (fun τ : ArrSign planes.length => arrRank planes τ = 3)
    (Classical.decPred _) (arrRealizable planes R_box)
  chambers_in.Nonempty ∧
  Disjoint chambers_in chambers_out ∧
  chambers_in ∪ chambers_out = chambers_box ∧
  M₀ = (⋃ τ ∈ chambers_in, arrClosedFace planes R_box τ) ∧
  closedCube3 R_box \ interior M₀ = (⋃ τ ∈ chambers_out, arrClosedFace planes R_box τ) ∧
  (∀ τ ∈ chambers_in, arrClosedFace planes R_box τ ⊆ openCube3 R_box) ∧
  (∀ σ ∈ arrRealizable planes R_box,
    arrRank planes σ ≤ 2 → arrBary planes R_box σ ∈ openCube3 R_box →
    (∃ τ₃ ∈ chambers_box, arrSignLe σ τ₃) ∧
    IsChamberGraphConn planes R_box chambers_box σ) ∧
  (∀ σ ∈ arrActiveVerts planes R_box chambers_in, arrRank planes σ ≤ 2 →
    (arrBary planes R_box σ ∈ interior M₀ →
      ∀ τ₃ ∈ chambers_box, arrSignLe σ τ₃ → τ₃ ∈ chambers_in) ∧
    (arrBary planes R_box σ ∈ M₀ \ interior M₀ →
      (∃ τ₃ ∈ chambers_in, arrSignLe σ τ₃) ∧
      (∃ τ₃ ∈ chambers_out, arrSignLe σ τ₃) ∧
      (arrRank planes σ ≤ 1 →
        IsChamberGraphConn planes R_box chambers_in σ ∧
        IsChamberGraphConn planes R_box chambers_out σ)))

noncomputable def coneTetEval (n : ℕ) (u : Fin n) (O_u : R3) (F : R3 × R3 × R3)
    (Ψ : R3 → (Fin n → ℝ)) (x : R3) : Fin n → ℝ :=
  let T : Tet3 := (O_u, F.1, F.2.1, F.2.2)
  tetBary0 T x • simpBarycenter n {u} +
  tetBary1 T x • Ψ F.1 +
  tetBary2 T x • Ψ F.2.1 +
  tetBary3 T x • Ψ F.2.2


def bicollarCupTriples (n : ℕ) (DVerts : Finset (Fin n))
    (cupTris : Fin n → Bool → List (R3 × R3 × R3)) :
    List (Fin n × Bool × (R3 × R3 × R3)) :=
  ((List.finRange n).filter (fun u => decide (u ∈ DVerts))).flatMap (fun u =>
    [true, false].flatMap (fun b =>
      (cupTris u b).map (fun F => (u, b, F))))


noncomputable def bicollarConeCells (n : ℕ) (DVerts : Finset (Fin n))
    (qPos : Fin n → ℝ × ℝ) (cupTris : Fin n → Bool → List (R3 × R3 × R3)) :
    List PolyCell3 :=
  (bicollarCupTriples n DVerts cupTris).map (fun item =>
    let u := item.1
    let F := item.2.2
    let O_u := BraidClosure.mkR3 (qPos u).1 (qPos u).2 0
    tetCell (O_u, F.1, F.2.1, F.2.2))


noncomputable def evalConeTriples (n : ℕ) (qPos : Fin n → ℝ × ℝ)
    (Ψ_cup : Fin n → Bool → R3 → (Fin n → ℝ)) :
    List (Fin n × Bool × (R3 × R3 × R3)) → R3 → (Fin n → ℝ)
  | [], _ => 0
  | (u, b, F) :: rest, x =>
      let O_u := BraidClosure.mkR3 (qPos u).1 (qPos u).2 0
      @ite _ (x ∈ polyCellSet (tetCell (O_u, F.1, F.2.1, F.2.2)))
        (Classical.propDecidable _)
        (coneTetEval n u O_u F (Ψ_cup u b) x)
        (evalConeTriples n qPos Ψ_cup rest x)

def IsValidDeckInvolutionData (d₀ : ℝ) (D_til : Set R3) (Θ : R3 → R3)
    (deckPieces : List (PolyCell3 × (R3 →ᵃ[ℝ] R3))) : Prop :=
  0 < d₀ ∧ d₀ < 1 / 2 ∧
  IsCompact D_til ∧
  D_til ⊆ closedCube3 1 ∧
  D_til = {x : R3 | ∃ P ∈ deckPieces, x ∈ polyCellSet P.1} ∧
  (∀ P ∈ deckPieces,
    polyCellSet P.1 ⊆ closedCube3 1 ∧
    Function.Bijective P.2 ∧
    Set.EqOn Θ P.2 (polyCellSet P.1)) ∧
  ContinuousOn Θ D_til ∧
  Set.MapsTo Θ D_til D_til ∧
  (∀ x ∈ D_til, Θ (Θ x) = x ∧ ∃ i : Fin 3, d₀ ≤ |Θ x i - x i|) ∧
  (∀ x ∈ D_til, max (|Θ x 0|) (|Θ x 1|) = 1 ↔ max (|x 0|) (|x 1|) = 1) ∧
  (∀ y₁ ∈ D_til, |y₁ 2| < 1 → |Θ y₁ 2| < 1 → ∀ r : ℝ, 0 < r →
    ∃ δ : ℝ, 0 < δ ∧ ∀ y' ∈ closedCube3 1,
      ‖y' - Θ y₁‖ < δ → y' ∈ D_til ∧ ‖Θ y' - y₁‖ < r)


def IsPerturbedBicollarDisk (_d₀ : ℝ) (D_til : Set R3) (Θ : R3 → R3)
    (planes_til : List (R3 × ℝ))
    (tris₀ : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
    (Ψ : R3 → R3)
    (rawCirs rawArcs : List (List (ℝ × ℝ))) : Prop :=
  IsSquareTri2 tris₀ ∧
  ContinuousOn Ψ (closedCube3 1) ∧
  Set.MapsTo Ψ (closedCube3 1) {y : R3 | y ∈ closedCube3 1 ∧ |y 2| ≤ 1 / 2} ∧
  (∀ T ∈ tris₀, ∃ A_T : R3 →ᵃ[ℝ] R3,
    Function.Bijective A_T ∧
    Set.EqOn Ψ A_T {x : R3 | (x 0, x 1) ∈ triHull2D T ∧ |x 2| ≤ 1}) ∧
  (∃ c_lip : ℝ, 0 < c_lip ∧
    ∀ x₁ ∈ closedCube3 1, ∀ x₂ ∈ closedCube3 1,
      c_lip * ‖x₁ - x₂‖ ≤ ‖Ψ x₁ - Ψ x₂‖) ∧
  (∀ x ∈ closedCube3 1,
    (x 0 = 1 → Ψ x 0 = 1) ∧ (x 0 = -1 → Ψ x 0 = -1) ∧
    (x 1 = 1 → Ψ x 1 = 1) ∧ (x 1 = -1 → Ψ x 1 = -1) ∧
    (max (|Ψ x 0|) (|Ψ x 1|) = 1 ↔ max (|x 0|) (|x 1|) = 1)) ∧
  (∃ ε_slab : ℝ, 0 < ε_slab ∧
    (∀ p ∈ closedSquare2 1, |Ψ (mkCubePt p 0) 2| < ε_slab / 2) ∧
    {y : R3 | y ∈ closedCube3 1 ∧ |y 2| ≤ ε_slab} ⊆ Ψ '' closedCube3 1) ∧
  (∀ C ∈ rawCirs,
    IsSimplePoly2D C ∧ C.Nodup ∧
    polyEdgeSet2D C ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1}) ∧
  (∀ A ∈ rawArcs, IsProperSimpleArc2D A) ∧
  List.Pairwise Disjoint ((rawCirs.map polyEdgeSet2D) ++ (rawArcs.map polyArcSet2D)) ∧
  {p : ℝ × ℝ | p ∈ closedSquare2 1 ∧
    ∃ q ∈ closedSquare2 1, q ≠ p ∧
      Ψ (mkCubePt p 0) ∈ D_til ∧ Θ (Ψ (mkCubePt p 0)) = Ψ (mkCubePt q 0)} =
    (⋃ C ∈ rawCirs, polyEdgeSet2D C) ∪ (⋃ A ∈ rawArcs, polyArcSet2D A) ∧
  (∀ C ∈ rawCirs, ∀ i : Fin C.length,
    (∃ T ∈ tris₀, ∀ α ∈ Set.Ioo (0 : ℝ) 1,
      (1 - α) • (C[i.val]'i.isLt) +
        α • (C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ∈
        interior (triHull2D T)) ∧
    (∀ p ∈ planes_til, p.1 ≠ 0 →
      ¬ ∀ α ∈ Set.Ioo (0 : ℝ) 1,
        let q := (1 - α) • (C[i.val]'i.isLt) +
          α • (C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
        inner ℝ p.1 (Ψ (mkCubePt q 0)) = p.2))

def IsSurfUndirEdge (S : List AnnTri3) (e : R3 × R3) : Prop :=
  e ∈ annDirEdges S ∨ (e.2, e.1) ∈ annDirEdges S


def IsSurfClosedWalk (S : List AnnTri3) (W : List (R3 × R3)) : Prop :=
  ∃ hne : W ≠ [],
    (∀ e ∈ W, IsSurfUndirEdge S e) ∧
    (∀ i : ℕ, (hi : i + 1 < W.length) →
      (W[i]'(Nat.lt_of_succ_lt hi)).2 = (W[i + 1]'hi).1) ∧
    (W[W.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one)).2 =
      (W[0]'(List.length_pos_of_ne_nil hne)).1


noncomputable def pairChain1 (a b : R3) : R3 × R3 → ℚ :=
  letI : DecidableEq (R3 × R3) := Classical.decEq (R3 × R3)
  fun p => (if p = (a, b) then (1 : ℚ) else 0) - (if p = (b, a) then (1 : ℚ) else 0)


noncomputable def walkChain1 (W : List (R3 × R3)) : R3 × R3 → ℚ :=
  (W.map fun e => pairChain1 e.1 e.2).sum


noncomputable def triBdry1 (t : AnnTri3) : R3 × R3 → ℚ :=
  pairChain1 t.1 t.2.1 + pairChain1 t.2.1 t.2.2 + pairChain1 t.2.2 t.1


def IsSurfBoundary1 (S : List AnnTri3) (c : R3 × R3 → ℚ) : Prop :=
  c ∈ Submodule.span ℚ {b : R3 × R3 → ℚ | ∃ t ∈ S, b = triBdry1 t}


noncomputable def walkLoop (W : List (R3 × R3)) (t : ℝ) : R3 :=
  if hW : W = [] then 0
  else
    let L : ℕ := W.length
    let s : ℝ := max 0 (min 1 t) * (L : ℝ)
    let r : ℕ := min (L - 1) (Int.floor s).toNat
    let hr : r < L := Nat.lt_of_le_of_lt (min_le_left _ _)
      (Nat.sub_lt (List.length_pos_of_ne_nil hW) Nat.zero_lt_one)
    let α : ℝ := s - (r : ℝ)
    (1 - α) • (W[r]'hr).1 + α • (W[r]'hr).2

def pcut_GlobalPALatticeSpec : Prop :=
  (∀ (w : R3) (c : ℝ), IsGlobalPA (fun x => inner ℝ w x + c)) ∧
  (∀ (a : ℝ) (f : R3 → ℝ), IsGlobalPA f → IsGlobalPA (fun x => a * f x)) ∧
  (∀ f g : R3 → ℝ, IsGlobalPA f → IsGlobalPA g →
    IsGlobalPA (fun x => f x + g x) ∧
    IsGlobalPA (fun x => f x - g x) ∧
    IsGlobalPA (fun x => max (f x) (g x)) ∧
    IsGlobalPA (fun x => min (f x) (g x))) ∧
  (∀ (X : Set R3) (cells_X : List PolyCell3) (f₀ f₁ f₂ : R3 → ℝ),
    IsPolyCellPartition X cells_X →
    IsGlobalPA f₀ → IsGlobalPA f₁ → IsGlobalPA f₂ →
    IsPiecewiseAffineMapOn X (fun x => BraidClosure.mkR3 (f₀ x) (f₁ x) (f₂ x)))

def sdDiskVerts (n : ℕ) (tris_D : List (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Finset (Fin n))).filter
    (fun σ => σ.Nonempty ∧ ∃ f ∈ tris_D, σ ⊆ f)


def sdBdryVerts (n : ℕ) (tris_D : List (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Finset (Fin n))).filter
    (fun σ => σ.Nonempty ∧ ∃ e ∈ surf2BdryEdges n tris_D, σ ⊆ e)


def sdIntVerts (n : ℕ) (tris_D : List (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  sdDiskVerts n tris_D \ sdBdryVerts n tris_D


def combSimplices (K : CombMan3) : Finset (Finset (Fin K.n)) :=
  (Finset.univ : Finset (Finset (Fin K.n))).filter
    (fun σ => σ.Nonempty ∧ ∃ t ∈ K.tets, σ ⊆ tetFinset t)


def sdMidpointFinset (K : CombMan3) (tris_D : List (Finset (Fin K.n))) :
    Finset (Finset (Fin K.n) × Finset (Fin K.n)) :=
  ((sdIntVerts K.n tris_D) ×ˢ (combSimplices K \ sdIntVerts K.n tris_D)).filter
    (fun p => p.1 ⊂ p.2 ∨ p.2 ⊂ p.1)


noncomputable def sliceN (K : CombMan3) (tris_D : List (Finset (Fin K.n))) : ℕ :=
  (sdMidpointFinset K tris_D).card


noncomputable def sliceEquiv (K : CombMan3) (tris_D : List (Finset (Fin K.n))) :
    ↥(sdMidpointFinset K tris_D) ≃ Fin (sliceN K tris_D) :=
  Fintype.equivFinOfCardEq (Fintype.card_coe (sdMidpointFinset K tris_D))


noncomputable def slicePairOpt (K : CombMan3) (tris_D : List (Finset (Fin K.n)))
    (a b : Finset (Fin K.n)) : Option (Fin (sliceN K tris_D)) :=
  if h : (a, b) ∈ sdMidpointFinset K tris_D then
    some (sliceEquiv K tris_D ⟨(a, b), h⟩)
  else none


noncomputable def sliceTriOpt (K : CombMan3) (tris_D : List (Finset (Fin K.n)))
    (p₁ p₂ p₃ : Finset (Fin K.n) × Finset (Fin K.n)) :
    List (Finset (Fin (sliceN K tris_D))) :=
  match slicePairOpt K tris_D p₁.1 p₁.2,
        slicePairOpt K tris_D p₂.1 p₂.2,
        slicePairOpt K tris_D p₃.1 p₃.2 with
  | some j₁, some j₂, some j₃ => [{j₁, j₂, j₃}]
  | _, _, _ => []


def sliceFlagsFinset (K : CombMan3) :
    Finset (Finset (Fin K.n) × Finset (Fin K.n) × Finset (Fin K.n) × Finset (Fin K.n)) :=
  Finset.univ.filter (fun fl =>
    fl.1.Nonempty ∧
    fl.1 ⊂ fl.2.1 ∧ fl.2.1 ⊂ fl.2.2.1 ∧ fl.2.2.1 ⊂ fl.2.2.2 ∧
    fl.2.2.2 ∈ K.tets.map tetFinset)


noncomputable def sliceTris (K : CombMan3) (tris_D : List (Finset (Fin K.n))) :
    List (Finset (Fin (sliceN K tris_D))) :=
  ((sliceFlagsFinset K).toList).flatMap (fun fl =>
    let I₀ := sdIntVerts K.n tris_D
    let L := [fl.1, fl.2.1, fl.2.2.1, fl.2.2.2]
    let A := L.filter (fun s => decide (s ∈ I₀))
    let B := L.filter (fun s => decide (s ∉ I₀))
    match A, B with
    | [a₀], [b₀, b₁, b₂] =>
        sliceTriOpt K tris_D (a₀, b₀) (a₀, b₁) (a₀, b₂)
    | [a₀, a₁, a₂], [b₀] =>
        sliceTriOpt K tris_D (a₀, b₀) (a₁, b₀) (a₂, b₀)
    | [a₀, a₁], [b₀, b₁] =>
        sliceTriOpt K tris_D (a₀, b₀) (a₀, b₁) (a₁, b₁) ++
        sliceTriOpt K tris_D (a₀, b₀) (a₁, b₀) (a₁, b₁)
    | _, _ => [])


noncomputable def sliceVertBary (K : CombMan3) (tris_D : List (Finset (Fin K.n)))
    (j : Fin (sliceN K tris_D)) : Fin K.n → ℝ :=
  let p := ((sliceEquiv K tris_D).symm j).val
  (1 / 2 : ℝ) • (simpBarycenter K.n p.1 + simpBarycenter K.n p.2)


noncomputable def sliceIota (K : CombMan3) (tris_D : List (Finset (Fin K.n))) :
    (Fin (sliceN K tris_D) → ℝ) →ₗ[ℝ] (Fin K.n → ℝ) where
  toFun w := ∑ j : Fin (sliceN K tris_D), (w j) • sliceVertBary K tris_D j
  map_add' x y := by
    ext i
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Finset.sum_apply]
  map_smul' r x := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc,
      Finset.sum_apply, ← Finset.mul_sum]


def SliceBdryEdgesSpec (K : CombMan3) (tris_D : List (Finset (Fin K.n))) : Prop :=
  (∀ f_b : Finset (Fin K.n), K.isBdryFace f_b →
    (∃ a ∈ sdIntVerts K.n tris_D, a ⊆ f_b) → f_b ∈ tris_D) ∧
  (∀ e_S : Finset (Fin (sliceN K tris_D)),
    e_S ∈ surf2BdryEdges (sliceN K tris_D) (sliceTris K tris_D) ↔
      ∃ (σ₀ σ₁ f : Finset (Fin K.n)),
        f ∈ tris_D ∧
        σ₀ ∈ sdBdryVerts K.n tris_D ∧
        σ₀.card = 1 ∧ σ₁.card = 2 ∧
        σ₀ ⊂ σ₁ ∧ σ₁ ⊂ f ∧
        ((∃ (h₁ : (f, σ₀) ∈ sdMidpointFinset K tris_D)
            (h₂ : (f, σ₁) ∈ sdMidpointFinset K tris_D),
            σ₁ ∈ sdBdryVerts K.n tris_D ∧
            e_S = {sliceEquiv K tris_D ⟨(f, σ₀), h₁⟩,
                   sliceEquiv K tris_D ⟨(f, σ₁), h₂⟩}) ∨
         (∃ (h₁ : (σ₁, σ₀) ∈ sdMidpointFinset K tris_D)
            (h₂ : (f, σ₀) ∈ sdMidpointFinset K tris_D),
            σ₁ ∈ sdIntVerts K.n tris_D ∧
            e_S = {sliceEquiv K tris_D ⟨(σ₁, σ₀), h₁⟩,
                   sliceEquiv K tris_D ⟨(f, σ₀), h₂⟩})))


def SliceLocalDiskProps (K : CombMan3) (tris_D : List (Finset (Fin K.n))) : Prop :=
  let N_S := sliceN K tris_D
  let tris_S := sliceTris K tris_D
  tris_S ≠ [] ∧
  tris_S.Nodup ∧
  (∀ f ∈ tris_S, f.card = 3) ∧
  (∀ e ∈ surf2Edges N_S tris_S,
    (tris_S.filter (fun f => decide (e ⊆ f))).length = 1 ∨
    (tris_S.filter (fun f => decide (e ⊆ f))).length = 2) ∧
  (∀ v ∈ surf2Verts N_S tris_S,
    let lkEdges := (tris_S.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
    let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
    IsSimpleGraphConn lkVerts lkEdges ∧
    ((∃ e ∈ surf2BdryEdges N_S tris_S, v ∈ e) →
      (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
      ∀ u ∈ lkVerts,
        (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
        (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
    ((¬ ∃ e ∈ surf2BdryEdges N_S tris_S, v ∈ e) →
      ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2)) ∧
  IsSimpleGraphConn (surf2Verts N_S tris_S) tris_S

noncomputable def relSqModelPoly2D (M d_max : ℕ) : List (ℝ × ℝ) :=
  [(-(3 / 2 : ℝ), -(3 / 2 : ℝ))] ++
  (List.range (d_max - 1)).map (fun j =>
    ((3 / 2 : ℝ), -(3 / 2 : ℝ) + 3 * (j : ℝ) / ((d_max - 1 : ℕ) : ℝ))) ++
  [((3 / 2 : ℝ), (3 / 2 : ℝ))] ++
  (List.range (M - d_max - 1)).map (fun j =>
    (-(3 / 2 : ℝ), (3 / 2 : ℝ) - 3 * (j : ℝ) / ((M - d_max - 1 : ℕ) : ℝ)))


noncomputable def relSqSouthPoly2D (Q : List (ℝ × ℝ)) (d_max : ℕ) : List (ℝ × ℝ) :=
  [((-3 : ℝ), (0 : ℝ)), ((-3 : ℝ), (-3 : ℝ)), ((3 : ℝ), (-3 : ℝ)), ((3 : ℝ), (0 : ℝ))] ++
    (Q.take (d_max + 1)).reverse


noncomputable def relSqNorthPoly2D (Q : List (ℝ × ℝ)) (d_max : ℕ) : List (ℝ × ℝ) :=
  [((3 : ℝ), (0 : ℝ)), ((3 : ℝ), (3 : ℝ)), ((-3 : ℝ), (3 : ℝ)), ((-3 : ℝ), (0 : ℝ))] ++
    (match Q with | [] => [] | q₀ :: _ => (Q.drop d_max ++ [q₀]).reverse)


noncomputable def relSqRegionPoly (Q : List (ℝ × ℝ)) (d_max : ℕ) (f : Fin 3) : List (ℝ × ℝ) :=
  match f.val with
  | 0 => Q
  | 1 => relSqSouthPoly2D Q d_max
  | _ => relSqNorthPoly2D Q d_max


noncomputable def relSqSkelEdges2D (Q₁ Q₂ : List (ℝ × ℝ)) (d_max : ℕ) :
    List (((ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ))) :=
  let outerPts : List ((ℝ × ℝ) × (ℝ × ℝ)) :=
    [(((-3 : ℝ), (0 : ℝ)), ((-3 : ℝ), (-3 : ℝ))),
     (((-3 : ℝ), (-3 : ℝ)), ((3 : ℝ), (-3 : ℝ))),
     (((3 : ℝ), (-3 : ℝ)), ((3 : ℝ), (0 : ℝ))),
     (((3 : ℝ), (0 : ℝ)), ((3 : ℝ), (3 : ℝ))),
     (((3 : ℝ), (3 : ℝ)), ((-3 : ℝ), (3 : ℝ))),
     (((-3 : ℝ), (3 : ℝ)), ((-3 : ℝ), (0 : ℝ)))]
  (outerPts.map (fun e => (e, e))) ++
  (if h : 0 < Q₁.length ∧ 0 < Q₂.length ∧ d_max < Q₁.length ∧ d_max < Q₂.length then
    [((((3 : ℝ), (0 : ℝ)), Q₁[d_max]'h.2.2.1), (((3 : ℝ), (0 : ℝ)), Q₂[d_max]'h.2.2.2)),
     ((Q₁[0]'h.1, ((-3 : ℝ), (0 : ℝ))), (Q₂[0]'h.2.1, ((-3 : ℝ), (0 : ℝ))))]
   else []) ++
  (if hlen : Q₁.length = Q₂.length then
    (List.finRange Q₁.length).map (fun i =>
      let i1 := (i.val + 1) % Q₁.length
      let a₁ := Q₁[i.val]'i.isLt
      let b₁ := Q₁[i1]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
      let a₂ := Q₂[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen)
      let b₂ := Q₂[i1]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen)
      ((a₁, b₁), (a₂, b₂)))
   else [])

noncomputable def stdSimplexVert (N : ℕ) (v : Fin N) : Fin N → ℝ :=
  fun j => if j = v then 1 else 0


def tri2Verts (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {T.1, T.2.1, T.2.2}


def triDirEdges (pTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) :
    List ((ℝ × ℝ) × (ℝ × ℝ)) :=
  pTris.flatMap (fun T => [(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)])


def polyDirEdges (Q : List (ℝ × ℝ)) : List ((ℝ × ℝ) × (ℝ × ℝ)) :=
  (List.finRange Q.length).map (fun i =>
    (Q[i.val]'i.isLt,
     Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))))


def IsWeakConvexCCW (Q : List (ℝ × ℝ)) : Prop :=
  let C : Set (ℝ × ℝ) := convexHull ℝ {q : ℝ × ℝ | q ∈ Q}
  IsSimplePoly2D Q ∧
  (∀ i : Fin Q.length, ∀ p ∈ C,
    0 ≤ det2D (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) - Q[i.val]'i.isLt)
              (p - Q[i.val]'i.isLt)) ∧
  (C = {p : ℝ × ℝ | ∀ i : Fin Q.length,
    0 ≤ det2D (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) - Q[i.val]'i.isLt)
              (p - Q[i.val]'i.isLt)}) ∧
  (∃ p_int : ℝ × ℝ,
    (∀ i : Fin Q.length,
      0 < det2D (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) - Q[i.val]'i.isLt)
                (p_int - Q[i.val]'i.isLt)) ∧
    wRay Q p_int = 1)


def ConvexDiskParamData (N : ℕ) (tris : List (Finset (Fin N))) (cyc : List (Fin N))
    (Q : List (ℝ × ℝ))
    (pTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
    (Φ : ℝ × ℝ → (Fin N → ℝ)) : Prop :=
  let M : ℕ := cyc.length
  let C : Set (ℝ × ℝ) := convexHull ℝ {q : ℝ × ℝ | q ∈ Q}
  Q.length = M ∧
  (∀ T ∈ pTris, 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1)) ∧
  (∀ r s : Fin pTris.length, r ≠ s →
    tri2Verts (pTris[r.val]'r.isLt) ≠ tri2Verts (pTris[s.val]'s.isLt)) ∧
  (∀ T₁ ∈ pTris, ∀ T₂ ∈ pTris,
    triHull2D T₁ ∩ triHull2D T₂ = convexHull ℝ (tri2Verts T₁ ∩ tri2Verts T₂)) ∧
  (∀ r s : Fin pTris.length, r ≠ s →
    Disjoint (interior (triHull2D (pTris[r.val]'r.isLt)))
             (interior (triHull2D (pTris[s.val]'s.isLt)))) ∧
  C = {p : ℝ × ℝ | ∃ T ∈ pTris, p ∈ triHull2D T} ∧
  (∀ i : Fin M, ∀ hiQ : i.val < Q.length, ∀ hjQ : (i.val + 1) % M < Q.length,
    ∃ T ∈ pTris, Q[i.val]'hiQ ∈ tri2Verts T ∧ Q[(i.val + 1) % M]'hjQ ∈ tri2Verts T) ∧
  (∃ intEdges : List ((ℝ × ℝ) × (ℝ × ℝ)),
    (triDirEdges pTris).Perm
      (polyDirEdges Q ++ intEdges ++ intEdges.map Prod.swap)) ∧
  ContinuousOn Φ C ∧
  Set.InjOn Φ C ∧
  Φ '' C = surf2Carrier N tris ∧
  (∀ T ∈ pTris,
    (∃ A : (ℝ × ℝ) →ᵃ[ℝ] (Fin N → ℝ), Set.EqOn Φ A (triHull2D T)) ∧
    (∃ f ∈ tris, Φ '' (triHull2D T) ⊆ simplexCarrier N f)) ∧
  (∀ p ∈ C, Φ p ∈ surf2BdryCarrier N tris ↔ p ∈ polyEdgeSet2D Q) ∧
  (∀ i : Fin M, ∀ hiQ : i.val < Q.length, ∀ hjQ : (i.val + 1) % M < Q.length,
    ∀ α ∈ Set.Icc (0 : ℝ) 1,
      Φ ((1 - α) • (Q[i.val]'hiQ) + α • (Q[(i.val + 1) % M]'hjQ)) =
        (1 - α) • stdSimplexVert N (cyc[i.val]'i.isLt) +
        α • stdSimplexVert N (cyc[(i.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))))


def IsInteriorApexPeel (N : ℕ) (tris : List (Finset (Fin N))) (cyc : List (Fin N))
    (i : Fin cyc.length) (f₀ : Finset (Fin N)) (w : Fin N) : Prop :=
  let M : ℕ := cyc.length
  let b₀ : Fin N := cyc[i.val]'i.isLt
  let b₁ : Fin N := cyc[(i.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
  let tris' : List (Finset (Fin N)) := tris.erase f₀
  let cyc' : List (Fin N) := cyc.take (i.val + 1) ++ [w] ++ cyc.drop (i.val + 1)
  f₀ ∈ tris ∧
  w ∉ cyc ∧
  f₀ = ({b₀, b₁, w} : Finset (Fin N)) ∧
  tris'.length + 1 = tris.length ∧
  IsCombDisk2 N tris' ∧
  IsBdryCycleWalk2 N tris' cyc' ∧
  surf2Carrier N tris = surf2Carrier N tris' ∪ simplexCarrier N f₀ ∧
  surf2Carrier N tris' ∩ simplexCarrier N f₀ =
    simplexCarrier N ({b₀, w} : Finset (Fin N)) ∪
    simplexCarrier N ({w, b₁} : Finset (Fin N)) ∧
  surf2BdryEdges N tris' =
    ((surf2BdryEdges N tris).erase ({b₀, b₁} : Finset (Fin N))) ∪
      ({({b₀, w} : Finset (Fin N)), ({w, b₁} : Finset (Fin N))} : Finset (Finset (Fin N)))


def IsEarPeel (N : ℕ) (tris : List (Finset (Fin N))) (cyc : List (Fin N))
    (i : Fin cyc.length) (f₀ : Finset (Fin N)) : Prop :=
  let M : ℕ := cyc.length
  let b_prev : Fin N := cyc[(i.val + M - 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
  let b_cur : Fin N := cyc[i.val]'i.isLt
  let b_next : Fin N := cyc[(i.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
  let tris' : List (Finset (Fin N)) := tris.erase f₀
  let cyc' : List (Fin N) := cyc.take i.val ++ cyc.drop (i.val + 1)
  4 ≤ M ∧
  f₀ ∈ tris ∧
  f₀ = ({b_prev, b_cur, b_next} : Finset (Fin N)) ∧
  b_cur ∉ surf2Verts N tris' ∧
  ({b_prev, b_next} : Finset (Fin N)) ∉ surf2BdryEdges N tris ∧
  tris'.length + 1 = tris.length ∧
  IsCombDisk2 N tris' ∧
  IsBdryCycleWalk2 N tris' cyc' ∧
  surf2Carrier N tris = surf2Carrier N tris' ∪ simplexCarrier N f₀ ∧
  surf2Carrier N tris' ∩ simplexCarrier N f₀ =
    simplexCarrier N ({b_prev, b_next} : Finset (Fin N)) ∧
  surf2BdryEdges N tris' =
    (((surf2BdryEdges N tris).erase ({b_prev, b_cur} : Finset (Fin N))).erase
      ({b_cur, b_next} : Finset (Fin N))) ∪
      ({({b_prev, b_next} : Finset (Fin N))} : Finset (Finset (Fin N)))


noncomputable def squareBdryPoly (M : ℕ) : List (ℝ × ℝ) :=
  [(1, -1), (1, 1), (-1, 1), (-1, -1)] ++
    (List.range (M - 4)).map (fun r =>
      (-1 + 2 * (((r + 1 : ℕ) : ℝ) / ((M - 3 : ℕ) : ℝ)), -1))

noncomputable def jordanInt2D (Q : List (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p ∉ polyEdgeSet2D Q ∧ wRay Q p ≠ 0}


noncomputable def jordanDisk2D (Q : List (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  polyEdgeSet2D Q ∪ jordanInt2D Q


def IsLocallyInjCombBicollar (V : CombMan3) (F : R3 → (Fin V.n → ℝ)) (r_loc : ℝ) : Prop :=
  0 < r_loc ∧
  ContinuousOn F (closedCube3 1) ∧
  Set.MapsTo F (closedCube3 1) V.carrier ∧
  (∃ cells : List PolyCell3,
    IsPolyCellPartition (closedCube3 1) cells ∧
    ∀ H ∈ cells,
      (∃ A : R3 →ᵃ[ℝ] (Fin V.n → ℝ), Set.EqOn F A (polyCellSet H)) ∧
      (∃ t ∈ V.tets, F '' (polyCellSet H) ⊆ simplexCarrier V.n (tetFinset t))) ∧
  (∀ x ∈ closedCube3 1, F x ∈ V.bdryCarrier ↔ max (|x 0|) (|x 1|) = 1) ∧
  (∀ x₁ ∈ closedCube3 1, ∀ x₂ ∈ closedCube3 1, ‖x₁ - x₂‖ < r_loc → F x₁ = F x₂ → x₁ = x₂)

def lexLeR3 (p q : R3) : Prop :=
  p 0 < q 0 ∨ (p 0 = q 0 ∧ (p 1 < q 1 ∨ (p 1 = q 1 ∧ p 2 ≤ q 2)))


noncomputable def edgeRoot (w : R3) (b : ℝ) (p q : R3) : R3 :=
  if @decide (lexLeR3 p q) (Classical.propDecidable _) then
    let hp := inner ℝ w p - b
    let hq := inner ℝ w q - b
    let lam := -hp / (hq - hp)
    (1 - lam) • p + lam • q
  else
    let hp := inner ℝ w q - b
    let hq := inner ℝ w p - b
    let lam := -hp / (hq - hp)
    (1 - lam) • q + lam • p


noncomputable def cutTriByPlane (w : R3) (b : ℝ) (t : AnnTri3) : List AnnTri3 :=
  let p₀ := t.1
  let p₁ := t.2.1
  let p₂ := t.2.2
  let h : R3 → ℝ := fun x => inner ℝ w x - b
  if @decide ((0 ≤ h p₀ ∧ 0 ≤ h p₁ ∧ 0 ≤ h p₂) ∨ (h p₀ ≤ 0 ∧ h p₁ ≤ 0 ∧ h p₂ ≤ 0))
      (Classical.propDecidable _) then
    [t]
  else if @decide (h p₀ = 0) (Classical.propDecidable _) then
    let M := edgeRoot w b p₁ p₂
    [(p₀, p₁, M), (p₀, M, p₂)]
  else if @decide (h p₁ = 0) (Classical.propDecidable _) then
    let M := edgeRoot w b p₂ p₀
    [(p₁, p₂, M), (p₁, M, p₀)]
  else if @decide (h p₂ = 0) (Classical.propDecidable _) then
    let M := edgeRoot w b p₀ p₁
    [(p₂, p₀, M), (p₂, M, p₁)]
  else if @decide (h p₀ * h p₁ < 0 ∧ h p₀ * h p₂ < 0) (Classical.propDecidable _) then
    let M₁ := edgeRoot w b p₀ p₁
    let M₂ := edgeRoot w b p₀ p₂
    [(p₀, M₁, M₂), (M₁, p₁, p₂), (M₁, p₂, M₂)]
  else if @decide (h p₁ * h p₂ < 0 ∧ h p₁ * h p₀ < 0) (Classical.propDecidable _) then
    let M₁ := edgeRoot w b p₁ p₂
    let M₂ := edgeRoot w b p₁ p₀
    [(p₁, M₁, M₂), (M₁, p₂, p₀), (M₁, p₀, M₂)]
  else
    let M₁ := edgeRoot w b p₂ p₀
    let M₂ := edgeRoot w b p₂ p₁
    [(p₂, M₁, M₂), (M₁, p₀, p₁), (M₁, p₁, M₂)]


noncomputable def cutSurfByPlane (w : R3) (b : ℝ) (S : List AnnTri3) : List AnnTri3 :=
  S.flatMap (cutTriByPlane w b)


noncomputable def cutSurfByPlanes (planes : List (R3 × ℝ)) (S : List AnnTri3) : List AnnTri3 :=
  planes.foldl (fun acc p => cutSurfByPlane p.1 p.2 acc) S


noncomputable def triCentroid (t : AnnTri3) : R3 :=
  (1 / 3 : ℝ) • (t.1 + t.2.1 + t.2.2)


def planarFrame (c r₁ r₂ : ℝ) : Set R3 :=
  {u : R3 | r₁ ≤ max (|u 0 - 2|) (|u 2|) ∧ max (|u 0 - 2|) (|u 2|) ≤ r₂ ∧ u 1 = c}


def planarFrameBdry (c r : ℝ) : Set R3 :=
  {u : R3 | max (|u 0 - 2|) (|u 2|) = r ∧ u 1 = c}


def annModelZone (r₁ r₂ : ℝ) : Set R3 :=
  {u : R3 | u ∈ shellPieceAnn ∧ r₁ ≤ plTorusDist u ∧ plTorusDist u ≤ r₂ ∧ u 1 = 0}


noncomputable def sliceClamp (r_tgt c : ℝ) (u : R3) : R3 :=
  let r_safe : ℝ := max (plTorusDist u) (1 / 4)
  let lam : ℝ := r_tgt / r_safe
  BraidClosure.mkR3 (2 + lam * (u 0 - 2)) c (lam * u 2)

noncomputable def cubeNorm3 (z : R3) : ℝ :=
  max (max (|z 0|) (|z 1|)) (|z 2|)


noncomputable def cubeSphereProj (ρ : ℝ) (z : R3) : R3 :=
  (ρ / cubeNorm3 z) • z


def cubeFacePatchOpen (ρ : ℝ) (i₀ : Fin 3) (σ₀ : ℝ) (q_center : R3) (η : ℝ) : Set R3 :=
  {q : R3 | q ∈ plCubeBdry ρ ∧ q i₀ = σ₀ * ρ ∧ ∀ j : Fin 3, j ≠ i₀ → |q j - q_center j| < η}


def PuncturedCubeChartSpec : Prop :=
  ∀ (ρ : ℝ) (i₀ : Fin 3) (σ₀ : ℝ) (q_center : R3) (η : ℝ),
    0 < ρ →
    (σ₀ = 1 ∨ σ₀ = -1) →
    q_center ∈ plCubeBdry ρ →
    q_center i₀ = σ₀ * ρ →
    0 < η →
    (∀ j : Fin 3, j ≠ i₀ → |q_center j| + η < ρ) →
    ∃ (piChart : R3 → ℝ × ℝ) (piInv : ℝ × ℝ → R3) (conePlanes : List R3),
      let S_dom := plCubeBdry ρ \ cubeFacePatchOpen ρ i₀ σ₀ q_center η
      ContinuousOn piChart S_dom ∧
      ContinuousOn piInv (closedSquare2 3) ∧
      Set.MapsTo piChart S_dom (closedSquare2 3) ∧
      Set.MapsTo piInv (closedSquare2 3) S_dom ∧
      (∀ q ∈ S_dom, piInv (piChart q) = q) ∧
      (∀ p ∈ closedSquare2 3, piChart (piInv p) = p) ∧
      (∀ v₁ v₂ v₃ : R3,
        let H := convexHull ℝ ({v₁, v₂, v₃} : Set R3)
        (∀ v ∈ H, 0 < cubeNorm3 v ∧ cubeSphereProj ρ v ∈ S_dom) →
        (∀ n ∈ conePlanes, (∀ v ∈ H, inner ℝ n v ≤ 0) ∨ (∀ v ∈ H, 0 ≤ inner ℝ n v)) →
        let p₁ := piChart (cubeSphereProj ρ v₁)
        let p₂ := piChart (cubeSphereProj ρ v₂)
        let p₃ := piChart (cubeSphereProj ρ v₃)
        (piChart '' (cubeSphereProj ρ '' H) = triHull2D (p₁, p₂, p₃)) ∧
        (∀ α₁ α₂ α₃ : ℝ, 0 ≤ α₁ → 0 ≤ α₂ → 0 ≤ α₃ → α₁ + α₂ + α₃ = 1 →
          let q₁ := cubeSphereProj ρ v₁
          let q₂ := cubeSphereProj ρ v₂
          let q₃ := cubeSphereProj ρ v₃
          α₁ • q₁ + α₂ • q₂ + α₃ • q₃ ∈ S_dom ∧
          piChart (α₁ • q₁ + α₂ • q₂ + α₃ • q₃) = α₁ • p₁ + α₂ • p₂ + α₃ • p₃) ∧
        (0 < det3Vec v₁ v₂ v₃ → 0 < det2D (p₂ - p₁) (p₃ - p₁)) ∧
        (det3Vec v₁ v₂ v₃ < 0 → det2D (p₂ - p₁) (p₃ - p₁) < 0))


def dualWall3D {n : ℕ} (qPos : Fin n → ℝ × ℝ)
    (dTris : List (Fin n × Fin n × Fin n)) (u : Fin n) (posSide : Bool) : Set R3 :=
  {x : R3 | (x 0, x 1) ∈ dualGammaInt2D qPos dTris u ∧
    (if posSide then 0 ≤ x 2 ∧ x 2 ≤ 1 else -1 ≤ x 2 ∧ x 2 ≤ 0)}


def dualLid3D {n : ℕ} (qPos : Fin n → ℝ × ℝ)
    (dTris : List (Fin n × Fin n × Fin n)) (u : Fin n) (posSide : Bool) : Set R3 :=
  {x : R3 | (x 0, x 1) ∈ dualStar2D qPos dTris u ∧ x 2 = (if posSide then (1 : ℝ) else -1)}


def CoherentTwoSidedLinkData (K₁ : CombMan3)
    (DVerts : Finset (Fin K₁.n))
    (qPos : Fin K₁.n → ℝ × ℝ)
    (dTris : List (Fin K₁.n × Fin K₁.n × Fin K₁.n))
    (sideOfTet : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Bool)
    (dStarVerts : Fin K₁.n → List (Fin K₁.n))
    (puncData : Fin K₁.n → Bool → R3 × Fin 3 × ℝ × ℝ × ℝ) : Prop :=
  (∀ τ ∈ dTris, ∀ b : Bool,
    ∃! t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n,
      t₁ ∈ K₁.tets ∧ dTriFinset τ ⊆ tetFinset t₁ ∧ sideOfTet t₁ = b ∧
      ∀ w ∈ tetFinset t₁ \ dTriFinset τ, w ∉ DVerts ∧
        (if b then 0 < det3Vec (K₁.pos τ.2.1 - K₁.pos τ.1) (K₁.pos τ.2.2 - K₁.pos τ.1)
                         (K₁.pos w - K₁.pos τ.1)
         else det3Vec (K₁.pos τ.2.1 - K₁.pos τ.1) (K₁.pos τ.2.2 - K₁.pos τ.1)
                (K₁.pos w - K₁.pos τ.1) < 0)) ∧
  (∀ u ∈ DVerts,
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
          (k.val = 0 ∨ k.val + 1 = zs.length)))) ∧
  (∀ u ∈ DVerts, ∀ b : Bool,
    let lkB := (K₁.tets.filter (fun t => decide (u ∈ tetFinset t) && (sideOfTet t == b)))
    let q_c := (puncData u b).1
    let i₀ := (puncData u b).2.1
    let σ₀ := (puncData u b).2.2.1
    let ρ := (puncData u b).2.2.2.1
    let η := (puncData u b).2.2.2.2
    lkB ≠ [] ∧
    (∀ t₁ ∈ K₁.tets, ∀ t₂ ∈ K₁.tets,
      u ∈ tetFinset t₁ → u ∈ tetFinset t₂ →
      (tetFinset t₁ ∩ tetFinset t₂).card = 3 →
      ¬ (tetFinset t₁ ∩ tetFinset t₂ ⊆ DVerts) →
      sideOfTet t₁ = sideOfTet t₂) ∧
    (∀ t₁ ∈ K₁.tets, ∀ t₂ ∈ K₁.tets,
      u ∈ tetFinset t₁ → u ∈ tetFinset t₂ →
      ∀ w : Fin K₁.n, w ∉ DVerts → w ∈ tetFinset t₁ → w ∈ tetFinset t₂ →
        sideOfTet t₁ = sideOfTet t₂) ∧
    (∀ t_a ∈ lkB, ∀ t_b ∈ lkB,
      Relation.ReflTransGen (fun x y => x ∈ lkB ∧ y ∈ lkB ∧
        ((tetFinset x ∩ tetFinset y).card = 3 ∧ ¬ (tetFinset x ∩ tetFinset y ⊆ DVerts))) t_a t_b) ∧
    0 < ρ ∧ (σ₀ = 1 ∨ σ₀ = -1) ∧ q_c ∈ plCubeBdry ρ ∧ q_c i₀ = σ₀ * ρ ∧ 0 < η ∧
    (∀ j : Fin 3, j ≠ i₀ → |q_c j| + η < ρ) ∧
    (∀ t₁ ∈ K₁.tets, u ∈ tetFinset t₁ →
      Disjoint {y : R3 | y - K₁.pos u ∈ closedCube3 ρ}
        (K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁ \ {u}))) ∧
    (∀ t₁ ∈ lkB, ∀ w ∈ simplexCarrier K₁.n (tetFinset t₁ \ {u}),
      let v := K₁.geomMap w - K₁.pos u
      0 < cubeNorm3 v ∧ cubeSphereProj ρ v ∉ cubeFacePatchOpen ρ i₀ σ₀ q_c η))

