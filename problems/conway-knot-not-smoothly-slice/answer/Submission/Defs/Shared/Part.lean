import ChallengeDeps
import Mathlib

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

abbrev Crossing : Type := ℕ × ℕ × ℕ × ℕ × Bool



abbrev PlanarDiagram : Type := List Crossing



def conwayDiagram : PlanarDiagram :=
  [(1, 18, 2, 19, false), (19, 2, 20, 3, false), (13, 21, 14, 20, true),
   (3, 14, 4, 15, false), (21, 5, 22, 4, true),  (15, 22, 16, 1, false),
   (8, 6, 9, 5, true),    (16, 9, 17, 10, false), (10, 17, 11, 18, false),
   (6, 12, 7, 11, true),  (12, 8, 13, 7, true)]



def piccirilloDiagram : PlanarDiagram :=
  [(101, 35, 102, 34, true), (110, 76, 1, 75, true),   (18, 58, 19, 57, true),
   (64, 16, 65, 15, true),   (21, 2, 22, 3, false),    (19, 98, 20, 99, false),
   (78, 108, 79, 107, true), (63, 50, 64, 51, false),  (47, 58, 48, 59, false),
   (22, 44, 23, 43, true),   (13, 67, 14, 66, true),   (77, 60, 78, 61, false),
   (51, 89, 52, 88, true),   (4, 23, 5, 24, false),    (85, 10, 86, 11, false),
   (103, 69, 104, 68, true), (25, 6, 26, 7, false),    (14, 89, 15, 90, false),
   (84, 36, 85, 35, true),   (54, 33, 55, 34, false),  (62, 106, 63, 105, true),
   (79, 48, 80, 49, false),  (72, 30, 73, 29, true),   (104, 87, 105, 88, false),
   (32, 55, 33, 56, false),  (71, 36, 72, 37, false),  (53, 13, 54, 12, true),
   (93, 106, 94, 107, false),(41, 25, 42, 24, true),   (3, 43, 4, 42, true),
   (80, 18, 81, 17, true),   (46, 98, 47, 97, true),   (102, 11, 103, 12, false),
   (45, 74, 46, 75, false),  (109, 96, 110, 97, false),(20, 74, 21, 73, true),
   (37, 29, 38, 28, true),   (76, 96, 77, 95, true),   (40, 6, 41, 5, true),
   (52, 67, 53, 68, false),  (65, 91, 66, 90, true),   (8, 27, 9, 28, false),
   (56, 81, 57, 82, false),  (44, 2, 45, 1, true),     (70, 10, 71, 9, true),
   (91, 16, 92, 17, false),  (26, 40, 27, 39, true),   (7, 39, 8, 38, true),
   (31, 101, 32, 100, true), (92, 50, 93, 49, true),   (108, 60, 109, 59, true),
   (83, 30, 84, 31, false),  (99, 83, 100, 82, true),  (94, 62, 95, 61, true),
   (86, 70, 87, 69, true)]


def crossingIsPos (c : Crossing) : Bool :=
  c.2.2.2.2


def crossingOverIn (c : Crossing) : ℕ :=
  if crossingIsPos c then c.2.2.2.1 else c.2.1


def crossingOverOut (c : Crossing) : ℕ :=
  if crossingIsPos c then c.2.1 else c.2.2.2.1


def diagramAllArcsFlat (D : PlanarDiagram) : List ℕ :=
  D.flatMap (fun c => [c.1, c.2.1, c.2.2.1, c.2.2.2.1])


def insertSortedNat (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if Nat.ble x y then x :: y :: ys else y :: insertSortedNat x ys


def sortNatList : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertSortedNat x (sortNatList xs)


def isWellFormedDiagramBool (D : PlanarDiagram) : Bool :=
  let n := D.length
  Nat.ble 1 n &&
  (sortNatList (diagramAllArcsFlat D) ==
    (List.range (2 * n)).flatMap (fun k => [k + 1, k + 1]))



abbrev IsWellFormedDiagram (D : PlanarDiagram) : Prop :=
  isWellFormedDiagramBool D = true


def isSingleKnotDiagramBool (D : PlanarDiagram) : Bool :=
  let n := D.length
  let e := 2 * n
  isWellFormedDiagramBool D &&
  D.all (fun c =>
    (c.2.2.1 == (c.1 % e) + 1) &&
    (crossingOverOut c == (crossingOverIn c % e) + 1)) &&
  (sortNatList (D.flatMap (fun c => [c.1, crossingOverIn c])) ==
    (List.range e).map (fun k => k + 1))


def projXY (p : R3) : ℝ × ℝ := (p 0, p 1)


def projZ (p : R3) : ℝ := p 2



def ProjectsDirectlyTo (K : Knot) (D : PlanarDiagram) : Prop :=
  isSingleKnotDiagramBool D = true ∧
  (∀ t : ℝ, deriv (projXY ∘ K.curve) t ≠ 0) ∧
  ∃ τ : ℤ → ℝ,
    StrictMono τ ∧
    (∀ k : ℤ, τ (k + (2 * D.length : ℕ)) = τ k + 2 * Real.pi) ∧
    (∀ j k : ℤ, ∀ s ∈ Set.Ioo (τ j) (τ (j + 1)), ∀ t ∈ Set.Ioo (τ k) (τ (k + 1)),
      projXY (K.curve s) = projXY (K.curve t) →
      ∃ m : ℤ, s - t = (m : ℝ) * (2 * Real.pi)) ∧
    (∀ j k : ℤ, ∀ s ∈ Set.Ioo (τ j) (τ (j + 1)),
      projXY (K.curve s) ≠ projXY (K.curve (τ k))) ∧
    (∀ r : Fin D.length,
      let c := D[r.val]'r.isLt
      let u := τ (c.1 : ℤ)
      let o := τ (crossingOverIn c : ℤ)
      let vo := deriv (projXY ∘ K.curve) o
      let vu := deriv (projXY ∘ K.curve) u
      let det := vo.1 * vu.2 - vo.2 * vu.1
      projXY (K.curve u) = projXY (K.curve o) ∧
      projZ (K.curve u) < projZ (K.curve o) ∧
      (∀ r' : Fin D.length, r' ≠ r →
        projXY (K.curve u) ≠ projXY (K.curve (τ ((D[r'.val]'r'.isLt).1 : ℤ)))) ∧
      (if crossingIsPos c then 0 < det else det < 0))



def RepresentsDiagram (K : Knot) (D : PlanarDiagram) : Prop :=
  ∃ Φ : AmbientIsotopy, ∃ Ktilde : Knot,
    Φ.H 1 '' Set.range K.curve = Set.range Ktilde.curve ∧
    ProjectsDirectlyTo Ktilde D


def det3Vec (u v w : R3) : ℝ :=
  u 0 * (v 1 * w 2 - v 2 * w 1) -
  u 1 * (v 0 * w 2 - v 2 * w 0) +
  u 2 * (v 0 * w 1 - v 1 * w 0)



noncomputable def gaussLinking (γ₁ γ₂ : ℝ → R3) : ℝ :=
  (1 / (4 * Real.pi)) *
    intervalIntegral
      (fun s =>
        intervalIntegral
          (fun t =>
            det3Vec (deriv γ₁ s) (deriv γ₂ t) (γ₁ s - γ₂ t) / ‖γ₁ s - γ₂ t‖ ^ 3)
          0 (2 * Real.pi) MeasureTheory.volume)
      0 (2 * Real.pi) MeasureTheory.volume


def openDisk2 (R : ℝ) : Set (ℝ × ℝ) :=
  {w | w.1 ^ 2 + w.2 ^ 2 < R ^ 2}


def lowerHalf4 : Set (R3 × ℝ) :=
  {q | q.2 < 0}


def handle2 : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  Set.prod (openDisk2 2) (openDisk2 (1 / 2))



def IsZeroFramedTube (K : Knot) (τ : ℝ × (ℝ × ℝ) → R3) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) τ ∧
  (∀ θ w, τ (θ + 2 * Real.pi, w) = τ (θ, w)) ∧
  (∀ θ, τ (θ, (0, 0)) = K.curve θ) ∧
  Set.InjOn τ (Set.prod (Set.Ico 0 (2 * Real.pi)) (openDisk2 1)) ∧
  (∀ θ : ℝ, ∀ w ∈ openDisk2 1,
    let L := fderiv ℝ τ (θ, w)
    0 < det3Vec (L (1, (0, 0))) (L (0, (1, 0))) (L (0, (0, 1)))) ∧
  gaussLinking K.curve (fun θ => τ (θ, (1 / 2, 0))) = 0



def ZeroTraceEmbedsInR4 (K : Knot) : Prop :=
  ∃ τ : ℝ × (ℝ × ℝ) → R3,
  ∃ f₀ : R3 × ℝ → R3 × ℝ,
  ∃ f₂ : (ℝ × ℝ) × (ℝ × ℝ) → R3 × ℝ,
    IsZeroFramedTube K τ ∧
    (ContDiffOn ℝ (⊤ : ℕ∞) f₀ lowerHalf4 ∧
      Set.InjOn f₀ lowerHalf4 ∧
      ∀ q ∈ lowerHalf4, DifferentiableAt ℝ f₀ q ∧ Function.Bijective (fderiv ℝ f₀ q)) ∧
    (ContDiffOn ℝ (⊤ : ℕ∞) f₂ handle2 ∧
      Set.InjOn f₂ handle2 ∧
      ∀ p ∈ handle2, DifferentiableAt ℝ f₂ p ∧ Function.Bijective (fderiv ℝ f₂ p)) ∧
    (∀ θ : ℝ, ∀ r ∈ Set.Ioo (1 : ℝ) 2, ∀ w ∈ openDisk2 (1 / 2),
      f₂ ((r * Real.cos θ, r * Real.sin θ), w) = f₀ (τ (θ, w), 1 - r)) ∧
    (∀ q ∈ lowerHalf4, ∀ p ∈ handle2,
      f₀ q = f₂ p → 1 < p.1.1 ^ 2 + p.1.2 ^ 2)



abbrev LeeGen : Type := List Bool × List Bool


def sigmaArcFlat (D : PlanarDiagram) (p : ℕ) : ℕ :=
  let arcs := diagramAllArcsFlat D
  let lbl := arcs.getD p 0
  match (List.range (4 * D.length)).find? (fun q => (q != p) && (arcs.getD q 0 == lbl)) with
  | some q => q
  | none => p


def sigmaResFlat (v : List Bool) (p : ℕ) : ℕ :=
  let r := p / 4
  let j := p % 4
  let j' :=
    if v.getD r false then
      match j with
      | 0 => 3
      | 1 => 2
      | 2 => 1
      | _ => 0
    else
      match j with
      | 0 => 1
      | 1 => 0
      | 2 => 3
      | _ => 2
  4 * r + j'


def dedupNat : List ℕ → List ℕ
  | [] => []
  | x :: xs =>
      let rest := dedupNat xs
      if rest.contains x then rest else x :: rest


def leeStepPortFlat (D : PlanarDiagram) (v : List Bool) (L : List ℕ) : List ℕ :=
  dedupNat (L ++ L.map (sigmaArcFlat D) ++ L.map (sigmaResFlat v))


def circleOfFlat (D : PlanarDiagram) (v : List Bool) (p : ℕ) : List ℕ :=
  ((leeStepPortFlat D v)^[4 * D.length]) [p]


def sameCircleFlat (D : PlanarDiagram) (v : List Bool) (p q : ℕ) : Bool :=
  (circleOfFlat D v p).contains q


def isValidLeeGen (D : PlanarDiagram) (g : LeeGen) : Bool :=
  let n := D.length
  (g.1.length == n) &&
  (g.2.length == 4 * n) &&
  (List.range (4 * n)).all (fun p =>
    (g.2.getD (sigmaArcFlat D p) false == g.2.getD p false) &&
    (g.2.getD (sigmaResFlat g.1 p) false == g.2.getD p false))


def numPosCrossings (D : PlanarDiagram) : ℕ :=
  (D.filter crossingIsPos).length


def numNegCrossings (D : PlanarDiagram) : ℕ :=
  (D.filter (fun c => !crossingIsPos c)).length


def leeHomGrading (D : PlanarDiagram) (v : List Bool) : ℤ :=
  ((v.filter (fun b => b)).length : ℤ) - (numNegCrossings D : ℤ)


def circleRepsFlat (D : PlanarDiagram) (v : List Bool) : List ℕ :=
  let ports := List.range (4 * D.length)
  ports.filter (fun p => ports.find? (fun q => sameCircleFlat D v p q) == some p)


def leePGrading (D : PlanarDiagram) (g : LeeGen) : ℤ :=
  ((circleRepsFlat D g.1).map (fun p => if g.2.getD p false then (1 : ℤ) else -1)).sum


def leeQuantumGrading (D : PlanarDiagram) (g : LeeGen) : ℤ :=
  leePGrading D g + leeHomGrading D g.1 + (numPosCrossings D : ℤ) - (numNegCrossings D : ℤ)


def setCircleLabelFlat (n : ℕ) (C : List ℕ) (b : Bool) (f : List Bool) : List Bool :=
  (List.range (4 * n)).map (fun p => if C.contains p then b else f.getD p false)


def koszulSignInt (v : List Bool) (r : ℕ) : ℤ :=
  let cnt := ((v.take r).filter (fun b => b)).length
  if cnt % 2 == 0 then 1 else -1


def leeEdgeCoeffInt (D : PlanarDiagram) (g g' : LeeGen) (r : ℕ) : ℤ :=
  let n := D.length
  let v := g.1
  let f := g.2
  if v.getD r false then 0
  else
    let v' := v.set r true
    let sgn := koszulSignInt v r
    let p0 := 4 * r
    let p1 := 4 * r + 1
    let p2 := 4 * r + 2
    let b0 := f.getD p0 false
    let b2 := f.getD p2 false
    if !sameCircleFlat D v p0 p2 then
      let cm := circleOfFlat D v' p0
      let fout := setCircleLabelFlat n cm (b0 == b2) f
      if g' == (v', fout) then sgn else 0
    else
      let c1 := circleOfFlat D v' p0
      let c2 := circleOfFlat D v' p1
      if b0 then
        let fout1 := setCircleLabelFlat n c1 true (setCircleLabelFlat n c2 false f)
        let fout2 := setCircleLabelFlat n c1 false (setCircleLabelFlat n c2 true f)
        (if g' == (v', fout1) then sgn else 0) + (if g' == (v', fout2) then sgn else 0)
      else
        let fout1 := setCircleLabelFlat n c1 false (setCircleLabelFlat n c2 false f)
        let fout2 := setCircleLabelFlat n c1 true (setCircleLabelFlat n c2 true f)
        (if g' == (v', fout1) then sgn else 0) + (if g' == (v', fout2) then sgn else 0)


def leeDiffCoeffInt (D : PlanarDiagram) (g g' : LeeGen) : ℤ :=
  if isValidLeeGen D g then
    ((List.range D.length).map (fun r => leeEdgeCoeffInt D g g' r)).sum
  else 0


def allBoolLists : ℕ → List (List Bool)
  | 0 => [[]]
  | k + 1 =>
      let rest := allBoolLists k
      rest.map (fun bs => false :: bs) ++ rest.map (fun bs => true :: bs)


def allCircleLabelingsFlat (D : PlanarDiagram) (v : List Bool) : List (List Bool) :=
  let n := D.length
  (circleRepsFlat D v).foldr
    (fun rep acc =>
      let c := circleOfFlat D v rep
      acc.map (fun f => setCircleLabelFlat n c false f) ++
      acc.map (fun f => setCircleLabelFlat n c true f))
    [List.replicate (4 * n) false]


def allValidLeeGens (D : PlanarDiagram) : List LeeGen :=
  (allBoolLists D.length).flatMap (fun v =>
    (allCircleLabelingsFlat D v).map (fun f => (v, f)))


def leeDiff (D : PlanarDiagram) (z : LeeGen → ℚ) : LeeGen → ℚ :=
  fun g' =>
    if (allValidLeeGens D).contains g' then
      ((allValidLeeGens D).map (fun g => z g * (leeDiffCoeffInt D g g' : ℚ))).sum
    else 0


def IsLeeChain (D : PlanarDiagram) (i : ℤ) (z : LeeGen → ℚ) : Prop :=
  ∀ g : LeeGen, z g ≠ 0 →
    (allValidLeeGens D).contains g = true ∧ leeHomGrading D g.1 = i



def HasNonzeroLeeClassAtLeast (D : PlanarDiagram) (q₀ : ℤ) : Prop :=
  IsWellFormedDiagram D ∧
  ∃ z : LeeGen → ℚ,
    IsLeeChain D 0 z ∧
    (∀ g : LeeGen, z g ≠ 0 → q₀ ≤ leeQuantumGrading D g) ∧
    leeDiff D z = 0 ∧
    ¬ ∃ y : LeeGen → ℚ, IsLeeChain D (-1) y ∧ leeDiff D y = z

def SmoothlyAmbIsotopicSet (A B : Set R3) : Prop :=
  ∃ Φ : AmbientIsotopy, Φ.H 1 '' A = B


noncomputable def symmStep (x : ℝ) : ℝ :=
  (Real.smoothTransition x + 1 - Real.smoothTransition (1 - x)) / 2


noncomputable def smoothAbsUnit (w : ℝ) : ℝ :=
  1 + intervalIntegral (fun σ => 2 * symmStep ((σ + 1) / 2) - 1) (-1) w MeasureTheory.volume


noncomputable def smoothAbs (ε u : ℝ) : ℝ :=
  if ε ≤ 0 then |u| else ε * smoothAbsUnit (u / ε)


noncomputable def smoothCornerRound (V : List R3) (ε : ℝ) (t : ℝ) : R3 :=
  if h : V.length = 0 then 0
  else
    let n : ℕ := V.length
    let s : ℝ := (n : ℝ) * t / (2 * Real.pi)
    let k : ℤ := Int.floor (s + 1 / 2)
    let u : ℝ := s - (k : ℝ)
    let idx : ℕ := (k % (n : ℤ)).toNat
    let v_prev : R3 := V[(idx + n - 1) % n]'(Nat.mod_lt _ (Nat.pos_of_ne_zero h))
    let v_curr : R3 := V[idx % n]'(Nat.mod_lt _ (Nat.pos_of_ne_zero h))
    let v_next : R3 := V[(idx + 1) % n]'(Nat.mod_lt _ (Nat.pos_of_ne_zero h))
    let d_in : R3 := v_curr - v_prev
    let d_out : R3 := v_next - v_curr
    v_curr + (u / 2) • (d_in + d_out) + (smoothAbs ε u / 2) • (d_out - d_in)


noncomputable def cornerTri (V : List R3) (ε : ℝ) (k : Fin V.length) : Set R3 :=
  convexHull ℝ
    ({plCurve V ((k.val : ℝ) - ε), V[k.val]'k.isLt, plCurve V ((k.val : ℝ) + ε)} : Set R3)


noncomputable def truncSeg (V : List R3) (ε : ℝ) (k : Fin V.length) : Set R3 :=
  segment ℝ (plCurve V ((k.val : ℝ) + ε)) (plCurve V ((k.val : ℝ) + 1 - ε))


def ValidRoundingRadius (V : List R3) (ε : ℝ) : Prop :=
  3 ≤ V.length ∧ 0 < ε ∧ ε ≤ 1 / 4 ∧
  (∀ i j : Fin V.length, i ≠ j → Disjoint (cornerTri V ε i) (cornerTri V ε j)) ∧
  (∀ k j : Fin V.length, j.val ≠ k.val → (j.val + 1) % V.length ≠ k.val →
    Disjoint (cornerTri V ε k) (truncSeg V ε j))


noncomputable def plPolyImage (V : List R3) : Set R3 :=
  plCurve V '' Set.Ico (0 : ℝ) (V.length : ℝ)


def IsSimplePoly (V : List R3) : Prop :=
  3 ≤ V.length ∧
  ∀ s ∈ Set.Ico (0 : ℝ) (V.length : ℝ),
  ∀ t ∈ Set.Ico (0 : ℝ) (V.length : ℝ),
  plCurve V s = plCurve V t → s = t


def CyclicShiftStep (V₁ V₂ : List R3) : Prop :=
  ∃ v vs, V₁ = v :: vs ∧ V₂ = vs ++ [v]


def ReverseStep (V₁ V₂ : List R3) : Prop :=
  V₂ = V₁.reverse


def ElementaryTriangleExpand (V₁ V₂ : List R3) : Prop :=
  ∃ L₁ : List R3, ∃ A B C : R3, ∃ L₂ : List R3,
    V₁ = L₁ ++ [A, C] ++ L₂ ∧
    V₂ = L₁ ++ [A, B, C] ++ L₂ ∧
    ¬ Collinear ℝ ({A, B, C} : Set R3) ∧
    plPolyImage V₁ ∩ convexHull ℝ ({A, B, C} : Set R3) = segment ℝ A C


def PLDeltaStep (V₁ V₂ : List R3) : Prop :=
  IsSimplePoly V₁ ∧ IsSimplePoly V₂ ∧
    (CyclicShiftStep V₁ V₂ ∨ ReverseStep V₁ V₂ ∨
     ElementaryTriangleExpand V₁ V₂ ∨ ElementaryTriangleExpand V₂ V₁)


def PLDeltaEquiv (P₁ P₂ : PLKnot) : Prop :=
  P₁.IsSimple ∧ P₂.IsSimple ∧ Relation.EqvGen PLDeltaStep P₁.vertices P₂.vertices

def ProjectsPolygonalTo (P : List R3) (D : PlanarDiagram) : Prop :=
  3 ≤ P.length ∧
  isSingleKnotDiagramBool D = true ∧
  (∀ k : Fin P.length,
    projXY (P[(k.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) ≠
      projXY (P[k.val]'k.isLt)) ∧
  (∀ j : ℤ, ∀ t : ℝ,
    projXY (plCurve P (j : ℝ)) = projXY (plCurve P t) →
    ∃ m : ℤ, (j : ℝ) - t = (m : ℝ) * (P.length : ℝ)) ∧
  ∃ τ : ℤ → ℝ,
    StrictMono τ ∧
    (∀ k : ℤ, τ (k + (2 * D.length : ℕ)) = τ k + (P.length : ℝ)) ∧
    (∀ k j : ℤ, τ k ≠ (j : ℝ)) ∧
    (∀ j k : ℤ, ∀ s ∈ Set.Ioo (τ j) (τ (j + 1)), ∀ t ∈ Set.Ioo (τ k) (τ (k + 1)),
      projXY (plCurve P s) = projXY (plCurve P t) →
      ∃ m : ℤ, s - t = (m : ℝ) * (P.length : ℝ)) ∧
    (∀ j k : ℤ, ∀ s ∈ Set.Ioo (τ j) (τ (j + 1)),
      projXY (plCurve P s) ≠ projXY (plCurve P (τ k))) ∧
    (∀ r : Fin D.length,
      let c := D[r.val]'r.isLt
      let u := τ (c.1 : ℤ)
      let o := τ (crossingOverIn c : ℤ)
      let vo := deriv (projXY ∘ plCurve P) o
      let vu := deriv (projXY ∘ plCurve P) u
      let det := vo.1 * vu.2 - vo.2 * vu.1
      projXY (plCurve P u) = projXY (plCurve P o) ∧
      projZ (plCurve P u) < projZ (plCurve P o) ∧
      (∀ r' : Fin D.length, r' ≠ r →
        projXY (plCurve P u) ≠ projXY (plCurve P (τ ((D[r'.val]'r'.isLt).1 : ℤ)))) ∧
      (if crossingIsPos c then 0 < det else det < 0))


structure CheckerboardLink where
  crossings : PlanarDiagram
  numFree : ℕ
  cornerColor : List Bool
  freeRightColor : List Bool
  numSecondComps : ℕ
  portSurfComp : List ℕ
  freeSurfComp : List ℕ


def refPortIn (D : PlanarDiagram) (p : ℕ) : Bool :=
  let r := p / 4
  let j := p % 4
  let isPos := if h : r < D.length then crossingIsPos (D[r]'h) else true
  match j with
  | 0 => true
  | 1 => !isPos
  | 2 => false
  | _ => isPos


def IsValidCheckerboardLink (L : CheckerboardLink) : Prop :=
  let n := L.crossings.length
  ((n = 0 ∧ 1 ≤ L.numFree) ∨
    (IsWellFormedDiagram L.crossings ∧
      ∀ p < 4 * n, refPortIn L.crossings (sigmaArcFlat L.crossings p) = !refPortIn L.crossings p)) ∧
  L.cornerColor.length = 4 * n ∧
  L.freeRightColor.length = L.numFree ∧
  L.portSurfComp.length = 4 * n ∧
  L.freeSurfComp.length = L.numFree ∧
  (∀ r < n, ∀ j < 4,
    L.cornerColor.getD (4 * r + (j + 1) % 4) false = !L.cornerColor.getD (4 * r + j) false) ∧
  (∀ r < n, ∀ j < 4,
    L.cornerColor.getD (sigmaArcFlat L.crossings (4 * r + j)) false =
      L.cornerColor.getD (4 * r + (j + 3) % 4) false) ∧
  (∀ p < 4 * n,
    L.portSurfComp.getD (sigmaArcFlat L.crossings p) 0 = L.portSurfComp.getD p 0) ∧
  (∀ r < n, ∀ j < 4,
    L.portSurfComp.getD (4 * r + (j + 2) % 4) 0 = L.portSurfComp.getD (4 * r + j) 0) ∧
  (∀ α ∈ L.portSurfComp, α ≤ L.numSecondComps) ∧
  (∀ α ∈ L.freeSurfComp, α ≤ L.numSecondComps) ∧
  (∀ α ≤ L.numSecondComps, α ∈ L.portSurfComp ++ L.freeSurfComp)


abbrev LinkLeeGen : Type := List Bool × List Bool × List Bool


def relabelCrossingArcs (π : ℕ → ℕ) (D : PlanarDiagram) : PlanarDiagram :=
  D.map (fun c => (π c.1, π c.2.1, π c.2.2.1, π c.2.2.2.1, c.2.2.2.2))


def setCrossingPort (c : Crossing) (j a : ℕ) : Crossing :=
  match j with
  | 0 => (a, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2)
  | 1 => (c.1, a, c.2.2.1, c.2.2.2.1, c.2.2.2.2)
  | 2 => (c.1, c.2.1, a, c.2.2.2.1, c.2.2.2.2)
  | _ => (c.1, c.2.1, c.2.2.1, a, c.2.2.2.2)


def setDiagramPort (D : PlanarDiagram) (p a : ℕ) : PlanarDiagram :=
  let r := p / 4
  let j := p % 4
  if h : r < D.length then D.set r (setCrossingPort (D[r]'h) j a) else D


def replaceArcAtEntry (D : PlanarDiagram) (aOld aNew : ℕ) : PlanarDiagram :=
  (List.range D.length).map (fun r =>
    let c := D.getD r (0, 0, 0, 0, true)
    let upd := fun j cur => if cur == aOld && refPortIn D (4 * r + j) then aNew else cur
    (upd 0 c.1, upd 1 c.2.1, upd 2 c.2.2.1, upd 3 c.2.2.2.1, c.2.2.2.2))


def swapListAdj {α : Type} (L : List α) (i : ℕ) : List α :=
  if h : i + 1 < L.length then
    let x := L[i]'(by omega)
    let y := L[i + 1]'h
    (L.set i y).set (i + 1) x
  else L


def swapPortBlock4 {α : Type} (L : List α) (r : ℕ) (defVal : α) : List α :=
  (List.range L.length).map (fun p =>
    let r' := p / 4
    let j := p % 4
    if r' == r then L.getD (4 * (r + 1) + j) defVal
    else if r' == r + 1 then L.getD (4 * r + j) defVal
    else L.getD p defVal)


def entryPortOfArc (D : PlanarDiagram) (a : ℕ) : ℕ :=
  ((List.range (4 * D.length)).find? (fun p =>
    ((diagramAllArcsFlat D).getD p 0 == a) && refPortIn D p)).getD 0


def mergeSurfIdx (α₁ α₂ β : ℕ) : ℕ :=
  let lo := min α₁ α₂
  let hi := max α₁ α₂
  if β == hi then lo else if hi < β then β - 1 else β


inductive R1Variant where
  | posLeft | posRight | negRight | negLeft


def applyR1Add (L : CheckerboardLink) (v : R1Variant) : CheckerboardLink :=
  let n := L.crossings.length
  let pEnt := entryPortOfArc L.crossings (2 * n)
  let cR := L.cornerColor.getD pEnt false
  let α := L.portSurfComp.getD pEnt 0
  let baseCr := replaceArcAtEntry L.crossings (2 * n) (2 * n + 2)
  let (newCr, cbSuf) :=
    match v with
    | R1Variant.posLeft =>
        ((2 * n, 2 * n + 2, 2 * n + 1, 2 * n + 1, true), [cR, !cR, cR, !cR])
    | R1Variant.posRight =>
        ((2 * n + 1, 2 * n + 1, 2 * n + 2, 2 * n, true), [!cR, cR, !cR, cR])
    | R1Variant.negRight =>
        ((2 * n, 2 * n + 1, 2 * n + 1, 2 * n + 2, false), [cR, !cR, cR, !cR])
    | R1Variant.negLeft =>
        ((2 * n + 1, 2 * n, 2 * n + 2, 2 * n + 1, false), [!cR, cR, !cR, cR])
  { L with
    crossings := baseCr ++ [newCr]
    cornerColor := L.cornerColor ++ cbSuf
    portSurfComp := L.portSurfComp ++ [α, α, α, α] }


inductive R2Variant where
  | antiLeft | antiRight | coPosNeg | coNegPos


def applyR2Add (L : CheckerboardLink) (v : R2Variant) : CheckerboardLink :=
  let n := L.crossings.length
  let pEnt1 := entryPortOfArc L.crossings (2 * n - 1)
  let pEnt2 := entryPortOfArc L.crossings (2 * n)
  let cR2 := L.cornerColor.getD pEnt2 false
  let α₁ := L.portSurfComp.getD pEnt1 0
  let α₂ := L.portSurfComp.getD pEnt2 0
  let baseCr := replaceArcAtEntry (replaceArcAtEntry L.crossings (2 * n - 1) (2 * n + 2))
                  (2 * n) (2 * n + 4)
  let (crA, crB, cbSuf) :=
    match v with
    | R2Variant.antiLeft =>
        ((2 * n + 3, 2 * n + 1, 2 * n + 4, 2 * n - 1, true),
         (2 * n, 2 * n + 1, 2 * n + 3, 2 * n + 2, false),
         [!cR2, cR2, !cR2, cR2, cR2, !cR2, cR2, !cR2])
    | R2Variant.antiRight =>
        ((2 * n, 2 * n + 2, 2 * n + 3, 2 * n + 1, true),
         (2 * n + 3, 2 * n - 1, 2 * n + 4, 2 * n + 1, false),
         [cR2, !cR2, cR2, !cR2, !cR2, cR2, !cR2, cR2])
    | R2Variant.coPosNeg =>
        ((2 * n, 2 * n + 1, 2 * n + 3, 2 * n - 1, true),
         (2 * n + 3, 2 * n + 1, 2 * n + 4, 2 * n + 2, false),
         [cR2, !cR2, cR2, !cR2, !cR2, cR2, !cR2, cR2])
    | R2Variant.coNegPos =>
        ((2 * n, 2 * n - 1, 2 * n + 3, 2 * n + 1, false),
         (2 * n + 3, 2 * n + 2, 2 * n + 4, 2 * n + 1, true),
         [cR2, !cR2, cR2, !cR2, !cR2, cR2, !cR2, cR2])
  { L with
    crossings := baseCr ++ [crA, crB]
    cornerColor := L.cornerColor ++ cbSuf
    portSurfComp := L.portSurfComp ++ [α₂, α₁, α₂, α₁, α₂, α₁, α₂, α₁] }


def r2ColorsCompatible (L : CheckerboardLink) (v : R2Variant) : Prop :=
  let n := L.crossings.length
  let cR1 := L.cornerColor.getD (entryPortOfArc L.crossings (2 * n - 1)) false
  let cR2 := L.cornerColor.getD (entryPortOfArc L.crossings (2 * n)) false
  match v with
  | R2Variant.antiLeft => cR1 = cR2
  | R2Variant.antiRight => cR1 = cR2
  | R2Variant.coPosNeg => cR1 = !cR2
  | R2Variant.coNegPos => cR1 = !cR2


def mkR3Pair (base : CheckerboardLink)
    (a₁ a₂ a₃ m₁ m₂ m₃ b₁ b₂ b₃ : ℕ) (c₀ : Bool) (s₁ s₂ s₃ : ℕ) :
    CheckerboardLink × CheckerboardLink :=
  let lhsCr := [(a₁, m₁, m₂, a₂, true), (m₂, m₃, b₃, a₃, true), (m₁, b₁, b₂, m₃, true)]
  let rhsCr := [(a₂, m₁, m₂, a₃, true), (a₁, b₁, m₃, m₁, true), (m₃, b₂, b₃, m₂, true)]
  let lhsCb := [!c₀, c₀, !c₀, c₀, c₀, !c₀, c₀, !c₀, !c₀, c₀, !c₀, c₀]
  let rhsCb := [c₀, !c₀, c₀, !c₀, !c₀, c₀, !c₀, c₀, c₀, !c₀, c₀, !c₀]
  let lhsSc := [s₁, s₂, s₁, s₂, s₁, s₃, s₁, s₃, s₂, s₃, s₂, s₃]
  let rhsSc := [s₂, s₃, s₂, s₃, s₁, s₃, s₁, s₃, s₁, s₂, s₁, s₂]
  ({ base with
      crossings := base.crossings ++ lhsCr
      cornerColor := base.cornerColor ++ lhsCb
      portSurfComp := base.portSurfComp ++ lhsSc },
   { base with
      crossings := base.crossings ++ rhsCr
      cornerColor := base.cornerColor ++ rhsCb
      portSurfComp := base.portSurfComp ++ rhsSc })


def swapSecondCompIdx (α β : ℕ) : ℕ :=
  if β == α then α + 1 else if β == α + 1 then α else β


def applyFreeCurl (L : CheckerboardLink) (cOut : Bool) : CheckerboardLink :=
  let n := L.crossings.length
  let f' := L.numFree - 1
  let α := L.freeSurfComp.getD f' 0
  { crossings := L.crossings ++ [(2 * n + 1, 2 * n + 1, 2 * n + 2, 2 * n + 2, true)]
    numFree := f'
    cornerColor := L.cornerColor ++ [!cOut, cOut, !cOut, cOut]
    freeRightColor := L.freeRightColor.take f'
    numSecondComps := L.numSecondComps
    portSurfComp := L.portSurfComp ++ [α, α, α, α]
    freeSurfComp := L.freeSurfComp.take f' }


def applyMorseSaddle (L : CheckerboardLink) (pA pB : ℕ) : CheckerboardLink :=
  let aA := (diagramAllArcsFlat L.crossings).getD pA 0
  let aB := (diagramAllArcsFlat L.crossings).getD pB 0
  let qA := sigmaArcFlat L.crossings pA
  let qB := sigmaArcFlat L.crossings pB
  let newCr := setDiagramPort (setDiagramPort L.crossings qA aB) qB aA
  let α₁ := L.portSurfComp.getD pA 0
  let α₂ := L.portSurfComp.getD pB 0
  if α₁ == α₂ then
    { L with crossings := newCr }
  else
    { L with
      crossings := newCr
      numSecondComps := L.numSecondComps - 1
      portSurfComp := L.portSurfComp.map (mergeSurfIdx α₁ α₂)
      freeSurfComp := L.freeSurfComp.map (mergeSurfIdx α₁ α₂) }


inductive ElementaryMovieStep : CheckerboardLink → CheckerboardLink → ℤ → Prop where
  | arcRelabel (L : CheckerboardLink) (π : ℕ → ℕ)
      (hBij : Set.BijOn π (Set.Icc 1 (2 * L.crossings.length)) (Set.Icc 1 (2 * L.crossings.length))) :
      ElementaryMovieStep L { L with crossings := relabelCrossingArcs π L.crossings } 0
  | swapCrossings (L : CheckerboardLink) (r : ℕ) (hr : r + 1 < L.crossings.length) :
      ElementaryMovieStep L
        { L with
          crossings := swapListAdj L.crossings r
          cornerColor := swapPortBlock4 L.cornerColor r false
          portSurfComp := swapPortBlock4 L.portSurfComp r 0 } 0
  | swapFreeCircles (L : CheckerboardLink) (u : ℕ) (hu : u + 1 < L.numFree) :
      ElementaryMovieStep L
        { L with
          freeRightColor := swapListAdj L.freeRightColor u
          freeSurfComp := swapListAdj L.freeSurfComp u } 0
  | swapSecondComps (L : CheckerboardLink) (α : ℕ)
      (hα1 : 1 ≤ α) (hα2 : α + 1 ≤ L.numSecondComps) :
      ElementaryMovieStep L
        { L with
          portSurfComp := L.portSurfComp.map (swapSecondCompIdx α)
          freeSurfComp := L.freeSurfComp.map (swapSecondCompIdx α) } 0
  | freeCurl (L : CheckerboardLink) (cOut : Bool) (hf : 1 ≤ L.numFree) :
      ElementaryMovieStep L (applyFreeCurl L cOut) 0
  | curlFree (L L' : CheckerboardLink) (cOut : Bool) (hf : 1 ≤ L'.numFree)
      (hRev : L = applyFreeCurl L' cOut) :
      ElementaryMovieStep L L' 0
  | r1Add (L : CheckerboardLink) (v : R1Variant) (hn : 1 ≤ L.crossings.length) :
      ElementaryMovieStep L (applyR1Add L v) 0
  | r1Rem (L L' : CheckerboardLink) (v : R1Variant) (hn : 1 ≤ L'.crossings.length)
      (hRev : L = applyR1Add L' v) :
      ElementaryMovieStep L L' 0
  | r2Add (L : CheckerboardLink) (v : R2Variant) (hn : 1 ≤ L.crossings.length)
      (hCol : r2ColorsCompatible L v) :
      ElementaryMovieStep L (applyR2Add L v) 0
  | r2Rem (L L' : CheckerboardLink) (v : R2Variant) (hn : 1 ≤ L'.crossings.length)
      (hCol : r2ColorsCompatible L' v) (hRev : L = applyR2Add L' v) :
      ElementaryMovieStep L L' 0
  | r3Slide (base L L' : CheckerboardLink)
      (a₁ a₂ a₃ m₁ m₂ m₃ b₁ b₂ b₃ : ℕ) (c₀ : Bool) (s₁ s₂ s₃ : ℕ)
      (hm : List.Nodup [m₁, m₂, m₃] ∧
        ∀ m ∈ [m₁, m₂, m₃], m ∉ diagramAllArcsFlat base.crossings ∧ m ∉ [a₁, a₂, a₃, b₁, b₂, b₃])
      (hPair : mkR3Pair base a₁ a₂ a₃ m₁ m₂ m₃ b₁ b₂ b₃ c₀ s₁ s₂ s₃ = (L, L') ∨
               mkR3Pair base a₁ a₂ a₃ m₁ m₂ m₃ b₁ b₂ b₃ c₀ s₁ s₂ s₃ = (L', L)) :
      ElementaryMovieStep L L' 0
  | morseBirth (L : CheckerboardLink) (cR : Bool) :
      ElementaryMovieStep L
        { L with
          numFree := L.numFree + 1
          freeRightColor := L.freeRightColor ++ [cR]
          numSecondComps := L.numSecondComps + 1
          freeSurfComp := L.freeSurfComp ++ [L.numSecondComps + 1] } 1
  | morseDeath (L : CheckerboardLink) (hf : 1 ≤ L.numFree)
      (hNonEmpty : 1 ≤ L.crossings.length ∨ 2 ≤ L.numFree)
      (hKeep : L.freeSurfComp.getD (L.numFree - 1) 0 ∈
        L.portSurfComp ++ L.freeSurfComp.take (L.numFree - 1)) :
      ElementaryMovieStep L
        { L with
          numFree := L.numFree - 1
          freeRightColor := L.freeRightColor.take (L.numFree - 1)
          freeSurfComp := L.freeSurfComp.take (L.numFree - 1) } 1
  | morseSaddle (L : CheckerboardLink) (pA pB : ℕ)
      (hpA : pA < 4 * L.crossings.length)
      (hpB : pB < 4 * L.crossings.length)
      (hOutA : refPortIn L.crossings pA = false)
      (hOutB : refPortIn L.crossings pB = false)
      (hDistArcs : (diagramAllArcsFlat L.crossings).getD pA 0 ≠
                   (diagramAllArcsFlat L.crossings).getD pB 0)
      (hCol : L.cornerColor.getD (4 * (pA / 4) + (pA % 4 + 3) % 4) false =
              L.cornerColor.getD (4 * (pB / 4) + (pB % 4 + 3) % 4) false) :
      ElementaryMovieStep L (applyMorseSaddle L pA pB) (-1)


inductive CheckerboardMovie : CheckerboardLink → CheckerboardLink → ℤ → Prop where
  | refl (L : CheckerboardLink) (hL : IsValidCheckerboardLink L) :
      CheckerboardMovie L L 0
  | step (L₁ L₂ L₃ : CheckerboardLink) (d₁ d₂ : ℤ)
      (hL₁ : IsValidCheckerboardLink L₁)
      (hL₂ : IsValidCheckerboardLink L₂)
      (hStep : ElementaryMovieStep L₁ L₂ d₁)
      (hRest : CheckerboardMovie L₂ L₃ d₂) :
      CheckerboardMovie L₁ L₃ (d₁ + d₂)


noncomputable def polarRadius (z : ℝ × ℝ) : ℝ :=
  Real.sqrt (z.1 ^ 2 + z.2 ^ 2)


noncomputable def polarAngle (z : ℝ × ℝ) : ℝ :=
  if 0 < z.1 then Real.arctan (z.2 / z.1)
  else if 0 < z.2 then Real.pi / 2 - Real.arctan (z.1 / z.2)
  else if z.1 < 0 then Real.pi + Real.arctan (z.2 / z.1)
  else -(Real.pi / 2) - Real.arctan (z.1 / z.2)


def HasVerticalCollarSliceDisk (K : Knot) : Prop :=
  ∃ D_vert : ℝ × ℝ → R3 × ℝ, ∃ δ : ℝ,
    0 < δ ∧ δ < 1 / 2 ∧
    ContDiff ℝ (⊤ : ℕ∞) D_vert ∧
    Set.InjOn D_vert (openDisk2 2) ∧
    (∀ z ∈ openDisk2 2, Function.Injective (fderiv ℝ D_vert z)) ∧
    (∀ z ∈ openDisk2 1, 0 < (D_vert z).2) ∧
    (∀ r ∈ Set.Ioo (1 - δ) 2, ∀ θ : ℝ,
      D_vert (r * Real.cos θ, r * Real.sin θ) = (K.curve θ, 1 - r))


def SmoothKnotIsotopyFamily (K₀ K₁ : Knot) : Prop :=
  ∃ Γ : ℝ × ℝ → R3,
    ContDiff ℝ (⊤ : ℕ∞) Γ ∧
    (∀ t θ : ℝ, Γ (t, θ + 2 * Real.pi) = Γ (t, θ)) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, Set.InjOn (fun θ => Γ (t, θ)) (Set.Ico 0 (2 * Real.pi))) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ : ℝ, deriv (fun s => Γ (t, s)) θ ≠ 0) ∧
    (∀ θ : ℝ, Γ (0, θ) = K₀.curve θ ∧ Γ (1, θ) = K₁.curve θ)


def DisjointUpperDiskBounds (γ₁ γ₂ : ℝ → R3) : Prop :=
  ∃ E₁ E₂ : ℝ × ℝ → R3 × ℝ,
    ContDiff ℝ (⊤ : ℕ∞) E₁ ∧
    ContDiff ℝ (⊤ : ℕ∞) E₂ ∧
    (∀ p ∈ disk2, ∀ q ∈ disk2, E₁ p ≠ E₂ q) ∧
    (∀ p ∈ disk2, 0 ≤ (E₁ p).2) ∧
    (∀ q ∈ disk2, 0 ≤ (E₂ q).2) ∧
    (∀ θ : ℝ, E₁ (Real.cos θ, Real.sin θ) = (γ₁ θ, 0)) ∧
    (∀ θ : ℝ, E₂ (Real.cos θ, Real.sin θ) = (γ₂ θ, 0))


def UnlinkedZeroTraceData (K : Knot) (τ : ℝ × (ℝ × ℝ) → R3)
    (f₀ : R3 × ℝ → R3 × ℝ) (f₂ : (ℝ × ℝ) × (ℝ × ℝ) → R3 × ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) τ ∧
  (∀ θ w, τ (θ + 2 * Real.pi, w) = τ (θ, w)) ∧
  (∀ θ, τ (θ, (0, 0)) = K.curve θ) ∧
  Set.InjOn τ (Set.prod (Set.Ico 0 (2 * Real.pi)) (openDisk2 1)) ∧
  (∀ θ : ℝ, ∀ w ∈ openDisk2 1,
    let L := fderiv ℝ τ (θ, w)
    0 < det3Vec (L (1, (0, 0))) (L (0, (1, 0))) (L (0, (0, 1)))) ∧
  (ContDiffOn ℝ (⊤ : ℕ∞) f₀ lowerHalf4 ∧
    Set.InjOn f₀ lowerHalf4 ∧
    ∀ q ∈ lowerHalf4, DifferentiableAt ℝ f₀ q ∧ Function.Bijective (fderiv ℝ f₀ q)) ∧
  (ContDiffOn ℝ (⊤ : ℕ∞) f₂ handle2 ∧
    Set.InjOn f₂ handle2 ∧
    ∀ p ∈ handle2, DifferentiableAt ℝ f₂ p ∧ Function.Bijective (fderiv ℝ f₂ p)) ∧
  (∀ θ : ℝ, ∀ r ∈ Set.Ioo (1 : ℝ) 2, ∀ w ∈ openDisk2 (1 / 2),
    f₂ ((r * Real.cos θ, r * Real.sin θ), w) = f₀ (τ (θ, w), 1 - r)) ∧
  (∀ q ∈ lowerHalf4, ∀ p ∈ handle2,
    f₀ q = f₂ p → 1 < p.1.1 ^ 2 + p.1.2 ^ 2)

noncomputable def crossR3 (u v : R3) : R3 :=
  BraidClosure.mkR3
    (u 1 * v 2 - u 2 * v 1)
    (u 2 * v 0 - u 0 * v 2)
    (u 0 * v 1 - u 1 * v 0)


noncomputable def torusRho (u : R3) : ℝ :=
  Real.sqrt (u 0 ^ 2 + u 1 ^ 2)


def solidTorus (r : ℝ) : Set R3 :=
  {u : R3 | 1 / 4 < u 0 ^ 2 + u 1 ^ 2 ∧ (torusRho u - 1) ^ 2 + u 2 ^ 2 < r ^ 2}


def stdUnitCircle : Set R3 :=
  Set.range (fun θ : ℝ => BraidClosure.mkR3 (Real.cos θ) (Real.sin θ) 0)


noncomputable def torusSectionPoint (ξ : ℝ → ℝ × ℝ) (θ : ℝ) : R3 :=
  BraidClosure.mkR3
    ((1 + (ξ θ).1) * Real.cos θ)
    ((1 + (ξ θ).1) * Real.sin θ)
    (ξ θ).2


def torusSectionSet (ξ : ℝ → ℝ × ℝ) : Set R3 :=
  Set.range (torusSectionPoint ξ)


noncomputable def liftCircle {E : Type*} (g : ℝ → E) (u : R3) : E :=
  if 0 ≤ u 0 then
    g (2 * Real.arctan (u 1 / (torusRho u + u 0)))
  else
    g (Real.pi - 2 * Real.arctan (u 1 / (torusRho u - u 0)))

structure StateQ4 where
  pos : ℕ
  vertices : List (ℤ × ℤ × ℤ)


def ValidPlanar2DClearance (V : List R3) (ε : ℝ) : Prop :=
  (∀ i j : Fin V.length, i ≠ j →
    Disjoint (projXY '' cornerTri V ε i) (projXY '' cornerTri V ε j)) ∧
  (∀ k j : Fin V.length, j.val ≠ k.val → (j.val + 1) % V.length ≠ k.val →
    Disjoint (projXY '' cornerTri V ε k) (projXY '' truncSeg V ε j))


def IsFramedTube (K : Knot) (m : ℤ) (τ : ℝ × (ℝ × ℝ) → R3) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) τ ∧
  (∀ θ w, τ (θ + 2 * Real.pi, w) = τ (θ, w)) ∧
  (∀ θ, τ (θ, (0, 0)) = K.curve θ) ∧
  Set.InjOn τ (Set.prod (Set.Ico 0 (2 * Real.pi)) (openDisk2 1)) ∧
  (∀ θ : ℝ, ∀ w ∈ openDisk2 1,
    let L := fderiv ℝ τ (θ, w)
    0 < det3Vec (L (1, (0, 0))) (L (0, (1, 0))) (L (0, (0, 1)))) ∧
  gaussLinking K.curve (fun θ => τ (θ, (1 / 2, 0))) = (m : ℝ)


def rbgTorus3 : Set R3 :=
  {x | (7 / 8 : ℝ) ^ 2 ≤ (x 0) ^ 2 + (x 1) ^ 2 ∧
       (x 0) ^ 2 + (x 1) ^ 2 ≤ (9 / 8 : ℝ) ^ 2 ∧ |x 2| ≤ 1 / 16}


def rInDisk3 : Set R3 :=
  {x | (x 0) ^ 2 + (x 1) ^ 2 ≤ 5 / 8 ∧ |x 2| ≤ 1 / 16}


def IsInnerRLongitude (R_in : Knot) : Prop :=
  ∀ θ : ℝ, R_in.curve θ =
    BraidClosure.mkR3 ((3 / 4) * Real.cos θ) ((3 / 4) * Real.sin θ) 0


def openBandBox3 : Set (ℝ × (ℝ × ℝ)) :=
  Set.prod (Set.Ioo (-2 : ℝ) 2)
    (Set.prod (Set.Ioo (-15 / 16 : ℝ) (15 / 16)) (Set.Ioo (-1 : ℝ) 1))


def IsFramedBandSum (K₁ : Knot) (m₁ : ℤ) (K₂ : Knot) (m₂ : ℤ)
    (K_sum : Knot) (m_sum : ℤ) (avoid : Set R3) : Prop :=
  ∃ τ₁ τ₂ τ_sum : ℝ × (ℝ × ℝ) → R3,
  ∃ ε : ℝ,
  ∃ β_box : ℝ × (ℝ × ℝ) → R3,
  ∃ δ₁ δ₂ θ_b θ_c θ_d : ℝ,
  ∃ σ₁ σ₂ : ℝ → ℝ,
  ∃ γ₁ γ₂ : ℝ → ℝ × ℝ,
    (ε = 1 ∨ ε = -1) ∧
    ContDiff ℝ (⊤ : ℕ∞) β_box ∧
    Set.InjOn β_box openBandBox3 ∧
    (∀ p ∈ openBandBox3,
      let L := fderiv ℝ β_box p
      0 < det3Vec (L (1, (0, 0))) (L (0, (1, 0))) (L (0, (0, 1)))) ∧
    0 < δ₁ ∧ δ₁ < Real.pi / 2 ∧
    0 < δ₂ ∧ δ₂ < Real.pi / 2 ∧
    0 < θ_b ∧ θ_b < θ_c ∧ θ_c < θ_d ∧ θ_d < 2 * Real.pi ∧
    ContDiff ℝ (⊤ : ℕ∞) σ₁ ∧ ContDiff ℝ (⊤ : ℕ∞) σ₂ ∧
    (∀ θ ∈ Set.Icc 0 θ_b, 0 < deriv σ₁ θ) ∧
    σ₁ 0 = δ₁ ∧ σ₁ θ_b = 2 * Real.pi - δ₁ ∧
    (∀ θ ∈ Set.Icc θ_c θ_d, 0 < deriv σ₂ θ) ∧
    σ₂ θ_c = δ₂ ∧ σ₂ θ_d = 2 * Real.pi - δ₂ ∧
    ContDiff ℝ (⊤ : ℕ∞) γ₁ ∧ ContDiff ℝ (⊤ : ℕ∞) γ₂ ∧
    Set.InjOn γ₁ (Set.Icc θ_b θ_c) ∧
    Set.InjOn γ₂ (Set.Icc θ_d (2 * Real.pi)) ∧
    γ₁ θ_b = (-1, -3 / 4) ∧ γ₁ θ_c = (-1, 3 / 4) ∧
    γ₂ θ_d = (1, 3 / 4) ∧ γ₂ (2 * Real.pi) = (1, -3 / 4) ∧
    (∀ θ ∈ Set.Ioo θ_b θ_c,
      (γ₁ θ).1 ∈ Set.Ioo (-1 : ℝ) (-1 / 4) ∧
      (γ₁ θ).2 ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4)) ∧
    (∀ θ ∈ Set.Ioo θ_d (2 * Real.pi),
      (γ₂ θ).1 ∈ Set.Ioo (1 / 4 : ℝ) 1 ∧
      (γ₂ θ).2 ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4)) ∧
    (∀ θ ∈ Set.Icc θ_b θ_c,
      0 < ((γ₁ θ).1 + 1) * (deriv γ₁ θ).2 - (γ₁ θ).2 * (deriv γ₁ θ).1) ∧
    (∀ θ ∈ Set.Icc θ_d (2 * Real.pi),
      0 < ((γ₂ θ).1 - 1) * (deriv γ₂ θ).2 - (γ₂ θ).2 * (deriv γ₂ θ).1) ∧
    IsFramedTube K₁ m₁ τ₁ ∧
    IsFramedTube K₂ m₂ τ₂ ∧
    IsFramedTube K_sum m_sum τ_sum ∧
    Disjoint (τ₁ '' Set.prod Set.univ (openDisk2 1))
      (τ₂ '' Set.prod Set.univ (openDisk2 1)) ∧
    Disjoint (τ₁ '' Set.prod Set.univ (openDisk2 1)) avoid ∧
    Disjoint (τ₂ '' Set.prod Set.univ (openDisk2 1)) avoid ∧
    Disjoint (β_box '' openBandBox3) avoid ∧
    Disjoint (β_box '' openBandBox3)
      (τ₂ '' Set.prod Set.univ (openDisk2 (1 / 16))) ∧
    (∀ θ ∈ Set.Icc (-(3 / 2) * δ₁) ((3 / 2) * δ₁), ∀ w ∈ openDisk2 1,
      τ₁ (θ, w) = β_box (θ / δ₁, (-3 / 4 + (1 / 8) * w.1, (1 / 8) * w.2))) ∧
    (∀ θ ∈ Set.Icc ((3 / 2) * δ₁) (2 * Real.pi - (3 / 2) * δ₁), ∀ w ∈ openDisk2 1,
      τ₁ (θ, ((1 / 2) * w.1, (1 / 2) * w.2)) ∉
        β_box '' Set.prod (Set.Icc (-5 / 4 : ℝ) (5 / 4))
          (Set.prod (Set.Icc (-7 / 8 : ℝ) (7 / 8)) (Set.Icc (-1 / 2 : ℝ) (1 / 2)))) ∧
    (∀ θ ∈ Set.Icc (-(3 / 2) * δ₂) ((3 / 2) * δ₂), ∀ w ∈ openDisk2 1,
      τ₂ (ε * θ, (1 / 4 + (1 / 8) * w.1, (1 / 8) * ε * w.2)) =
        β_box (-θ / δ₂, (3 / 4 - (1 / 8) * w.1, (1 / 8) * w.2))) ∧
    (∀ θ ∈ Set.Icc ((3 / 2) * δ₂) (2 * Real.pi - (3 / 2) * δ₂), ∀ w ∈ openDisk2 1,
      τ₂ (ε * θ, (1 / 4 + (1 / 16) * w.1, (1 / 16) * ε * w.2)) ∉
        β_box '' Set.prod (Set.Icc (-5 / 4 : ℝ) (5 / 4))
          (Set.prod (Set.Icc (-7 / 8 : ℝ) (7 / 8)) (Set.Icc (-1 / 2 : ℝ) (1 / 2)))) ∧
    (∀ w ∈ openDisk2 1,
      (∀ θ ∈ Set.Icc 0 θ_b,
        τ_sum (θ, w) = τ₁ (σ₁ θ, ((1 / 2) * w.1, (1 / 2) * w.2))) ∧
      (∀ θ ∈ Set.Icc θ_b θ_c,
        let d := deriv γ₁ θ
        let spd := Real.sqrt (d.1 ^ 2 + d.2 ^ 2)
        τ_sum (θ, w) =
          β_box ((γ₁ θ).1 - (1 / 16) * w.1 * (d.2 / spd),
            ((γ₁ θ).2 + (1 / 16) * w.1 * (d.1 / spd), (1 / 16) * w.2))) ∧
      (∀ θ ∈ Set.Icc θ_c θ_d,
        τ_sum (θ, w) =
          τ₂ (ε * σ₂ θ, (1 / 4 + (1 / 16) * w.1, (1 / 16) * ε * w.2))) ∧
      (∀ θ ∈ Set.Icc θ_d (2 * Real.pi),
        let d := deriv γ₂ θ
        let spd := Real.sqrt (d.1 ^ 2 + d.2 ^ 2)
        τ_sum (θ, w) =
          β_box ((γ₂ θ).1 - (1 / 16) * w.1 * (d.2 / spd),
            ((γ₂ θ).2 + (1 / 16) * w.1 * (d.1 / spd), (1 / 16) * w.2))))


inductive RBGStep : Knot → ℤ → Knot → ℤ → Knot → ℤ → Knot → ℤ → Prop where
  | isotopy (B₁ : Knot) (b₁ : ℤ) (G₁ : Knot) (g₁ : ℤ) (B₂ G₂ : Knot)
      (Ψ : AmbientIsotopy)
      (hFix : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ rbgTorus3, Ψ.H t x = x)
      (hB : Ψ.H 1 '' Set.range B₁.curve = Set.range B₂.curve)
      (hG : Ψ.H 1 '' Set.range G₁.curve = Set.range G₂.curve) :
      RBGStep B₁ b₁ G₁ g₁ B₂ b₁ G₂ g₁
  | slide_G_over_B (B₁ : Knot) (b₁ : ℤ) (G₁ : Knot) (g₁ : ℤ) (G₂ : Knot) (g₂ : ℤ)
      (hBand : IsFramedBandSum G₁ g₁ B₁ b₁ G₂ g₂ rbgTorus3) :
      RBGStep B₁ b₁ G₁ g₁ B₁ b₁ G₂ g₂
  | slide_B_over_R (B₁ : Knot) (b₁ : ℤ) (G₁ : Knot) (g₁ : ℤ)
      (B₂ : Knot) (b₂ : ℤ) (R_in : Knot)
      (hAvoidB : Disjoint (Set.range B₁.curve) rInDisk3)
      (hAvoidG : Disjoint (Set.range G₁.curve) rInDisk3)
      (hRin : IsInnerRLongitude R_in)
      (hBand : IsFramedBandSum B₁ b₁ R_in 0 B₂ b₂ (rbgTorus3 ∪ Set.range G₁.curve)) :
      RBGStep B₁ b₁ G₁ g₁ B₂ b₂ G₁ g₁


inductive RBGChain : Knot → ℤ → Knot → ℤ → Knot → ℤ → Knot → ℤ → Prop where
  | refl (B : Knot) (b : ℤ) (G : Knot) (g : ℤ) :
      RBGChain B b G g B b G g
  | step (B₁ : Knot) (b₁ : ℤ) (G₁ : Knot) (g₁ : ℤ)
      (B₂ : Knot) (b₂ : ℤ) (G₂ : Knot) (g₂ : ℤ)
      (B₃ : Knot) (b₃ : ℤ) (G₃ : Knot) (g₃ : ℤ)
      (hStep : RBGStep B₁ b₁ G₁ g₁ B₂ b₂ G₂ g₂)
      (hRest : RBGChain B₂ b₂ G₂ g₂ B₃ b₃ G₃ g₃) :
      RBGChain B₁ b₁ G₁ g₁ B₃ b₃ G₃ g₃

def closedCube3 (R : ℝ) : Set R3 :=
  {x : R3 | ∀ i : Fin 3, |x i| ≤ R}


def openCube3 (R : ℝ) : Set R3 :=
  {x : R3 | ∀ i : Fin 3, |x i| < R}


def IsOrientPreservingCubePLEmbed (R : ℝ) (F : R3 → R3) : Prop :=
  0 < R ∧
  ContinuousOn F (closedCube3 R) ∧
  Set.InjOn F (closedCube3 R) ∧
  ∃ planes : List (R3 × ℝ),
    ∀ C : Set R3, C ⊆ closedCube3 R → Convex ℝ C →
      (∀ p ∈ planes, (∀ x ∈ C, inner ℝ p.1 x ≤ p.2) ∨ (∀ x ∈ C, p.2 ≤ inner ℝ p.1 x)) →
      ∃ A : R3 →ᵃ[ℝ] R3,
        0 < LinearMap.det A.linear ∧ Set.EqOn F A C

noncomputable def normSq4 (q : R3 × ℝ) : ℝ :=
  ‖q.1‖ ^ 2 + q.2 ^ 2


noncomputable def inner4 (p q : R3 × ℝ) : ℝ :=
  inner ℝ p.1 q.1 + p.2 * q.2


noncomputable def mobiusUpper (y : R3 × ℝ) : R3 × ℝ :=
  let D := ‖y.1‖ ^ 2 + (y.2 + 1) ^ 2
  ((2 / D) • y.1, (‖y.1‖ ^ 2 + y.2 ^ 2 - 1) / D)

def IsSmoothKnotFamily (Γ : ℝ → ℝ → R3) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry Γ) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ : ℝ, Γ t (θ + 2 * Real.pi) = Γ t θ) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) 1, Set.InjOn (Γ t) (Set.Ico 0 (2 * Real.pi))) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ : ℝ, deriv (Γ t) θ ≠ 0)

noncomputable def plEdgeUnion (V : List R3) : Set R3 :=
  ⋃ i : Fin V.length,
    segment ℝ (V[i.val]'i.isLt)
      (V[(i.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))


def SegmentSimple (V : List R3) : Prop :=
  3 ≤ V.length ∧
  (∀ i : Fin V.length,
    V[i.val]'i.isLt ≠
      V[(i.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ∧
  (∀ i : Fin V.length,
    segment ℝ (V[i.val]'i.isLt)
        (V[(i.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ∩
      segment ℝ (V[(i.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
        (V[(i.val + 2) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ⊆
      {V[(i.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))}) ∧
  (∀ i j : Fin V.length,
    i.val ≠ j.val →
    (i.val + 1) % V.length ≠ j.val →
    (j.val + 1) % V.length ≠ i.val →
    Disjoint
      (segment ℝ (V[i.val]'i.isLt)
        (V[(i.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))))
      (segment ℝ (V[j.val]'j.isLt)
        (V[(j.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))))


def IsReducedSegmentSimple (U : List R3) : Prop :=
  SegmentSimple U ∧
  ∀ k : Fin U.length,
    ¬ Collinear ℝ ({
      U[(k.val + U.length - 1) % U.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)),
      U[k.val]'k.isLt,
      U[(k.val + 1) % U.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} : Set R3)

noncomputable def det2Linear (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) : ℝ :=
  (L (1, 0)).1 * (L (0, 1)).2 - (L (1, 0)).2 * (L (0, 1)).1


def muEdgeCoeff (D : PlanarDiagram) (v κ : List Bool) (r : ℕ) : ℚ :=
  if r < D.length then
    if v.getD r false || (κ.getD (4 * r) false != κ.getD (4 * r + 2) false) then 0
    else
      let sgn : ℚ := (koszulSignInt v r : ℚ)
      if !sameCircleFlat D v (4 * r) (4 * r + 2) then
        sgn * (if κ.getD (4 * r) false then 2 else -2)
      else
        sgn
  else 0


def CubePLStep (R : ℝ) (V₁ V₂ : List R3) : Prop :=
  IsSimplePoly V₁ ∧
  IsSimplePoly V₂ ∧
  plPolyImage V₁ ⊆ closedCube3 R ∧
  plPolyImage V₂ ⊆ closedCube3 R ∧
  (CyclicShiftStep V₁ V₂ ∨
   ElementaryTriangleExpand V₁ V₂ ∨
   ElementaryTriangleExpand V₂ V₁)


abbrev strictSplitsSeg (p : R3 × ℝ) (X Y : R3) : Prop :=
  (inner ℝ p.1 X < p.2 ∧ p.2 < inner ℝ p.1 Y) ∨
  (inner ℝ p.1 Y < p.2 ∧ p.2 < inner ℝ p.1 X)


noncomputable def cutParamFinset (planes : List (R3 × ℝ)) (X Y : R3) : Finset ℝ :=
  insert (0 : ℝ)
    ((planes.filter (fun p => decide (strictSplitsSeg p X Y))).map
      (fun p => (p.2 - inner ℝ p.1 X) / (inner ℝ p.1 Y - inner ℝ p.1 X))).toFinset


noncomputable def subdivEdge (planes : List (R3 × ℝ)) (X Y : R3) : List R3 :=
  ((cutParamFinset planes X Y).sort (· ≤ ·)).map (fun t => (1 - t) • X + t • Y)


noncomputable def subdivChain (planes : List (R3 × ℝ)) (endV : R3) : List R3 → List R3
  | [] => []
  | [x] => subdivEdge planes x endV
  | x :: y :: rest => subdivEdge planes x y ++ subdivChain planes endV (y :: rest)


noncomputable def subdivPoly (planes : List (R3 × ℝ)) (V : List R3) : List R3 :=
  subdivChain planes (V.headD 0) V

noncomputable def inscribedProjR3 (j : Fin 3) : R3 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).toContinuousLinearMap


structure FilteredChainComplex where
  gens : List LinkLeeGen
  homGr : LinkLeeGen → ℤ
  qGr : LinkLeeGen → ℤ
  diff : (LinkLeeGen → ℚ) → (LinkLeeGen → ℚ)


structure BlockPivotSpec where
  isB : LinkLeeGen → Bool
  mate : LinkLeeGen → LinkLeeGen
  sgn : LinkLeeGen → ℚ


noncomputable def rayEdgeCross (qa qb pt : ℝ × ℝ) : Bool :=
  @decide
    (((qa.2 ≤ pt.2 ∧ pt.2 < qb.2) ∨ (qb.2 ≤ pt.2 ∧ pt.2 < qa.2)) ∧
      pt.1 < qa.1 + (pt.2 - qa.2) * (qb.1 - qa.1) / (qb.2 - qa.2))
    (Classical.propDecidable _)


noncomputable def polyEdges2D (P : List R3) : List ((ℝ × ℝ) × (ℝ × ℝ)) :=
  (List.range P.length).map (fun k =>
    (projXY (P.getD k 0), projXY (P.getD ((k + 1) % P.length) 0)))


noncomputable def linkEdges2D (polys : List (List R3)) : List ((ℝ × ℝ) × (ℝ × ℝ)) :=
  polys.flatMap polyEdges2D


noncomputable def rayColor (polys : List (List R3)) (pt : ℝ × ℝ) : Bool :=
  ((linkEdges2D polys).filter (fun e => rayEdgeCross e.1 e.2 pt)).length % 2 == 1


noncomputable def rayGermColor (polys : List (List R3)) (x₀ v : ℝ × ℝ) : Bool :=
  @decide
    (∃ δ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) δ,
      rayColor polys (x₀.1 + ε * v.1, x₀.2 + ε * v.2) = true)
    (Classical.propDecidable _)


structure RawPolyCrossing where
  cU : ℕ
  kU : ℕ
  sU : ℝ
  cO : ℕ
  kO : ℕ
  sO : ℝ
  pt : ℝ × ℝ
  du : ℝ × ℝ
  doVec : ℝ × ℝ
  isPos : Bool


noncomputable def edgePairCrossingOpt (polys : List (List R3))
    (cU kU cO kO : ℕ) : Option RawPolyCrossing :=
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
  let dx1 := a2.1 - a1.1
  let dy1 := a2.2 - a1.2
  let dx2 := b2.1 - b1.1
  let dy2 := b2.2 - b1.2
  let det := dx1 * dy2 - dy1 * dx2
  if @decide (det = 0) (Classical.propDecidable _) then none
  else
    let rx := b1.1 - a1.1
    let ry := b1.2 - a1.2
    let s := (rx * dy2 - ry * dx2) / det
    let t := (rx * dy1 - ry * dx1) / det
    let zU := projZ p1 + s * (projZ p2 - projZ p1)
    let zO := projZ q1 + t * (projZ q2 - projZ q1)
    if @decide (0 < s ∧ s < 1 ∧ 0 < t ∧ t < 1 ∧ zU < zO) (Classical.propDecidable _) then
      let detOU := dx2 * dy1 - dy2 * dx1
      some {
        cU := cU, kU := kU, sU := s,
        cO := cO, kO := kO, sO := t,
        pt := (a1.1 + s * dx1, a1.2 + s * dy1),
        du := (dx1, dy1),
        doVec := (dx2, dy2),
        isPos := @decide (0 < detOU) (Classical.propDecidable _)
      }
    else none


noncomputable def rawCrossingLe (x y : RawPolyCrossing) : Bool :=
  if x.cU != y.cU then decide (x.cU ≤ y.cU)
  else if x.kU != y.kU then decide (x.kU ≤ y.kU)
  else if @decide (x.sU ≠ y.sU) (Classical.propDecidable _) then
    @decide (x.sU ≤ y.sU) (Classical.propDecidable _)
  else if x.cO != y.cO then decide (x.cO ≤ y.cO)
  else if x.kO != y.kO then decide (x.kO ≤ y.kO)
  else @decide (x.sO ≤ y.sO) (Classical.propDecidable _)


noncomputable def rawPolyCrossings (polys : List (List R3)) : List RawPolyCrossing :=
  let unsorted := (List.range polys.length).flatMap (fun cU =>
    (List.range (polys.getD cU []).length).flatMap (fun kU =>
      (List.range polys.length).flatMap (fun cO =>
        (List.range (polys.getD cO []).length).filterMap (fun kO =>
          edgePairCrossingOpt polys cU kU cO kO))))
  unsorted.mergeSort rawCrossingLe


noncomputable def polyEventLe (e₁ e₂ : ℝ × ℕ × ℕ × ℕ) : Bool :=
  if @decide (e₁.1 ≠ e₂.1) (Classical.propDecidable _) then
    @decide (e₁.1 ≤ e₂.1) (Classical.propDecidable _)
  else if e₁.2.1 != e₂.2.1 then decide (e₁.2.1 ≤ e₂.2.1)
  else decide (e₁.2.2.1 ≤ e₂.2.2.1)


noncomputable def compCrossingEvents (crs : List RawPolyCrossing) (c : ℕ) :
    List (ℝ × ℕ × ℕ × ℕ) :=
  let rawEvs := (List.range crs.length).flatMap (fun r =>
    match crs[r]? with
    | none => []
    | some cr =>
        (if cr.cU == c then [((cr.kU : ℝ) + cr.sU, r, 0, 2)] else []) ++
        (if cr.cO == c then
          [((cr.kO : ℝ) + cr.sO, r,
            if cr.isPos then 3 else 1,
            if cr.isPos then 1 else 3)]
         else []))
  rawEvs.mergeSort polyEventLe


def rInTorus3 : Set R3 :=
  {x | (1 / 2 : ℝ) ≤ (x 0) ^ 2 + (x 1) ^ 2 ∧
       (x 0) ^ 2 + (x 1) ^ 2 ≤ (7 / 8 : ℝ) ^ 2 ∧ |x 2| ≤ 1 / 16}


inductive RBGAnnulusStep : Knot → ℤ → Knot → ℤ → Knot → ℤ → Knot → ℤ → Prop where
  | isotopy (B₁ : Knot) (b₁ : ℤ) (G₁ : Knot) (g₁ : ℤ) (B₂ G₂ : Knot)
      (Ψ : AmbientIsotopy)
      (hFix : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ rbgTorus3, Ψ.H t x = x)
      (hB : Ψ.H 1 '' Set.range B₁.curve = Set.range B₂.curve)
      (hG : Ψ.H 1 '' Set.range G₁.curve = Set.range G₂.curve) :
      RBGAnnulusStep B₁ b₁ G₁ g₁ B₂ b₁ G₂ g₁
  | slide_G_over_B (B₁ : Knot) (b₁ : ℤ) (G₁ : Knot) (g₁ : ℤ) (G₂ : Knot) (g₂ : ℤ)
      (hBand : IsFramedBandSum G₁ g₁ B₁ b₁ G₂ g₂ rbgTorus3) :
      RBGAnnulusStep B₁ b₁ G₁ g₁ B₁ b₁ G₂ g₂
  | slide_B_over_R (B₁ : Knot) (b₁ : ℤ) (G₁ : Knot) (g₁ : ℤ)
      (B₂ : Knot) (b₂ : ℤ) (R_in : Knot)
      (hAvoidB : Disjoint (Set.range B₁.curve) rInTorus3)
      (hAvoidG : Disjoint (Set.range G₁.curve) rInTorus3)
      (hRin : IsInnerRLongitude R_in)
      (hBand : IsFramedBandSum B₁ b₁ R_in 0 B₂ b₂ (rbgTorus3 ∪ Set.range G₁.curve)) :
      RBGAnnulusStep B₁ b₁ G₁ g₁ B₂ b₂ G₁ g₁


inductive RBGAnnulusChain : Knot → ℤ → Knot → ℤ → Knot → ℤ → Knot → ℤ → Prop where
  | refl (B : Knot) (b : ℤ) (G : Knot) (g : ℤ) :
      RBGAnnulusChain B b G g B b G g
  | step (B₁ : Knot) (b₁ : ℤ) (G₁ : Knot) (g₁ : ℤ)
      (B₂ : Knot) (b₂ : ℤ) (G₂ : Knot) (g₂ : ℤ)
      (B₃ : Knot) (b₃ : ℤ) (G₃ : Knot) (g₃ : ℤ)
      (hStep : RBGAnnulusStep B₁ b₁ G₁ g₁ B₂ b₂ G₂ g₂)
      (hRest : RBGAnnulusChain B₂ b₂ G₂ g₂ B₃ b₃ G₃ g₃) :
      RBGAnnulusChain B₁ b₁ G₁ g₁ B₃ b₃ G₃ g₃

def det2D (u v : ℝ × ℝ) : ℝ :=
  u.1 * v.2 - u.2 * v.1


def closedSquare2 (R : ℝ) : Set (ℝ × ℝ) :=
  {p | |p.1| ≤ R ∧ |p.2| ≤ R}


def triHull2D (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  convexHull ℝ ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ))


def triEdges2D (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  segment ℝ t.1 t.2.1 ∪ segment ℝ t.2.1 t.2.2 ∪ segment ℝ t.2.2 t.1


def triInt2D (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  triHull2D t \ triEdges2D t


noncomputable def polyEdgeSet2D (Q : List (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  ⋃ i : Fin Q.length,
    segment ℝ (Q[i.val]'i.isLt)
      (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))


def IsSimplePoly2D (Q : List (ℝ × ℝ)) : Prop :=
  3 ≤ Q.length ∧
  (∀ i : Fin Q.length,
    Q[i.val]'i.isLt ≠
      Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ∧
  (∀ i : Fin Q.length,
    segment ℝ (Q[i.val]'i.isLt)
        (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ∩
      segment ℝ (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
        (Q[(i.val + 2) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ⊆
      {Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))}) ∧
  (∀ i j : Fin Q.length,
    i.val ≠ j.val →
    (i.val + 1) % Q.length ≠ j.val →
    (j.val + 1) % Q.length ≠ i.val →
    Disjoint
      (segment ℝ (Q[i.val]'i.isLt)
        (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))))
      (segment ℝ (Q[j.val]'j.isLt)
        (Q[(j.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))))


noncomputable def edgeCrossInt (a b x : ℝ × ℝ) : ℤ :=
  if a.2 ≤ x.2 ∧ x.2 < b.2 then
    if (x.1 - a.1) * (b.2 - a.2) < (b.1 - a.1) * (x.2 - a.2) then 1 else 0
  else if b.2 ≤ x.2 ∧ x.2 < a.2 then
    if (x.1 - b.1) * (a.2 - b.2) < (a.1 - b.1) * (x.2 - b.2) then -1 else 0
  else 0


noncomputable def wRay (Q : List (ℝ × ℝ)) (x : ℝ × ℝ) : ℤ :=
  ((List.finRange Q.length).map (fun i =>
    edgeCrossInt (Q[i.val]'i.isLt)
      (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) x)).sum


def parabolaPoly (M : ℕ) : List (ℝ × ℝ) :=
  List.ofFn (fun m : Fin M => ((m.val : ℝ), (m.val : ℝ) ^ 2))


def squareLoop2D (R : ℝ) : List (ℝ × ℝ) :=
  [(R, -R), (R, R), (-R, R), (-R, -R)]


def WindingEngineSpec : Prop :=
  (∀ a b x : ℝ × ℝ, edgeCrossInt b a x = -edgeCrossInt a b x) ∧
  (∀ a b m x : ℝ × ℝ, m ∈ segment ℝ a b →
    edgeCrossInt a m x + edgeCrossInt m b x = edgeCrossInt a b x) ∧
  (∀ (Q : List (ℝ × ℝ)), 3 ≤ Q.length →
    ∀ (S : Set (ℝ × ℝ)), IsPreconnected S → Disjoint S (polyEdgeSet2D Q) →
      ∀ x₀ ∈ S, ∀ x₁ ∈ S, wRay Q x₀ = wRay Q x₁) ∧
  (∀ (Q : List (ℝ × ℝ)), IsSimplePoly2D Q → ∀ i : Fin Q.length,
    let a := Q[i.val]'i.isLt
    let b := Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
    let mid := ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b)
    let nL := (-(b.2 - a.2), b.1 - a.1)
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      mid + δ • nL ∉ polyEdgeSet2D Q ∧
      mid - δ • nL ∉ polyEdgeSet2D Q ∧
      wRay Q (mid + δ • nL) - wRay Q (mid - δ • nL) = 1) ∧
  (∀ (a b c : ℝ × ℝ) (ε : ℤ),
    (ε = 1 ∨ ε = -1) →
    0 < (ε : ℝ) * det2D (b - a) (c - a) →
    (∀ x : ℝ × ℝ, x ∉ triHull2D (a, b, c) → wRay [a, b, c] x = 0) ∧
    (∀ x : ℝ × ℝ, x ∈ triInt2D (a, b, c) → wRay [a, b, c] x = ε) ∧
    (ε = 1 → ∀ x : ℝ × ℝ, wRay [a, b, c] x = 0 ∨ wRay [a, b, c] x = 1)) ∧
  (∀ R : ℝ, 0 < R → ∀ x : ℝ × ℝ, |x.1| < R → |x.2| < R →
    wRay (squareLoop2D R) x = 1)


def PolyTriangulationData (Q : List (ℝ × ℝ)) (ε : ℤ)
    (tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) : Prop :=
  (ε = 1 ∨ ε = -1) ∧
  (∀ t ∈ tris, t.1 ∈ Q ∧ t.2.1 ∈ Q ∧ t.2.2 ∈ Q ∧
    0 < (ε : ℝ) * det2D (t.2.1 - t.1) (t.2.2 - t.1)) ∧
  List.Pairwise (fun t₁ t₂ => Disjoint (triInt2D t₁) (triInt2D t₂)) tris ∧
  let D : Set (ℝ × ℝ) := ⋃ t ∈ tris, triHull2D t
  polyEdgeSet2D Q ⊆ D ∧
  (∀ x : ℝ × ℝ, x ∉ polyEdgeSet2D Q →
    ((x ∈ D ↔ wRay Q x = ε) ∧ (wRay Q x = 0 ∨ wRay Q x = ε))) ∧
  (ε = 1 → ∀ x : ℝ × ℝ, wRay Q x = 0 ∨ wRay Q x = 1)


def ParabolaHomeoData (Q : List (ℝ × ℝ))
    (tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
    (uTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
    (Φ : ℝ × ℝ → ℝ × ℝ) : Prop :=
  let M := Q.length
  let C := parabolaPoly M
  let convC : Set (ℝ × ℝ) := convexHull ℝ {p | p ∈ C}
  let D : Set (ℝ × ℝ) := ⋃ t ∈ tris, triHull2D t
  uTris.length = tris.length ∧
  (⋃ u ∈ uTris, triHull2D u) = convC ∧
  (∀ t ∈ tris, t.1 ∈ Q ∧ t.2.1 ∈ Q ∧ t.2.2 ∈ Q ∧ 0 < det2D (t.2.1 - t.1) (t.2.2 - t.1)) ∧
  (∀ u ∈ uTris, 0 < det2D (u.2.1 - u.1) (u.2.2 - u.1)) ∧
  Set.BijOn Φ convC D ∧
  Φ '' polyEdgeSet2D C = polyEdgeSet2D Q ∧
  (∀ k : Fin tris.length, ∀ hk : k.val < uTris.length,
    let u := uTris[k.val]'hk
    let t := tris[k.val]'k.isLt
    Φ '' triHull2D u = triHull2D t ∧
    ∃ m00 m01 m10 m11 b0 b1 : ℝ,
      0 < m00 * m11 - m01 * m10 ∧
      ∀ p ∈ triHull2D u,
        Φ p = (m00 * p.1 + m01 * p.2 + b0, m10 * p.1 + m11 * p.2 + b1)) ∧
  (∀ i : Fin M, ∀ α ∈ Set.Icc (0 : ℝ) 1,
    let ci : ℝ × ℝ := ((i.val : ℝ), (i.val : ℝ) ^ 2)
    let j : ℕ := (i.val + 1) % M
    let ci1 : ℝ × ℝ := ((j : ℝ), (j : ℝ) ^ 2)
    let qi := Q[i.val]'i.isLt
    let qi1 := Q[j]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
    Φ ((1 - α) • ci + α • ci1) = (1 - α) • qi + α • qi1)

def rotList2D (L : List (ℝ × ℝ)) (u : ℕ) : List (ℝ × ℝ) :=
  L.drop u ++ L.take u


def chordPolyLeft (L : List (ℝ × ℝ)) (d : ℕ) : List (ℝ × ℝ) :=
  L.take (d + 1)


def chordPolyRight (L : List (ℝ × ℝ)) (d : ℕ) : List (ℝ × ℝ) :=
  match L with
  | [] => []
  | x₀ :: _ => x₀ :: L.drop d


def StrictConvexCCW (C : List (ℝ × ℝ)) : Prop :=
  ∀ i j k : ℕ, ∀ hij : i < j, ∀ hjk : j < k, ∀ hk : k < C.length,
    (0 : ℝ) < det2D (C[j]'(Nat.lt_trans hjk hk) - C[i]'(Nat.lt_trans hij (Nat.lt_trans hjk hk)))
              (C[k]'hk - C[i]'(Nat.lt_trans hij (Nat.lt_trans hjk hk)))


def ConvexHomeoData (Q C : List (ℝ × ℝ))
    (tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
    (uTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
    (Φ : ℝ × ℝ → ℝ × ℝ) : Prop :=
  let M := Q.length
  let convC : Set (ℝ × ℝ) := convexHull ℝ {p | p ∈ C}
  let D : Set (ℝ × ℝ) := ⋃ t ∈ tris, triHull2D t
  C.length = M ∧
  uTris.length = tris.length ∧
  (⋃ u ∈ uTris, triHull2D u) = convC ∧
  (∀ t ∈ tris, t.1 ∈ Q ∧ t.2.1 ∈ Q ∧ t.2.2 ∈ Q ∧ (0 : ℝ) < det2D (t.2.1 - t.1) (t.2.2 - t.1)) ∧
  (∀ u ∈ uTris, (0 : ℝ) < det2D (u.2.1 - u.1) (u.2.2 - u.1)) ∧
  Set.BijOn Φ convC D ∧
  Φ '' polyEdgeSet2D C = polyEdgeSet2D Q ∧
  (∀ k : Fin tris.length, ∀ hk : k.val < uTris.length,
    let u := uTris[k.val]'hk
    let t := tris[k.val]'k.isLt
    Φ '' triHull2D u = triHull2D t ∧
    ∃ m00 m01 m10 m11 b0 b1 : ℝ,
      (0 : ℝ) < m00 * m11 - m01 * m10 ∧
      ∀ p ∈ triHull2D u,
        Φ p = (m00 * p.1 + m01 * p.2 + b0, m10 * p.1 + m11 * p.2 + b1)) ∧
  (∀ i : Fin M, ∀ hiC : i.val < C.length, ∀ hjC : (i.val + 1) % M < C.length,
    ∀ α ∈ Set.Icc (0 : ℝ) 1,
    let ci := C[i.val]'hiC
    let ci1 := C[(i.val + 1) % M]'hjC
    let qi := Q[i.val]'i.isLt
    let qi1 := Q[(i.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
    Φ ((1 - α) • ci + α • ci1) = (1 - α) • qi + α • qi1)

inductive SkelVert where
  | crossing (r : Fin 11)
  | arcInt (a : ℕ) (k : ℕ)
  | box (b : Fin 6)


instance instDecidableEqSkelVert : DecidableEq SkelVert := fun x y =>
  match x, y with
  | SkelVert.crossing r₁, SkelVert.crossing r₂ =>
      if h : r₁ = r₂ then isTrue (h ▸ rfl)
      else isFalse (fun heq => by injection heq with hr; exact h hr)
  | SkelVert.arcInt a₁ k₁, SkelVert.arcInt a₂ k₂ =>
      if h : a₁ = a₂ ∧ k₁ = k₂ then isTrue (by rw [h.1, h.2])
      else isFalse (fun heq => by injection heq with ha hk; exact h ⟨ha, hk⟩)
  | SkelVert.box b₁, SkelVert.box b₂ =>
      if h : b₁ = b₂ then isTrue (h ▸ rfl)
      else isFalse (fun heq => by injection heq with hb; exact h hb)
  | SkelVert.crossing _, SkelVert.arcInt _ _ => isFalse (by intro h; injection h)
  | SkelVert.crossing _, SkelVert.box _ => isFalse (by intro h; injection h)
  | SkelVert.arcInt _ _, SkelVert.crossing _ => isFalse (by intro h; injection h)
  | SkelVert.arcInt _ _, SkelVert.box _ => isFalse (by intro h; injection h)
  | SkelVert.box _, SkelVert.crossing _ => isFalse (by intro h; injection h)
  | SkelVert.box _, SkelVert.arcInt _ _ => isFalse (by intro h; injection h)


def purePsi (D : PlanarDiagram) (v κ : List Bool) : LeeGen → ℚ :=
  fun g =>
    if (allValidLeeGens D).contains g && (g.1 == v) then
      ((circleRepsFlat D v).map (fun p =>
        if (!κ.getD p false) && g.2.getD p false then (-1 : ℚ) else 1)).prod
    else 0


def DiagramCircleSpec (D : PlanarDiagram) : Prop :=
  let n := D.length
  1 ≤ n ∧
  (diagramAllArcsFlat D).length = 4 * n ∧
  (∀ p < 4 * n,
    sigmaArcFlat D p < 4 * n ∧
    sigmaArcFlat D p ≠ p ∧
    sigmaArcFlat D (sigmaArcFlat D p) = p ∧
    (diagramAllArcsFlat D).getD (sigmaArcFlat D p) 0 = (diagramAllArcsFlat D).getD p 0) ∧
  (∀ p q : ℕ, p < 4 * n → q < 4 * n → p ≠ q →
    (diagramAllArcsFlat D).getD p 0 = (diagramAllArcsFlat D).getD q 0 →
    sigmaArcFlat D p = q) ∧
  (∀ (v : List Bool) (p : ℕ), p < 4 * n →
    sigmaResFlat v p < 4 * n ∧ sigmaResFlat v (sigmaResFlat v p) = p) ∧
  (∀ (v : List Bool) (p : ℕ), p < 4 * n →
    p ∈ circleOfFlat D v p ∧
    (∀ x ∈ circleOfFlat D v p,
      x < 4 * n ∧
      sigmaArcFlat D x ∈ circleOfFlat D v p ∧
      sigmaResFlat v x ∈ circleOfFlat D v p) ∧
    (∀ S : Set ℕ, p ∈ S →
      (∀ x ∈ S, x < 4 * n → sigmaArcFlat D x ∈ S ∧ sigmaResFlat v x ∈ S) →
      ∀ x ∈ circleOfFlat D v p, x ∈ S)) ∧
  (∀ (v : List Bool) (p q : ℕ), p < 4 * n → q < 4 * n →
    sameCircleFlat D v p q = sameCircleFlat D v q p) ∧
  (∀ (v : List Bool) (p q w : ℕ), p < 4 * n →
    sameCircleFlat D v p q = true → sameCircleFlat D v q w = true →
    sameCircleFlat D v p w = true) ∧
  (∀ v : List Bool,
    (circleRepsFlat D v).Nodup ∧
    (∀ r ∈ circleRepsFlat D v, r < 4 * n) ∧
    (∀ r₁ ∈ circleRepsFlat D v, ∀ r₂ ∈ circleRepsFlat D v, r₁ ≠ r₂ →
      sameCircleFlat D v r₁ r₂ = false) ∧
    (∀ q < 4 * n, ∃ r ∈ circleRepsFlat D v, sameCircleFlat D v r q = true)) ∧
  (∀ v f : List Bool, isValidLeeGen D (v, f) = true ↔
    (v.length = n ∧ f.length = 4 * n ∧
      ∀ p < 4 * n, ∀ x ∈ circleOfFlat D v p, f.getD x false = f.getD p false)) ∧
  (∀ v : List Bool,
    (allCircleLabelingsFlat D v).Nodup ∧
    (v.length = n → ∀ f : List Bool, f ∈ allCircleLabelingsFlat D v ↔ isValidLeeGen D (v, f) = true)) ∧
  (allValidLeeGens D).Nodup ∧
  (∀ g : LeeGen, g ∈ allValidLeeGens D ↔ isValidLeeGen D g = true)


def BinaryCircleSurgery (D₁ D₂ : PlanarDiagram) (v₁ v₂ : List Bool) (x₁ x₂ y₁ y₂ : ℕ) : Prop :=
  D₂.length = D₁.length ∧
  v₁.length = D₁.length ∧
  v₂.length = D₁.length ∧
  x₁ < 4 * D₁.length ∧ x₂ < 4 * D₁.length ∧
  y₁ < 4 * D₁.length ∧ y₂ < 4 * D₁.length ∧
  x₁ ∈ circleOfFlat D₂ v₂ y₁ ∧ x₂ ∈ circleOfFlat D₂ v₂ y₂ ∧
  (sameCircleFlat D₁ v₁ x₁ x₂ = false →
    (∀ p : ℕ, p ∈ circleOfFlat D₂ v₂ y₁ ↔
      p ∈ circleOfFlat D₁ v₁ x₁ ∨ p ∈ circleOfFlat D₁ v₁ x₂) ∧
    (∀ q < 4 * D₁.length, q ∉ circleOfFlat D₂ v₂ y₁ →
      ∀ p : ℕ, p ∈ circleOfFlat D₂ v₂ q ↔ p ∈ circleOfFlat D₁ v₁ q) ∧
    (circleRepsFlat D₂ v₂).length + 1 = (circleRepsFlat D₁ v₁).length) ∧
  (sameCircleFlat D₁ v₁ x₁ x₂ = true →
    sameCircleFlat D₂ v₂ y₁ y₂ = false ∧
    (∀ p : ℕ, p ∈ circleOfFlat D₁ v₁ x₁ ↔
      p ∈ circleOfFlat D₂ v₂ y₁ ∨ p ∈ circleOfFlat D₂ v₂ y₂) ∧
    (∀ q < 4 * D₁.length, q ∉ circleOfFlat D₁ v₁ x₁ →
      ∀ p : ℕ, p ∈ circleOfFlat D₂ v₂ q ↔ p ∈ circleOfFlat D₁ v₁ q) ∧
    (circleRepsFlat D₂ v₂).length = (circleRepsFlat D₁ v₁).length + 1)


def LexLt2D (p q : ℝ × ℝ) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

noncomputable def q64ToR3 (q : ℤ × ℤ × ℤ) : R3 :=
  BraidClosure.mkR3 ((q.1 : ℝ) / 64) ((q.2.1 : ℝ) / 64) ((q.2.2 : ℝ) / 64)


structure CombMan3 where
  n : ℕ
  pos : Fin n → R3
  tets : List (Fin n × Fin n × Fin n × Fin n)
  oldBdry : List (Finset (Fin n))


def dot2D (a b : ℝ × ℝ) : ℝ :=
  a.1 * b.1 + a.2 * b.2


noncomputable def liftPt2D (z : ℝ) (p : ℝ × ℝ) : R3 :=
  BraidClosure.mkR3 p.1 p.2 z


noncomputable def z3ToR3 (q : ℤ × ℤ × ℤ) : R3 :=
  BraidClosure.mkR3 (q.1 : ℝ) (q.2.1 : ℝ) (q.2.2 : ℝ)


structure BdryChartCell2D where
  halfPlanes : List ((ℝ × ℝ) × ℝ)
  m00 : ℝ
  m01 : ℝ
  m10 : ℝ
  m11 : ℝ
  b0 : ℝ
  b1 : ℝ


def bdryChartCellEval (c : BdryChartCell2D) (p : ℝ × ℝ) : ℝ × ℝ :=
  (c.m00 * p.1 + c.m01 * p.2 + c.b0, c.m10 * p.1 + c.m11 * p.2 + c.b1)


def bdryChartCellDet (c : BdryChartCell2D) : ℝ :=
  c.m00 * c.m11 - c.m01 * c.m10


def bdryChartHalfPlaneSet (H : List ((ℝ × ℝ) × ℝ)) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | ∀ h ∈ H, h.1.1 * p.1 + h.1.2 * p.2 ≤ h.2}


structure CollarColumnChart where
  φ : R3 → R3
  P : R3 → R3
  P_inv : R3 → R3
  hat : R3 → ℝ


structure GraftContext where
  baseCr : PlanarDiagram
  baseCc : List Bool
  baseSc : List ℕ
  la0 : ℕ
  la1 : ℕ
  la2 : ℕ
  oa0 : ℕ
  oa1 : ℕ
  oa2 : ℕ
  lb0 : ℕ
  lb1 : ℕ
  lb2 : ℕ
  ob0 : ℕ
  ob1 : ℕ
  ob2 : ℕ
  numFree : ℕ
  freeRightColor : List Bool
  numSecondComps : ℕ
  freeSurfComp : List ℕ
  sT : ℕ
  sM : ℕ
  sB : ℕ


inductive ModelAction where
  | relabel (img : List ℕ)
  | swap (r : ℕ)
  | r2Add (v : R2Variant)
  | r3Slide (lToR : Bool)


noncomputable def scaleZ3 (ε : ℝ) (x : R3) : R3 :=
  BraidClosure.mkR3 (x 0) (x 1) (ε * x 2)


structure ZHCombMan3 where
  n : ℕ
  tets : List (Fin n × Fin n × Fin n × Fin n)


structure ZHLoopMan3 (N_base : ℕ) where
  n : ℕ
  starPos : Fin n → Fin n → R3
  baseVert : Fin n → (Fin N_base → ℝ)
  tets : List (Fin n × Fin n × Fin n × Fin n)
  oldBdry : List (Finset (Fin n))


structure PBTCCombSurf2 where
  n : ℕ
  tris : List (Fin n × Fin n × Fin n)


def pcr_edgeHalfPlane2D (p q : ℝ × ℝ) : (ℝ × ℝ) × ℝ :=
  ((q.2 - p.2, -(q.1 - p.1)), (q.2 - p.2) * p.1 - (q.1 - p.1) * p.2)


def pcr_triHalfPlanes2D (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) : List ((ℝ × ℝ) × ℝ) :=
  [pcr_edgeHalfPlane2D t.1 t.2.1,
   pcr_edgeHalfPlane2D t.2.1 t.2.2,
   pcr_edgeHalfPlane2D t.2.2 t.1]


inductive PSSPAExpr (k : ℕ) where
  | var (i : Fin k) : PSSPAExpr k
  | const (c : ℝ) : PSSPAExpr k
  | add (e₁ e₂ : PSSPAExpr k) : PSSPAExpr k
  | smul (c : ℝ) (e : PSSPAExpr k) : PSSPAExpr k
  | max (e₁ e₂ : PSSPAExpr k) : PSSPAExpr k
  | min (e₁ e₂ : PSSPAExpr k) : PSSPAExpr k


inductive HSTopKey (M₀ M_s : ℕ) where
  | cent (c : ℕ)
  | intBase (w : ℕ)
  | mid (c u : ℕ)
  | edgeD (u v : ℕ)
  | wedge (m : Fin M_s)
  | pkInt (k : Fin M₀) (r : ℕ)


def hsTopKeyCode {M₀ M_s : ℕ} : HSTopKey M₀ M_s → Fin 6 × ℕ × ℕ
  | .cent c => (0, c, 0)
  | .intBase w => (1, w, 0)
  | .mid c u => (2, c, u)
  | .edgeD u v => (3, u, v)
  | .wedge m => (4, m.val, 0)
  | .pkInt k r => (5, k.val, r)


instance instDecidableEqHSTopKey (M₀ M_s : ℕ) : DecidableEq (HSTopKey M₀ M_s) :=
  fun x y => decidable_of_iff (hsTopKeyCode x = hsTopKeyCode y) ⟨fun h => by
    cases x <;> cases y <;> simp [hsTopKeyCode] at h
    · exact h ▸ rfl
    · exact h ▸ rfl
    · exact h.1 ▸ h.2 ▸ rfl
    · exact h.1 ▸ h.2 ▸ rfl
    · exact congrArg HSTopKey.wedge (Fin.ext h)
    · exact (Fin.ext h.1) ▸ h.2 ▸ rfl,
    fun h => h ▸ rfl⟩


noncomputable def tau1Pos (t : ℝ) : ℝ :=
  if t ≤ 1 then t
  else
    let k : ℕ := (Int.floor t).toNat
    2 - ((1 / 2 : ℝ) ^ (k - 1)) * (1 - (t - (k : ℝ)) / 2)


noncomputable def tau1 (t : ℝ) : ℝ :=
  if 0 ≤ t then tau1Pos t else -tau1Pos (-t)


noncomputable def psiVert (u : R3) : R3 :=
  BraidClosure.mkR3 (u 0) (u 1) (tau1 (u 2))

def openChainSet2D (C : List (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  ⋃ (i : ℕ) (hi : i + 1 < C.length),
    segment ℝ (C[i]'(Nat.lt_of_succ_lt hi)) (C[i + 1]'hi)


def IsOpenSimpleChain2D (C : List (ℝ × ℝ)) : Prop :=
  2 ≤ C.length ∧
  (∀ (i : ℕ) (hi : i + 1 < C.length),
    C[i]'(Nat.lt_of_succ_lt hi) ≠ C[i + 1]'hi) ∧
  (∀ (i : ℕ) (hi : i + 2 < C.length),
    segment ℝ (C[i]'(Nat.lt_trans (Nat.lt_succ_self i) (Nat.lt_of_succ_lt hi)))
        (C[i + 1]'(Nat.lt_of_succ_lt hi)) ∩
      segment ℝ (C[i + 1]'(Nat.lt_of_succ_lt hi)) (C[i + 2]'hi) ⊆
      {C[i + 1]'(Nat.lt_of_succ_lt hi)}) ∧
  (∀ (i j : ℕ) (hi : i + 1 < C.length) (hj : j + 1 < C.length),
    i + 1 < j →
    Disjoint
      (segment ℝ (C[i]'(Nat.lt_of_succ_lt hi)) (C[i + 1]'hi))
      (segment ℝ (C[j]'(Nat.lt_of_succ_lt hj)) (C[j + 1]'hj)))

inductive IsLatticePA4 : (R3 × ℝ → ℝ) → Prop
  | aff (w : R3) (a c : ℝ) : IsLatticePA4 (fun q => inner ℝ w q.1 + a * q.2 + c)
  | smul (r : ℝ) {f : R3 × ℝ → ℝ} : IsLatticePA4 f → IsLatticePA4 (fun q => r * f q)
  | add {f g : R3 × ℝ → ℝ} : IsLatticePA4 f → IsLatticePA4 g → IsLatticePA4 (fun q => f q + g q)
  | sub {f g : R3 × ℝ → ℝ} : IsLatticePA4 f → IsLatticePA4 g → IsLatticePA4 (fun q => f q - g q)
  | max {f g : R3 × ℝ → ℝ} : IsLatticePA4 f → IsLatticePA4 g → IsLatticePA4 (fun q => max (f q) (g q))
  | min {f g : R3 × ℝ → ℝ} : IsLatticePA4 f → IsLatticePA4 g → IsLatticePA4 (fun q => min (f q) (g q))


structure AnnBdryChart4D where
  y₀ : R3
  ρ : ℝ
  φ_ext : R3 → R3
  φ_inv_ext : R3 → R3
  hat : R3 → ℝ


structure AlignedCollarChart where
  S_supp : Set R3
  S_midOpen : Set R3
  S_midAmb : Set R3
  S_fullOpen : Set R3
  S_trim : Set R3
  S_ext : Set R3
  Ψ : R3 → R3
  Ψ_inv : R3 → R3
  baseHat : R3 → ℝ


inductive PicSkelVert where
  | crossing (r : Fin 55)
  | arcInt (a : ℕ) (k : ℕ)
  | box (b : Fin 6)


instance instDecidableEqPicSkelVert : DecidableEq PicSkelVert := fun x y =>
  match x, y with
  | PicSkelVert.crossing r₁, PicSkelVert.crossing r₂ =>
      if h : r₁ = r₂ then isTrue (h ▸ rfl)
      else isFalse (fun heq => by injection heq with hr; exact h hr)
  | PicSkelVert.arcInt a₁ k₁, PicSkelVert.arcInt a₂ k₂ =>
      if h : a₁ = a₂ ∧ k₁ = k₂ then isTrue (by rw [h.1, h.2])
      else isFalse (fun heq => by injection heq with ha hk; exact h ⟨ha, hk⟩)
  | PicSkelVert.box b₁, PicSkelVert.box b₂ =>
      if h : b₁ = b₂ then isTrue (h ▸ rfl)
      else isFalse (fun heq => by injection heq with hb; exact h hb)
  | PicSkelVert.crossing _, PicSkelVert.arcInt _ _ => isFalse (by intro h; injection h)
  | PicSkelVert.crossing _, PicSkelVert.box _ => isFalse (by intro h; injection h)
  | PicSkelVert.arcInt _ _, PicSkelVert.crossing _ => isFalse (by intro h; injection h)
  | PicSkelVert.arcInt _ _, PicSkelVert.box _ => isFalse (by intro h; injection h)
  | PicSkelVert.box _, PicSkelVert.crossing _ => isFalse (by intro h; injection h)
  | PicSkelVert.box _, PicSkelVert.arcInt _ _ => isFalse (by intro h; injection h)


structure R3LocalTriadData where
  ckT : ℕ × ℕ
  ckM : ℕ × ℕ
  ckB : ℕ × ℕ
  crTM₁ : RawPolyCrossing
  crTB₁ : RawPolyCrossing
  crMB₁ : RawPolyCrossing
  crTM₂ : RawPolyCrossing
  crTB₂ : RawPolyCrossing
  crMB₂ : RawPolyCrossing


structure fle_BBox3 where
  xlo : ℤ
  xhi : ℤ
  ylo : ℤ
  yhi : ℤ
  zlo : ℤ
  zhi : ℤ


inductive fle_BVH (α : Type) where
  | empty : fle_BVH α
  | leaf  : fle_BBox3 → α → fle_BVH α
  | node  : fle_BBox3 → fle_BVH α → fle_BVH α → fle_BVH α


structure fle_ItemBig where
  idx  : ℕ
  ball : fle_BBox3
  bes  : fle_BBox3
  es   : List (ℤ × ℤ × ℤ)
  btr  : fle_BBox3
  tr   : List (ℤ × ℤ × ℤ)
  bts  : fle_BBox3
  ts   : List (ℤ × ℤ × ℤ)
  vm0  : ℤ × ℤ × ℤ
  vm1  : ℤ × ℤ × ℤ


structure fle_BlueItemBig where
  ball : fle_BBox3
  beb  : fle_BBox3
  eb   : List (ℤ × ℤ × ℤ)
  btb  : fle_BBox3
  tb   : List (ℤ × ℤ × ℤ)
  bp0  : ℤ × ℤ × ℤ
  bp1  : ℤ × ℤ × ℤ


inductive csus_rvf_StdCone2 : Type
  | full
  | upperHalf
  | firstQuad
  | reflexThreeQuad


inductive Z3EdgeBVH where
  | leaf (x0 x1 y0 y1 z0 z1 : ℤ) (P Q : ℤ × ℤ × ℤ)
  | node (sz : ℕ) (x0 x1 y0 y1 z0 z1 : ℤ) (L R : Z3EdgeBVH)


inductive R3StrandId where
  | T | M | B


instance instDecidableEqR3StrandId : DecidableEq R3StrandId := fun x y =>
  match x, y with
  | .T, .T => isTrue rfl
  | .M, .M => isTrue rfl
  | .B, .B => isTrue rfl
  | .T, .M => isFalse (by intro h; injection h)
  | .T, .B => isFalse (by intro h; injection h)
  | .M, .T => isFalse (by intro h; injection h)
  | .M, .B => isFalse (by intro h; injection h)
  | .B, .T => isFalse (by intro h; injection h)
  | .B, .M => isFalse (by intro h; injection h)


inductive R3CompItem where
  | ext (r : ℕ) (isOver : Bool)
  | loc (X : R3StrandId) (isSecond : Bool)


instance instDecidableEqR3CompItem : DecidableEq R3CompItem := fun x y =>
  match x, y with
  | .ext r₁ b₁, .ext r₂ b₂ =>
      if h : r₁ = r₂ ∧ b₁ = b₂ then isTrue (by rw [h.1, h.2])
      else isFalse (fun heq => by injection heq with hr hb; exact h ⟨hr, hb⟩)
  | .loc X₁ b₁, .loc X₂ b₂ =>
      if h : X₁ = X₂ ∧ b₁ = b₂ then isTrue (by rw [h.1, h.2])
      else isFalse (fun heq => by injection heq with hX hb; exact h ⟨hX, hb⟩)
  | .ext _ _, .loc _ _ => isFalse (by intro h; injection h)
  | .loc _ _, .ext _ _ => isFalse (by intro h; injection h)


abbrev KhFrac : Type := Bool × ℕ × ℕ


inductive KhNatTrie (α : Type) where
  | empty : KhNatTrie α
  | node : Option α → KhNatTrie α → KhNatTrie α → KhNatTrie α


abbrev KhMatching : Type := List (ℕ × ℕ)

abbrev KhCobLinComb : Type := List (ℕ × KhFrac)


structure KhSmoothData where
  bNew : List ℕ
  mNew : KhMatching
  loops : List (List ℕ)
  glues : List (ℕ × ℕ)
  openPairs : List (ℕ × ℕ)


structure KhTangleDeg where
  h : ℤ
  objs : List (KhMatching × ℤ)
  diff : List ((ℕ × ℕ) × KhCobLinComb)


structure KhTangleComplex where
  frontier : List ℕ
  degs : List KhTangleDeg


structure KhClosedThreeTerm where
  n0 : ℕ
  n1 : ℕ
  n2 : ℕ
  dInByTgt : KhNatTrie (List (ℕ × KhFrac))
  dOutByTgt : KhNatTrie (List (ℕ × KhFrac))


structure KhPairPrecomp where
  frontier : List ℕ
  n0 : ℕ
  n1 : ℕ
  n2 : ℕ
  mTrie : KhNatTrie KhMatching
  midLTrie : KhNatTrie (KhNatTrie ℕ)
  midRTrie : KhNatTrie (KhNatTrie ℕ)
  pairTrie : KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (ℕ × KhNatTrie ℕ))))
  outLTrie : KhNatTrie (KhNatTrie (List (ℕ × KhCobLinComb)))
  outRTrie : KhNatTrie (KhNatTrie (List (ℕ × KhCobLinComb)))
  activePairs : List (ℤ × ℕ × ℤ × ℕ)


structure StarCollarData (R : ℕ) (X : ℕ → R3 × ℝ) (v₀ k : ℕ) where
  hk : k = 2 ∨ k = 3
  sv : ℝ
  hsv : sv = 1 ∨ sv = -1
  bdyEdges : Fin (2 * k) → ℕ × ℕ
  lowRuns : Fin k → List ℕ
  highRuns : Fin k → List ℕ
  nextIn : Equiv.Perm (Fin k)
  extChains : Fin k → List (ℕ × ℕ)
  bgCycles : List (List (ℕ × ℕ))
  q_m : ℕ
  inSurf_m : Fin k → ℕ
  bgScs_m : List ℕ
  r_ext : ℝ
  ρ_out : ℝ
  ρ_in : ℝ


structure TwoChordSaddleWitness
    (polys₁ : List (List R3)) (scs₁ : List ℕ) (q₁ : ℕ)
    (polys₂ : List (List R3)) (scs₂ : List ℕ) (q₂ : ℕ) where
  isMerge : Bool
  extA : List R3
  extB : List R3
  chAB : List R3
  chCD : List R3
  chAD : List R3
  chCB : List R3
  bgPolys : List (List R3)
  p₀ : ℝ × ℝ
  r₀ : ℝ
  cr_a : RawPolyCrossing
  cr_b : RawPolyCrossing
  cr_c : RawPolyCrossing
  cr_d : RawPolyCrossing
  r_a : Fin (rawPolyCrossings polys₁).length
  r_b : Fin (rawPolyCrossings polys₁).length
  r_c : Fin (rawPolyCrossings polys₁).length
  r_d : Fin (rawPolyCrossings polys₁).length
  hr₀ : 0 < r₀
  hextA : 7 ≤ extA.length
  hextB : 7 ≤ extB.length
  hchAB : 1 ≤ chAB.length
  hchCD : 1 ≤ chCD.length
  hchAD : 1 ≤ chAD.length
  hchCB : 1 ≤ chCB.length
  htop :
    (isMerge = true ∧
      ∃ (α₁ α₂ : ℕ) (bgScs : List ℕ),
        polys₁ = [extA ++ chAB, extB ++ chCD] ++ bgPolys ∧
        polys₂ = [extA ++ chAD ++ extB ++ chCB] ++ bgPolys ∧
        scs₁ = [α₁, α₂] ++ bgScs ∧
        (if α₁ = α₂ then
           q₂ = q₁ ∧ scs₂ = [α₁] ++ bgScs
         else
           q₂ = q₁ - 1 ∧
           scs₂ = [mergeSurfIdx α₁ α₂ α₁] ++ bgScs.map (mergeSurfIdx α₁ α₂))) ∨
    (isMerge = false ∧
      ∃ (α : ℕ) (bgScs : List ℕ),
        polys₁ = [extA ++ chCD ++ extB ++ chAB] ++ bgPolys ∧
        polys₂ = [extA ++ chCB, extB ++ chAD] ++ bgPolys ∧
        scs₁ = [α] ++ bgScs ∧
        q₂ = q₁ ∧
        scs₂ = [α, α] ++ bgScs)
  hBallVerts :
    ∀ v ∈ [extA.getD 0 0, extA.getD (extA.length - 1) 0,
           extB.getD 0 0, extB.getD (extB.length - 1) 0] ++
            chAB ++ chCD ++ chAD ++ chCB,
      projXY v ∈ Metric.closedBall p₀ r₀
  hCrOut₁ : ∀ cr ∈ rawPolyCrossings polys₁, cr.pt ∉ Metric.closedBall p₀ r₀
  hCrOut₂ : ∀ cr ∈ rawPolyCrossings polys₂, cr.pt ∉ Metric.closedBall p₀ r₀
  hFreeMidOut₁ :
    ∀ c < polys₁.length,
      (compCrossingEvents (rawPolyCrossings polys₁) c).isEmpty = true →
      let P := polys₁.getD c []
      let a := projXY (P.getD 0 0)
      let b := projXY (P.getD 1 0)
      ((a.1 + b.1) / 2, (a.2 + b.2) / 2) ∉ Metric.closedBall p₀ r₀
  hActive₁ :
    ∀ cr ∈ rawPolyCrossings polys₁,
      (isMerge = true →
        (cr.cU = 0 → 1 ≤ cr.kU ∧ cr.kU < extA.length - 2) ∧
        (cr.cO = 0 → 1 ≤ cr.kO ∧ cr.kO < extA.length - 2) ∧
        (cr.cU = 1 → 1 ≤ cr.kU ∧ cr.kU < extB.length - 2) ∧
        (cr.cO = 1 → 1 ≤ cr.kO ∧ cr.kO < extB.length - 2)) ∧
      (isMerge = false →
        (cr.cU = 0 → (1 ≤ cr.kU ∧ cr.kU < extA.length - 2) ∨
          (extA.length + chCD.length + 1 ≤ cr.kU ∧
            cr.kU < extA.length + chCD.length + extB.length - 2)) ∧
        (cr.cO = 0 → (1 ≤ cr.kO ∧ cr.kO < extA.length - 2) ∨
          (extA.length + chCD.length + 1 ≤ cr.kO ∧
            cr.kO < extA.length + chCD.length + extB.length - 2)))
  hActive₂ :
    ∀ cr ∈ rawPolyCrossings polys₂,
      (isMerge = true →
        (cr.cU = 0 → (1 ≤ cr.kU ∧ cr.kU < extA.length - 2) ∨
          (extA.length + chAD.length + 1 ≤ cr.kU ∧
            cr.kU < extA.length + chAD.length + extB.length - 2)) ∧
        (cr.cO = 0 → (1 ≤ cr.kO ∧ cr.kO < extA.length - 2) ∨
          (extA.length + chAD.length + 1 ≤ cr.kO ∧
            cr.kO < extA.length + chAD.length + extB.length - 2))) ∧
      (isMerge = false →
        (cr.cU = 0 → 1 ≤ cr.kU ∧ cr.kU < extA.length - 2) ∧
        (cr.cO = 0 → 1 ≤ cr.kO ∧ cr.kO < extA.length - 2) ∧
        (cr.cU = 1 → 1 ≤ cr.kU ∧ cr.kU < extB.length - 2) ∧
        (cr.cO = 1 → 1 ≤ cr.kO ∧ cr.kO < extB.length - 2))
  hr_a : (rawPolyCrossings polys₁)[r_a.val]'r_a.isLt = cr_a
  hr_b : (rawPolyCrossings polys₁)[r_b.val]'r_b.isLt = cr_b
  hr_c : (rawPolyCrossings polys₁)[r_c.val]'r_c.isLt = cr_c
  hr_d : (rawPolyCrossings polys₁)[r_d.val]'r_d.isLt = cr_d
  hFlankA :
    let c_a : ℕ := 0
    let k_a : ℕ := if isMerge then extA.length - 3 else extA.length + chCD.length + extB.length - 3
    cr_a.cO = c_a ∧ cr_a.kO = k_a ∧ cr_a.isPos = true ∧
    ∀ cr ∈ rawPolyCrossings polys₁,
      ((cr.cU = c_a ∧ cr.kU = k_a) ∨ (cr.cO = c_a ∧ cr.kO = k_a)) →
      cr = cr_a ∧ ¬ (cr.cU = c_a ∧ cr.kU = k_a)
  hFlankB :
    cr_b.cU = 0 ∧ cr_b.kU = 1 ∧
    ∀ cr ∈ rawPolyCrossings polys₁,
      ((cr.cU = 0 ∧ cr.kU = 1) ∨ (cr.cO = 0 ∧ cr.kO = 1)) →
      cr = cr_b ∧ ¬ (cr.cO = 0 ∧ cr.kO = 1)
  hFlankC :
    let c_c : ℕ := if isMerge then 1 else 0
    let k_c : ℕ := if isMerge then extB.length - 3 else extA.length - 3
    cr_c.cO = c_c ∧ cr_c.kO = k_c ∧ cr_c.isPos = true ∧
    ∀ cr ∈ rawPolyCrossings polys₁,
      ((cr.cU = c_c ∧ cr.kU = k_c) ∨ (cr.cO = c_c ∧ cr.kO = k_c)) →
      cr = cr_c ∧ ¬ (cr.cU = c_c ∧ cr.kU = k_c)
  hFlankD :
    let c_d : ℕ := if isMerge then 1 else 0
    let k_d : ℕ := if isMerge then 1 else extA.length + chCD.length + 1
    cr_d.cU = c_d ∧ cr_d.kU = k_d ∧
    ∀ cr ∈ rawPolyCrossings polys₁,
      ((cr.cU = c_d ∧ cr.kU = k_d) ∨ (cr.cO = c_d ∧ cr.kO = k_d)) →
      cr = cr_d ∧ ¬ (cr.cO = c_d ∧ cr.kO = k_d)
  hNodupPts : List.Nodup [cr_a.pt, cr_b.pt, cr_c.pt, cr_d.pt]
  hChordGerm :
    let Z_a := if isMerge then extA.getD (extA.length - 1) 0 else extB.getD (extB.length - 1) 0
    let S_a := chAB.getD 0 0
    let Z_c := if isMerge then extB.getD (extB.length - 1) 0 else extA.getD (extA.length - 1) 0
    let S_c := chCD.getD 0 0
    let d_a := projXY S_a - projXY Z_a
    let d_c := projXY S_c - projXY Z_c
    rayGermColor polys₁ ((1 / 2 : ℝ) • projXY Z_a + (1 / 2 : ℝ) • projXY S_a) (d_a.2, -d_a.1) =
      rayGermColor polys₁ ((1 / 2 : ℝ) • projXY Z_c + (1 / 2 : ℝ) • projXY S_c) (d_c.2, -d_c.1)


structure PolarSurface (I : Type) where
  nComps : ℕ
  g : Fin nComps → ℕ
  d : Fin nComps → ℕ
  compOf : I → Fin nComps
  pol : I → Bool


def embIdx (p0 i : ℕ) : ℕ :=
  if i < p0 then i else i + 1


inductive KhVec16 (α : Type) where
  | mk : α → α → α → α → α → α → α → α → α → α → α → α → α → α → α → α → KhVec16 α


abbrev KhVec256 (α : Type) := KhVec16 (KhVec16 α)

abbrev KhVec4096 (α : Type) := KhVec16 (KhVec256 α)

structure KhAttachHeader5 where
  bPrev : List ℕ
  bNew : List ℕ
  h0 : ℤ
  h1 : ℤ
  nMs : ℕ
  mVec : KhVec256 KhMatching
  smVec : KhVec256 (KhSmoothData × KhSmoothData)
  midWordsTrie : KhNatTrie (ℕ × ℕ)
  idxWordsTrie : KhNatTrie (ℕ × ℕ)
  sortedObjs : List (ℤ × List (KhMatching × ℤ))


structure KhLazyThreeTerm where
  n0 : ℕ
  n1 : ℕ
  n2 : ℕ
  evalInRows : List ℕ → List (List (ℕ × KhFrac))
  evalOutRows : List ℕ → List (List (ℕ × KhFrac))


structure KhWfState where
  prevDiff   : List ((ℕ × ℕ) × KhCobLinComb)
  currObjs   : List (KhMatching × ℤ)
  aliveTMask : Option ℕ


structure KhElimLoopState where
  candS      : List ℕ
  pivCnt     : ℕ
  aliveSMask : ℕ
  aliveTMask : ℕ
  rowNeMask  : ℕ
  hasPivMask : ℕ
  rowDeg     : KhVec4096 ℕ
  colDeg     : KhVec4096 ℕ
  pivRow     : KhVec4096 (KhNatTrie ℤ)
  outPk      : KhVec4096 (KhNatTrie ℕ)
  colMask    : KhVec4096 ℕ


structure KhTmaskBox where
  val : ℕ

