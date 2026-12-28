import ChallengeDeps
import Mathlib
import Submission.Defs.Shared.Part

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

def hexPolarNumVerts (R : ℕ) : ℕ :=
  1 + 3 * R * (R + 1)


def hexPolarNumIntVerts (R : ℕ) : ℕ :=
  1 + 3 * R * (R - 1)


def hexPolarRingStart (j : ℕ) : ℕ :=
  if j = 0 then 0 else 1 + 3 * (j - 1) * j


def hexPolarTriangles (R : ℕ) : List (ℕ × ℕ × ℕ) :=
  if R = 0 then []
  else
    let fan := (List.range 6).map (fun s => (0, 1 + s, 1 + (s + 1) % 6))
    let strips := ((List.range (R - 1)).map (fun d => d + 2)).flatMap (fun j =>
      (List.range 6).flatMap (fun s =>
        let inV := fun k => hexPolarRingStart (j - 1) + ((j - 1) * s + k) % (6 * (j - 1))
        let outV := fun k => hexPolarRingStart j + (j * s + k) % (6 * j)
        let upTris := (List.range j).map (fun k => (inV k, outV k, outV (k + 1)))
        let dnTris := (List.range (j - 1)).map (fun k => (inV k, outV (k + 1), inV (k + 1)))
        upTris ++ dnTris))
    fan ++ strips


def hexPolarLinkWalk (pairs : List (ℕ × ℕ)) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, cur =>
      let nxt := ((pairs.find? (fun p => p.1 == cur)).map Prod.snd).getD cur
      cur :: hexPolarLinkWalk pairs k nxt


def hexPolarLink (R v : ℕ) : List ℕ :=
  let pairs := (hexPolarTriangles R).filterMap (fun t =>
    if t.1 == v then some (t.2.1, t.2.2)
    else if t.2.1 == v then some (t.2.2, t.1)
    else if t.2.2 == v then some (t.1, t.2.1)
    else none)
  match pairs with
  | [] => []
  | p0 :: _ => hexPolarLinkWalk pairs pairs.length p0.1


noncomputable def plSignChanges (R : ℕ) (X : ℕ → R3 × ℝ) (v : ℕ) : ℕ :=
  let lk := hexPolarLink R v
  let d := lk.length
  ((List.range d).filter (fun k =>
    let b1 := @decide ((X v).2 < (X (lk.getD k 0)).2) (Classical.propDecidable _)
    let b2 := @decide ((X v).2 < (X (lk.getD ((k + 1) % d) 0)).2) (Classical.propDecidable _)
    b1 != b2)).length


def IsBarycentric3 (w : ℝ × ℝ × ℝ) : Prop :=
  0 ≤ w.1 ∧ 0 ≤ w.2.1 ∧ 0 ≤ w.2.2 ∧ w.1 + w.2.1 + w.2.2 = 1


noncomputable def plEvalTri (X : ℕ → R3 × ℝ) (t : ℕ × ℕ × ℕ) (w : ℝ × ℝ × ℝ) : R3 × ℝ :=
  w.1 • X t.1 + w.2.1 • X t.2.1 + w.2.2 • X t.2.2


def plTriWeight (t : ℕ × ℕ × ℕ) (w : ℝ × ℝ × ℝ) (u : ℕ) : ℝ :=
  (if u = t.1 then w.1 else 0) +
  (if u = t.2.1 then w.2.1 else 0) +
  (if u = t.2.2 then w.2.2 else 0)


def det2XY (a b c : R3) : ℝ :=
  ((projXY b).1 - (projXY a).1) * ((projXY c).2 - (projXY a).2) -
  ((projXY b).2 - (projXY a).2) * ((projXY c).1 - (projXY a).1)


def plCollarEdges (R : ℕ) : List (ℕ × ℕ) :=
  if R < 2 then []
  else
    (List.range 6).flatMap (fun s =>
      let inV := fun k => hexPolarRingStart (R - 1) + ((R - 1) * s + k) % (6 * (R - 1))
      let outV := fun k => hexPolarRingStart R + (R * s + k) % (6 * R)
      ((List.range (R - 1)).flatMap (fun k => [(inV k, outV k), (inV k, outV (k + 1))])) ++
        [(inV (R - 1), outV (R - 1))])


noncomputable def plCollarPolygon (R : ℕ) (X : ℕ → R3 × ℝ) (η : ℝ) : List R3 :=
  (plCollarEdges R).map (fun e =>
    let α := η / (X e.1).2
    α • (X e.1).1 + (1 - α) • (X e.2).1)


def IsValidPLSliceDisk (D : PlanarDiagram) (R : ℕ) (X : ℕ → R3 × ℝ) : Prop :=
  2 ≤ R ∧
  isSingleKnotDiagramBool D = true ∧
  (∀ w : ℕ, hexPolarNumIntVerts R ≤ w → w < hexPolarNumVerts R → (X w).2 = 0) ∧
  (∀ v : ℕ, v < hexPolarNumIntVerts R → 0 < (X v).2) ∧
  (∀ v₁ v₂ : ℕ, v₁ < v₂ → v₂ < hexPolarNumIntVerts R → (X v₁).2 ≠ (X v₂).2) ∧
  (∀ t₁ ∈ hexPolarTriangles R, ∀ w₁ : ℝ × ℝ × ℝ, IsBarycentric3 w₁ →
    ∀ t₂ ∈ hexPolarTriangles R, ∀ w₂ : ℝ × ℝ × ℝ, IsBarycentric3 w₂ →
      plEvalTri X t₁ w₁ = plEvalTri X t₂ w₂ →
      ∀ u : ℕ, plTriWeight t₁ w₁ u = plTriWeight t₂ w₂ u) ∧
  (∀ v : ℕ, v < hexPolarNumIntVerts R → plSignChanges R X v ≠ 2 →
    (∃ sv : ℝ, (sv = 1 ∨ sv = -1) ∧
      ∀ t ∈ hexPolarTriangles R, v ∈ [t.1, t.2.1, t.2.2] →
        0 < sv * det2XY (X t.1).1 (X t.2.1).1 (X t.2.2).1) ∧
    (∀ t₁ ∈ hexPolarTriangles R, v ∈ [t₁.1, t₁.2.1, t₁.2.2] → ∀ w₁ : ℝ × ℝ × ℝ, IsBarycentric3 w₁ →
      ∀ t₂ ∈ hexPolarTriangles R, v ∈ [t₂.1, t₂.2.1, t₂.2.2] → ∀ w₂ : ℝ × ℝ × ℝ, IsBarycentric3 w₂ →
        projXY (plEvalTri X t₁ w₁).1 = projXY (plEvalTri X t₂ w₂).1 →
        ∀ u : ℕ, plTriWeight t₁ w₁ u = plTriWeight t₂ w₂ u) ∧
    (∀ t ∈ hexPolarTriangles R, v ∉ [t.1, t.2.1, t.2.2] →
      ∀ w : ℝ × ℝ × ℝ, IsBarycentric3 w →
        (plEvalTri X t w).2 = (X v).2 →
        projXY (plEvalTri X t w).1 ≠ projXY (X v).1)) ∧
  (∃ η₀ : ℝ, 0 < η₀ ∧
    (∀ v : ℕ, v < hexPolarNumIntVerts R → η₀ < (X v).2) ∧
    (∀ η : ℝ, 0 < η → η ≤ η₀ → ProjectsPolygonalTo (plCollarPolygon R X η) D))


def allValidLinkLeeGens (L : CheckerboardLink) : List LinkLeeGen :=
  (allValidLeeGens L.crossings).flatMap (fun g =>
    (allBoolLists L.numFree).map (fun ff => (g.1, g.2, ff)))


def linkLeeHomGrading (L : CheckerboardLink) (v : List Bool) : ℤ :=
  leeHomGrading L.crossings v


def linkLeePGrading (L : CheckerboardLink) (g : LinkLeeGen) : ℤ :=
  leePGrading L.crossings (g.1, g.2.1) +
    ((g.2.2.map (fun b => if b then (1 : ℤ) else -1)).sum)


def linkLeeQuantumGrading (L : CheckerboardLink) (g : LinkLeeGen) : ℤ :=
  linkLeePGrading L g + linkLeeHomGrading L g.1 +
    (numPosCrossings L.crossings : ℤ) - (numNegCrossings L.crossings : ℤ)


def linkLeeDiffCoeffInt (L : CheckerboardLink) (g g' : LinkLeeGen) : ℤ :=
  if g.2.2 == g'.2.2 then leeDiffCoeffInt L.crossings (g.1, g.2.1) (g'.1, g'.2.1) else 0


def linkLeeDiff (L : CheckerboardLink) (z : LinkLeeGen → ℚ) : LinkLeeGen → ℚ :=
  fun g' =>
    if (allValidLinkLeeGens L).contains g' then
      ((allValidLinkLeeGens L).map (fun g => z g * (linkLeeDiffCoeffInt L g g' : ℚ))).sum
    else 0


def IsLinkLeeChain (L : CheckerboardLink) (i : ℤ) (z : LinkLeeGen → ℚ) : Prop :=
  ∀ g : LinkLeeGen, z g ≠ 0 →
    (allValidLinkLeeGens L).contains g = true ∧ linkLeeHomGrading L g.1 = i


def IsValidLinkOri (L : CheckerboardLink) (o : List Bool × List Bool) : Prop :=
  let n := L.crossings.length
  o.1.length = 4 * n ∧
  o.2.length = L.numFree ∧
  (∀ p < 4 * n, o.1.getD (sigmaArcFlat L.crossings p) false = !o.1.getD p false) ∧
  (∀ r < n, ∀ j < 4, o.1.getD (4 * r + (j + 2) % 4) false = !o.1.getD (4 * r + j) false)


def oriRes (L : CheckerboardLink) (o : List Bool × List Bool) : List Bool :=
  (List.range L.crossings.length).map (fun r =>
    o.1.getD (4 * r) false == o.1.getD (4 * r + 1) false)


def portRightCol (L : CheckerboardLink) (o : List Bool × List Bool) (p : ℕ) : Bool :=
  if o.1.getD p false then L.cornerColor.getD p false
  else L.cornerColor.getD (4 * (p / 4) + (p % 4 + 3) % 4) false


def freeRightCol (L : CheckerboardLink) (o : List Bool × List Bool) (u : ℕ) : Bool :=
  o.2.getD u false == L.freeRightColor.getD u false


def canonicalCocycle (L : CheckerboardLink) (o : List Bool × List Bool) : LinkLeeGen → ℚ :=
  fun g =>
    if (allValidLinkLeeGens L).contains g && (g.1 == oriRes L o) then
      let pProd := ((circleRepsFlat L.crossings g.1).map (fun p =>
        if (!portRightCol L o p) && g.2.1.getD p false then (-1 : ℚ) else 1)).prod
      let fProd := ((List.range L.numFree).map (fun u =>
        if (!freeRightCol L o u) && g.2.2.getD u false then (-1 : ℚ) else 1)).prod
      pProd * fProd
    else 0


def permissibleOri (L : CheckerboardLink) (rootPos : Bool) (σ : List Bool) : List Bool × List Bool :=
  let signs := rootPos :: σ
  let portIn := (List.range (4 * L.crossings.length)).map (fun p =>
    refPortIn L.crossings p == signs.getD (L.portSurfComp.getD p 0) false)
  let freeOri := (List.range L.numFree).map (fun u =>
    signs.getD (L.freeSurfComp.getD u 0) false)
  (portIn, freeOri)


def CheckerboardMovieZeroChi (L₀ L_end : CheckerboardLink) : Prop :=
  CheckerboardMovie L₀ L_end 0

def hexPolarRingOf (R u : ℕ) : ℕ :=
  (((List.range R).map (· + 1)).find? (fun j => decide (u < hexPolarRingStart (j + 1)))).getD 0


noncomputable def hexPolarPoint (R : ℕ) (θ₀ : ℝ) (u : ℕ) : ℝ × ℝ :=
  if u = 0 ∨ hexPolarNumVerts R ≤ u then (0, 0)
  else
    let j := hexPolarRingOf R u
    let m := u - hexPolarRingStart j
    (((j : ℝ) / (R : ℝ)) * Real.cos (θ₀ + 2 * Real.pi * (m : ℝ) / (6 * (j : ℝ))),
     ((j : ℝ) / (R : ℝ)) * Real.sin (θ₀ + 2 * Real.pi * (m : ℝ) / (6 * (j : ℝ))))


noncomputable def plEvalDom (P : ℕ → ℝ × ℝ) (t : ℕ × ℕ × ℕ) (w : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  w.1 • P t.1 + w.2.1 • P t.2.1 + w.2.2 • P t.2.2


def hexPolarRealization (R : ℕ) (θ₀ : ℝ) : Set (ℝ × ℝ) :=
  {z | ∃ t ∈ hexPolarTriangles R, ∃ w : ℝ × ℝ × ℝ,
    IsBarycentric3 w ∧ z = plEvalDom (hexPolarPoint R θ₀) t w}


def IsMorseCriticalPlaneDisk (Ktilde : Knot) (Δ : ℝ × ℝ → R3 × ℝ)
    (δ₁ : ℝ) (Crits : Finset (ℝ × ℝ)) (ρ : ℝ) : Prop :=
  0 < δ₁ ∧ δ₁ < 1 / 2 ∧ 0 < ρ ∧
  ContDiff ℝ (⊤ : ℕ∞) Δ ∧
  Set.InjOn Δ (openDisk2 (3 / 2)) ∧
  (∀ z ∈ openDisk2 (3 / 2), Function.Injective (fderiv ℝ Δ z)) ∧
  (∀ z ∈ openDisk2 1, 0 < (Δ z).2) ∧
  (∀ r ∈ Set.Ioo (1 - δ₁) (3 / 2), ∀ θ : ℝ,
    Δ (r * Real.cos θ, r * Real.sin θ) = (Ktilde.curve θ, 1 - r)) ∧
  (∀ p ∈ Crits, ∀ z ∈ Metric.closedBall p ρ, z ∈ openDisk2 (1 - δ₁)) ∧
  (∃ c_grad : ℝ, 0 < c_grad ∧
    ∀ z ∈ disk2, (∀ p ∈ Crits, ρ / 2 ≤ dist z p) →
      c_grad ≤ polarRadius (fderiv ℝ (Prod.snd ∘ Δ) z (1, 0), fderiv ℝ (Prod.snd ∘ Δ) z (0, 1))) ∧
  (∃ c_det : ℝ, 0 < c_det ∧
    ∀ p ∈ Crits,
      Set.InjOn (projXY ∘ Prod.fst ∘ Δ) (Metric.closedBall p ρ) ∧
      ∃ s_p : ℝ, (s_p = 1 ∨ s_p = -1) ∧
        ∀ z ∈ Metric.closedBall p ρ,
          c_det ≤ s_p * det2Linear (fderiv ℝ (projXY ∘ Prod.fst ∘ Δ) z))


def HexPolarMeshSpec (R : ℕ) (θ₀ : ℝ) : Prop :=
  let P := hexPolarPoint R θ₀
  (∀ v < hexPolarNumIntVerts R, P v ∈ openDisk2 1) ∧
  (∀ w, hexPolarNumIntVerts R ≤ w → w < hexPolarNumVerts R → P w ∈ circle1) ∧
  (∀ m < 6 * R,
    P (hexPolarRingStart R + m) =
      (Real.cos (θ₀ + 2 * Real.pi * (m : ℝ) / (6 * (R : ℝ))),
       Real.sin (θ₀ + 2 * Real.pi * (m : ℝ) / (6 * (R : ℝ))))) ∧
  (∀ k < 6 * (R - 1),
    P (hexPolarRingStart (R - 1) + k) =
      ((((R - 1 : ℕ) : ℝ) / (R : ℝ)) *
        Real.cos (θ₀ + 2 * Real.pi * (k : ℝ) / (6 * ((R - 1 : ℕ) : ℝ))),
       (((R - 1 : ℕ) : ℝ) / (R : ℝ)) *
        Real.sin (θ₀ + 2 * Real.pi * (k : ℝ) / (6 * ((R - 1 : ℕ) : ℝ))))) ∧
  (∀ t ∈ hexPolarTriangles R,
    t.1 < hexPolarNumVerts R ∧
    t.2.1 < hexPolarNumVerts R ∧
    t.2.2 < hexPolarNumVerts R ∧
    List.Nodup [t.1, t.2.1, t.2.2] ∧
    polarRadius (P t.2.1 - P t.1) ≤ 2 / (R : ℝ) ∧
    polarRadius (P t.2.2 - P t.2.1) ≤ 2 / (R : ℝ) ∧
    polarRadius (P t.1 - P t.2.2) ≤ 2 / (R : ℝ) ∧
    1 / (2 * (R : ℝ) ^ 2) ≤
      ((P t.2.1).1 - (P t.1).1) * ((P t.2.2).2 - (P t.1).2) -
      ((P t.2.1).2 - (P t.1).2) * ((P t.2.2).1 - (P t.1).1)) ∧
  Convex ℝ (hexPolarRealization R θ₀) ∧
  hexPolarRealization R θ₀ ⊆ disk2 ∧
  (∀ t₁ ∈ hexPolarTriangles R, ∀ w₁ : ℝ × ℝ × ℝ, IsBarycentric3 w₁ →
    ∀ t₂ ∈ hexPolarTriangles R, ∀ w₂ : ℝ × ℝ × ℝ, IsBarycentric3 w₂ →
      plEvalDom P t₁ w₁ = plEvalDom P t₂ w₂ →
      ∀ u : ℕ, plTriWeight t₁ w₁ u = plTriWeight t₂ w₂ u) ∧
  (∀ v < hexPolarNumIntVerts R, ∀ X : ℕ → R3 × ℝ, ∀ g : ℝ × ℝ,
    0 < polarRadius g →
    (∀ u ∈ hexPolarLink R v,
      |(X u).2 - (X v).2 - (g.1 * ((P u).1 - (P v).1) + g.2 * ((P u).2 - (P v).2))| ≤
        polarRadius g / (8 * (R : ℝ))) →
    plSignChanges R X v = 2)


def IsCollarRingSample (Ktilde : Knot) (R : ℕ) (θ₀ : ℝ) (X : ℕ → R3 × ℝ) : Prop :=
  (∀ m < 6 * R,
    let w := hexPolarRingStart R + m
    (X w).1 = Ktilde.curve (θ₀ + 2 * Real.pi * (m : ℝ) / (6 * (R : ℝ))) ∧
    (X w).2 = 0) ∧
  (∀ k < 6 * (R - 1),
    let v := hexPolarRingStart (R - 1) + k
    (X v).1 = Ktilde.curve (θ₀ + 2 * Real.pi * (k : ℝ) / (6 * ((R - 1 : ℕ) : ℝ))) ∧
    |(X v).2 - 1 / (R : ℝ)| ≤ 1 / ((R : ℝ) ^ 3))

def innerLinkLee (L : CheckerboardLink) (u w : LinkLeeGen → ℚ) : ℚ :=
  ((allValidLinkLeeGens L).map (fun g => u g * w g)).sum


def psiBasis (L : CheckerboardLink) (v κ : List Bool) : LinkLeeGen → ℚ :=
  fun g =>
    if (allValidLinkLeeGens L).contains g && (g.1 == v) then
      ((circleRepsFlat L.crossings v).map (fun p =>
        if (!κ.getD p false) && g.2.1.getD p false then (-1 : ℚ) else 1)).prod
    else 0


def hadamardCoeff (L : CheckerboardLink) (z : LinkLeeGen → ℚ) (v κ : List Bool) : ℚ :=
  innerLinkLee L z (psiBasis L v κ) / ((2 : ℚ) ^ (circleRepsFlat L.crossings v).length)


def isAlternatingColoring (D : PlanarDiagram) (κ : List Bool) : Bool :=
  (List.range D.length).all (fun r => κ.getD (4 * r) false != κ.getD (4 * r + 2) false)

def IsLinearGenMap (Φ : (LinkLeeGen → ℚ) → (LinkLeeGen → ℚ)) : Prop :=
  ∀ g₁ g₂ : LinkLeeGen → ℚ, ∀ a b : ℚ, Φ (a • g₁ + b • g₂) = a • Φ g₁ + b • Φ g₂


def HasStepLeePropagation (L L' : CheckerboardLink) (dchi : ℤ) : Prop :=
  ∃ Φ : (LinkLeeGen → ℚ) → (LinkLeeGen → ℚ),
    (∀ g₁ g₂ : LinkLeeGen → ℚ, ∀ a b : ℚ, Φ (a • g₁ + b • g₂) = a • Φ g₁ + b • Φ g₂) ∧
    (∀ i : ℤ, ∀ z : LinkLeeGen → ℚ, IsLinkLeeChain L i z → IsLinkLeeChain L' i (Φ z)) ∧
    (∀ z : LinkLeeGen → ℚ, linkLeeDiff L' (Φ z) = Φ (linkLeeDiff L z)) ∧
    (∀ q₀ : ℤ, ∀ z : LinkLeeGen → ℚ,
      IsLinkLeeChain L 0 z →
      (∀ g : LinkLeeGen, z g ≠ 0 → q₀ ≤ linkLeeQuantumGrading L g) →
      ∀ g' : LinkLeeGen, Φ z g' ≠ 0 → q₀ + dchi ≤ linkLeeQuantumGrading L' g') ∧
    (∀ (rootPos : Bool) (coeffs : List Bool → ℚ),
      (∀ σ : List Bool, σ.length = L.numSecondComps → coeffs σ ≠ 0) →
      ∃ (coeffs' : List Bool → ℚ) (w : LinkLeeGen → ℚ),
        (∀ σ' : List Bool, σ'.length = L'.numSecondComps → coeffs' σ' ≠ 0) ∧
        IsLinkLeeChain L' (-1) w ∧
        Φ (((allBoolLists L.numSecondComps).map (fun σ =>
          coeffs σ • canonicalCocycle L (permissibleOri L rootPos σ))).sum) =
        ((allBoolLists L'.numSecondComps).map (fun σ' =>
          coeffs' σ' • canonicalCocycle L' (permissibleOri L' rootPos σ'))).sum +
          linkLeeDiff L' w)


def inGenList (gens : List LinkLeeGen) (z : LinkLeeGen → ℚ) : LinkLeeGen → ℚ :=
  fun g => if gens.contains g then z g else 0


def deltaLeeGen (g₀ : LinkLeeGen) : LinkLeeGen → ℚ :=
  fun g => if g = g₀ then 1 else 0


def leeStateVec (L : CheckerboardLink) (v : List Bool)
    (cPort : ℕ → Bool) (cFree : ℕ → Bool) : LinkLeeGen → ℚ :=
  fun g =>
    if (allValidLinkLeeGens L).contains g && (g.1 == v) then
      let pProd := ((circleRepsFlat L.crossings g.1).map (fun p =>
        if (!cPort p) && g.2.1.getD p false then (-1 : ℚ) else 1)).prod
      let fProd := ((List.range L.numFree).map (fun u =>
        if (!cFree u) && g.2.2.getD u false then (-1 : ℚ) else 1)).prod
      pProd * fProd
    else 0


def ExtColorSupported (L : CheckerboardLink) (extPorts : List ℕ)
    (κPort : ℕ → Bool) (κFree : ℕ → Bool) (z : LinkLeeGen → ℚ) : Prop :=
  ∀ (v : List Bool) (cPort : ℕ → Bool) (cFree : ℕ → Bool),
    (∀ p < 4 * L.crossings.length,
      cPort (sigmaArcFlat L.crossings p) = cPort p ∧
      cPort (sigmaResFlat v p) = cPort p) →
    ((∃ p ∈ extPorts, cPort p ≠ κPort p) ∨
     (∃ u < L.numFree, cFree u ≠ κFree u)) →
    innerLinkLee L (leeStateVec L v cPort cFree) z = 0


def linkComplexOf (L : CheckerboardLink) : FilteredChainComplex :=
  { gens := allValidLinkLeeGens L
    homGr := fun g => linkLeeHomGrading L g.1
    qGr := linkLeeQuantumGrading L
    diff := linkLeeDiff L }


def IsChainOf (C : FilteredChainComplex) (i : ℤ) (z : LinkLeeGen → ℚ) : Prop :=
  ∀ g : LinkLeeGen, z g ≠ 0 → C.gens.contains g = true ∧ C.homGr g = i


def IsValidFilteredComplex (C : FilteredChainComplex) : Prop :=
  C.gens.Nodup ∧
  IsLinearGenMap C.diff ∧
  (∀ z : LinkLeeGen → ℚ, ∀ g : LinkLeeGen, C.diff z g ≠ 0 → C.gens.contains g = true) ∧
  (∀ z : LinkLeeGen → ℚ, C.diff (inGenList C.gens z) = C.diff z) ∧
  (∀ i : ℤ, ∀ z : LinkLeeGen → ℚ, IsChainOf C i z → IsChainOf C (i + 1) (C.diff z)) ∧
  (∀ z : LinkLeeGen → ℚ, C.diff (C.diff z) = 0) ∧
  (∀ q₀ : ℤ, ∀ z : LinkLeeGen → ℚ,
    (∀ g : LinkLeeGen, C.gens.contains g = true → z g ≠ 0 → q₀ ≤ C.qGr g) →
    ∀ g' : LinkLeeGen, C.diff z g' ≠ 0 → q₀ ≤ C.qGr g')


def isPivotD (C : FilteredChainComplex) (piv : BlockPivotSpec) (g : LinkLeeGen) : Bool :=
  C.gens.any (fun b => piv.isB b && (piv.mate b == g))


def remGens (C : FilteredChainComplex) (piv : BlockPivotSpec) : List LinkLeeGen :=
  C.gens.filter (fun g => !piv.isB g && !isPivotD C piv g)


def gaussH (C : FilteredChainComplex) (piv : BlockPivotSpec)
    (x : LinkLeeGen → ℚ) : LinkLeeGen → ℚ :=
  let x₀ := inGenList C.gens x
  fun g => if C.gens.contains g && piv.isB g then piv.sgn g * x₀ (piv.mate g) else 0


def gaussF (C : FilteredChainComplex) (piv : BlockPivotSpec)
    (a : LinkLeeGen → ℚ) : LinkLeeGen → ℚ :=
  let a₀ := inGenList (remGens C piv) a
  a₀ - gaussH C piv (C.diff a₀)


def gaussG (C : FilteredChainComplex) (piv : BlockPivotSpec)
    (x : LinkLeeGen → ℚ) : LinkLeeGen → ℚ :=
  let x₀ := inGenList C.gens x
  inGenList (remGens C piv) (x₀ - C.diff (gaussH C piv x₀))


def gaussRedComplex (C : FilteredChainComplex) (piv : BlockPivotSpec) : FilteredChainComplex :=
  { C with
    gens := remGens C piv
    diff := fun a => gaussG C piv (C.diff (gaussF C piv a)) }


def ValidBlockPivot (C : FilteredChainComplex) (piv : BlockPivotSpec) : Prop :=
  (∀ b : LinkLeeGen, C.gens.contains b = true → piv.isB b = true →
    C.gens.contains (piv.mate b) = true ∧
    piv.isB (piv.mate b) = false ∧
    C.homGr (piv.mate b) = C.homGr b + 1 ∧
    C.qGr (piv.mate b) = C.qGr b ∧
    (piv.sgn b = 1 ∨ piv.sgn b = -1)) ∧
  (∀ b₁ b₂ : LinkLeeGen,
    C.gens.contains b₁ = true → C.gens.contains b₂ = true →
    piv.isB b₁ = true → piv.isB b₂ = true →
    piv.mate b₁ = piv.mate b₂ → b₁ = b₂) ∧
  (∀ b₁ b₂ : LinkLeeGen,
    C.gens.contains b₁ = true → C.gens.contains b₂ = true →
    piv.isB b₁ = true → piv.isB b₂ = true →
    C.diff (deltaLeeGen b₁) (piv.mate b₂) = if b₁ = b₂ then piv.sgn b₁ else 0)


def PivotPreservesExtColor (M : CheckerboardLink) (C : FilteredChainComplex)
    (extPorts : List ℕ) (piv : BlockPivotSpec) : Prop :=
  ∀ (κPort : ℕ → Bool) (κFree : ℕ → Bool) (z : LinkLeeGen → ℚ),
    (∀ g : LinkLeeGen, z g ≠ 0 → C.gens.contains g = true) →
    ExtColorSupported M extPorts κPort κFree z →
    ExtColorSupported M extPorts κPort κFree (inGenList (remGens C piv) z) ∧
    ExtColorSupported M extPorts κPort κFree (gaussH C piv z)


def GaussStepProps (N : CheckerboardLink) (C : FilteredChainComplex) (piv : BlockPivotSpec) : Prop :=
  IsValidFilteredComplex (gaussRedComplex C piv) ∧
  IsLinearGenMap (gaussF C piv) ∧
  IsLinearGenMap (gaussG C piv) ∧
  IsLinearGenMap (gaussH C piv) ∧
  (∀ i : ℤ, ∀ a : LinkLeeGen → ℚ,
    IsChainOf (gaussRedComplex C piv) i a → IsChainOf C i (gaussF C piv a)) ∧
  (∀ i : ℤ, ∀ x : LinkLeeGen → ℚ,
    IsChainOf C i x → IsChainOf (gaussRedComplex C piv) i (gaussG C piv x)) ∧
  (∀ i : ℤ, ∀ x : LinkLeeGen → ℚ,
    IsChainOf C i x → IsChainOf C (i - 1) (gaussH C piv x)) ∧
  (∀ a : LinkLeeGen → ℚ,
    C.diff (gaussF C piv a) = gaussF C piv ((gaussRedComplex C piv).diff a)) ∧
  (∀ x : LinkLeeGen → ℚ,
    (gaussRedComplex C piv).diff (gaussG C piv x) = gaussG C piv (C.diff x)) ∧
  (∀ a : LinkLeeGen → ℚ,
    gaussG C piv (gaussF C piv a) = inGenList (remGens C piv) a) ∧
  (∀ x : LinkLeeGen → ℚ,
    inGenList C.gens x - gaussF C piv (gaussG C piv x) =
      C.diff (gaussH C piv x) + gaussH C piv (C.diff x)) ∧
  (∀ q₀ : ℤ, ∀ a : LinkLeeGen → ℚ,
    (∀ g : LinkLeeGen, (remGens C piv).contains g = true → a g ≠ 0 → q₀ ≤ C.qGr g) →
    ∀ g' : LinkLeeGen, gaussF C piv a g' ≠ 0 → q₀ ≤ C.qGr g') ∧
  (∀ q₀ : ℤ, ∀ x : LinkLeeGen → ℚ,
    (∀ g : LinkLeeGen, C.gens.contains g = true → x g ≠ 0 → q₀ ≤ C.qGr g) →
    ∀ g' : LinkLeeGen, gaussG C piv x g' ≠ 0 → q₀ ≤ C.qGr g') ∧
  (∀ extP : List ℕ,
    (∀ (κP : ℕ → Bool) (κF : ℕ → Bool) (z : LinkLeeGen → ℚ),
      (∀ g : LinkLeeGen, z g ≠ 0 → C.gens.contains g = true) →
      ExtColorSupported N extP κP κF z →
      ExtColorSupported N extP κP κF (C.diff z)) →
    PivotPreservesExtColor N C extP piv →
    ∀ (κP : ℕ → Bool) (κF : ℕ → Bool),
      (∀ a : LinkLeeGen → ℚ,
        (∀ g : LinkLeeGen, a g ≠ 0 → (remGens C piv).contains g = true) →
        ExtColorSupported N extP κP κF a →
        ExtColorSupported N extP κP κF (gaussF C piv a)) ∧
      (∀ x : LinkLeeGen → ℚ,
        (∀ g : LinkLeeGen, x g ≠ 0 → C.gens.contains g = true) →
        ExtColorSupported N extP κP κF x →
        ExtColorSupported N extP κP κF (gaussG C piv x)) ∧
      (∀ a : LinkLeeGen → ℚ,
        (∀ g : LinkLeeGen, a g ≠ 0 → (remGens C piv).contains g = true) →
        ExtColorSupported N extP κP κF a →
        ExtColorSupported N extP κP κF ((gaussRedComplex C piv).diff a)))


def ValidExtHomotopyEquiv (L L' : CheckerboardLink) : Prop :=
  (∀ z : LinkLeeGen → ℚ, linkLeeDiff L' (linkLeeDiff L' z) = 0) ∧
  L.numSecondComps = L'.numSecondComps ∧
  ∃ F₀ G₀ K : (LinkLeeGen → ℚ) → (LinkLeeGen → ℚ),
    IsLinearGenMap F₀ ∧
    IsLinearGenMap G₀ ∧
    IsLinearGenMap K ∧
    (∀ i : ℤ, ∀ z : LinkLeeGen → ℚ, IsLinkLeeChain L i z → IsLinkLeeChain L' i (F₀ z)) ∧
    (∀ i : ℤ, ∀ z : LinkLeeGen → ℚ, IsLinkLeeChain L' i z → IsLinkLeeChain L i (G₀ z)) ∧
    (∀ i : ℤ, ∀ z : LinkLeeGen → ℚ, IsLinkLeeChain L i z → IsLinkLeeChain L (i - 1) (K z)) ∧
    (∀ z : LinkLeeGen → ℚ, linkLeeDiff L' (F₀ z) = F₀ (linkLeeDiff L z)) ∧
    (∀ z : LinkLeeGen → ℚ, linkLeeDiff L (G₀ z) = G₀ (linkLeeDiff L' z)) ∧
    (∀ q₀ : ℤ, ∀ z : LinkLeeGen → ℚ,
      IsLinkLeeChain L 0 z →
      (∀ g : LinkLeeGen, z g ≠ 0 → q₀ ≤ linkLeeQuantumGrading L g) →
      ∀ g' : LinkLeeGen, F₀ z g' ≠ 0 → q₀ ≤ linkLeeQuantumGrading L' g') ∧
    (∀ i : ℤ, ∀ z : LinkLeeGen → ℚ,
      IsLinkLeeChain L i z →
      G₀ (F₀ z) = z - linkLeeDiff L (K z) - K (linkLeeDiff L z)) ∧
    (∀ (rootPos : Bool) (σ : List Bool),
      σ.length = L.numSecondComps →
      ∀ o₂ : List Bool × List Bool,
        IsValidLinkOri L' o₂ →
        o₂ ≠ permissibleOri L' rootPos σ →
        innerLinkLee L' (canonicalCocycle L' o₂)
          (F₀ (canonicalCocycle L (permissibleOri L rootPos σ))) = 0)

def collarMajIdx (R : ℕ) (q : ℤ) : ℤ :=
  2 * q - q / (R : ℤ)


def collarOuterIdx (R : ℕ) (m : ℤ) : ℤ :=
  let w : ℤ := 2 * (R : ℤ) - 1
  (R : ℤ) * (m / w) + ((m % w) + 1) / 2


noncomputable def collarAngle (R : ℕ) (θ₀ : ℝ) (s : ℝ) : ℝ :=
  let m : ℤ := Int.floor s
  let α : ℝ := s - (m : ℝ)
  θ₀ + (Real.pi / (3 * (R : ℝ))) *
    ((1 - α) * (collarOuterIdx R m : ℝ) + α * (collarOuterIdx R (m + 1) : ℝ))


def SmoothDiagramSpec (Ktilde : Knot) (D : PlanarDiagram) (τ_sm : ℤ → ℝ)
    (M_K M_2 c_xy δ_θ ε_cr c_sep δ_z c_det : ℝ) : Prop :=
  let n := D.length
  let f := projXY ∘ Ktilde.curve
  1 ≤ n ∧
  (∀ r : Fin n,
    1 ≤ (D[r.val]'r.isLt).1 ∧
    (D[r.val]'r.isLt).1 ≤ 2 * n ∧
    1 ≤ crossingOverIn (D[r.val]'r.isLt) ∧
    crossingOverIn (D[r.val]'r.isLt) ≤ 2 * n ∧
    (D[r.val]'r.isLt).1 ≠ crossingOverIn (D[r.val]'r.isLt)) ∧
  (∀ r₁ r₂ : Fin n, r₁ ≠ r₂ →
    (D[r₁.val]'r₁.isLt).1 ≠ (D[r₂.val]'r₂.isLt).1 ∧
    (D[r₁.val]'r₁.isLt).1 ≠ crossingOverIn (D[r₂.val]'r₂.isLt) ∧
    crossingOverIn (D[r₁.val]'r₁.isLt) ≠ crossingOverIn (D[r₂.val]'r₂.isLt)) ∧
  (∀ a : ℕ, 1 ≤ a → a ≤ 2 * n →
    ∃ r : Fin n, a = (D[r.val]'r.isLt).1 ∨ a = crossingOverIn (D[r.val]'r.isLt)) ∧
  0 < M_K ∧ 0 < M_2 ∧ 0 < c_xy ∧ 0 < δ_θ ∧ 0 < ε_cr ∧ 0 < c_sep ∧ 0 < δ_z ∧ 0 < c_det ∧
  ε_cr ≤ δ_θ ∧
  8 * M_K * M_2 * δ_θ ≤ c_xy ^ 2 ∧
  32 * M_K * M_2 * ε_cr ≤ c_det ∧
  StrictMono τ_sm ∧
  (∀ k p : ℤ, τ_sm (k + (2 * (n : ℤ)) * p) = τ_sm k + (p : ℝ) * (2 * Real.pi)) ∧
  (∀ k : ℤ, 4 * ε_cr ≤ τ_sm (k + 1) - τ_sm k) ∧
  (∀ θ₁ θ₂ : ℝ, ‖Ktilde.curve θ₁ - Ktilde.curve θ₂‖ ≤ M_K * |θ₁ - θ₂|) ∧
  (∀ θ : ℝ, ‖deriv f θ‖ ≤ M_K) ∧
  (∀ θ₁ θ₂ : ℝ, ‖deriv f θ₁ - deriv f θ₂‖ ≤ M_2 * |θ₁ - θ₂|) ∧
  (∀ θ h : ℝ, ‖f (θ + h) - f θ - h • deriv f θ‖ ≤ M_2 * h ^ 2) ∧
  (∀ θ : ℝ, c_xy ^ 2 ≤ (deriv f θ).1 ^ 2 + (deriv f θ).2 ^ 2) ∧
  (∀ r : Fin n,
    let c := D[r.val]'r.isLt
    let u := τ_sm (c.1 : ℤ)
    let o := τ_sm (crossingOverIn c : ℤ)
    let vo := deriv f o
    let vu := deriv f u
    let det := vo.1 * vu.2 - vo.2 * vu.1
    f u = f o ∧
    projZ (Ktilde.curve u) + δ_z ≤ projZ (Ktilde.curve o) ∧
    (∀ r' : Fin n, r' ≠ r → c_sep ≤ ‖f u - f (τ_sm ((D[r'.val]'r'.isLt).1 : ℤ))‖) ∧
    c_det ≤ |det| ∧
    (if crossingIsPos c then 0 < det else det < 0)) ∧
  (∀ θ₁ θ₂ : ℝ, ‖f θ₁ - f θ₂‖ < c_sep →
    (∃ p : ℤ, |θ₁ - θ₂ - (p : ℝ) * (2 * Real.pi)| < δ_θ) ∨
    (∃ r : Fin n, ∃ p₁ p₂ : ℤ,
      (|θ₁ - (p₁ : ℝ) * (2 * Real.pi) - τ_sm ((D[r.val]'r.isLt).1 : ℤ)| < ε_cr ∧
       |θ₂ - (p₂ : ℝ) * (2 * Real.pi) - τ_sm (crossingOverIn (D[r.val]'r.isLt) : ℤ)| < ε_cr) ∨
      (|θ₁ - (p₁ : ℝ) * (2 * Real.pi) - τ_sm (crossingOverIn (D[r.val]'r.isLt) : ℤ)| < ε_cr ∧
       |θ₂ - (p₂ : ℝ) * (2 * Real.pi) - τ_sm ((D[r.val]'r.isLt).1 : ℤ)| < ε_cr))) ∧
  (∀ R : ℕ, 1 ≤ R → ∃ θ₀ : ℝ, ∀ k q : ℤ,
    Real.pi / (6 * (2 * (n : ℝ) + 1) * (R : ℝ)) ≤
      |τ_sm k - (θ₀ + (q : ℝ) * (Real.pi / (3 * (R : ℝ))))|)


def CollarBevelSpec (Ktilde : Knot) (R : ℕ) (θ₀ M_K M_2 : ℝ) (P : List R3) : Prop :=
  let Δθ := Real.pi / (3 * (R : ℝ))
  let f := projXY ∘ Ktilde.curve
  P.length = 12 * R - 6 ∧
  (∀ k : Fin P.length,
    plCurve P (k.val : ℝ) = P[k.val]'k.isLt ∧
    plCurve P (((k.val : ℤ) + 1 : ℤ) : ℝ) =
      P[(k.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) ∧
  (∀ m : ℤ, ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
    plCurve P ((m : ℝ) + α) =
      (1 - α) • plCurve P (m : ℝ) + α • plCurve P ((m + 1 : ℤ) : ℝ)) ∧
  (∀ s : ℝ, ∀ p : ℤ, plCurve P (s + (p : ℝ) * (P.length : ℝ)) = plCurve P s) ∧
  StrictMono (collarMajIdx R) ∧
  (∀ q p : ℤ, collarMajIdx R (q + (6 * (R : ℤ)) * p) = collarMajIdx R q + p * (P.length : ℤ)) ∧
  Monotone (collarOuterIdx R) ∧
  Monotone (collarAngle R θ₀) ∧
  (∀ s : ℝ, ∀ p : ℤ,
    collarAngle R θ₀ (s + (p : ℝ) * (P.length : ℝ)) = collarAngle R θ₀ s + (p : ℝ) * (2 * Real.pi)) ∧
  (∀ m : ℤ, collarAngle R θ₀ (m : ℝ) = θ₀ + (collarOuterIdx R m : ℝ) * Δθ) ∧
  (∀ s : ℝ, collarAngle R θ₀ s ≤ θ₀ + ((collarOuterIdx R (Int.floor s) + 1 : ℤ) : ℝ) * Δθ) ∧
  (∀ q : ℤ, ∀ α : ℝ, 0 ≤ α → α < 1 →
    collarAngle R θ₀ ((collarMajIdx R q : ℝ) + α) = θ₀ + ((q : ℝ) + α) * Δθ) ∧
  (∀ s : ℝ, ‖plCurve P s - Ktilde.curve (collarAngle R θ₀ s)‖ ≤ 3 * M_K / (R : ℝ)) ∧
  (∀ m : ℤ, ∃ κ : ℝ, ∃ E : ℝ × ℝ,
    0 < κ ∧
    ‖E‖ ≤ 2 * M_2 / (R : ℝ) ∧
    projXY (plCurve P ((m + 1 : ℤ) : ℝ)) - projXY (plCurve P (m : ℝ)) =
      κ • (deriv f (θ₀ + (collarOuterIdx R m : ℝ) * Δθ) + E)) ∧
  (∀ q : ℤ,
    let m := collarMajIdx R q
    (∀ β : ℝ, 0 ≤ β → β ≤ 1 →
      ‖projXY (plCurve P ((m : ℝ) + β)) - f (θ₀ + ((q : ℝ) + β) * Δθ)‖ ≤
        (M_K + 4 * M_2) / ((R : ℝ) ^ 2)) ∧
    ‖(1 / Δθ) • (projXY (plCurve P ((m + 1 : ℤ) : ℝ)) - projXY (plCurve P (m : ℝ))) -
        deriv f (θ₀ + (q : ℝ) * Δθ)‖ ≤ (M_K + 2 * M_2) / (R : ℝ))

def SublevelStep (R : ℕ) (X : ℕ → R3 × ℝ) (t : ℝ) (u₁ u₂ : ℕ) : Prop :=
  u₁ < hexPolarNumVerts R ∧ u₂ < hexPolarNumVerts R ∧
  (X u₁).2 < t ∧ (X u₂).2 < t ∧
  ∃ T ∈ hexPolarTriangles R,
    (u₁ = T.1 ∨ u₁ = T.2.1 ∨ u₁ = T.2.2) ∧
    (u₂ = T.1 ∨ u₂ = T.2.1 ∨ u₂ = T.2.2)


noncomputable def sublevelLowVerts (R : ℕ) (X : ℕ → R3 × ℝ) (t : ℝ) : List ℕ :=
  (List.range (hexPolarNumVerts R)).filter (fun u =>
    @decide ((X u).2 < t) (Classical.propDecidable _))


noncomputable def sublevelNonRootReps (R : ℕ) (X : ℕ → R3 × ℝ) (t : ℝ) : List ℕ :=
  let low := sublevelLowVerts R X t
  low.filter (fun u =>
    @decide
      (¬ Relation.ReflTransGen (SublevelStep R X t) u (hexPolarNumIntVerts R) ∧
        ∀ u' ∈ low, Relation.ReflTransGen (SublevelStep R X t) u u' → u ≤ u')
      (Classical.propDecidable _))


noncomputable def rawSliceNumSecond (R : ℕ) (X : ℕ → R3 × ℝ) (t : ℝ) : ℕ :=
  (sublevelNonRootReps R X t).length


noncomputable def sublevelCompIdx (R : ℕ) (X : ℕ → R3 × ℝ) (t : ℝ) (u : ℕ) : ℕ :=
  if @decide (Relation.ReflTransGen (SublevelStep R X t) u (hexPolarNumIntVerts R))
      (Classical.propDecidable _) then 0
  else
    let reps := sublevelNonRootReps R X t
    match (List.range reps.length).find? (fun idx =>
      @decide (Relation.ReflTransGen (SublevelStep R X t) u (reps.getD idx 0))
        (Classical.propDecidable _)) with
    | some idx => idx + 1
    | none => 0


noncomputable def activeTransitionPairs (R : ℕ) (X : ℕ → R3 × ℝ) (t : ℝ) :
    List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (hexPolarTriangles R).filterMap (fun T =>
    let eds : List (ℕ × ℕ) := [(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)]
    let eIn := eds.find? (fun e =>
      @decide ((X e.1).2 > t ∧ t > (X e.2).2) (Classical.propDecidable _))
    let eOut := eds.find? (fun e =>
      @decide ((X e.1).2 < t ∧ t < (X e.2).2) (Classical.propDecidable _))
    match eIn, eOut with
    | some (x, y), some (z, w) => some ((x, y), (w, z))
    | _, _ => none)


def lexNatPairLe (p q : ℕ × ℕ) : Bool :=
  if p.1 == q.1 then decide (p.2 ≤ q.2) else decide (p.1 ≤ q.1)


def dedupNatPairs : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | x :: xs =>
      let rest := dedupNatPairs xs
      if rest.contains x then rest else x :: rest


noncomputable def activeMeshEdges (R : ℕ) (X : ℕ → R3 × ℝ) (t : ℝ) : List (ℕ × ℕ) :=
  (dedupNatPairs ((activeTransitionPairs R X t).map Prod.fst)).mergeSort lexNatPairLe


noncomputable def nextActiveEdge (R : ℕ) (X : ℕ → R3 × ℝ) (t : ℝ) (e : ℕ × ℕ) : ℕ × ℕ :=
  (((activeTransitionPairs R X t).find? (fun p => p.1 == e)).map Prod.snd).getD e


def traceEdgeCycle (nxt : (ℕ × ℕ) → (ℕ × ℕ)) (start : ℕ × ℕ) :
    ℕ → (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, _ => []
  | fuel + 1, cur =>
      let cur' := nxt cur
      if cur' == start then [cur]
      else cur :: traceEdgeCycle nxt start fuel cur'


def collectEdgeCyclesAux (nxt : (ℕ × ℕ) → (ℕ × ℕ)) (maxFuel : ℕ) :
    ℕ → List (ℕ × ℕ) → List (List (ℕ × ℕ))
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, e :: rest =>
      let cyc := traceEdgeCycle nxt e maxFuel e
      cyc :: collectEdgeCyclesAux nxt maxFuel fuel ((e :: rest).filter (fun x => !cyc.contains x))


noncomputable def rawSliceEdgeCycles (R : ℕ) (X : ℕ → R3 × ℝ) (t : ℝ) : List (List (ℕ × ℕ)) :=
  let eds := activeMeshEdges R X t
  collectEdgeCyclesAux (nextActiveEdge R X t) eds.length eds.length eds


noncomputable def plLevelPt (X : ℕ → R3 × ℝ) (t : ℝ) (e : ℕ × ℕ) : R3 :=
  let α := (t - (X e.2).2) / ((X e.1).2 - (X e.2).2)
  α • (X e.1).1 + (1 - α) • (X e.2).1


noncomputable def rawSlicePolys (R : ℕ) (X : ℕ → R3 × ℝ) (t : ℝ) : List (List R3) :=
  (rawSliceEdgeCycles R X t).map (fun cyc => cyc.map (plLevelPt X t))


noncomputable def rawSliceSurfComps (R : ℕ) (X : ℕ → R3 × ℝ) (t : ℝ) : List ℕ :=
  (rawSliceEdgeCycles R X t).map (fun cyc =>
    match cyc with
    | [] => 0
    | e :: _ => sublevelCompIdx R X t e.2)


def IsEmbeddedPolygonalLink (polys : List (List R3)) : Prop :=
  1 ≤ polys.length ∧
  (∀ P ∈ polys, IsSimplePoly P) ∧
  (∀ i j : Fin polys.length, i ≠ j →
    Disjoint (plPolyImage (polys[i.val]'i.isLt)) (plPolyImage (polys[j.val]'j.isLt)))


def IsRegularPolygonalLink (polys : List (List R3)) : Prop :=
  IsEmbeddedPolygonalLink polys ∧
  (∀ P ∈ polys, ∀ k : Fin P.length,
    projXY (P[(k.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) ≠
      projXY (P[k.val]'k.isLt)) ∧
  (∀ i : Fin polys.length, ∀ k : Fin (polys[i.val]'i.isLt).length,
    ∀ j : Fin polys.length, ∀ s ∈ Set.Ico (0 : ℝ) ((polys[j.val]'j.isLt).length : ℝ),
      projXY ((polys[i.val]'i.isLt)[k.val]'k.isLt) = projXY (plCurve (polys[j.val]'j.isLt) s) →
      i = j ∧ s = (k.val : ℝ)) ∧
  (∀ i₁ i₂ : Fin polys.length,
    ∀ k₁ : Fin (polys[i₁.val]'i₁.isLt).length,
    ∀ k₂ : Fin (polys[i₂.val]'i₂.isLt).length,
    ∀ s₁ ∈ Set.Ioo (k₁.val : ℝ) ((k₁.val : ℝ) + 1),
    ∀ s₂ ∈ Set.Ioo (k₂.val : ℝ) ((k₂.val : ℝ) + 1),
      (i₁.val, s₁) ≠ (i₂.val, s₂) →
      projXY (plCurve (polys[i₁.val]'i₁.isLt) s₁) =
        projXY (plCurve (polys[i₂.val]'i₂.isLt) s₂) →
      let P₁ := polys[i₁.val]'i₁.isLt
      let P₂ := polys[i₂.val]'i₂.isLt
      let d₁ := projXY (P₁[(k₁.val + 1) % P₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₁.isLt))) -
                projXY (P₁[k₁.val]'k₁.isLt)
      let d₂ := projXY (P₂[(k₂.val + 1) % P₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₂.isLt))) -
                projXY (P₂[k₂.val]'k₂.isLt)
      d₁.1 * d₂.2 - d₁.2 * d₂.1 ≠ 0 ∧
      (∀ i₃ : Fin polys.length, ∀ s₃ ∈ Set.Ico (0 : ℝ) ((polys[i₃.val]'i₃.isLt).length : ℝ),
        projXY (plCurve (polys[i₃.val]'i₃.isLt) s₃) =
          projXY (plCurve (polys[i₁.val]'i₁.isLt) s₁) →
        (i₃ = i₁ ∧ s₃ = s₁) ∨ (i₃ = i₂ ∧ s₃ = s₂)))


def IsValidSurfLabeling (polys : List (List R3)) (scs : List ℕ) (q : ℕ) : Prop :=
  scs.length = polys.length ∧
  (∀ α ∈ scs, α ≤ q) ∧
  (∀ α ≤ q, α ∈ scs)


def LinkCompTriangleExpand (polys : List (List R3)) (i : Fin polys.length)
    (P₁ P₂ : List R3) : Prop :=
  ∃ (L₁ : List R3) (A B C : R3) (L₂ : List R3),
    P₁ = L₁ ++ [A, C] ++ L₂ ∧
    P₂ = L₁ ++ [A, B, C] ++ L₂ ∧
    plPolyImage P₁ ∩ convexHull ℝ ({A, B, C} : Set R3) = segment ℝ A C ∧
    (∀ j : Fin polys.length, j ≠ i →
      Disjoint (plPolyImage (polys[j.val]'j.isLt)) (convexHull ℝ ({A, B, C} : Set R3)))


def ElementaryLinkStep (polys₁ polys₂ : List (List R3)) : Prop :=
  IsEmbeddedPolygonalLink polys₁ ∧
  IsEmbeddedPolygonalLink polys₂ ∧
  ∃ hlen : polys₁.length = polys₂.length,
  ∃ i : Fin polys₁.length,
    (∀ j : Fin polys₁.length, j ≠ i →
      polys₁[j.val]'j.isLt = polys₂[j.val]'(hlen ▸ j.isLt)) ∧
    let P₁ := polys₁[i.val]'i.isLt
    let P₂ := polys₂[i.val]'(hlen ▸ i.isLt)
    (CyclicShiftStep P₁ P₂ ∨
     CyclicShiftStep P₂ P₁ ∨
     LinkCompTriangleExpand polys₁ i P₁ P₂ ∨
     LinkCompTriangleExpand polys₂ ⟨i.val, hlen ▸ i.isLt⟩ P₂ P₁)


def PLLinkIsotopic (polys₁ polys₂ : List (List R3)) : Prop :=
  Relation.ReflTransGen ElementaryLinkStep polys₁ polys₂


def PermutedLinkEquiv (polys₁ : List (List R3)) (scs₁ : List ℕ) (q₁ : ℕ)
    (polys₂ : List (List R3)) (scs₂ : List ℕ) (q₂ : ℕ) : Prop :=
  q₁ = q₂ ∧
  ∃ (σ : Equiv.Perm (Fin polys₁.length)) (τ : ℕ → ℕ),
    τ 0 = 0 ∧
    Set.BijOn τ (Set.Icc 1 q₁) (Set.Icc 1 q₁) ∧
    PLLinkIsotopic
      (List.ofFn (fun i : Fin polys₁.length => polys₁[(σ i).val]'(σ i).isLt))
      polys₂ ∧
    scs₂ = List.ofFn (fun i : Fin polys₁.length => τ (scs₁.getD (σ i).val 0))


noncomputable def extractCheckerboardLink (polys : List (List R3))
    (scs : List ℕ) (q : ℕ) : CheckerboardLink :=
  let crs := rawPolyCrossings polys
  let n := crs.length
  let freeComps := (List.range polys.length).filter (fun c =>
    (compCrossingEvents crs c).isEmpty)
  let freeRightColor := freeComps.map (fun c =>
    let P := polys.getD c []
    let a := projXY (P.getD 0 0)
    let b := projXY (P.getD 1 0)
    rayGermColor polys ((a.1 + b.1) / 2, (a.2 + b.2) / 2) (b.2 - a.2, -(b.1 - a.1)))
  let freeSurfComp := freeComps.map (fun c => scs.getD c 0)
  let allDirArcs : List (ℕ × ℕ × ℕ) := (List.range polys.length).flatMap (fun c =>
    let evs := compCrossingEvents crs c
    if evs.isEmpty then []
    else
      (List.range evs.length).map (fun idx =>
        let evOut := evs.getD idx (0, 0, 0, 0)
        let evIn := evs.getD ((idx + 1) % evs.length) (0, 0, 0, 0)
        (4 * evOut.2.1 + evOut.2.2.2, 4 * evIn.2.1 + evIn.2.2.1, scs.getD c 0)))
  let portArc := fun (p : ℕ) =>
    match (List.range allDirArcs.length).find? (fun k =>
      let e := allDirArcs.getD k (0, 0, 0)
      (e.1 == p) || (e.2.1 == p)) with
    | some k => k + 1
    | none => 0
  let portSurf := fun (p : ℕ) =>
    match allDirArcs.find? (fun e => (e.1 == p) || (e.2.1 == p)) with
    | some e => e.2.2
    | none => 0
  let crossings : PlanarDiagram := (List.range n).map (fun r =>
    let isPos := match crs[r]? with | some cr => cr.isPos | none => true
    (portArc (4 * r), portArc (4 * r + 1), portArc (4 * r + 2), portArc (4 * r + 3), isPos))
  let portSurfComp := (List.range (4 * n)).map portSurf
  let cornerColor := crs.flatMap (fun cr =>
    let r0 := (-cr.du.1, -cr.du.2)
    let r2 := cr.du
    let r1 := if cr.isPos then cr.doVec else (-cr.doVec.1, -cr.doVec.2)
    let r3 := if cr.isPos then (-cr.doVec.1, -cr.doVec.2) else cr.doVec
    let rays := [r0, r1, r2, r3]
    (List.range 4).map (fun j =>
      let u := rays.getD j (0, 0)
      let v := rays.getD ((j + 1) % 4) (0, 0)
      rayGermColor polys cr.pt (u.1 + v.1, u.2 + v.2)))
  { crossings := crossings
    numFree := freeComps.length
    cornerColor := cornerColor
    freeRightColor := freeRightColor
    numSecondComps := q
    portSurfComp := portSurfComp
    freeSurfComp := freeSurfComp }

def PortStepRel (D : PlanarDiagram) (v : List Bool) (p q : ℕ) : Prop :=
  q = sigmaArcFlat D p ∨ q = sigmaResFlat v p


def LinkDiagramCombinatorics (M : CheckerboardLink) : Prop :=
  let D := M.crossings
  let n := D.length
  (diagramAllArcsFlat D).length = 4 * n ∧
  (∀ p : ℕ, sigmaArcFlat D (sigmaArcFlat D p) = p) ∧
  (∀ p : ℕ, p < 4 * n ↔ sigmaArcFlat D p < 4 * n) ∧
  (∀ p : ℕ, 4 * n ≤ p → sigmaArcFlat D p = p) ∧
  (∀ (v : List Bool) (p : ℕ),
    sigmaResFlat v (sigmaResFlat v p) = p ∧ (p < 4 * n ↔ sigmaResFlat v p < 4 * n)) ∧
  (∀ a ∈ diagramAllArcsFlat D, a ∈ Set.Icc 1 (2 * n)) ∧
  (∀ p q : ℕ, p < 4 * n → q < 4 * n →
    (q = sigmaArcFlat D p ↔
      q ≠ p ∧ (diagramAllArcsFlat D).getD q 0 = (diagramAllArcsFlat D).getD p 0)) ∧
  (∀ (v : List Bool) (p : ℕ), p < 4 * n → ∀ q : ℕ,
    (circleOfFlat D v p).contains q = true ↔
      q < 4 * n ∧ Relation.ReflTransGen (PortStepRel D v) p q) ∧
  (∀ (v : List Bool) (p q : ℕ), p < 4 * n → q < 4 * n →
    sameCircleFlat D v p q = sameCircleFlat D v q p) ∧
  (∀ (v : List Bool) (p q r : ℕ), p < 4 * n → q < 4 * n → r < 4 * n →
    sameCircleFlat D v p q = true → sameCircleFlat D v q r = true →
    sameCircleFlat D v p r = true) ∧
  (∀ v : List Bool,
    (circleRepsFlat D v).Nodup ∧
    (∀ r ∈ circleRepsFlat D v, r < 4 * n) ∧
    (∀ p < 4 * n, ∃! r : ℕ, r ∈ circleRepsFlat D v ∧ sameCircleFlat D v p r = true)) ∧
  (∀ (v f : List Bool), isValidLeeGen D (v, f) = true →
    ∀ p q : ℕ, p < 4 * n → q < 4 * n →
      sameCircleFlat D v p q = true → f.getD p false = f.getD q false) ∧
  (∀ k : ℕ, (allBoolLists k).Nodup ∧ ∀ bs : List Bool, bs ∈ allBoolLists k ↔ bs.length = k) ∧
  ((allValidLeeGens D).Nodup ∧
    ∀ g : LeeGen, g ∈ allValidLeeGens D ↔ isValidLeeGen D g = true) ∧
  ((allValidLinkLeeGens M).Nodup ∧
    ∀ g : LinkLeeGen, g ∈ allValidLinkLeeGens M ↔
      isValidLeeGen D (g.1, g.2.1) = true ∧ g.2.2.length = M.numFree) ∧
  (∀ (rootPos : Bool) (σ : List Bool), IsValidLinkOri M (permissibleOri M rootPos σ)) ∧
  (∀ o : List Bool × List Bool, IsValidLinkOri M o →
    ∀ p q : ℕ, p < 4 * n → q < 4 * n →
      sameCircleFlat D (oriRes M o) p q = true → portRightCol M o p = portRightCol M o q)

def r3ExtPortsL (n : ℕ) : List ℕ :=
  List.range (4 * n) ++ [4 * n + 0, 4 * n + 3, 4 * n + 7, 4 * n + 9, 4 * n + 10, 4 * n + 6]


def r3ExtPortsR (n : ℕ) : List ℕ :=
  List.range (4 * n) ++ [4 * n + 4, 4 * n + 0, 4 * n + 3, 4 * n + 5, 4 * n + 9, 4 * n + 10]


def r3Piv1 (M : CheckerboardLink) (n : ℕ) : BlockPivotSpec :=
  { isB := fun g => g.1.drop n == [false, false, true]
    mate := fun g =>
      let v' := g.1.set n true
      let loopC := circleOfFlat M.crossings v' (4 * n + 1)
      (v', setCircleLabelFlat (n + 3) loopC false g.2.1, g.2.2)
    sgn := fun g => (koszulSignInt g.1 n : ℚ) }


def r3Piv2 (M : CheckerboardLink) (n : ℕ) : BlockPivotSpec :=
  { isB := fun g => (g.1.drop n == [true, false, true]) && g.2.1.getD (4 * n + 1) false
    mate := fun g =>
      let v' := g.1.set (n + 1) true
      let cm := circleOfFlat M.crossings v' (4 * n + 4)
      let bNew := (g.2.1.getD (4 * n + 4) false == g.2.1.getD (4 * n + 6) false)
      (v', setCircleLabelFlat (n + 3) cm bNew g.2.1, g.2.2)
    sgn := fun g => (koszulSignInt g.1 (n + 1) : ℚ) }


def r3Red1Complex (M : CheckerboardLink) (n : ℕ) : FilteredChainComplex :=
  gaussRedComplex (linkComplexOf M) (r3Piv1 M n)


def r3Red2Complex (M : CheckerboardLink) (n : ℕ) : FilteredChainComplex :=
  gaussRedComplex (r3Red1Complex M n) (r3Piv2 M n)


def isR3SurvTail (t : List Bool) : Bool :=
  (t == [false, false, false]) || (t == [true, false, false]) ||
  (t == [false, true, false]) || (t == [true, true, false]) ||
  (t == [false, true, true])


def r3Comp001 (M : CheckerboardLink) (n : ℕ) (g : LinkLeeGen) : LinkLeeGen :=
  let loopC := circleOfFlat M.crossings (g.1.take n ++ [true, false, true]) (4 * n + 1)
  (g.1.take n ++ [false, false, true],
   setCircleLabelFlat (n + 3) loopC (g.2.1.getD (4 * n) false) g.2.1,
   g.2.2)


def R3Red2Char (M : CheckerboardLink) (n : ℕ) : Prop :=
  let C₂ := r3Red2Complex M n
  C₂.gens = (allValidLinkLeeGens M).filter (fun g => isR3SurvTail (g.1.drop n)) ∧
  ∀ a : LinkLeeGen, C₂.gens.contains a = true →
    (a.1.drop n == [true, false, false] →
      (allValidLinkLeeGens M).contains (r3Comp001 M n a) = true) ∧
    C₂.diff (deltaLeeGen a) = inGenList C₂.gens
      (if a.1.drop n == [true, false, false] then
        linkLeeDiff M (deltaLeeGen a) + linkLeeDiff M (deltaLeeGen (r3Comp001 M n a))
       else
        linkLeeDiff M (deltaLeeGen a))


def r3TailSwap (t : List Bool) : List Bool :=
  if t == [false, false, false] then [false, false, false]
  else if t == [true, false, false] then [false, true, false]
  else if t == [false, true, false] then [true, false, false]
  else if t == [true, true, false] then [false, true, true]
  else if t == [false, true, true] then [true, true, false]
  else t


def r3MapGen (D_dst : PlanarDiagram) (extSrc extDst : List ℕ) (n : ℕ) (g : LinkLeeGen) :
    LinkLeeGen :=
  let v' := g.1.take n ++ r3TailSwap (g.1.drop n)
  let fp' := (List.range (4 * (n + 3))).map (fun p' =>
    match (List.range (4 * n + 6)).find? (fun k => sameCircleFlat D_dst v' p' (extDst.getD k 0)) with
    | some k => g.2.1.getD (extSrc.getD k 0) false
    | none => false)
  (v', fp', g.2.2)


def r3PsiMap (M_src M_dst : CheckerboardLink) (extSrc extDst : List ℕ) (n : ℕ)
    (z : LinkLeeGen → ℚ) : LinkLeeGen → ℚ :=
  let z₀ := inGenList (r3Red2Complex M_src n).gens z
  fun g' =>
    if (r3Red2Complex M_dst n).gens.contains g' then
      z₀ (r3MapGen M_src.crossings extDst extSrc n g')
    else 0


def FilteredComplexIso (C₁ C₂ : FilteredChainComplex)
    (Ψ Ψinv : (LinkLeeGen → ℚ) → (LinkLeeGen → ℚ)) : Prop :=
  IsLinearGenMap Ψ ∧
  IsLinearGenMap Ψinv ∧
  (∀ z : LinkLeeGen → ℚ, Ψ (inGenList C₁.gens z) = Ψ z) ∧
  (∀ w : LinkLeeGen → ℚ, Ψinv (inGenList C₂.gens w) = Ψinv w) ∧
  (∀ z : LinkLeeGen → ℚ, ∀ g' : LinkLeeGen, Ψ z g' ≠ 0 → C₂.gens.contains g' = true) ∧
  (∀ w : LinkLeeGen → ℚ, ∀ g : LinkLeeGen, Ψinv w g ≠ 0 → C₁.gens.contains g = true) ∧
  (∀ i : ℤ, ∀ z : LinkLeeGen → ℚ, IsChainOf C₁ i z → IsChainOf C₂ i (Ψ z)) ∧
  (∀ i : ℤ, ∀ w : LinkLeeGen → ℚ, IsChainOf C₂ i w → IsChainOf C₁ i (Ψinv w)) ∧
  (∀ z : LinkLeeGen → ℚ, C₂.diff (Ψ z) = Ψ (C₁.diff z)) ∧
  (∀ w : LinkLeeGen → ℚ, C₁.diff (Ψinv w) = Ψinv (C₂.diff w)) ∧
  (∀ q₀ : ℤ, ∀ z : LinkLeeGen → ℚ,
    (∀ g : LinkLeeGen, C₁.gens.contains g = true → z g ≠ 0 → q₀ ≤ C₁.qGr g) →
    ∀ g' : LinkLeeGen, Ψ z g' ≠ 0 → q₀ ≤ C₂.qGr g') ∧
  (∀ q₀ : ℤ, ∀ w : LinkLeeGen → ℚ,
    (∀ g' : LinkLeeGen, C₂.gens.contains g' = true → w g' ≠ 0 → q₀ ≤ C₂.qGr g') →
    ∀ g : LinkLeeGen, Ψinv w g ≠ 0 → q₀ ≤ C₁.qGr g) ∧
  (∀ z : LinkLeeGen → ℚ, Ψinv (Ψ z) = inGenList C₁.gens z) ∧
  (∀ w : LinkLeeGen → ℚ, Ψ (Ψinv w) = inGenList C₂.gens w)


def R3DiagramPairingSpec (n : ℕ) (L_lhs L_rhs : CheckerboardLink) : Prop :=
  (L_lhs.crossings.length = n + 3 ∧
   L_rhs.crossings.length = n + 3 ∧
   L_lhs.numFree = L_rhs.numFree ∧
   L_lhs.numSecondComps = L_rhs.numSecondComps) ∧
  ((∀ r < n,
     L_lhs.crossings.getD r (0, 0, 0, 0, true) =
       L_rhs.crossings.getD r (0, 0, 0, 0, true)) ∧
   (∀ k < 3,
     crossingIsPos (L_lhs.crossings.getD (n + k) (0, 0, 0, 0, true)) = true ∧
     crossingIsPos (L_rhs.crossings.getD (n + k) (0, 0, 0, 0, true)) = true)) ∧
  ((∀ p < 4 * (n + 3),
     sigmaArcFlat L_lhs.crossings p < 4 * (n + 3) ∧
     sigmaArcFlat L_lhs.crossings p ≠ p ∧
     sigmaArcFlat L_lhs.crossings (sigmaArcFlat L_lhs.crossings p) = p) ∧
   (∀ p < 4 * (n + 3),
     sigmaArcFlat L_rhs.crossings p < 4 * (n + 3) ∧
     sigmaArcFlat L_rhs.crossings p ≠ p ∧
     sigmaArcFlat L_rhs.crossings (sigmaArcFlat L_rhs.crossings p) = p)) ∧
  ((sigmaArcFlat L_lhs.crossings (4 * n + 1) = 4 * n + 8 ∧
    sigmaArcFlat L_lhs.crossings (4 * n + 8) = 4 * n + 1 ∧
    sigmaArcFlat L_lhs.crossings (4 * n + 2) = 4 * n + 4 ∧
    sigmaArcFlat L_lhs.crossings (4 * n + 4) = 4 * n + 2 ∧
    sigmaArcFlat L_lhs.crossings (4 * n + 5) = 4 * n + 11 ∧
    sigmaArcFlat L_lhs.crossings (4 * n + 11) = 4 * n + 5) ∧
   (sigmaArcFlat L_rhs.crossings (4 * n + 1) = 4 * n + 7 ∧
    sigmaArcFlat L_rhs.crossings (4 * n + 7) = 4 * n + 1 ∧
    sigmaArcFlat L_rhs.crossings (4 * n + 2) = 4 * n + 11 ∧
    sigmaArcFlat L_rhs.crossings (4 * n + 11) = 4 * n + 2 ∧
    sigmaArcFlat L_rhs.crossings (4 * n + 6) = 4 * n + 8 ∧
    sigmaArcFlat L_rhs.crossings (4 * n + 8) = 4 * n + 6)) ∧
  (∀ k < 4 * n + 6, ∃ k' < 4 * n + 6,
    sigmaArcFlat L_lhs.crossings ((r3ExtPortsL n).getD k 0) = (r3ExtPortsL n).getD k' 0 ∧
    sigmaArcFlat L_rhs.crossings ((r3ExtPortsR n).getD k 0) = (r3ExtPortsR n).getD k' 0)

def idlePivot : BlockPivotSpec :=
  { isB := fun _ => false, mate := id, sgn := fun _ => 1 }


def monoGenMap (gens_tgt : List LinkLeeGen) (f_inv : LinkLeeGen → LinkLeeGen)
    (z : LinkLeeGen → ℚ) : LinkLeeGen → ℚ :=
  fun g' => if gens_tgt.contains g' then z (f_inv g') else 0


def DiagramCircleAndStateProps : Prop :=
  (∀ D : PlanarDiagram, IsWellFormedDiagram D →
    (∀ p < 4 * D.length,
      sigmaArcFlat D p < 4 * D.length ∧
      sigmaArcFlat D p ≠ p ∧
      (diagramAllArcsFlat D).getD p 0 ∈ Set.Icc 1 (2 * D.length) ∧
      (diagramAllArcsFlat D).getD (sigmaArcFlat D p) 0 = (diagramAllArcsFlat D).getD p 0 ∧
      sigmaArcFlat D (sigmaArcFlat D p) = p ∧
      ∀ q < 4 * D.length, q ≠ p →
        ((diagramAllArcsFlat D).getD q 0 = (diagramAllArcsFlat D).getD p 0 ↔
          q = sigmaArcFlat D p)) ∧
    (∀ (v : List Bool) (p : ℕ), p < 4 * D.length →
      sameCircleFlat D v p p = true ∧
      sameCircleFlat D v p (sigmaArcFlat D p) = true ∧
      sameCircleFlat D v p (sigmaResFlat v p) = true ∧
      (∀ q : ℕ, sameCircleFlat D v p q = true →
        q < 4 * D.length ∧ sameCircleFlat D v q p = true) ∧
      (∀ q r : ℕ, sameCircleFlat D v p q = true → sameCircleFlat D v q r = true →
        sameCircleFlat D v p r = true) ∧
      (∀ P : ℕ → Prop, P p →
        (∀ x < 4 * D.length, P x → P (sigmaArcFlat D x) ∧ P (sigmaResFlat v x)) →
        ∀ q : ℕ, sameCircleFlat D v p q = true → P q))) ∧
  (∀ (D₁ D₂ : PlanarDiagram) (v₁ v₂ : List Bool) (N₀ : ℕ),
    IsWellFormedDiagram D₁ → IsWellFormedDiagram D₂ →
    N₀ ≤ 4 * D₁.length → N₀ ≤ 4 * D₂.length →
    (∀ p < N₀, ∀ q < N₀, sameCircleFlat D₂ v₂ p q = sameCircleFlat D₁ v₁ p q) →
    (∀ p : ℕ, N₀ ≤ p → p < 4 * D₁.length → ∃ q < N₀, sameCircleFlat D₁ v₁ p q = true) →
    ((∀ p : ℕ, N₀ ≤ p → p < 4 * D₂.length → ∃ q < N₀, sameCircleFlat D₂ v₂ p q = true) →
      circleRepsFlat D₂ v₂ = circleRepsFlat D₁ v₁) ∧
    (∀ lp : ℕ, N₀ ≤ lp → lp < 4 * D₂.length →
      (∀ q : ℕ, sameCircleFlat D₂ v₂ lp q = true → lp ≤ q) →
      (∀ p : ℕ, N₀ ≤ p → p < 4 * D₂.length → sameCircleFlat D₂ v₂ lp p = false →
        ∃ q < N₀, sameCircleFlat D₂ v₂ p q = true) →
      circleRepsFlat D₂ v₂ = circleRepsFlat D₁ v₁ ++ [lp])) ∧
  (∀ L : CheckerboardLink, IsValidCheckerboardLink L → 1 ≤ L.crossings.length →
    (∀ a ∈ Set.Icc 1 (2 * L.crossings.length),
      entryPortOfArc L.crossings a < 4 * L.crossings.length ∧
      (diagramAllArcsFlat L.crossings).getD (entryPortOfArc L.crossings a) 0 = a ∧
      refPortIn L.crossings (entryPortOfArc L.crossings a) = true) ∧
    (∀ g : LinkLeeGen,
      (allValidLinkLeeGens L).contains g = true ↔
        isValidLeeGen L.crossings (g.1, g.2.1) = true ∧ g.2.2.length = L.numFree) ∧
    (∀ o : List Bool × List Bool, IsValidLinkOri L o →
      ∀ p < 4 * L.crossings.length,
        portRightCol L o (sigmaArcFlat L.crossings p) = portRightCol L o p ∧
        portRightCol L o (sigmaResFlat (oriRes L o) p) = portRightCol L o p) ∧
    (∀ (rootPos : Bool) (σ : List Bool),
      IsValidLinkOri L (permissibleOri L rootPos σ)) ∧
    (∀ (extP : List ℕ) (o : List Bool × List Bool),
      (∀ p ∈ extP, p < 4 * L.crossings.length) →
      IsValidLinkOri L o →
      ExtColorSupported L extP (portRightCol L o) (freeRightCol L o) (canonicalCocycle L o)))


def ExtTwoStepSpec (M M' : CheckerboardLink) : Prop :=
  M.crossings.length ≤ M'.crossings.length ∧
  M.numSecondComps = M'.numSecondComps ∧
  M.numFree = M'.numFree ∧
  (∀ (rootPos : Bool) (σ : List Bool),
    (∀ p < 4 * M.crossings.length,
      portRightCol M' (permissibleOri M' rootPos σ) p =
        portRightCol M (permissibleOri M rootPos σ) p) ∧
    (∀ u < M.numFree,
      freeRightCol M' (permissibleOri M' rootPos σ) u =
        freeRightCol M (permissibleOri M rootPos σ) u)) ∧
  (∀ o₁ o₂ : List Bool × List Bool,
    IsValidLinkOri M' o₁ → IsValidLinkOri M' o₂ →
    (∀ p < 4 * M.crossings.length, portRightCol M' o₁ p = portRightCol M' o₂ p) →
    (∀ u < M'.numFree, freeRightCol M' o₁ u = freeRightCol M' o₂ u) →
    o₁ = o₂) ∧
  ∃ (piv₁ piv₂ : BlockPivotSpec) (bijGen invGen : LinkLeeGen → LinkLeeGen),
    let extP := List.range (4 * M.crossings.length)
    let CM := linkComplexOf M
    let C₀ := linkComplexOf M'
    let C₁ := gaussRedComplex C₀ piv₁
    let C₂ := gaussRedComplex C₁ piv₂
    ValidBlockPivot C₀ piv₁ ∧
    PivotPreservesExtColor M' C₀ extP piv₁ ∧
    ValidBlockPivot C₁ piv₂ ∧
    PivotPreservesExtColor M' C₁ extP piv₂ ∧
    (∀ g : LinkLeeGen, CM.gens.contains g = true →
      C₂.gens.contains (bijGen g) = true ∧
      invGen (bijGen g) = g ∧
      C₂.homGr (bijGen g) = CM.homGr g ∧
      C₂.qGr (bijGen g) = CM.qGr g) ∧
    (∀ g' : LinkLeeGen, C₂.gens.contains g' = true →
      CM.gens.contains (invGen g') = true ∧
      bijGen (invGen g') = g') ∧
    (∀ g g' : LinkLeeGen,
      CM.gens.contains g = true → CM.gens.contains g' = true →
      C₂.diff (deltaLeeGen (bijGen g)) (bijGen g') = CM.diff (deltaLeeGen g) g') ∧
    (∀ (v' : List Bool) (cPort' : ℕ → Bool) (cFree' : ℕ → Bool),
      (∀ p < 4 * M'.crossings.length,
        cPort' (sigmaArcFlat M'.crossings p) = cPort' p ∧
        cPort' (sigmaResFlat v' p) = cPort' p) →
      (∀ g : LinkLeeGen, CM.gens.contains g = true → (bijGen g).1 ≠ v') ∨
      (∃ (v₀ : List Bool) (cPort₀ : ℕ → Bool) (ε : ℚ),
        (∀ p < 4 * M.crossings.length,
          cPort₀ (sigmaArcFlat M.crossings p) = cPort₀ p ∧
          cPort₀ (sigmaResFlat v₀ p) = cPort₀ p) ∧
        (∀ p < 4 * M.crossings.length, cPort₀ p = cPort' p) ∧
        ∀ g : LinkLeeGen, CM.gens.contains g = true →
          leeStateVec M' v' cPort' cFree' (bijGen g) =
            ε * leeStateVec M v₀ cPort₀ cFree' g)) ∧
    (∀ o₂ : List Bool × List Bool, IsValidLinkOri M o₂ →
      ∃ (v' : List Bool) (cPort' : ℕ → Bool),
        (∀ p < 4 * M'.crossings.length,
          cPort' (sigmaArcFlat M'.crossings p) = cPort' p ∧
          cPort' (sigmaResFlat v' p) = cPort' p) ∧
        (∀ p < 4 * M.crossings.length, cPort' p = portRightCol M o₂ p) ∧
        ∀ g : LinkLeeGen, CM.gens.contains g = true →
          leeStateVec M' v' cPort' (freeRightCol M o₂) (bijGen g) =
            canonicalCocycle M o₂ g)

def AvoidsLinkEdges2D (polys : List (List R3)) (pt : ℝ × ℝ) : Prop :=
  ∀ e ∈ linkEdges2D polys, pt ∉ segment ℝ e.1 e.2


def IsIsolatedEdgeInteriorPt2D (polys : List (List R3))
    (i : Fin polys.length) (k : Fin (polys[i.val]'i.isLt).length) (α : ℝ) : Prop :=
  α ∈ Set.Ioo (0 : ℝ) 1 ∧
  let P := polys[i.val]'i.isLt
  let qa := projXY (P[k.val]'k.isLt)
  let qb := projXY (P[(k.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))
  let pStar := (1 - α) • qa + α • qb
  ∀ j : Fin polys.length, ∀ s ∈ Set.Ico (0 : ℝ) ((polys[j.val]'j.isLt).length : ℝ),
    projXY (plCurve (polys[j.val]'j.isLt) s) = pStar →
    j = i ∧ s = (k.val : ℝ) + α


def IsReindexedCheckerboardLink (L₁ L₂ : CheckerboardLink) : Prop :=
  L₂.crossings.length = L₁.crossings.length ∧
  L₂.numFree = L₁.numFree ∧
  L₂.numSecondComps = L₁.numSecondComps ∧
  L₂.cornerColor.length = 4 * L₁.crossings.length ∧
  L₂.portSurfComp.length = 4 * L₁.crossings.length ∧
  ∃ (π_cr : Equiv.Perm (Fin L₁.crossings.length))
    (π_arc : ℕ → ℕ)
    (π_free : Equiv.Perm (Fin L₁.numFree))
    (τ : ℕ → ℕ),
    Set.BijOn π_arc (Set.Icc 1 (2 * L₁.crossings.length)) (Set.Icc 1 (2 * L₁.crossings.length)) ∧
    τ 0 = 0 ∧
    Set.BijOn τ (Set.Icc 1 L₁.numSecondComps) (Set.Icc 1 L₁.numSecondComps) ∧
    L₂.crossings = List.ofFn (fun r : Fin L₁.crossings.length =>
      let c := L₁.crossings[(π_cr r).val]'(π_cr r).isLt
      (π_arc c.1, π_arc c.2.1, π_arc c.2.2.1, π_arc c.2.2.2.1, c.2.2.2.2)) ∧
    (∀ r : Fin L₁.crossings.length, ∀ j < 4,
      L₂.cornerColor.getD (4 * r.val + j) false =
        L₁.cornerColor.getD (4 * (π_cr r).val + j) false) ∧
    (∀ r : Fin L₁.crossings.length, ∀ j < 4,
      L₂.portSurfComp.getD (4 * r.val + j) 0 =
        τ (L₁.portSurfComp.getD (4 * (π_cr r).val + j) 0)) ∧
    L₂.freeRightColor = List.ofFn (fun u : Fin L₁.numFree =>
      L₁.freeRightColor.getD (π_free u).val false) ∧
    L₂.freeSurfComp = List.ofFn (fun u : Fin L₁.numFree =>
      τ (L₁.freeSurfComp.getD (π_free u).val 0))

def r1IsPos (v : R1Variant) : Bool :=
  match v with
  | R1Variant.posLeft => true
  | R1Variant.posRight => true
  | R1Variant.negRight => false
  | R1Variant.negLeft => false


def r1SurvBit (v : R1Variant) : Bool :=
  !r1IsPos v


def r1LoopPort (v : R1Variant) (n : ℕ) : ℕ :=
  match v with
  | R1Variant.posLeft => 4 * n + 2
  | R1Variant.posRight => 4 * n
  | R1Variant.negRight => 4 * n + 1
  | R1Variant.negLeft => 4 * n


def r1LoopPort2 (v : R1Variant) (n : ℕ) : ℕ :=
  match v with
  | R1Variant.posLeft => 4 * n + 3
  | R1Variant.posRight => 4 * n + 1
  | R1Variant.negRight => 4 * n + 2
  | R1Variant.negLeft => 4 * n + 3


def r1ExtExitPort (v : R1Variant) (n : ℕ) : ℕ :=
  match v with
  | R1Variant.posLeft => 4 * n
  | R1Variant.posRight => 4 * n + 3
  | R1Variant.negRight => 4 * n
  | R1Variant.negLeft => 4 * n + 1


def r1ExtEntPort (v : R1Variant) (n : ℕ) : ℕ :=
  match v with
  | R1Variant.posLeft => 4 * n + 1
  | R1Variant.posRight => 4 * n + 2
  | R1Variant.negRight => 4 * n + 3
  | R1Variant.negLeft => 4 * n + 2


def r1Suf (v : R1Variant) (b : Bool) : List Bool :=
  match v with
  | R1Variant.posLeft => [b, b, false, false]
  | R1Variant.posRight => [false, false, b, b]
  | R1Variant.negRight => [b, true, true, b]
  | R1Variant.negLeft => [true, b, b, true]


def r1Pivot (M M' : CheckerboardLink) (v : R1Variant) : BlockPivotSpec :=
  let n := M.crossings.length
  let lp := r1LoopPort v n
  { isB := fun g =>
      (g.1.length == n + 1) && (!g.1.getD n false) &&
      (if r1IsPos v then g.2.1.getD lp false else true)
    mate := fun g =>
      let v' := g.1.set n true
      let fp := g.2.1
      let fp' :=
        match v with
        | R1Variant.posLeft | R1Variant.posRight =>
            let cm := circleOfFlat M'.crossings v' (4 * n)
            setCircleLabelFlat (n + 1) cm (fp.getD (4 * n) false == fp.getD (4 * n + 2) false) fp
        | R1Variant.negRight =>
            let c1 := circleOfFlat M'.crossings v' (4 * n)
            let c2 := circleOfFlat M'.crossings v' (4 * n + 1)
            setCircleLabelFlat (n + 1) c1 (fp.getD (4 * n) false)
              (setCircleLabelFlat (n + 1) c2 false fp)
        | R1Variant.negLeft =>
            let c1 := circleOfFlat M'.crossings v' (4 * n)
            let c2 := circleOfFlat M'.crossings v' (4 * n + 1)
            setCircleLabelFlat (n + 1) c1 false
              (setCircleLabelFlat (n + 1) c2 (fp.getD (4 * n) false) fp)
      (v', fp', g.2.2)
    sgn := fun g => (koszulSignInt g.1 n : ℚ) }


def r1BijGen (M : CheckerboardLink) (v : R1Variant) (g : LinkLeeGen) : LinkLeeGen :=
  let n := M.crossings.length
  let pEnt := entryPortOfArc M.crossings (2 * n)
  let pExit := sigmaArcFlat M.crossings pEnt
  let b := g.2.1.getD pExit false
  (g.1 ++ [r1SurvBit v], g.2.1 ++ r1Suf v b, g.2.2)


def r1InvGen (M : CheckerboardLink) (g' : LinkLeeGen) : LinkLeeGen :=
  let n := M.crossings.length
  (g'.1.take n, g'.2.1.take (4 * n), g'.2.2)


def R1PortPairingSpec (M M' : CheckerboardLink) (v : R1Variant) : Prop :=
  let n := M.crossings.length
  let pEnt := entryPortOfArc M.crossings (2 * n)
  let pExit := sigmaArcFlat M.crossings pEnt
  let lp := r1LoopPort v n
  let lp2 := r1LoopPort2 v n
  let epExit := r1ExtExitPort v n
  let epEnt := r1ExtEntPort v n
  M'.crossings.length = n + 1 ∧
  M.numSecondComps = M'.numSecondComps ∧
  M.numFree = M'.numFree ∧
  numPosCrossings M'.crossings = numPosCrossings M.crossings + (if r1IsPos v then 1 else 0) ∧
  numNegCrossings M'.crossings = numNegCrossings M.crossings + (if r1IsPos v then 0 else 1) ∧
  pEnt < 4 * n ∧ pExit < 4 * n ∧ pExit ≠ pEnt ∧
  sigmaArcFlat M.crossings pEnt = pExit ∧
  sigmaArcFlat M.crossings pExit = pEnt ∧
  lp < lp2 ∧
  4 * n ≤ lp ∧ lp < 4 * (n + 1) ∧
  4 * n ≤ lp2 ∧ lp2 < 4 * (n + 1) ∧
  4 * n ≤ epExit ∧ epExit < 4 * (n + 1) ∧
  4 * n ≤ epEnt ∧ epEnt < 4 * (n + 1) ∧
  List.Nodup [lp, lp2, epExit, epEnt] ∧
  (∀ p : ℕ, 4 * n ≤ p → p < 4 * (n + 1) →
    p = lp ∨ p = lp2 ∨ p = epExit ∨ p = epEnt) ∧
  (∀ p < 4 * n, p ≠ pEnt → p ≠ pExit →
    sigmaArcFlat M'.crossings p = sigmaArcFlat M.crossings p) ∧
  sigmaArcFlat M'.crossings pExit = epExit ∧
  sigmaArcFlat M'.crossings epExit = pExit ∧
  sigmaArcFlat M'.crossings pEnt = epEnt ∧
  sigmaArcFlat M'.crossings epEnt = pEnt ∧
  sigmaArcFlat M'.crossings lp = lp2 ∧
  sigmaArcFlat M'.crossings lp2 = lp ∧
  (∀ v₀ : List Bool, v₀.length = n →
    let v_lp := v₀ ++ [r1SurvBit v]
    let v_mg := v₀ ++ [!r1SurvBit v]
    (sigmaResFlat v_lp lp = lp2 ∧ sigmaResFlat v_lp lp2 = lp ∧
     sigmaResFlat v_lp epExit = epEnt ∧ sigmaResFlat v_lp epEnt = epExit) ∧
    ((sigmaResFlat v_mg lp = epExit ∧ sigmaResFlat v_mg lp2 = epEnt ∧
      sigmaResFlat v_mg epExit = lp ∧ sigmaResFlat v_mg epEnt = lp2) ∨
     (sigmaResFlat v_mg lp = epEnt ∧ sigmaResFlat v_mg lp2 = epExit ∧
      sigmaResFlat v_mg epEnt = lp ∧ sigmaResFlat v_mg epExit = lp2))) ∧
  (∀ (fp₀ : List Bool) (b : Bool), fp₀.length = 4 * n →
    (fp₀ ++ r1Suf v b).length = 4 * (n + 1) ∧
    (fp₀ ++ r1Suf v b).getD lp false = r1SurvBit v ∧
    (fp₀ ++ r1Suf v b).getD lp2 false = r1SurvBit v ∧
    (fp₀ ++ r1Suf v b).getD epExit false = b ∧
    (fp₀ ++ r1Suf v b).getD epEnt false = b)


def R1CircleAndGenSpec (M M' : CheckerboardLink) (v : R1Variant) : Prop :=
  let n := M.crossings.length
  let pEnt := entryPortOfArc M.crossings (2 * n)
  let pExit := sigmaArcFlat M.crossings pEnt
  let lp := r1LoopPort v n
  let lp2 := r1LoopPort2 v n
  let epExit := r1ExtExitPort v n
  let epEnt := r1ExtEntPort v n
  ∀ v₀ : List Bool, v₀.length = n →
    let v_lp := v₀ ++ [r1SurvBit v]
    let v_mg := v₀ ++ [!r1SurvBit v]
    (∀ q : ℕ, sameCircleFlat M'.crossings v_lp lp q = true ↔ (q = lp ∨ q = lp2)) ∧
    sameCircleFlat M'.crossings v_lp epExit pExit = true ∧
    sameCircleFlat M'.crossings v_lp epEnt pExit = true ∧
    (∀ p < 4 * n, ∀ q < 4 * n,
      sameCircleFlat M'.crossings v_lp p q = sameCircleFlat M.crossings v₀ p q) ∧
    circleRepsFlat M'.crossings v_lp = circleRepsFlat M.crossings v₀ ++ [lp] ∧
    (∀ j < 4, sameCircleFlat M'.crossings v_mg (4 * n + j) pExit = true) ∧
    (∀ p < 4 * n, ∀ q < 4 * n,
      sameCircleFlat M'.crossings v_mg p q = sameCircleFlat M.crossings v₀ p q) ∧
    circleRepsFlat M'.crossings v_mg = circleRepsFlat M.crossings v₀ ∧
    sameCircleFlat M'.crossings (v₀ ++ [false]) (4 * n) (4 * n + 2) = !r1IsPos v ∧
    (∀ fp' : List Bool,
      isValidLeeGen M'.crossings (v_lp, fp') = true ↔
        isValidLeeGen M.crossings (v₀, fp'.take (4 * n)) = true ∧
        fp'.length = 4 * (n + 1) ∧
        fp'.getD lp false = fp'.getD lp2 false ∧
        fp'.getD epExit false = fp'.getD pExit false ∧
        fp'.getD epEnt false = fp'.getD pExit false) ∧
    (∀ fp' : List Bool,
      isValidLeeGen M'.crossings (v_mg, fp') = true ↔
        isValidLeeGen M.crossings (v₀, fp'.take (4 * n)) = true ∧
        fp'.length = 4 * (n + 1) ∧
        (∀ j < 4, fp'.getD (4 * n + j) false = fp'.getD pExit false))


def R1RemGensChar (M M' : CheckerboardLink) (v : R1Variant) : Prop :=
  let n := M.crossings.length
  let C₀ := linkComplexOf M'
  let piv₁ := r1Pivot M M' v
  ∀ g : LinkLeeGen,
    (remGens C₀ piv₁).contains g = true ↔
      C₀.gens.contains g = true ∧
      g.1.drop n = [r1SurvBit v] ∧
      g.2.1.getD (r1LoopPort v n) false = r1SurvBit v

def r2LoopBits : R2Variant → List Bool
  | R2Variant.coPosNeg => [true, false]
  | _ => [false, true]


def r2IdBits : R2Variant → List Bool
  | R2Variant.coPosNeg => [false, true]
  | _ => [true, false]


def r2SplitOff : R2Variant → ℕ
  | R2Variant.coPosNeg => 0
  | _ => 1


def r2MergeOff : R2Variant → ℕ
  | R2Variant.coPosNeg => 1
  | _ => 0


def r2LpOff : R2Variant → ℕ
  | R2Variant.antiLeft => 0
  | R2Variant.coPosNeg => 1
  | _ => 2


def r2EpMergeOff : R2Variant → ℕ
  | R2Variant.antiLeft => 2
  | R2Variant.coPosNeg => 6
  | _ => 0


def r2SplitLoopIsC1 : R2Variant → Bool
  | R2Variant.antiLeft => false
  | R2Variant.coPosNeg => false
  | _ => true


def r2LoopList (n : ℕ) : R2Variant → List ℕ
  | R2Variant.antiLeft => [4 * n, 4 * n + 1, 4 * n + 5, 4 * n + 6]
  | R2Variant.coPosNeg => [4 * n + 1, 4 * n + 2, 4 * n + 4, 4 * n + 5]
  | _ => [4 * n + 2, 4 * n + 3, 4 * n + 4, 4 * n + 7]


def r2IdS1List (n : ℕ) : R2Variant → List ℕ
  | R2Variant.antiLeft => [4 * n, 4 * n + 3, 4 * n + 6, 4 * n + 7]
  | R2Variant.coPosNeg => [4 * n + 2, 4 * n + 3, 4 * n + 4, 4 * n + 7]
  | _ => [4 * n + 1, 4 * n + 2, 4 * n + 4, 4 * n + 5]


def r2IdS2List (n : ℕ) : R2Variant → List ℕ
  | R2Variant.antiLeft => [4 * n + 1, 4 * n + 2, 4 * n + 4, 4 * n + 5]
  | R2Variant.coPosNeg => [4 * n, 4 * n + 1, 4 * n + 5, 4 * n + 6]
  | _ => [4 * n, 4 * n + 3, 4 * n + 6, 4 * n + 7]


def r2IdSuf (v : R2Variant) (b₁ b₂ : Bool) : List Bool :=
  match v with
  | R2Variant.antiLeft => [b₁, b₂, b₂, b₁, b₂, b₂, b₁, b₁]
  | R2Variant.coPosNeg => [b₂, b₂, b₁, b₁, b₁, b₂, b₂, b₁]
  | _ => [b₂, b₁, b₁, b₂, b₁, b₁, b₂, b₂]


def r2Piv1 (D' : PlanarDiagram) (n : ℕ) (v : R2Variant) : BlockPivotSpec :=
  let r_split := n + r2SplitOff v
  { isB := fun g => (g.1.length == n + 2) && (g.1.drop n == [false, false])
    mate := fun g =>
      let v' := g.1.set r_split true
      let c1 := circleOfFlat D' v' (4 * r_split)
      let c2 := circleOfFlat D' v' (4 * r_split + 1)
      let b0 := g.2.1.getD (4 * r_split) false
      let fout :=
        if r2SplitLoopIsC1 v then
          setCircleLabelFlat (n + 2) c1 false (setCircleLabelFlat (n + 2) c2 b0 g.2.1)
        else
          setCircleLabelFlat (n + 2) c1 b0 (setCircleLabelFlat (n + 2) c2 false g.2.1)
      (v', fout, g.2.2)
    sgn := fun g => (koszulSignInt g.1 r_split : ℚ) }


def r2Piv2 (D' : PlanarDiagram) (n : ℕ) (v : R2Variant) : BlockPivotSpec :=
  let r_merge := n + r2MergeOff v
  let lp := 4 * n + r2LpOff v
  let p_em := 4 * n + r2EpMergeOff v
  { isB := fun g =>
      (g.1.length == n + 2) && (g.1.drop n == r2LoopBits v) && g.2.1.getD lp false
    mate := fun g =>
      let v' := g.1.set r_merge true
      let cm := circleOfFlat D' v' (4 * r_merge)
      let b_ext := g.2.1.getD p_em false
      (v', setCircleLabelFlat (n + 2) cm b_ext g.2.1, g.2.2)
    sgn := fun g => (koszulSignInt g.1 r_merge : ℚ) }


def r2BijGen (M : CheckerboardLink) (v : R2Variant) (g : LinkLeeGen) : LinkLeeGen :=
  let n := M.crossings.length
  let pExit1 := sigmaArcFlat M.crossings (entryPortOfArc M.crossings (2 * n - 1))
  let pExit2 := sigmaArcFlat M.crossings (entryPortOfArc M.crossings (2 * n))
  let b₁ := g.2.1.getD pExit1 false
  let b₂ := g.2.1.getD pExit2 false
  (g.1 ++ r2IdBits v, g.2.1 ++ r2IdSuf v b₁ b₂, g.2.2)


def r2InvGen (n : ℕ) (g' : LinkLeeGen) : LinkLeeGen :=
  (g'.1.take n, g'.2.1.take (4 * n), g'.2.2)


def R2PortPairingSpec (M M' : CheckerboardLink) (v : R2Variant) : Prop :=
  let D := M.crossings
  let D' := M'.crossings
  let n := D.length
  let pEnt1 := entryPortOfArc D (2 * n - 1)
  let pExit1 := sigmaArcFlat D pEnt1
  let pEnt2 := entryPortOfArc D (2 * n)
  let pExit2 := sigmaArcFlat D pEnt2
  D'.length = n + 2 ∧
  numPosCrossings D' = numPosCrossings D + 1 ∧
  numNegCrossings D' = numNegCrossings D + 1 ∧
  M.numSecondComps = M'.numSecondComps ∧
  M.numFree = M'.numFree ∧
  pEnt1 < 4 * n ∧ pExit1 < 4 * n ∧ pEnt2 < 4 * n ∧ pExit2 < 4 * n ∧
  List.Nodup [pEnt1, pExit1, pEnt2, pExit2] ∧
  sigmaArcFlat D pEnt1 = pExit1 ∧
  sigmaArcFlat D pExit1 = pEnt1 ∧
  sigmaArcFlat D pEnt2 = pExit2 ∧
  sigmaArcFlat D pExit2 = pEnt2 ∧
  (∀ p < 4 * n, p ∉ [pEnt1, pExit1, pEnt2, pExit2] →
    sigmaArcFlat D' p = sigmaArcFlat D p) ∧
  match v with
  | R2Variant.antiLeft =>
      sigmaArcFlat D' (4 * n) = 4 * n + 6 ∧
      sigmaArcFlat D' (4 * n + 6) = 4 * n ∧
      sigmaArcFlat D' (4 * n + 1) = 4 * n + 5 ∧
      sigmaArcFlat D' (4 * n + 5) = 4 * n + 1 ∧
      sigmaArcFlat D' (4 * n + 2) = pEnt2 ∧
      sigmaArcFlat D' pEnt2 = 4 * n + 2 ∧
      sigmaArcFlat D' (4 * n + 3) = pExit1 ∧
      sigmaArcFlat D' pExit1 = 4 * n + 3 ∧
      sigmaArcFlat D' (4 * n + 4) = pExit2 ∧
      sigmaArcFlat D' pExit2 = 4 * n + 4 ∧
      sigmaArcFlat D' (4 * n + 7) = pEnt1 ∧
      sigmaArcFlat D' pEnt1 = 4 * n + 7
  | R2Variant.antiRight =>
      sigmaArcFlat D' (4 * n) = pExit2 ∧
      sigmaArcFlat D' pExit2 = 4 * n ∧
      sigmaArcFlat D' (4 * n + 1) = pEnt1 ∧
      sigmaArcFlat D' pEnt1 = 4 * n + 1 ∧
      sigmaArcFlat D' (4 * n + 2) = 4 * n + 4 ∧
      sigmaArcFlat D' (4 * n + 4) = 4 * n + 2 ∧
      sigmaArcFlat D' (4 * n + 3) = 4 * n + 7 ∧
      sigmaArcFlat D' (4 * n + 7) = 4 * n + 3 ∧
      sigmaArcFlat D' (4 * n + 5) = pExit1 ∧
      sigmaArcFlat D' pExit1 = 4 * n + 5 ∧
      sigmaArcFlat D' (4 * n + 6) = pEnt2 ∧
      sigmaArcFlat D' pEnt2 = 4 * n + 6
  | R2Variant.coPosNeg =>
      sigmaArcFlat D' (4 * n) = pExit2 ∧
      sigmaArcFlat D' pExit2 = 4 * n ∧
      sigmaArcFlat D' (4 * n + 1) = 4 * n + 5 ∧
      sigmaArcFlat D' (4 * n + 5) = 4 * n + 1 ∧
      sigmaArcFlat D' (4 * n + 2) = 4 * n + 4 ∧
      sigmaArcFlat D' (4 * n + 4) = 4 * n + 2 ∧
      sigmaArcFlat D' (4 * n + 3) = pExit1 ∧
      sigmaArcFlat D' pExit1 = 4 * n + 3 ∧
      sigmaArcFlat D' (4 * n + 6) = pEnt2 ∧
      sigmaArcFlat D' pEnt2 = 4 * n + 6 ∧
      sigmaArcFlat D' (4 * n + 7) = pEnt1 ∧
      sigmaArcFlat D' pEnt1 = 4 * n + 7
  | R2Variant.coNegPos =>
      sigmaArcFlat D' (4 * n) = pExit2 ∧
      sigmaArcFlat D' pExit2 = 4 * n ∧
      sigmaArcFlat D' (4 * n + 1) = pExit1 ∧
      sigmaArcFlat D' pExit1 = 4 * n + 1 ∧
      sigmaArcFlat D' (4 * n + 2) = 4 * n + 4 ∧
      sigmaArcFlat D' (4 * n + 4) = 4 * n + 2 ∧
      sigmaArcFlat D' (4 * n + 3) = 4 * n + 7 ∧
      sigmaArcFlat D' (4 * n + 7) = 4 * n + 3 ∧
      sigmaArcFlat D' (4 * n + 5) = pEnt1 ∧
      sigmaArcFlat D' pEnt1 = 4 * n + 5 ∧
      sigmaArcFlat D' (4 * n + 6) = pEnt2 ∧
      sigmaArcFlat D' pEnt2 = 4 * n + 6


def R2BigonCircleSpec (M M' : CheckerboardLink) (v : R2Variant) : Prop :=
  let D := M.crossings
  let D' := M'.crossings
  let n := D.length
  let pEnt1 := entryPortOfArc D (2 * n - 1)
  let pExit1 := sigmaArcFlat D pEnt1
  let pEnt2 := entryPortOfArc D (2 * n)
  let pExit2 := sigmaArcFlat D pEnt2
  let r_split := n + r2SplitOff v
  let r_merge := n + r2MergeOff v
  let lp := 4 * n + r2LpOff v
  let p_em := 4 * n + r2EpMergeOff v
  let C_loop := r2LoopList n v
  let S₁ := r2IdS1List n v
  let S₂ := r2IdS2List n v
  D'.length = n + 2 ∧
  numPosCrossings D' = numPosCrossings D + 1 ∧
  numNegCrossings D' = numNegCrossings D + 1 ∧
  M.numFree = M'.numFree ∧
  pExit1 < 4 * n ∧ pExit2 < 4 * n ∧
  ∀ v₀ : List Bool, v₀.length = n →
    let v_ff := v₀ ++ [false, false]
    let v_lp := v₀ ++ r2LoopBits v
    let v_id := v₀ ++ r2IdBits v
    let v_tt := v₀ ++ [true, true]
    (∀ p < 4 * (n + 2), ∃ q < 4 * n, sameCircleFlat D' v_ff p q = true) ∧
    (∀ p < 4 * (n + 2), ∃ q < 4 * n, sameCircleFlat D' v_tt p q = true) ∧
    (∀ r ∈ circleRepsFlat D' v_ff, r < 4 * n) ∧
    circleRepsFlat D' v_tt = circleRepsFlat D' v_ff ∧
    circleRepsFlat D' v_lp = circleRepsFlat D' v_ff ++ [lp] ∧
    circleRepsFlat D' v_id = circleRepsFlat D v₀ ∧
    (∀ p ∈ C_loop, 4 * n ≤ p ∧ p < 4 * (n + 2)) ∧
    lp ∈ C_loop ∧
    (∀ p < 4 * (n + 2), p ∈ C_loop ↔ sameCircleFlat D' v_lp lp p = true) ∧
    (∀ p < 4 * (n + 2),
      (p ∈ C_loop ↔ sigmaArcFlat D' p ∈ C_loop) ∧
      (p ∈ C_loop ↔ sigmaResFlat v_lp p ∈ C_loop)) ∧
    sameCircleFlat D' v_ff (4 * r_split) (4 * r_split + 2) = true ∧
    (let p_es := if r2SplitLoopIsC1 v then 4 * r_split + 1 else 4 * r_split
     let c1 := circleOfFlat D' v_lp (4 * r_split)
     let c2 := circleOfFlat D' v_lp (4 * r_split + 1)
     p_es ∉ C_loop ∧
     sigmaResFlat v_lp p_es ∉ C_loop ∧
     (∀ j < 4, 4 * r_split + j ∈ C_loop ∨
       4 * r_split + j = p_es ∨ 4 * r_split + j = sigmaResFlat v_lp p_es) ∧
     (if r2SplitLoopIsC1 v then
        (∀ q : ℕ, c1.contains q = C_loop.contains q) ∧
        (∀ q : ℕ, c2.contains q = true → q ∉ C_loop ∧ sameCircleFlat D' v_ff (4 * r_split) q = true)
      else
        (∀ q : ℕ, c2.contains q = C_loop.contains q) ∧
        (∀ q : ℕ, c1.contains q = true → q ∉ C_loop ∧ sameCircleFlat D' v_ff (4 * r_split) q = true))) ∧
    sameCircleFlat D' v_lp (4 * r_merge) (4 * r_merge + 2) = false ∧
    p_em < 4 * (n + 2) ∧
    p_em ∉ C_loop ∧
    sigmaResFlat v_lp p_em ∉ C_loop ∧
    ((4 * r_merge ∈ C_loop ∧ 4 * r_merge + 2 = p_em) ∨
     (4 * r_merge = p_em ∧ 4 * r_merge + 2 ∈ C_loop)) ∧
    (∀ j < 4, 4 * r_merge + j ∈ C_loop ∨
      4 * r_merge + j = p_em ∨ 4 * r_merge + j = sigmaResFlat v_lp p_em) ∧
    (let cm := circleOfFlat D' v_tt (4 * r_merge)
     (∀ q ∈ C_loop, cm.contains q = true) ∧
     cm.contains p_em = true ∧
     (∀ j < 4, cm.contains (4 * r_merge + j) = true) ∧
     (∀ q : ℕ, cm.contains q = true → q ∈ C_loop ∨ sameCircleFlat D' v_lp p_em q = true)) ∧
    (∀ k < 8, (4 * n + k ∈ S₁ ∧ 4 * n + k ∉ S₂) ∨ (4 * n + k ∈ S₂ ∧ 4 * n + k ∉ S₁)) ∧
    (∀ (b₁ b₂ : Bool) (k : ℕ), k < 8 →
      (r2IdSuf v b₁ b₂).getD k false = if 4 * n + k ∈ S₁ then b₁ else b₂) ∧
    (∀ p < 4 * n, ∀ q < 4 * n, sameCircleFlat D' v_id p q = sameCircleFlat D v₀ p q) ∧
    (∀ p ∈ S₁, sameCircleFlat D' v_id p pExit1 = true) ∧
    (∀ p ∈ S₂, sameCircleFlat D' v_id p pExit2 = true) ∧
    (∀ fp₀ : List Bool, isValidLeeGen D (v₀, fp₀) = true →
      isValidLeeGen D'
        (v_id, fp₀ ++ r2IdSuf v (fp₀.getD pExit1 false) (fp₀.getD pExit2 false)) = true) ∧
    (∀ fp' : List Bool, isValidLeeGen D' (v_id, fp') = true →
      isValidLeeGen D (v₀, fp'.take (4 * n)) = true ∧
      fp' = fp'.take (4 * n) ++ r2IdSuf v (fp'.getD pExit1 false) (fp'.getD pExit2 false)) ∧
    (∀ cPort' : ℕ → Bool,
      (∀ p < 4 * (n + 2),
        cPort' (sigmaArcFlat D' p) = cPort' p ∧ cPort' (sigmaResFlat v_id p) = cPort' p) →
      ∀ p < 4 * n, cPort' (sigmaArcFlat D p) = cPort' p ∧ cPort' (sigmaResFlat v₀ p) = cPort' p) ∧
    (∀ cPort₀ : ℕ → Bool,
      (∀ p < 4 * n,
        cPort₀ (sigmaArcFlat D p) = cPort₀ p ∧ cPort₀ (sigmaResFlat v₀ p) = cPort₀ p) →
      let cPort' := fun p =>
        if p < 4 * n then cPort₀ p else if p ∈ S₁ then cPort₀ pExit1 else cPort₀ pExit2
      ∀ p < 4 * (n + 2),
        cPort' (sigmaArcFlat D' p) = cPort' p ∧ cPort' (sigmaResFlat v_id p) = cPort' p)

def CheckerboardZeroStep (L₁ L₂ : CheckerboardLink) : Prop :=
  IsValidCheckerboardLink L₁ ∧ IsValidCheckerboardLink L₂ ∧ ElementaryMovieStep L₁ L₂ 0


def CheckerboardZeroMovie : CheckerboardLink → CheckerboardLink → Prop :=
  Relation.ReflTransGen CheckerboardZeroStep


def polyEdgeSeg2D (polys : List (List R3)) (c k : ℕ) : Set (ℝ × ℝ) :=
  let P := polys.getD c []
  segment ℝ (projXY (P.getD k 0)) (projXY (P.getD ((k + 1) % P.length) 0))


def IsNonIncBgEdgeIdx (polys : List (List R3)) (i : Fin polys.length) (m c k : ℕ) : Prop :=
  c < polys.length ∧ k < (polys.getD c []).length ∧
  (c, k) ≠ (i.val, m - 1) ∧ (c, k) ≠ (i.val, m) ∧ (c, k) ≠ (i.val, m + 1)


def CommonTriRegular (polys₁ polys₂ : List (List R3)) (i : Fin polys₁.length)
    (L₁ : List R3) (A B C : R3) (L₂ : List R3) : Prop :=
  let T2D := triHull2D (projXY A, projXY B, projXY C)
  IsRegularPolygonalLink polys₁ ∧
  IsRegularPolygonalLink polys₂ ∧
  1 ≤ L₁.length ∧
  det2XY A B C ≠ 0 ∧
  (∃ hlen : polys₁.length = polys₂.length,
    (∀ j : Fin polys₁.length, j ≠ i →
      polys₁[j.val]'j.isLt = polys₂[j.val]'(hlen ▸ j.isLt)) ∧
    polys₁[i.val]'i.isLt = L₁ ++ [A, C] ++ L₂ ∧
    polys₂[i.val]'(hlen ▸ i.isLt) = L₁ ++ [A, B, C] ++ L₂) ∧
  plPolyImage (polys₁[i.val]'i.isLt) ∩ convexHull ℝ ({A, B, C} : Set R3) = segment ℝ A C ∧
  (∀ j : Fin polys₁.length, j ≠ i →
    Disjoint (plPolyImage (polys₁[j.val]'j.isLt)) (convexHull ℝ ({A, B, C} : Set R3))) ∧
  (∀ c : Fin polys₁.length,
    let Pc := polys₁[c.val]'c.isLt
    let a := projXY (Pc.getD 0 0)
    let b := projXY (Pc.getD 1 0)
    ((a.1 + b.1) / 2, (a.2 + b.2) / 2) ∉ T2D)


inductive AtomicRegularStep (polys₁ polys₂ : List (List R3)) : Prop where
  | cyclicShift
      (hReg₁ : IsRegularPolygonalLink polys₁)
      (hReg₂ : IsRegularPolygonalLink polys₂)
      (hlen : polys₁.length = polys₂.length)
      (i : Fin polys₁.length)
      (hOther : ∀ j : Fin polys₁.length, j ≠ i →
        polys₁[j.val]'j.isLt = polys₂[j.val]'(hlen ▸ j.isLt))
      (hShift : CyclicShiftStep (polys₁[i.val]'i.isLt) (polys₂[i.val]'(hlen ▸ i.isLt))) :
      AtomicRegularStep polys₁ polys₂
  | preservingTri
      (i : Fin polys₁.length) (L₁ : List R3) (A B C : R3) (L₂ : List R3)
      (hCom : CommonTriRegular polys₁ polys₂ i L₁ A B C L₂)
      (hPrev : polyEdgeSeg2D polys₁ i.val (L₁.length - 1) ∩
        triHull2D (projXY A, projXY B, projXY C) = {projXY A})
      (hNext : polyEdgeSeg2D polys₁ i.val (L₁.length + 1) ∩
        triHull2D (projXY A, projXY B, projXY C) = {projXY C})
      (hGeom :
        ((∀ c < polys₁.length, ∀ k < (polys₁.getD c []).length,
            (c, k) ≠ (i.val, L₁.length) → (c, k) ≠ (i.val, L₁.length + 1) →
            projXY ((polys₁.getD c []).getD k 0) ∉ triHull2D (projXY A, projXY B, projXY C)) ∧
          (∀ c k, IsNonIncBgEdgeIdx polys₁ i L₁.length c k →
            (polyEdgeSeg2D polys₁ c k ∩ triHull2D (projXY A, projXY B, projXY C)).Nonempty →
            (polyEdgeSeg2D polys₁ c k ∩ openSegment ℝ (projXY A) (projXY C)).Nonempty ∧
            (polyEdgeSeg2D polys₁ c k ∩
              (openSegment ℝ (projXY A) (projXY B) ∪
               openSegment ℝ (projXY B) (projXY C))).Nonempty) ∧
          (∀ c₁ k₁ c₂ k₂,
            IsNonIncBgEdgeIdx polys₁ i L₁.length c₁ k₁ →
            IsNonIncBgEdgeIdx polys₁ i L₁.length c₂ k₂ →
            (c₁, k₁) ≠ (c₂, k₂) →
            Disjoint
              (polyEdgeSeg2D polys₁ c₁ k₁ ∩ triHull2D (projXY A, projXY B, projXY C))
              (polyEdgeSeg2D polys₁ c₂ k₂ ∩ triHull2D (projXY A, projXY B, projXY C)))) ∨
        (∃ c_v k_v : ℕ,
          let Pv := polys₁.getD c_v []
          let k_in := (k_v + Pv.length - 1) % Pv.length
          c_v < polys₁.length ∧ k_v < Pv.length ∧
          projXY (Pv.getD k_v 0) ∈ triInt2D (projXY A, projXY B, projXY C) ∧
          IsNonIncBgEdgeIdx polys₁ i L₁.length c_v k_in ∧
          IsNonIncBgEdgeIdx polys₁ i L₁.length c_v k_v ∧
          projXY (Pv.getD k_in 0) ∉ triHull2D (projXY A, projXY B, projXY C) ∧
          projXY (Pv.getD ((k_v + 1) % Pv.length) 0) ∉ triHull2D (projXY A, projXY B, projXY C) ∧
          (∀ c k, IsNonIncBgEdgeIdx polys₁ i L₁.length c k →
            (c, k) ≠ (c_v, k_in) → (c, k) ≠ (c_v, k_v) →
            Disjoint (polyEdgeSeg2D polys₁ c k) (triHull2D (projXY A, projXY B, projXY C))) ∧
          (((polyEdgeSeg2D polys₁ c_v k_in ∩ openSegment ℝ (projXY A) (projXY C)).Nonempty ∧
            (polyEdgeSeg2D polys₁ c_v k_v ∩
              (openSegment ℝ (projXY A) (projXY B) ∪
               openSegment ℝ (projXY B) (projXY C))).Nonempty) ∨
           ((polyEdgeSeg2D polys₁ c_v k_v ∩ openSegment ℝ (projXY A) (projXY C)).Nonempty ∧
            (polyEdgeSeg2D polys₁ c_v k_in ∩
              (openSegment ℝ (projXY A) (projXY B) ∪
               openSegment ℝ (projXY B) (projXY C))).Nonempty)))) :
      AtomicRegularStep polys₁ polys₂
  | r1Tri
      (i : Fin polys₁.length) (L₁ : List R3) (A B C : R3) (L₂ : List R3)
      (hCom : CommonTriRegular polys₁ polys₂ i L₁ A B C L₂)
      (hBgDisj : ∀ c k, IsNonIncBgEdgeIdx polys₁ i L₁.length c k →
        Disjoint (polyEdgeSeg2D polys₁ c k) (triHull2D (projXY A, projXY B, projXY C)))
      (hTwist :
        (polyEdgeSeg2D polys₁ i.val (L₁.length + 1) ∩
            triHull2D (projXY A, projXY B, projXY C) = {projXY C} ∧
          projXY ((polys₁[i.val]'i.isLt).getD (L₁.length - 1) 0) ∉
            triHull2D (projXY A, projXY B, projXY C) ∧
          (polyEdgeSeg2D polys₁ i.val (L₁.length - 1) ∩
            openSegment ℝ (projXY B) (projXY C)).Nonempty) ∨
        (polyEdgeSeg2D polys₁ i.val (L₁.length - 1) ∩
            triHull2D (projXY A, projXY B, projXY C) = {projXY A} ∧
          projXY ((polys₁[i.val]'i.isLt).getD
            ((L₁.length + 2) % (polys₁[i.val]'i.isLt).length) 0) ∉
            triHull2D (projXY A, projXY B, projXY C) ∧
          (polyEdgeSeg2D polys₁ i.val (L₁.length + 1) ∩
            openSegment ℝ (projXY A) (projXY B)).Nonempty)) :
      AtomicRegularStep polys₁ polys₂
  | r2Tri
      (i : Fin polys₁.length) (L₁ : List R3) (A B C : R3) (L₂ : List R3)
      (hCom : CommonTriRegular polys₁ polys₂ i L₁ A B C L₂)
      (hPrev : polyEdgeSeg2D polys₁ i.val (L₁.length - 1) ∩
        triHull2D (projXY A, projXY B, projXY C) = {projXY A})
      (hNext : polyEdgeSeg2D polys₁ i.val (L₁.length + 1) ∩
        triHull2D (projXY A, projXY B, projXY C) = {projXY C})
      (hPoke :
        (∃ c₀ k₀ : ℕ,
          let P₀ := polys₁.getD c₀ []
          IsNonIncBgEdgeIdx polys₁ i L₁.length c₀ k₀ ∧
          projXY (P₀.getD k₀ 0) ∉ triHull2D (projXY A, projXY B, projXY C) ∧
          projXY (P₀.getD ((k₀ + 1) % P₀.length) 0) ∉ triHull2D (projXY A, projXY B, projXY C) ∧
          Disjoint (polyEdgeSeg2D polys₁ c₀ k₀) (segment ℝ (projXY A) (projXY C)) ∧
          (polyEdgeSeg2D polys₁ c₀ k₀ ∩ openSegment ℝ (projXY A) (projXY B)).Nonempty ∧
          (polyEdgeSeg2D polys₁ c₀ k₀ ∩ openSegment ℝ (projXY B) (projXY C)).Nonempty ∧
          (∀ c k, IsNonIncBgEdgeIdx polys₁ i L₁.length c k → (c, k) ≠ (c₀, k₀) →
            Disjoint (polyEdgeSeg2D polys₁ c k) (triHull2D (projXY A, projXY B, projXY C)))) ∨
        (∃ c_v k_v : ℕ,
          let Pv := polys₁.getD c_v []
          let k_in := (k_v + Pv.length - 1) % Pv.length
          c_v < polys₁.length ∧ k_v < Pv.length ∧
          projXY (Pv.getD k_v 0) ∈ triInt2D (projXY A, projXY B, projXY C) ∧
          IsNonIncBgEdgeIdx polys₁ i L₁.length c_v k_in ∧
          IsNonIncBgEdgeIdx polys₁ i L₁.length c_v k_v ∧
          projXY (Pv.getD k_in 0) ∉ triHull2D (projXY A, projXY B, projXY C) ∧
          projXY (Pv.getD ((k_v + 1) % Pv.length) 0) ∉ triHull2D (projXY A, projXY B, projXY C) ∧
          (∀ c k, IsNonIncBgEdgeIdx polys₁ i L₁.length c k →
            (c, k) ≠ (c_v, k_in) → (c, k) ≠ (c_v, k_v) →
            Disjoint (polyEdgeSeg2D polys₁ c k) (triHull2D (projXY A, projXY B, projXY C))) ∧
          (((polyEdgeSeg2D polys₁ c_v k_in ∩ openSegment ℝ (projXY A) (projXY C)).Nonempty ∧
            (polyEdgeSeg2D polys₁ c_v k_v ∩ openSegment ℝ (projXY A) (projXY C)).Nonempty) ∨
           ((polyEdgeSeg2D polys₁ c_v k_in ∩
              (openSegment ℝ (projXY A) (projXY B) ∪
               openSegment ℝ (projXY B) (projXY C))).Nonempty ∧
            (polyEdgeSeg2D polys₁ c_v k_v ∩
              (openSegment ℝ (projXY A) (projXY B) ∪
               openSegment ℝ (projXY B) (projXY C))).Nonempty)))) :
      AtomicRegularStep polys₁ polys₂
  | r3Tri
      (i : Fin polys₁.length) (L₁ : List R3) (A B C : R3) (L₂ : List R3)
      (hCom : CommonTriRegular polys₁ polys₂ i L₁ A B C L₂)
      (hPrev : polyEdgeSeg2D polys₁ i.val (L₁.length - 1) ∩
        triHull2D (projXY A, projXY B, projXY C) = {projXY A})
      (hNext : polyEdgeSeg2D polys₁ i.val (L₁.length + 1) ∩
        triHull2D (projXY A, projXY B, projXY C) = {projXY C})
      (c₁ k₁ c₂ k₂ : ℕ)
      (hBg₁ : IsNonIncBgEdgeIdx polys₁ i L₁.length c₁ k₁)
      (hBg₂ : IsNonIncBgEdgeIdx polys₁ i L₁.length c₂ k₂)
      (hNe : (c₁, k₁) ≠ (c₂, k₂))
      (hEnd₁ :
        let P₁' := polys₁.getD c₁ []
        projXY (P₁'.getD k₁ 0) ∉ triHull2D (projXY A, projXY B, projXY C) ∧
        projXY (P₁'.getD ((k₁ + 1) % P₁'.length) 0) ∉ triHull2D (projXY A, projXY B, projXY C))
      (hEnd₂ :
        let P₂' := polys₁.getD c₂ []
        projXY (P₂'.getD k₂ 0) ∉ triHull2D (projXY A, projXY B, projXY C) ∧
        projXY (P₂'.getD ((k₂ + 1) % P₂'.length) 0) ∉ triHull2D (projXY A, projXY B, projXY C))
      (hCross : ∃ x₁₂ ∈ triInt2D (projXY A, projXY B, projXY C),
        x₁₂ ∈ polyEdgeSeg2D polys₁ c₁ k₁ ∧ x₁₂ ∈ polyEdgeSeg2D polys₁ c₂ k₂)
      (hBase₁ : (polyEdgeSeg2D polys₁ c₁ k₁ ∩ openSegment ℝ (projXY A) (projXY C)).Nonempty)
      (hBase₂ : (polyEdgeSeg2D polys₁ c₂ k₂ ∩ openSegment ℝ (projXY A) (projXY C)).Nonempty)
      (hOtherDisj : ∀ c k, IsNonIncBgEdgeIdx polys₁ i L₁.length c k →
        (c, k) ≠ (c₁, k₁) → (c, k) ≠ (c₂, k₂) →
        Disjoint (polyEdgeSeg2D polys₁ c k) (triHull2D (projXY A, projXY B, projXY C))) :
      AtomicRegularStep polys₁ polys₂


def SymAtomicRegularStep (polys₁ polys₂ : List (List R3)) : Prop :=
  AtomicRegularStep polys₁ polys₂ ∨ AtomicRegularStep polys₂ polys₁


def DiagramPermEquiv (L₁ L₂ : CheckerboardLink) : Prop :=
  let n := L₁.crossings.length
  L₂.crossings.length = n ∧
  L₂.numFree = L₁.numFree ∧
  L₂.numSecondComps = L₁.numSecondComps ∧
  L₁.cornerColor.length = 4 * n ∧
  L₂.cornerColor.length = 4 * n ∧
  L₁.portSurfComp.length = 4 * n ∧
  L₂.portSurfComp.length = 4 * n ∧
  L₁.freeRightColor.length = L₁.numFree ∧
  L₂.freeRightColor.length = L₁.numFree ∧
  L₁.freeSurfComp.length = L₁.numFree ∧
  L₂.freeSurfComp.length = L₁.numFree ∧
  ∃ (σ_cr : Equiv.Perm (Fin n))
    (π_arc : ℕ → ℕ)
    (σ_free : Equiv.Perm (Fin L₁.numFree)),
    Set.BijOn π_arc (Set.Icc 1 (2 * n)) (Set.Icc 1 (2 * n)) ∧
    L₂.crossings = List.ofFn (fun r : Fin n =>
      let c := L₁.crossings[(σ_cr r).val]'(σ_cr r).isLt
      (π_arc c.1, π_arc c.2.1, π_arc c.2.2.1, π_arc c.2.2.2.1, c.2.2.2.2)) ∧
    (∀ r : Fin n, ∀ j < 4,
      L₂.cornerColor.getD (4 * r.val + j) false =
        L₁.cornerColor.getD (4 * (σ_cr r).val + j) false) ∧
    (∀ r : Fin n, ∀ j < 4,
      L₂.portSurfComp.getD (4 * r.val + j) 0 =
        L₁.portSurfComp.getD (4 * (σ_cr r).val + j) 0) ∧
    L₂.freeRightColor = List.ofFn (fun u : Fin L₁.numFree =>
      L₁.freeRightColor.getD (σ_free u).val false) ∧
    L₂.freeSurfComp = List.ofFn (fun u : Fin L₁.numFree =>
      L₁.freeSurfComp.getD (σ_free u).val 0)


def CurlStabilizes : CheckerboardLink → CheckerboardLink → Prop :=
  Relation.ReflTransGen (fun A B =>
    IsValidCheckerboardLink A ∧ IsValidCheckerboardLink B ∧
    (DiagramPermEquiv A B ∨
     (1 ≤ A.numFree ∧ ∃ cOut : Bool, B = applyFreeCurl A cOut) ∨
     (1 ≤ A.crossings.length ∧ B = applyR1Add A R1Variant.posRight)))


def mkSingleCrossing (inU outU inO outO : ℕ) (isPos c0 : Bool) (sU sO : ℕ) :
    Crossing × List Bool × List ℕ :=
  ((inU, if isPos then outO else inO, outU, if isPos then inO else outO, isPos),
   [c0, !c0, c0, !c0],
   [sU, sO, sU, sO])


def mkOrientedR3Side (base : CheckerboardLink) (cycOrder oT oM oB sideRhs : Bool)
    (aT aM aB mT mM mB bT bM bB : ℕ) (cTri : Bool) (sT sM sB : ℕ) : CheckerboardLink :=
  let posTM := (cycOrder == (oT == oM))
  let posTB := (oT != oB)
  let posMB := (oM != oB)
  let fT := ((cycOrder == oT) != sideRhs)
  let fM := ((cycOrder == oM) != sideRhs)
  let fB := ((!oB) != sideRhs)
  let (inT_TM, outT_TM, inT_TB, outT_TB) := if fT then (aT, mT, mT, bT) else (mT, bT, aT, mT)
  let (inM_TM, outM_TM, inM_MB, outM_MB) := if fM then (aM, mM, mM, bM) else (mM, bM, aM, mM)
  let (inB_TB, outB_TB, inB_MB, outB_MB) := if fB then (aB, mB, mB, bB) else (mB, bB, aB, mB)
  let c0Even := ((cTri != cycOrder) != sideRhs)
  let (crTM, cbTM, scTM) := mkSingleCrossing inM_TM outM_TM inT_TM outT_TM posTM c0Even sM sT
  let (crTB, cbTB, scTB) := mkSingleCrossing inB_TB outB_TB inT_TB outT_TB posTB (!c0Even) sB sT
  let (crMB, cbMB, scMB) := mkSingleCrossing inB_MB outB_MB inM_MB outM_MB posMB c0Even sB sM
  { base with
    crossings := base.crossings ++ [crTM, crTB, crMB]
    cornerColor := base.cornerColor ++ cbTM ++ cbTB ++ cbMB
    portSurfComp := base.portSurfComp ++ scTM ++ scTB ++ scMB }


def mkOrientedR3Pair (base : CheckerboardLink) (cycOrder oT oM oB : Bool)
    (aT aM aB mT mM mB bT bM bB : ℕ) (cTri : Bool) (sT sM sB : ℕ) :
    CheckerboardLink × CheckerboardLink :=
  (mkOrientedR3Side base cycOrder oT oM oB false aT aM aB mT mM mB bT bM bB cTri sT sM sB,
   mkOrientedR3Side base cycOrder oT oM oB true  aT aM aB mT mM mB bT bM bB cTri sT sM sB)


def NonR3TemplateFwd (L₁ L₂ : CheckerboardLink) : Prop :=
  ∃ M₁ M₂ : CheckerboardLink,
    IsValidCheckerboardLink M₁ ∧
    IsValidCheckerboardLink M₂ ∧
    CurlStabilizes L₁ M₁ ∧
    CurlStabilizes L₂ M₂ ∧
    (M₁ = M₂ ∨
     (1 ≤ M₁.numFree ∧
      let n := M₁.crossings.length
      let f' := M₁.numFree - 1
      let α := M₁.freeSurfComp.getD f' 0
      ∃ c₀ : Bool,
        M₂ = { crossings := M₁.crossings ++ [(2 * n + 1, 2 * n + 2, 2 * n + 2, 2 * n + 1, false)]
               numFree := f'
               cornerColor := M₁.cornerColor ++ [!c₀, c₀, !c₀, c₀]
               freeRightColor := M₁.freeRightColor.take f'
               numSecondComps := M₁.numSecondComps
               portSurfComp := M₁.portSurfComp ++ [α, α, α, α]
               freeSurfComp := M₁.freeSurfComp.take f' }) ∨
     (1 ≤ M₁.crossings.length ∧ ∃ v : R1Variant, M₂ = applyR1Add M₁ v) ∨
     (1 ≤ M₁.crossings.length ∧ ∃ v : R2Variant,
       r2ColorsCompatible M₁ v ∧ M₂ = applyR2Add M₁ v))


def NonR3TemplateStep (L₁ L₂ : CheckerboardLink) : Prop :=
  NonR3TemplateFwd L₁ L₂ ∨ NonR3TemplateFwd L₂ L₁


def R3TemplateStep (L₁ L₂ : CheckerboardLink) : Prop :=
  ∃ (L₁' L₂' base : CheckerboardLink)
    (cycOrder oT oM oB cTri : Bool)
    (aT aM aB mT mM mB bT bM bB sT sM sB : ℕ),
    IsValidCheckerboardLink L₁' ∧
    IsValidCheckerboardLink L₂' ∧
    DiagramPermEquiv L₁ L₁' ∧
    DiagramPermEquiv L₂' L₂ ∧
    base.cornerColor.length = 4 * base.crossings.length ∧
    base.portSurfComp.length = 4 * base.crossings.length ∧
    List.Nodup [aT, aM, aB] ∧
    List.Nodup [bT, bM, bB] ∧
    List.Nodup [mT, mM, mB] ∧
    (∀ m ∈ [mT, mM, mB],
      m ∉ diagramAllArcsFlat base.crossings ∧
      m ∉ [aT, aM, aB, bT, bM, bB]) ∧
    (mkOrientedR3Pair base cycOrder oT oM oB aT aM aB mT mM mB bT bM bB cTri sT sM sB = (L₁', L₂') ∨
     mkOrientedR3Pair base cycOrder oT oM oB aT aM aB mT mM mB bT bM bB cTri sT sM sB = (L₂', L₁'))


def DiagramTemplateStep (L₁ L₂ : CheckerboardLink) : Prop :=
  NonR3TemplateStep L₁ L₂ ∨ R3TemplateStep L₁ L₂

def saddleScalar (D : PlanarDiagram) (v κ : List Bool) (pA pB : ℕ) : ℚ :=
  if κ.getD pA false != κ.getD pB false then 0
  else if !sameCircleFlat D v pA pB then
    if κ.getD pA false then 2 else -2
  else 1


def leeSaddleCoeffInt (D D' : PlanarDiagram) (pA pB : ℕ) (g g' : LeeGen) : ℤ :=
  if isValidLeeGen D g && (g.1 == g'.1) then
    let n := D.length
    let v := g.1
    let f := g.2
    let bA := f.getD pA false
    let bB := f.getD pB false
    if !sameCircleFlat D v pA pB then
      let cm := circleOfFlat D' v pA
      let fout := setCircleLabelFlat n cm (bA == bB) f
      if g' == (v, fout) then 1 else 0
    else
      let c1 := circleOfFlat D' v pA
      let c2 := circleOfFlat D' v pB
      if bA then
        let fout1 := setCircleLabelFlat n c1 true (setCircleLabelFlat n c2 false f)
        let fout2 := setCircleLabelFlat n c1 false (setCircleLabelFlat n c2 true f)
        (if g' == (v, fout1) then 1 else 0) + (if g' == (v, fout2) then 1 else 0)
      else
        let fout1 := setCircleLabelFlat n c1 false (setCircleLabelFlat n c2 false f)
        let fout2 := setCircleLabelFlat n c1 true (setCircleLabelFlat n c2 true f)
        (if g' == (v, fout1) then 1 else 0) + (if g' == (v, fout2) then 1 else 0)
  else 0


def leeSaddleMap (D D' : PlanarDiagram) (pA pB : ℕ) (u : LeeGen → ℚ) : LeeGen → ℚ :=
  fun g' =>
    if (allValidLeeGens D').contains g' then
      ((allValidLeeGens D).map (fun g => u g * (leeSaddleCoeffInt D D' pA pB g g' : ℚ))).sum
    else 0


def frobStepCoeff (D₁ D₂ : PlanarDiagram) (v₁ v₂ : List Bool)
    (x₁ x₂ y₁ y₂ : ℕ) (f f' : List Bool) : ℤ :=
  let n := D₁.length
  let b1 := f.getD x₁ false
  let b2 := f.getD x₂ false
  if !sameCircleFlat D₁ v₁ x₁ x₂ then
    let cm := circleOfFlat D₂ v₂ y₁
    let fout := setCircleLabelFlat n cm (b1 == b2) f
    if f' == fout then 1 else 0
  else
    let c1 := circleOfFlat D₂ v₂ y₁
    let c2 := circleOfFlat D₂ v₂ y₂
    if b1 then
      let fout1 := setCircleLabelFlat n c1 true (setCircleLabelFlat n c2 false f)
      let fout2 := setCircleLabelFlat n c1 false (setCircleLabelFlat n c2 true f)
      (if f' == fout1 then 1 else 0) + (if f' == fout2 then 1 else 0)
    else
      let fout1 := setCircleLabelFlat n c1 false (setCircleLabelFlat n c2 false f)
      let fout2 := setCircleLabelFlat n c1 true (setCircleLabelFlat n c2 true f)
      (if f' == fout1 then 1 else 0) + (if f' == fout2 then 1 else 0)


def LeeSaddleMapProps (D D' : PlanarDiagram) (pA pB : ℕ) : Prop :=
  (∀ u₁ u₂ : LeeGen → ℚ, ∀ a b : ℚ,
    leeSaddleMap D D' pA pB (a • u₁ + b • u₂) =
      a • leeSaddleMap D D' pA pB u₁ + b • leeSaddleMap D D' pA pB u₂) ∧
  (∀ i : ℤ, ∀ u : LeeGen → ℚ, IsLeeChain D i u → IsLeeChain D' i (leeSaddleMap D D' pA pB u)) ∧
  (∀ u : LeeGen → ℚ,
    leeDiff D' (leeSaddleMap D D' pA pB u) = leeSaddleMap D D' pA pB (leeDiff D u)) ∧
  (∀ q₀ : ℤ, ∀ u : LeeGen → ℚ,
    (∀ g : LeeGen, u g ≠ 0 → q₀ ≤ leeQuantumGrading D g) →
    ∀ g' : LeeGen, leeSaddleMap D D' pA pB u g' ≠ 0 → q₀ - 1 ≤ leeQuantumGrading D' g') ∧
  (∀ v κ : List Bool, isValidLeeGen D (v, κ) = true →
    leeSaddleMap D D' pA pB (purePsi D v κ) = saddleScalar D v κ pA pB • purePsi D' v κ)


def phiSaddle (L L' : CheckerboardLink) (pA pB : ℕ)
    (z : LinkLeeGen → ℚ) (g' : LinkLeeGen) : ℚ :=
  if (allBoolLists L'.numFree).contains g'.2.2 then
    leeSaddleMap L.crossings L'.crossings pA pB (fun g₀ => z (g₀.1, g₀.2, g'.2.2)) (g'.1, g'.2.1)
  else 0

def ValidSymmZeroMovie (L₁ L₂ : CheckerboardLink) : Prop :=
  IsValidCheckerboardLink L₁ ∧
  IsValidCheckerboardLink L₂ ∧
  CheckerboardMovie L₁ L₂ 0 ∧
  CheckerboardMovie L₂ L₁ 0


def permuteCrossingsLink (L : CheckerboardLink)
    (π_cr : Equiv.Perm (Fin L.crossings.length)) : CheckerboardLink :=
  let n := L.crossings.length
  { L with
    crossings := List.ofFn (fun r : Fin n => L.crossings[(π_cr r).val]'(π_cr r).isLt)
    cornerColor := (List.range (4 * n)).map (fun p =>
      if h : p / 4 < n then
        L.cornerColor.getD (4 * (π_cr ⟨p / 4, h⟩).val + p % 4) false
      else false)
    portSurfComp := (List.range (4 * n)).map (fun p =>
      if h : p / 4 < n then
        L.portSurfComp.getD (4 * (π_cr ⟨p / 4, h⟩).val + p % 4) 0
      else 0) }


def permuteFreeAndSurfLink (L : CheckerboardLink)
    (π_free : Equiv.Perm (Fin L.numFree)) (τ : ℕ → ℕ) : CheckerboardLink :=
  { L with
    portSurfComp := L.portSurfComp.map τ
    freeRightColor := List.ofFn (fun u : Fin L.numFree =>
      L.freeRightColor.getD (π_free u).val false)
    freeSurfComp := List.ofFn (fun u : Fin L.numFree =>
      τ (L.freeSurfComp.getD (π_free u).val 0)) }


def PermutedPolysExtractionSync (polys₁ polys₂ : List (List R3))
    (σ : Equiv.Perm (Fin polys₁.length)) : Prop :=
  let crs₁ := rawPolyCrossings polys₁
  let crs₂ := rawPolyCrossings polys₂
  (∀ pt : ℝ × ℝ, rayColor polys₂ pt = rayColor polys₁ pt) ∧
  (∀ cr ∈ crs₁, cr.cU < polys₁.length ∧ cr.cO < polys₁.length) ∧
  (∀ cr ∈ crs₂, cr.cU < polys₂.length ∧ cr.cO < polys₂.length) ∧
  ∃ (h_cr : crs₂.length = crs₁.length) (π_cr : Equiv.Perm (Fin crs₁.length)),
    (∀ r : Fin crs₁.length,
      let cr₂ := crs₂[r.val]'(Nat.lt_of_lt_of_eq r.isLt h_cr.symm)
      let cr₁ := crs₁[(π_cr r).val]'(π_cr r).isLt
      cr₂.pt = cr₁.pt ∧
      cr₂.du = cr₁.du ∧
      cr₂.doVec = cr₁.doVec ∧
      cr₂.isPos = cr₁.isPos) ∧
    (∀ i : Fin polys₁.length,
      compCrossingEvents crs₁ (σ i).val =
        (compCrossingEvents crs₂ i.val).map (fun ev =>
          (ev.1,
           if hr : ev.2.1 < crs₁.length then (π_cr ⟨ev.2.1, hr⟩).val else ev.2.1,
           ev.2.2.1,
           ev.2.2.2)))

def hexPolarDirEdges (R : ℕ) : List (ℕ × ℕ) :=
  (hexPolarTriangles R).flatMap (fun T => [(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)])

def IsLocallyFlatPLSliceDisk (D : PlanarDiagram) (R : ℕ) (X : ℕ → R3 × ℝ) : Prop :=
  IsValidPLSliceDisk D R X ∧
  (∀ v : ℕ, v < hexPolarNumIntVerts R → plSignChanges R X v = 2 →
    (∀ t₁ ∈ hexPolarTriangles R, v ∈ [t₁.1, t₁.2.1, t₁.2.2] → ∀ w₁ : ℝ × ℝ × ℝ, IsBarycentric3 w₁ →
      ∀ t₂ ∈ hexPolarTriangles R, v ∈ [t₂.1, t₂.2.1, t₂.2.2] → ∀ w₂ : ℝ × ℝ × ℝ, IsBarycentric3 w₂ →
        projXY (plEvalTri X t₁ w₁).1 = projXY (plEvalTri X t₂ w₂).1 →
        ∀ u : ℕ, plTriWeight t₁ w₁ u = plTriWeight t₂ w₂ u) ∨
    (∃ i : Fin 3, ∃ sv : ℝ, (sv = 1 ∨ sv = -1) ∧
      ∀ t ∈ hexPolarTriangles R, v ∈ [t.1, t.2.1, t.2.2] →
        0 < sv * (((X t.2.1).1 i - (X t.1).1 i) * ((X t.2.2).2 - (X t.1).2) -
                  ((X t.2.1).2 - (X t.1).2) * ((X t.2.2).1 i - (X t.1).1 i))))

def r3LoopListL (n : ℕ) : List ℕ :=
  [4 * n + 1, 4 * n + 2, 4 * n + 4, 4 * n + 5, 4 * n + 8, 4 * n + 11]


def r3LoopListR (n : ℕ) : List ℕ :=
  [4 * n + 1, 4 * n + 2, 4 * n + 6, 4 * n + 7, 4 * n + 8, 4 * n + 11]


def R3SingleSideCircleSpec (n : ℕ) (M : CheckerboardLink)
    (extM loopList : List ℕ) (p_em : ℕ) : Prop :=
  let D := M.crossings
  D.length = n + 3 ∧
  loopList.Nodup ∧
  (∀ p ∈ loopList, 4 * n < p ∧ p < 4 * (n + 3)) ∧
  (∀ p ∈ extM, p < 4 * (n + 3)) ∧
  (∀ p < 4 * (n + 3), (p ∈ extM ∧ p ∉ loopList) ∨ (p ∈ loopList ∧ p ∉ extM)) ∧
  4 * n ∈ extM ∧ 4 * n + 3 ∈ extM ∧ 4 * n + 1 ∈ loopList ∧ 4 * n + 2 ∈ loopList ∧
  4 * n + 8 ∈ loopList ∧ 4 * n + 11 ∈ loopList ∧ 4 * n + 9 ∈ extM ∧ 4 * n + 10 ∈ extM ∧
  ((4 * n + 4 ∈ loopList ∧ 4 * n + 5 ∈ loopList ∧
    p_em = 4 * n + 6 ∧ 4 * n + 6 ∈ extM ∧ 4 * n + 7 ∈ extM) ∨
   (4 * n + 6 ∈ loopList ∧ 4 * n + 7 ∈ loopList ∧
    p_em = 4 * n + 4 ∧ 4 * n + 4 ∈ extM ∧ 4 * n + 5 ∈ extM)) ∧
  (∀ p < 4 * (n + 3),
    (p ∈ loopList ↔ sigmaArcFlat D p ∈ loopList) ∧
    (p ∈ extM ↔ sigmaArcFlat D p ∈ extM)) ∧
  ∀ v₀ : List Bool, v₀.length = n →
    let v₀₀₁ := v₀ ++ [false, false, true]
    let v₁₀₁ := v₀ ++ [true, false, true]
    let v₁₁₁ := v₀ ++ [true, true, true]
    let v₁₀₀ := v₀ ++ [true, false, false]
    (∀ q : ℕ, (circleOfFlat D v₁₀₁ (4 * n + 1)).contains q = loopList.contains q) ∧
    (∀ p < 4 * (n + 3), p ∈ loopList ↔ sigmaResFlat v₁₀₁ p ∈ loopList) ∧
    4 * n + 1 ∈ circleRepsFlat D v₁₀₁ ∧
    sameCircleFlat D v₁₀₁ (4 * n) (4 * n + 3) = true ∧
    sameCircleFlat D v₁₀₁ (4 * n + 9) (4 * n + 10) = true ∧
    (∀ p ∈ extM, ∀ q ∈ extM,
      sameCircleFlat D v₀₀₁ p q = sameCircleFlat D v₁₀₁ p q ∧
      sameCircleFlat D v₁₁₁ p q = sameCircleFlat D v₁₀₁ p q ∧
      sameCircleFlat D v₁₀₀ p q = sameCircleFlat D v₁₀₁ p q) ∧
    sameCircleFlat D v₀₀₁ (4 * n) (4 * n + 2) = true ∧
    (∀ q : ℕ, (circleOfFlat D v₀₀₁ (4 * n)).contains q = true ↔
      q ∈ loopList ∨ sameCircleFlat D v₁₀₁ (4 * n) q = true) ∧
    (∀ q : ℕ, (circleOfFlat D v₁₀₁ (4 * n)).contains q = true → q ∉ loopList) ∧
    (∀ r ∈ circleRepsFlat D v₀₀₁, r ∈ extM) ∧
    (circleRepsFlat D v₁₀₁).Perm ((4 * n + 1) :: circleRepsFlat D v₀₀₁) ∧
    sameCircleFlat D v₁₀₁ (4 * n + 4) (4 * n + 6) = false ∧
    (∀ q : ℕ, (circleOfFlat D v₁₁₁ (4 * n + 4)).contains q = true ↔
      q ∈ loopList ∨ sameCircleFlat D v₁₀₁ p_em q = true) ∧
    (∀ j < 4, (circleOfFlat D v₁₁₁ (4 * n + 4)).contains (4 * (n + 1) + j) = true) ∧
    (∃ (r_em : ℕ) (otherReps : List ℕ),
      r_em ∈ extM ∧
      sameCircleFlat D v₁₀₁ p_em r_em = true ∧
      (∀ r ∈ otherReps, r ∈ extM ∧ (circleOfFlat D v₁₁₁ (4 * n + 4)).contains r = false) ∧
      (circleRepsFlat D v₁₀₁).Perm ((4 * n + 1) :: r_em :: otherReps) ∧
      (circleRepsFlat D v₁₁₁).Perm (min (4 * n + 1) r_em :: otherReps)) ∧
    sameCircleFlat D v₁₀₀ (4 * n + 8) (4 * n + 10) = true ∧
    (∀ q : ℕ, (circleOfFlat D v₁₀₁ (4 * n + 8)).contains q = loopList.contains q) ∧
    (∀ q : ℕ, (circleOfFlat D v₁₀₀ (4 * n + 8)).contains q = true ↔
      q ∈ loopList ∨ sameCircleFlat D v₁₀₁ (4 * n + 9) q = true) ∧
    (∀ q : ℕ, (circleOfFlat D v₁₀₁ (4 * n + 9)).contains q = true → q ∉ loopList)


def R3Step1Char (n : ℕ) (M : CheckerboardLink) : Prop :=
  let C₀ := linkComplexOf M
  let piv₁ := r3Piv1 M n
  (∀ d : LinkLeeGen,
    isPivotD C₀ piv₁ d = true ↔
      C₀.gens.contains d = true ∧
      d.1.drop n = [true, false, true] ∧
      d.2.1.getD (4 * n + 1) false = false) ∧
  (r3Red1Complex M n).gens =
    (allValidLinkLeeGens M).filter (fun g =>
      !(g.1.drop n == [false, false, true]) &&
      !((g.1.drop n == [true, false, true]) && !g.2.1.getD (4 * n + 1) false))

def r3ZeroFreeLink (M : CheckerboardLink) : CheckerboardLink :=
  { crossings := M.crossings
    numFree := 0
    cornerColor := M.cornerColor
    freeRightColor := []
    numSecondComps := 0
    portSurfComp := List.replicate (4 * M.crossings.length) 0
    freeSurfComp := [] }


def r3FreeLift (ff : List Bool) (w₀ : LinkLeeGen → ℚ) : LinkLeeGen → ℚ :=
  fun g => if g.2.2 == ff then w₀ (g.1, g.2.1, []) else 0


def r3PsiLift (M : CheckerboardLink) (v κ ff : List Bool) : LinkLeeGen → ℚ :=
  r3FreeLift ff (psiBasis (r3ZeroFreeLink M) v κ)


def R3LocalCompSpec (n : ℕ) (D : PlanarDiagram) (extM : List ℕ) : Prop :=
  extM.length = 4 * n + 6 ∧
  extM.Nodup ∧
  (∀ k < 4 * n + 6, extM.getD k 0 < 4 * (n + 3)) ∧
  (∀ v₀ : List Bool, v₀.length = n →
    let v₁₀₀ := v₀ ++ [true, false, false]
    let v₁₀₁ := v₀ ++ [true, false, true]
    let v₀₀₁ := v₀ ++ [false, false, true]
    let loopC := circleOfFlat D v₁₀₁ (4 * n + 1)
    (∀ p < 4 * (n + 3), loopC.contains p = true ↔ ∀ k < 4 * n + 6, p ≠ extM.getD k 0) ∧
    (∃ k₀ < 4 * n + 6, extM.getD k₀ 0 = 4 * n) ∧
    (∃ k₉ < 4 * n + 6, extM.getD k₉ 0 = 4 * n + 9) ∧
    (∀ p < 4 * (n + 3), loopC.contains p = true →
      sameCircleFlat D v₀₀₁ p (4 * n) = true ∧
      sameCircleFlat D v₁₀₀ p (4 * n + 9) = true) ∧
    (∀ j₁ < 4 * n + 6, ∀ j₂ < 4 * n + 6,
      sameCircleFlat D v₀₀₁ (extM.getD j₁ 0) (extM.getD j₂ 0) =
        sameCircleFlat D v₁₀₀ (extM.getD j₁ 0) (extM.getD j₂ 0)))


def R3FiveTailCircleSpec (n : ℕ) (L_lhs L_rhs : CheckerboardLink) : Prop :=
  let D_L := L_lhs.crossings
  let D_R := L_rhs.crossings
  let extL := r3ExtPortsL n
  let extR := r3ExtPortsR n
  R3LocalCompSpec n D_L extL ∧
  R3LocalCompSpec n D_R extR ∧
  (∀ k < 4 * n, extL.getD k 0 = k ∧ extR.getD k 0 = k) ∧
  (numPosCrossings D_L = numPosCrossings D_R ∧
   numNegCrossings D_L = numNegCrossings D_R) ∧
  (∀ t : List Bool, isR3SurvTail t = true →
    t.length = 3 ∧
    (r3TailSwap t).length = 3 ∧
    isR3SurvTail (r3TailSwap t) = true ∧
    r3TailSwap (r3TailSwap t) = t ∧
    ((r3TailSwap t).filter (fun b => b)).length = (t.filter (fun b => b)).length) ∧
  (∀ v₀ : List Bool, v₀.length = n → ∀ t_L : List Bool, isR3SurvTail t_L = true →
    let v_L := v₀ ++ t_L
    let v_R := v₀ ++ r3TailSwap t_L
    (∀ p < 4 * (n + 3), ∃ k < 4 * n + 6, sameCircleFlat D_L v_L p (extL.getD k 0) = true) ∧
    (∀ p' < 4 * (n + 3), ∃ k < 4 * n + 6, sameCircleFlat D_R v_R p' (extR.getD k 0) = true) ∧
    (∀ j₁ < 4 * n + 6, ∀ j₂ < 4 * n + 6,
      sameCircleFlat D_L v_L (extL.getD j₁ 0) (extL.getD j₂ 0) =
        sameCircleFlat D_R v_R (extR.getD j₁ 0) (extR.getD j₂ 0))) ∧
  (∀ v₀ : List Bool, v₀.length = n →
    let vL000 := v₀ ++ [false, false, false]
    let vR000 := v₀ ++ [false, false, false]
    let vL100 := v₀ ++ [true, false, false]
    let vR010 := v₀ ++ [false, true, false]
    let vL010 := v₀ ++ [false, true, false]
    let vR100 := v₀ ++ [true, false, false]
    let vL001 := v₀ ++ [false, false, true]
    let vR001 := v₀ ++ [false, false, true]
    (sameCircleFlat D_L vL000 (4 * n) (extL.getD (4 * n + 0) 0) = true ∧
     sameCircleFlat D_L vL000 (4 * n + 2) (extL.getD (4 * n + 1) 0) = true ∧
     sameCircleFlat D_R vR000 (4 * (n + 1)) (extR.getD (4 * n + 0) 0) = true ∧
     sameCircleFlat D_R vR000 (4 * (n + 1) + 2) (extR.getD (4 * n + 1) 0) = true) ∧
    (sameCircleFlat D_L vL000 (4 * (n + 1)) (extL.getD (4 * n + 1) 0) = true ∧
     sameCircleFlat D_L vL000 (4 * (n + 1) + 2) (extL.getD (4 * n + 2) 0) = true ∧
     sameCircleFlat D_R vR000 (4 * n) (extR.getD (4 * n + 1) 0) = true ∧
     sameCircleFlat D_R vR000 (4 * n + 2) (extR.getD (4 * n + 2) 0) = true) ∧
    (sameCircleFlat D_L vL100 (4 * (n + 1)) (extL.getD (4 * n + 3) 0) = true ∧
     sameCircleFlat D_L vL100 (4 * (n + 1) + 2) (extL.getD (4 * n + 5) 0) = true ∧
     sameCircleFlat D_R vR010 (4 * (n + 2)) (extR.getD (4 * n + 3) 0) = true ∧
     sameCircleFlat D_R vR010 (4 * (n + 2) + 2) (extR.getD (4 * n + 5) 0) = true) ∧
    (sameCircleFlat D_L vL010 (4 * (n + 2)) (extL.getD (4 * n + 0) 0) = true ∧
     sameCircleFlat D_L vL010 (4 * (n + 2) + 2) (extL.getD (4 * n + 4) 0) = true ∧
     sameCircleFlat D_R vR100 (4 * (n + 1)) (extR.getD (4 * n + 0) 0) = true ∧
     sameCircleFlat D_R vR100 (4 * (n + 1) + 2) (extR.getD (4 * n + 4) 0) = true) ∧
    (sameCircleFlat D_L vL001 (4 * (n + 1)) (extL.getD (4 * n + 1) 0) = true ∧
     sameCircleFlat D_L vL001 (4 * (n + 1) + 2) (extL.getD (4 * n + 5) 0) = true ∧
     sameCircleFlat D_R vR010 (4 * n) (extR.getD (4 * n + 1) 0) = true ∧
     sameCircleFlat D_R vR010 (4 * n + 2) (extR.getD (4 * n + 5) 0) = true) ∧
    (sameCircleFlat D_L vL010 (4 * n) (extL.getD (4 * n + 0) 0) = true ∧
     sameCircleFlat D_L vL010 (4 * n + 2) (extL.getD (4 * n + 1) 0) = true ∧
     sameCircleFlat D_R vR001 (4 * (n + 1)) (extR.getD (4 * n + 0) 0) = true ∧
     sameCircleFlat D_R vR001 (4 * (n + 1) + 2) (extR.getD (4 * n + 1) 0) = true))

def R3SymmPairSpec (n : ℕ) (M_src M_dst : CheckerboardLink) (extSrc extDst : List ℕ) : Prop :=
  let D_src := M_src.crossings
  let D_dst := M_dst.crossings
  D_src.length = n + 3 ∧
  D_dst.length = n + 3 ∧
  M_src.numFree = M_dst.numFree ∧
  extSrc.length = 4 * n + 6 ∧
  extDst.length = 4 * n + 6 ∧
  (∀ k < 4 * n + 6, extSrc.getD k 0 < 4 * (n + 3) ∧ extDst.getD k 0 < 4 * (n + 3)) ∧
  numPosCrossings D_src = numPosCrossings D_dst ∧
  numNegCrossings D_src = numNegCrossings D_dst ∧
  (r3Red2Complex M_src n).gens =
    (allValidLinkLeeGens M_src).filter (fun g => isR3SurvTail (g.1.drop n)) ∧
  (r3Red2Complex M_dst n).gens =
    (allValidLinkLeeGens M_dst).filter (fun g => isR3SurvTail (g.1.drop n)) ∧
  (∀ t : List Bool, isR3SurvTail t = true →
    t.length = 3 ∧
    (r3TailSwap t).length = 3 ∧
    isR3SurvTail (r3TailSwap t) = true ∧
    r3TailSwap (r3TailSwap t) = t ∧
    ((r3TailSwap t).filter (fun b => b)).length = (t.filter (fun b => b)).length) ∧
  (∀ v₀ : List Bool, v₀.length = n → ∀ t_src : List Bool, isR3SurvTail t_src = true →
    let v_src := v₀ ++ t_src
    let v_dst := v₀ ++ r3TailSwap t_src
    (∀ p < 4 * (n + 3), ∃ k < 4 * n + 6, sameCircleFlat D_src v_src p (extSrc.getD k 0) = true) ∧
    (∀ p' < 4 * (n + 3), ∃ k < 4 * n + 6, sameCircleFlat D_dst v_dst p' (extDst.getD k 0) = true) ∧
    (∀ j₁ < 4 * n + 6, ∀ j₂ < 4 * n + 6,
      sameCircleFlat D_src v_src (extSrc.getD j₁ 0) (extSrc.getD j₂ 0) =
        sameCircleFlat D_dst v_dst (extDst.getD j₁ 0) (extDst.getD j₂ 0)))


def R3GenBijSpec (n : ℕ) (M_src M_dst : CheckerboardLink) (extSrc extDst : List ℕ) : Prop :=
  let D_src := M_src.crossings
  let D_dst := M_dst.crossings
  let C_src := r3Red2Complex M_src n
  let C_dst := r3Red2Complex M_dst n
  (∀ (v_dst κ₁ κ₂ : List Bool),
    isR3SurvTail (v_dst.drop n) = true →
    isValidLeeGen D_dst (v_dst, κ₁) = true →
    isValidLeeGen D_dst (v_dst, κ₂) = true →
    (∀ k < 4 * n + 6, κ₁.getD (extDst.getD k 0) false = κ₂.getD (extDst.getD k 0) false) →
    κ₁ = κ₂) ∧
  (∀ (v_src κ_src ff : List Bool),
    isValidLeeGen D_src (v_src, κ_src) = true →
    isR3SurvTail (v_src.drop n) = true →
    let g_dst := r3MapGen D_dst extSrc extDst n (v_src, κ_src, ff)
    g_dst.1 = v_src.take n ++ r3TailSwap (v_src.drop n) ∧
    g_dst.2.2 = ff ∧
    isR3SurvTail (g_dst.1.drop n) = true ∧
    isValidLeeGen D_dst (g_dst.1, g_dst.2.1) = true ∧
    (∀ k < 4 * n + 6, g_dst.2.1.getD (extDst.getD k 0) false = κ_src.getD (extSrc.getD k 0) false) ∧
    r3MapGen D_src extDst extSrc n g_dst = (v_src, κ_src, ff)) ∧
  (∀ g : LinkLeeGen, C_src.gens.contains g = true →
    let g' := r3MapGen D_dst extSrc extDst n g
    C_dst.gens.contains g' = true ∧
    r3MapGen D_src extDst extSrc n g' = g ∧
    C_dst.homGr g' = C_src.homGr g)

def shiftTriEdge (i_val m c k : ℕ) : ℕ :=
  if c = i_val ∧ m < k then k + 1 else k


noncomputable def CrossingCornerBlock (polys : List (List R3)) (cr : RawPolyCrossing) : List Bool :=
  let r0 := (-cr.du.1, -cr.du.2)
  let r2 := cr.du
  let r1 := if cr.isPos then cr.doVec else (-cr.doVec.1, -cr.doVec.2)
  let r3 := if cr.isPos then (-cr.doVec.1, -cr.doVec.2) else cr.doVec
  let rays := [r0, r1, r2, r3]
  (List.range 4).map (fun j =>
    let u := rays.getD j (0, 0)
    let v := rays.getD ((j + 1) % 4) (0, 0)
    rayGermColor polys cr.pt (u.1 + v.1, u.2 + v.2))


noncomputable def FreeEdge0RightGerm (polys : List (List R3)) (c : ℕ) : Bool :=
  let P := polys.getD c []
  let a := projXY (P.getD 0 0)
  let b := projXY (P.getD 1 0)
  rayGermColor polys ((a.1 + b.1) / 2, (a.2 + b.2) / 2) (b.2 - a.2, -(b.1 - a.1))


def RegularCrossingCatalog (polys : List (List R3)) : Prop :=
  let crs := rawPolyCrossings polys
  crs.Nodup ∧
  (∀ cr ∈ crs,
    cr.cU < polys.length ∧ cr.kU < (polys.getD cr.cU []).length ∧
    cr.cO < polys.length ∧ cr.kO < (polys.getD cr.cO []).length ∧
    0 < cr.sU ∧ cr.sU < 1 ∧ 0 < cr.sO ∧ cr.sO < 1 ∧
    cr.du.1 * cr.doVec.2 - cr.du.2 * cr.doVec.1 ≠ 0 ∧
    edgePairCrossingOpt polys cr.cU cr.kU cr.cO cr.kO = some cr) ∧
  (∀ cU < polys.length, ∀ kU < (polys.getD cU []).length,
   ∀ cO < polys.length, ∀ kO < (polys.getD cO []).length,
   ∀ cr : RawPolyCrossing,
    edgePairCrossingOpt polys cU kU cO kO = some cr → cr ∈ crs) ∧
  (∀ (r₁ r₂ : Fin crs.length),
    (crs[r₁.val]'r₁.isLt).pt = (crs[r₂.val]'r₂.isLt).pt → r₁ = r₂) ∧
  (∀ c < polys.length,
    List.Pairwise (fun e₁ e₂ => e₁.1 < e₂.1) (compCrossingEvents crs c))


def TriCommonSync (polys₁ polys₂ : List (List R3)) (scs : List ℕ) (q : ℕ)
    (i : Fin polys₁.length) (L₁ : List R3) (A B C : R3) (_L₂ : List R3) : Prop :=
  let m := L₁.length
  let T2D := triHull2D (projXY A, projXY B, projXY C)
  let TInt := triInt2D (projXY A, projXY B, projXY C)
  polys₁.length = polys₂.length ∧
  IsValidSurfLabeling polys₂ scs q ∧
  RegularCrossingCatalog polys₁ ∧
  RegularCrossingCatalog polys₂ ∧
  (∀ pt : ℝ × ℝ, pt ∉ T2D → rayColor polys₂ pt = rayColor polys₁ pt) ∧
  (∀ pt : ℝ × ℝ, pt ∈ TInt → rayColor polys₂ pt = !rayColor polys₁ pt) ∧
  (∀ x₀ : ℝ × ℝ, x₀ ∉ T2D → ∀ v : ℝ × ℝ, rayGermColor polys₂ x₀ v = rayGermColor polys₁ x₀ v) ∧
  (∀ c < polys₁.length, FreeEdge0RightGerm polys₂ c = FreeEdge0RightGerm polys₁ c) ∧
  (∀ c < polys₁.length, ∀ k < (polys₁.getD c []).length, (c, k) ≠ (i.val, m) →
    let k' := shiftTriEdge i.val m c k
    k' < (polys₂.getD c []).length ∧
    (polys₂.getD c []).getD k' 0 = (polys₁.getD c []).getD k 0 ∧
    (polys₂.getD c []).getD ((k' + 1) % (polys₂.getD c []).length) 0 =
      (polys₁.getD c []).getD ((k + 1) % (polys₁.getD c []).length) 0 ∧
    polyEdgeSeg2D polys₂ c k' = polyEdgeSeg2D polys₁ c k) ∧
  (∀ c < polys₂.length, ∀ k₂ < (polys₂.getD c []).length,
    (c = i.val ∧ k₂ = m) ∨ (c = i.val ∧ k₂ = m + 1) ∨
    (∃ k < (polys₁.getD c []).length, (c, k) ≠ (i.val, m) ∧ k₂ = shiftTriEdge i.val m c k)) ∧
  (∀ c k, IsNonIncBgEdgeIdx polys₁ i m c k →
    let P := polys₁.getD c []
    Disjoint (segment ℝ (P.getD k 0) (P.getD ((k + 1) % P.length) 0))
      (convexHull ℝ ({A, B, C} : Set R3))) ∧
  (∀ cr₁ ∈ rawPolyCrossings polys₁, cr₁.pt ∉ T2D →
    (cr₁.cU, cr₁.kU) ≠ (i.val, m) ∧ (cr₁.cO, cr₁.kO) ≠ (i.val, m) ∧
    let cr₂ : RawPolyCrossing :=
      { cr₁ with kU := shiftTriEdge i.val m cr₁.cU cr₁.kU,
                 kO := shiftTriEdge i.val m cr₁.cO cr₁.kO }
    cr₂ ∈ rawPolyCrossings polys₂ ∧
    CrossingCornerBlock polys₂ cr₂ = CrossingCornerBlock polys₁ cr₁) ∧
  (∀ cr₂ ∈ rawPolyCrossings polys₂, cr₂.pt ∉ T2D →
    ∃ cr₁ ∈ rawPolyCrossings polys₁, cr₁.pt ∉ T2D ∧
      cr₂ = { cr₁ with kU := shiftTriEdge i.val m cr₁.cU cr₁.kU,
                       kO := shiftTriEdge i.val m cr₁.cO cr₁.kO })


def IsPreservingStepWithSync (polys₁ polys₂ : List (List R3)) (scs : List ℕ) (q : ℕ) : Prop :=
  (∃ (_hReg₁ : IsRegularPolygonalLink polys₁) (_hReg₂ : IsRegularPolygonalLink polys₂)
     (hlen : polys₁.length = polys₂.length) (i : Fin polys₁.length),
    (∀ j : Fin polys₁.length, j ≠ i →
      polys₁[j.val]'j.isLt = polys₂[j.val]'(hlen ▸ j.isLt)) ∧
    CyclicShiftStep (polys₁[i.val]'i.isLt) (polys₂[i.val]'(hlen ▸ i.isLt))) ∨
  (∃ (i : Fin polys₁.length) (L₁ : List R3) (A B C : R3) (L₂ : List R3),
    let T2D := triHull2D (projXY A, projXY B, projXY C)
    CommonTriRegular polys₁ polys₂ i L₁ A B C L₂ ∧
    TriCommonSync polys₁ polys₂ scs q i L₁ A B C L₂ ∧
    polyEdgeSeg2D polys₁ i.val (L₁.length - 1) ∩ T2D = {projXY A} ∧
    polyEdgeSeg2D polys₁ i.val (L₁.length + 1) ∩ T2D = {projXY C} ∧
    (((∀ c < polys₁.length, ∀ k < (polys₁.getD c []).length,
         (c, k) ≠ (i.val, L₁.length) → (c, k) ≠ (i.val, L₁.length + 1) →
         projXY ((polys₁.getD c []).getD k 0) ∉ T2D) ∧
       (∀ c k, IsNonIncBgEdgeIdx polys₁ i L₁.length c k →
         (polyEdgeSeg2D polys₁ c k ∩ T2D).Nonempty →
         (polyEdgeSeg2D polys₁ c k ∩ openSegment ℝ (projXY A) (projXY C)).Nonempty ∧
         (polyEdgeSeg2D polys₁ c k ∩
           (openSegment ℝ (projXY A) (projXY B) ∪ openSegment ℝ (projXY B) (projXY C))).Nonempty) ∧
       (∀ c₁ k₁ c₂ k₂,
         IsNonIncBgEdgeIdx polys₁ i L₁.length c₁ k₁ →
         IsNonIncBgEdgeIdx polys₁ i L₁.length c₂ k₂ →
         (c₁, k₁) ≠ (c₂, k₂) →
         Disjoint (polyEdgeSeg2D polys₁ c₁ k₁ ∩ T2D) (polyEdgeSeg2D polys₁ c₂ k₂ ∩ T2D))) ∨
     (∃ c_v k_v : ℕ,
       let Pv := polys₁.getD c_v []
       let k_in := (k_v + Pv.length - 1) % Pv.length
       c_v < polys₁.length ∧ k_v < Pv.length ∧
       projXY (Pv.getD k_v 0) ∈ triInt2D (projXY A, projXY B, projXY C) ∧
       IsNonIncBgEdgeIdx polys₁ i L₁.length c_v k_in ∧
       IsNonIncBgEdgeIdx polys₁ i L₁.length c_v k_v ∧
       projXY (Pv.getD k_in 0) ∉ T2D ∧
       projXY (Pv.getD ((k_v + 1) % Pv.length) 0) ∉ T2D ∧
       (∀ c k, IsNonIncBgEdgeIdx polys₁ i L₁.length c k →
         (c, k) ≠ (c_v, k_in) → (c, k) ≠ (c_v, k_v) →
         Disjoint (polyEdgeSeg2D polys₁ c k) T2D) ∧
       (((polyEdgeSeg2D polys₁ c_v k_in ∩ openSegment ℝ (projXY A) (projXY C)).Nonempty ∧
         (polyEdgeSeg2D polys₁ c_v k_v ∩
           (openSegment ℝ (projXY A) (projXY B) ∪ openSegment ℝ (projXY B) (projXY C))).Nonempty) ∨
        ((polyEdgeSeg2D polys₁ c_v k_v ∩ openSegment ℝ (projXY A) (projXY C)).Nonempty ∧
         (polyEdgeSeg2D polys₁ c_v k_in ∩
           (openSegment ℝ (projXY A) (projXY B) ∪ openSegment ℝ (projXY B) (projXY C))).Nonempty)))))


def IsR1OrR2TriGeom (polys₁ : List (List R3)) (i : Fin polys₁.length)
    (L₁ : List R3) (A B C : R3) : Prop :=
  let T2D := triHull2D (projXY A, projXY B, projXY C)
  ((∀ c k, IsNonIncBgEdgeIdx polys₁ i L₁.length c k →
      Disjoint (polyEdgeSeg2D polys₁ c k) T2D) ∧
    ((polyEdgeSeg2D polys₁ i.val (L₁.length + 1) ∩ T2D = {projXY C} ∧
      projXY ((polys₁[i.val]'i.isLt).getD (L₁.length - 1) 0) ∉ T2D ∧
      (polyEdgeSeg2D polys₁ i.val (L₁.length - 1) ∩ openSegment ℝ (projXY B) (projXY C)).Nonempty) ∨
     (polyEdgeSeg2D polys₁ i.val (L₁.length - 1) ∩ T2D = {projXY A} ∧
      projXY ((polys₁[i.val]'i.isLt).getD
        ((L₁.length + 2) % (polys₁[i.val]'i.isLt).length) 0) ∉ T2D ∧
      (polyEdgeSeg2D polys₁ i.val (L₁.length + 1) ∩ openSegment ℝ (projXY A) (projXY B)).Nonempty))) ∨
  (polyEdgeSeg2D polys₁ i.val (L₁.length - 1) ∩ T2D = {projXY A} ∧
   polyEdgeSeg2D polys₁ i.val (L₁.length + 1) ∩ T2D = {projXY C} ∧
   ((∃ c₀ k₀ : ℕ,
       let P₀ := polys₁.getD c₀ []
       IsNonIncBgEdgeIdx polys₁ i L₁.length c₀ k₀ ∧
       projXY (P₀.getD k₀ 0) ∉ T2D ∧
       projXY (P₀.getD ((k₀ + 1) % P₀.length) 0) ∉ T2D ∧
       Disjoint (polyEdgeSeg2D polys₁ c₀ k₀) (segment ℝ (projXY A) (projXY C)) ∧
       (polyEdgeSeg2D polys₁ c₀ k₀ ∩ openSegment ℝ (projXY A) (projXY B)).Nonempty ∧
       (polyEdgeSeg2D polys₁ c₀ k₀ ∩ openSegment ℝ (projXY B) (projXY C)).Nonempty ∧
       (∀ c k, IsNonIncBgEdgeIdx polys₁ i L₁.length c k → (c, k) ≠ (c₀, k₀) →
         Disjoint (polyEdgeSeg2D polys₁ c k) T2D)) ∨
    (∃ c_v k_v : ℕ,
       let Pv := polys₁.getD c_v []
       let k_in := (k_v + Pv.length - 1) % Pv.length
       c_v < polys₁.length ∧ k_v < Pv.length ∧
       projXY (Pv.getD k_v 0) ∈ triInt2D (projXY A, projXY B, projXY C) ∧
       IsNonIncBgEdgeIdx polys₁ i L₁.length c_v k_in ∧
       IsNonIncBgEdgeIdx polys₁ i L₁.length c_v k_v ∧
       projXY (Pv.getD k_in 0) ∉ T2D ∧
       projXY (Pv.getD ((k_v + 1) % Pv.length) 0) ∉ T2D ∧
       (∀ c k, IsNonIncBgEdgeIdx polys₁ i L₁.length c k →
         (c, k) ≠ (c_v, k_in) → (c, k) ≠ (c_v, k_v) →
         Disjoint (polyEdgeSeg2D polys₁ c k) T2D) ∧
       (((polyEdgeSeg2D polys₁ c_v k_in ∩ openSegment ℝ (projXY A) (projXY C)).Nonempty ∧
         (polyEdgeSeg2D polys₁ c_v k_v ∩ openSegment ℝ (projXY A) (projXY C)).Nonempty) ∨
        ((polyEdgeSeg2D polys₁ c_v k_in ∩
           (openSegment ℝ (projXY A) (projXY B) ∪ openSegment ℝ (projXY B) (projXY C))).Nonempty ∧
         (polyEdgeSeg2D polys₁ c_v k_v ∩
           (openSegment ℝ (projXY A) (projXY B) ∪ openSegment ℝ (projXY B) (projXY C))).Nonempty)))))


def IsR3TriGeom (polys₁ : List (List R3)) (i : Fin polys₁.length)
    (L₁ : List R3) (A B C : R3) (c₁ k₁ c₂ k₂ : ℕ) : Prop :=
  let T2D := triHull2D (projXY A, projXY B, projXY C)
  let P₁' := polys₁.getD c₁ []
  let P₂' := polys₁.getD c₂ []
  polyEdgeSeg2D polys₁ i.val (L₁.length - 1) ∩ T2D = {projXY A} ∧
  polyEdgeSeg2D polys₁ i.val (L₁.length + 1) ∩ T2D = {projXY C} ∧
  IsNonIncBgEdgeIdx polys₁ i L₁.length c₁ k₁ ∧
  IsNonIncBgEdgeIdx polys₁ i L₁.length c₂ k₂ ∧
  (c₁, k₁) ≠ (c₂, k₂) ∧
  (projXY (P₁'.getD k₁ 0) ∉ T2D ∧ projXY (P₁'.getD ((k₁ + 1) % P₁'.length) 0) ∉ T2D) ∧
  (projXY (P₂'.getD k₂ 0) ∉ T2D ∧ projXY (P₂'.getD ((k₂ + 1) % P₂'.length) 0) ∉ T2D) ∧
  (∃ x₁₂ ∈ triInt2D (projXY A, projXY B, projXY C),
    x₁₂ ∈ polyEdgeSeg2D polys₁ c₁ k₁ ∧ x₁₂ ∈ polyEdgeSeg2D polys₁ c₂ k₂) ∧
  (polyEdgeSeg2D polys₁ c₁ k₁ ∩ openSegment ℝ (projXY A) (projXY C)).Nonempty ∧
  (polyEdgeSeg2D polys₁ c₂ k₂ ∩ openSegment ℝ (projXY A) (projXY C)).Nonempty ∧
  (∀ c k, IsNonIncBgEdgeIdx polys₁ i L₁.length c k →
    (c, k) ≠ (c₁, k₁) → (c, k) ≠ (c₂, k₂) →
    Disjoint (polyEdgeSeg2D polys₁ c k) T2D)

def buildModelSide (cycOrder oT oM oB sideRhs cTri : Bool) : CheckerboardLink :=
  let cRT := (cTri == oT)
  let cRM := (cTri != oM)
  let cRB := ((cTri != cycOrder) == oB)
  let ccCurls : List Bool :=
    [!cRT, cRT, !cRT, cRT] ++ [!cRM, cRM, !cRM, cRM] ++ [!cRB, cRB, !cRB, cRB] ++
    [!cRT, cRT, !cRT, cRT] ++ [!cRM, cRM, !cRM, cRM] ++ [!cRB, cRB, !cRB, cRB]
  let scCurls : List ℕ :=
    [0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2]
  let crCurls : PlanarDiagram :=
    [(1, 1, 10, 7, true), (2, 2, 11, 8, true), (3, 3, 12, 9, true),
     (4, 4, 7, 13, true), (5, 5, 8, 14, true), (6, 6, 9, 15, true)]
  let modelBase : CheckerboardLink :=
    { crossings := crCurls
      numFree := 0
      cornerColor := ccCurls
      freeRightColor := []
      numSecondComps := 2
      portSurfComp := scCurls
      freeSurfComp := [] }
  mkOrientedR3Side modelBase cycOrder oT oM oB sideRhs 10 11 12 16 17 18 13 14 15 cTri 0 1 2


def ValidGraftContext (G : GraftContext) : Prop :=
  let n₀ := G.baseCr.length
  let K := 2 * n₀ + 9
  G.baseCc.length = 4 * n₀ ∧
  G.baseSc.length = 4 * n₀ ∧
  (∀ a ∈ diagramAllArcsFlat G.baseCr, 1 ≤ a ∧ a ≤ K) ∧
  (∀ a ∈ [G.la0, G.la1, G.la2, G.oa0, G.oa1, G.oa2,
          G.lb0, G.lb1, G.lb2, G.ob0, G.ob1, G.ob2], 1 ≤ a ∧ a ≤ K)


def graftSurfMap (G : GraftContext) (k : ℕ) : ℕ :=
  match k with
  | 0 => G.sT
  | 1 => G.sM
  | _ => G.sB


def embedGraft (G : GraftContext) (M : CheckerboardLink) : CheckerboardLink :=
  let n₀ := G.baseCr.length
  let sh := 2 * n₀
  let c0 := M.crossings.getD 0 (0, 0, 0, 0, true)
  let c1 := M.crossings.getD 1 (0, 0, 0, 0, true)
  let c2 := M.crossings.getD 2 (0, 0, 0, 0, true)
  let c3 := M.crossings.getD 3 (0, 0, 0, 0, true)
  let c4 := M.crossings.getD 4 (0, 0, 0, 0, true)
  let c5 := M.crossings.getD 5 (0, 0, 0, 0, true)
  let curlACr : PlanarDiagram :=
    [(G.la0, G.la0, c0.2.2.1 + sh, G.oa0, true),
     (G.la1, G.la1, c1.2.2.1 + sh, G.oa1, true),
     (G.la2, G.la2, c2.2.2.1 + sh, G.oa2, true)]
  let curlBCr : PlanarDiagram :=
    [(G.lb0, G.lb0, G.ob0, c3.2.2.2.1 + sh, true),
     (G.lb1, G.lb1, G.ob1, c4.2.2.2.1 + sh, true),
     (G.lb2, G.lb2, G.ob2, c5.2.2.2.1 + sh, true)]
  let tailCr : PlanarDiagram :=
    (M.crossings.drop 6).map (fun c =>
      (c.1 + sh, c.2.1 + sh, c.2.2.1 + sh, c.2.2.2.1 + sh, c.2.2.2.2))
  { crossings := G.baseCr ++ curlACr ++ curlBCr ++ tailCr
    numFree := G.numFree
    cornerColor := G.baseCc ++ M.cornerColor
    freeRightColor := G.freeRightColor
    numSecondComps := G.numSecondComps
    portSurfComp := G.baseSc ++ M.portSurfComp.map (graftSurfMap G)
    freeSurfComp := G.freeSurfComp }


def ValidModelState (M : CheckerboardLink) : Prop :=
  IsValidCheckerboardLink M ∧
  9 ≤ M.crossings.length ∧
  (∃ x₀ x₁ x₂ y₀ y₁ y₂ : ℕ,
    10 ≤ x₀ ∧ 10 ≤ x₁ ∧ 10 ≤ x₂ ∧
    10 ≤ y₀ ∧ 10 ≤ y₁ ∧ 10 ≤ y₂ ∧
    M.crossings.take 6 =
      [(1, 1, x₀, 7, true), (2, 2, x₁, 8, true), (3, 3, x₂, 9, true),
       (4, 4, 7, y₀, true), (5, 5, 8, y₁, true), (6, 6, 9, y₂, true)]) ∧
  (∀ c ∈ M.crossings.drop 6,
    10 ≤ c.1 ∧ 10 ≤ c.2.1 ∧ 10 ≤ c.2.2.1 ∧ 10 ≤ c.2.2.2.1)


def modelRelabelFn (n : ℕ) (img : List ℕ) (u : ℕ) : ℕ :=
  if u < 10 ∨ 2 * n < u then u else img.getD (u - 10) u


def r2ColorsCompatibleBool (M : CheckerboardLink) (v : R2Variant) : Bool :=
  let n := M.crossings.length
  let cR1 := M.cornerColor.getD (entryPortOfArc M.crossings (2 * n - 1)) false
  let cR2 := M.cornerColor.getD (entryPortOfArc M.crossings (2 * n)) false
  match v with
  | R2Variant.antiLeft  => cR1 == cR2
  | R2Variant.antiRight => cR1 == cR2
  | R2Variant.coPosNeg  => cR1 == !cR2
  | R2Variant.coNegPos  => cR1 == !cR2


def extractModelR3Params (M : CheckerboardLink) (lToR : Bool) :
    ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × Bool × ℕ × ℕ × ℕ :=
  let n := M.crossings.length
  let cA := M.crossings.getD (n - 3) (0, 0, 0, 0, true)
  let cB := M.crossings.getD (n - 2) (0, 0, 0, 0, true)
  let cC := M.crossings.getD (n - 1) (0, 0, 0, 0, true)
  let off := 4 * (n - 3)
  if lToR then
    (cA.1, cA.2.2.2.1, cB.2.2.2.1,
     cA.2.1, cA.2.2.1, cB.2.1,
     cC.2.1, cC.2.2.1, cB.2.2.1,
     M.cornerColor.getD (off + 1) false,
     M.portSurfComp.getD off 0,
     M.portSurfComp.getD (off + 1) 0,
     M.portSurfComp.getD (off + 5) 0)
  else
    (cB.1, cA.1, cA.2.2.2.1,
     cA.2.1, cA.2.2.1, cB.2.2.1,
     cB.2.1, cC.2.1, cC.2.2.1,
     M.cornerColor.getD off false,
     M.portSurfComp.getD (off + 4) 0,
     M.portSurfComp.getD off 0,
     M.portSurfComp.getD (off + 1) 0)


def r3ModelNodupNat : List ℕ → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && r3ModelNodupNat xs


def checkModelStep (M : CheckerboardLink) (act : ModelAction) : Bool :=
  let n := M.crossings.length
  Nat.ble 9 n &&
  match act with
  | ModelAction.relabel img =>
      let dom := List.range' 10 (2 * n - 9)
      (img.length == 2 * n - 9) &&
      r3ModelNodupNat img &&
      img.all (fun y => Nat.ble 10 y && Nat.ble y (2 * n)) &&
      dom.all (fun y => img.contains y)
  | ModelAction.swap r =>
      Nat.ble 6 r && Nat.ble (r + 2) n
  | ModelAction.r2Add v =>
      r2ColorsCompatibleBool M v
  | ModelAction.r3Slide lToR =>
      let (a₁, a₂, a₃, m₁, m₂, m₃, b₁, b₂, b₃, c₀, s₁, s₂, s₃) :=
        extractModelR3Params M lToR
      let baseM : CheckerboardLink :=
        { M with
          crossings := M.crossings.take (n - 3)
          cornerColor := M.cornerColor.take (4 * (n - 3))
          portSurfComp := M.portSurfComp.take (4 * (n - 3)) }
      let baseArcs := diagramAllArcsFlat baseM.crossings
      let pair := mkR3Pair baseM a₁ a₂ a₃ m₁ m₂ m₃ b₁ b₂ b₃ c₀ s₁ s₂ s₃
      let expected := if lToR then pair.1 else pair.2
      r3ModelNodupNat [m₁, m₂, m₃] &&
      [a₁, a₂, a₃, m₁, m₂, m₃, b₁, b₂, b₃].all (fun u => Nat.ble 10 u) &&
      [m₁, m₂, m₃].all (fun m =>
        !(baseArcs.contains m) && !([a₁, a₂, a₃, b₁, b₂, b₃].contains m)) &&
      (expected.crossings == M.crossings) &&
      (expected.cornerColor == M.cornerColor) &&
      (expected.portSurfComp == M.portSurfComp)


def stepModel (M : CheckerboardLink) (act : ModelAction) : CheckerboardLink :=
  let n := M.crossings.length
  match act with
  | ModelAction.relabel img =>
      { M with crossings := relabelCrossingArcs (modelRelabelFn n img) M.crossings }
  | ModelAction.swap r =>
      { M with
        crossings := swapListAdj M.crossings r
        cornerColor := swapPortBlock4 M.cornerColor r false
        portSurfComp := swapPortBlock4 M.portSurfComp r 0 }
  | ModelAction.r2Add v =>
      applyR2Add M v
  | ModelAction.r3Slide lToR =>
      let (a₁, a₂, a₃, m₁, m₂, m₃, b₁, b₂, b₃, c₀, s₁, s₂, s₃) :=
        extractModelR3Params M lToR
      let baseM : CheckerboardLink :=
        { M with
          crossings := M.crossings.take (n - 3)
          cornerColor := M.cornerColor.take (4 * (n - 3))
          portSurfComp := M.portSurfComp.take (4 * (n - 3)) }
      let pair := mkR3Pair baseM a₁ a₂ a₃ m₁ m₂ m₃ b₁ b₂ b₃ c₀ s₁ s₂ s₃
      if lToR then pair.2 else pair.1


def checkModelScript : CheckerboardLink → List ModelAction → Bool
  | _, [] => true
  | M, a :: as => checkModelStep M a && checkModelScript (stepModel M a) as


def execModelScript : CheckerboardLink → List ModelAction → CheckerboardLink
  | M, [] => M
  | M, a :: as => execModelScript (stepModel M a) as

def SameLinkShape (A B : List (List R3)) : Prop :=
  A.length = B.length ∧ ∀ c : ℕ, (A.getD c []).length = (B.getD c []).length


def InLinkBall (F : List (List R3)) (r : ℝ) (G : List (List R3)) : Prop :=
  SameLinkShape G F ∧
  ∀ c < F.length, ∀ k < (F.getD c []).length,
    ‖(G.getD c []).getD k 0 - (F.getD c []).getD k 0‖ < r


def RegularTriangleExpand (polys₁ polys₂ : List (List R3)) : Prop :=
  IsRegularPolygonalLink polys₁ ∧
  IsRegularPolygonalLink polys₂ ∧
  ∃ hlen : polys₁.length = polys₂.length,
  ∃ i : Fin polys₁.length,
    (∀ j : Fin polys₁.length, j ≠ i →
      polys₁[j.val]'j.isLt = polys₂[j.val]'(hlen ▸ j.isLt)) ∧
    ∃ (L₁ : List R3) (A B C : R3) (L₂ : List R3),
      polys₁[i.val]'i.isLt = L₁ ++ [A, C] ++ L₂ ∧
      polys₂[i.val]'(hlen ▸ i.isLt) = L₁ ++ [A, B, C] ++ L₂ ∧
      det2XY A B C ≠ 0 ∧
      plPolyImage (polys₁[i.val]'i.isLt) ∩ convexHull ℝ ({A, B, C} : Set R3) = segment ℝ A C ∧
      (∀ j : Fin polys₁.length, j ≠ i →
        Disjoint (plPolyImage (polys₁[j.val]'j.isLt)) (convexHull ℝ ({A, B, C} : Set R3)))


def RegularLinkStep (polys₁ polys₂ : List (List R3)) : Prop :=
  SymAtomicRegularStep polys₁ polys₂ ∨
  RegularTriangleExpand polys₁ polys₂ ∨
  RegularTriangleExpand polys₂ polys₁


def LocalSubTriExpand (polys₁ polys₂ : List (List R3)) : Prop :=
  ∃ (i : Fin polys₁.length) (L₁ : List R3) (A B C : R3) (L₂ : List R3),
    let T2D := triHull2D (projXY A, projXY B, projXY C)
    CommonTriRegular polys₁ polys₂ i L₁ A B C L₂ ∧
    polyEdgeSeg2D polys₁ i.val (L₁.length - 1) ∩ T2D = {projXY A} ∧
    polyEdgeSeg2D polys₁ i.val (L₁.length + 1) ∩ T2D = {projXY C} ∧
    ((∃ c_v k_v : ℕ,
        let Pv := polys₁.getD c_v []
        let k_in := (k_v + Pv.length - 1) % Pv.length
        c_v < polys₁.length ∧ k_v < Pv.length ∧
        projXY (Pv.getD k_v 0) ∈ triInt2D (projXY A, projXY B, projXY C) ∧
        IsNonIncBgEdgeIdx polys₁ i L₁.length c_v k_in ∧
        IsNonIncBgEdgeIdx polys₁ i L₁.length c_v k_v ∧
        projXY (Pv.getD k_in 0) ∉ T2D ∧
        projXY (Pv.getD ((k_v + 1) % Pv.length) 0) ∉ T2D ∧
        ∀ c k, IsNonIncBgEdgeIdx polys₁ i L₁.length c k →
          (c, k) ≠ (c_v, k_in) → (c, k) ≠ (c_v, k_v) →
          Disjoint (polyEdgeSeg2D polys₁ c k) T2D) ∨
     ((∀ c < polys₁.length, ∀ k < (polys₁.getD c []).length,
         (c, k) ≠ (i.val, L₁.length) → (c, k) ≠ (i.val, L₁.length + 1) →
         projXY ((polys₁.getD c []).getD k 0) ∉ T2D) ∧
      ∃ c₁ k₁ c₂ k₂ : ℕ,
        (∀ c k, IsNonIncBgEdgeIdx polys₁ i L₁.length c k →
          (polyEdgeSeg2D polys₁ c k ∩ T2D).Nonempty →
          (c, k) = (c₁, k₁) ∨ (c, k) = (c₂, k₂)) ∧
        (IsNonIncBgEdgeIdx polys₁ i L₁.length c₁ k₁ →
         IsNonIncBgEdgeIdx polys₁ i L₁.length c₂ k₂ →
         (c₁, k₁) ≠ (c₂, k₂) →
         (polyEdgeSeg2D polys₁ c₁ k₁ ∩ T2D).Nonempty →
         (polyEdgeSeg2D polys₁ c₂ k₂ ∩ T2D).Nonempty →
         Disjoint (polyEdgeSeg2D polys₁ c₁ k₁ ∩ T2D) (polyEdgeSeg2D polys₁ c₂ k₂ ∩ T2D) ∨
         (∃ x₁₂ ∈ triInt2D (projXY A, projXY B, projXY C),
           x₁₂ ∈ polyEdgeSeg2D polys₁ c₁ k₁ ∧ x₁₂ ∈ polyEdgeSeg2D polys₁ c₂ k₂))))

def CyclicEventExtractionSync (polys₁ polys₂ : List (List R3)) : Prop :=
  let crs₁ := rawPolyCrossings polys₁
  let crs₂ := rawPolyCrossings polys₂
  polys₁.length = polys₂.length ∧
  (∀ cr ∈ crs₁, cr.cU < polys₁.length ∧ cr.cO < polys₁.length) ∧
  (∀ cr ∈ crs₂, cr.cU < polys₂.length ∧ cr.cO < polys₂.length) ∧
  ∃ (h_cr : crs₂.length = crs₁.length) (σ_cr : Equiv.Perm (Fin crs₁.length)),
    (∀ r : Fin crs₁.length,
      let cr₂ := crs₂[r.val]'(Nat.lt_of_lt_of_eq r.isLt h_cr.symm)
      let cr₁ := crs₁[(σ_cr r).val]'(σ_cr r).isLt
      cr₂.isPos = cr₁.isPos ∧
      CrossingCornerBlock polys₂ cr₂ = CrossingCornerBlock polys₁ cr₁) ∧
    (∀ c < polys₁.length,
      let evs₁ := compCrossingEvents crs₁ c
      let evs₂ := compCrossingEvents crs₂ c
      (evs₁ = [] → FreeEdge0RightGerm polys₂ c = FreeEdge0RightGerm polys₁ c) ∧
      ∃ rot ≤ evs₁.length,
        evs₂.map (fun ev =>
          (if hr : ev.2.1 < crs₁.length then (σ_cr ⟨ev.2.1, hr⟩).val else ev.2.1,
           ev.2.2.1, ev.2.2.2)) =
        let ports₁ := evs₁.map (fun ev => (ev.2.1, ev.2.2.1, ev.2.2.2))
        ports₁.drop rot ++ ports₁.take rot)


noncomputable def triBary2D (a b c x : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let D := det2D (b - a) (c - a)
  let β := det2D (x - a) (c - a) / D
  let γ := det2D (b - a) (x - a) / D
  (1 - β - γ, β, γ)


noncomputable def triPlaneZ (A B C : R3) (x : ℝ × ℝ) : ℝ :=
  let w := triBary2D (projXY A) (projXY B) (projXY C) x
  w.1 * projZ A + w.2.1 * projZ B + w.2.2 * projZ C


def IsPreservingTriChords (polys₁ : List (List R3)) (i : Fin polys₁.length)
    (L₁ : List R3) (A B C : R3) : Prop :=
  let T2D := triHull2D (projXY A, projXY B, projXY C)
  (∀ c < polys₁.length, ∀ k < (polys₁.getD c []).length,
    (c, k) ≠ (i.val, L₁.length) → (c, k) ≠ (i.val, L₁.length + 1) →
    projXY ((polys₁.getD c []).getD k 0) ∉ T2D) ∧
  (∀ c k, IsNonIncBgEdgeIdx polys₁ i L₁.length c k →
    (polyEdgeSeg2D polys₁ c k ∩ T2D).Nonempty →
    (polyEdgeSeg2D polys₁ c k ∩ openSegment ℝ (projXY A) (projXY C)).Nonempty ∧
    (polyEdgeSeg2D polys₁ c k ∩
      (openSegment ℝ (projXY A) (projXY B) ∪ openSegment ℝ (projXY B) (projXY C))).Nonempty) ∧
  (∀ c₁ k₁ c₂ k₂,
    IsNonIncBgEdgeIdx polys₁ i L₁.length c₁ k₁ →
    IsNonIncBgEdgeIdx polys₁ i L₁.length c₂ k₂ →
    (c₁, k₁) ≠ (c₂, k₂) →
    Disjoint (polyEdgeSeg2D polys₁ c₁ k₁ ∩ T2D) (polyEdgeSeg2D polys₁ c₂ k₂ ∩ T2D))


def IsPreservingTriCorner (polys₁ : List (List R3)) (i : Fin polys₁.length)
    (L₁ : List R3) (A B C : R3) : Prop :=
  let T2D := triHull2D (projXY A, projXY B, projXY C)
  ∃ c_v k_v : ℕ,
    let Pv := polys₁.getD c_v []
    let k_in := (k_v + Pv.length - 1) % Pv.length
    c_v < polys₁.length ∧ k_v < Pv.length ∧
    projXY (Pv.getD k_v 0) ∈ triInt2D (projXY A, projXY B, projXY C) ∧
    IsNonIncBgEdgeIdx polys₁ i L₁.length c_v k_in ∧
    IsNonIncBgEdgeIdx polys₁ i L₁.length c_v k_v ∧
    projXY (Pv.getD k_in 0) ∉ T2D ∧
    projXY (Pv.getD ((k_v + 1) % Pv.length) 0) ∉ T2D ∧
    (∀ c k, IsNonIncBgEdgeIdx polys₁ i L₁.length c k →
      (c, k) ≠ (c_v, k_in) → (c, k) ≠ (c_v, k_v) →
      Disjoint (polyEdgeSeg2D polys₁ c k) T2D) ∧
    (((polyEdgeSeg2D polys₁ c_v k_in ∩ openSegment ℝ (projXY A) (projXY C)).Nonempty ∧
      (polyEdgeSeg2D polys₁ c_v k_v ∩
        (openSegment ℝ (projXY A) (projXY B) ∪ openSegment ℝ (projXY B) (projXY C))).Nonempty) ∨
     ((polyEdgeSeg2D polys₁ c_v k_v ∩ openSegment ℝ (projXY A) (projXY C)).Nonempty ∧
      (polyEdgeSeg2D polys₁ c_v k_in ∩
        (openSegment ℝ (projXY A) (projXY B) ∪ openSegment ℝ (projXY B) (projXY C))).Nonempty))

def bigonPortO (n : ℕ) (oPosFirst : Bool) : ℕ × ℕ × ℕ × ℕ :=
  if oPosFirst then (4 * n + 3, 4 * n + 1, 4 * n + 5, 4 * n + 7)
  else (4 * n + 5, 4 * n + 7, 4 * n + 3, 4 * n + 1)


def bigonPortU (n : ℕ) (uPosFirst : Bool) : ℕ × ℕ × ℕ × ℕ :=
  if uPosFirst then (4 * n, 4 * n + 2, 4 * n + 4, 4 * n + 6)
  else (4 * n + 4, 4 * n + 6, 4 * n, 4 * n + 2)


def CurlStabilizesValidSpec : Prop :=
  (∀ A : CheckerboardLink, IsValidCheckerboardLink A → DiagramPermEquiv A A) ∧
  (∀ A B : CheckerboardLink,
    IsValidCheckerboardLink A → DiagramPermEquiv A B → DiagramPermEquiv B A) ∧
  (∀ A B C : CheckerboardLink,
    DiagramPermEquiv A B → DiagramPermEquiv B C → DiagramPermEquiv A C) ∧
  (∀ A B : CheckerboardLink,
    IsValidCheckerboardLink A → DiagramPermEquiv A B → IsValidCheckerboardLink B) ∧
  (∀ (A : CheckerboardLink) (cOut : Bool),
    IsValidCheckerboardLink A → 1 ≤ A.numFree →
    IsValidCheckerboardLink (applyFreeCurl A cOut)) ∧
  (∀ A : CheckerboardLink,
    IsValidCheckerboardLink A → 1 ≤ A.crossings.length →
    IsValidCheckerboardLink (applyR1Add A R1Variant.posRight)) ∧
  (∀ L : CheckerboardLink, IsValidCheckerboardLink L → 1 ≤ L.crossings.length →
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
      refPortIn D (entryPortOfArc D a) = true)) ∧
  (∀ (L : CheckerboardLink) (π : ℕ → ℕ),
    IsValidCheckerboardLink L →
    1 ≤ L.crossings.length →
    Set.BijOn π (Set.Icc 1 (2 * L.crossings.length)) (Set.Icc 1 (2 * L.crossings.length)) →
    DiagramPermEquiv L { L with crossings := relabelCrossingArcs π L.crossings } ∧
    ∀ p < 4 * L.crossings.length,
      sigmaArcFlat (relabelCrossingArcs π L.crossings) p = sigmaArcFlat L.crossings p) ∧
  (∀ (L : CheckerboardLink) (π_free : Equiv.Perm (Fin L.numFree)),
    IsValidCheckerboardLink L →
    DiagramPermEquiv L (permuteFreeAndSurfLink L π_free id)) ∧
  (∀ (L : CheckerboardLink) (π_cr : Equiv.Perm (Fin L.crossings.length)),
    IsValidCheckerboardLink L →
    DiagramPermEquiv L (permuteCrossingsLink L π_cr) ∧
    ∀ (r : Fin L.crossings.length) (j : ℕ), j < 4 →
      let q := sigmaArcFlat L.crossings (4 * (π_cr r).val + j)
      ∃ hq : q / 4 < L.crossings.length,
        sigmaArcFlat (permuteCrossingsLink L π_cr).crossings (4 * r.val + j) =
          4 * (π_cr.symm ⟨q / 4, hq⟩).val + q % 4) ∧
  (∀ A B : CheckerboardLink,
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
    DiagramPermEquiv A B)


def IsDiscreteR1Insert (L_s L_b : CheckerboardLink) : Prop :=
  ∃ (M_s M_b : CheckerboardLink) (sPos : Bool),
    let n := M_s.crossings.length
    let D_s := M_s.crossings
    let D_b := M_b.crossings
    DiagramPermEquiv L_s M_s ∧
    DiagramPermEquiv L_b M_b ∧
    D_b.length = n + 1 ∧
    M_b.numSecondComps = M_s.numSecondComps ∧
    (∀ r < n,
      crossingIsPos (D_b.getD r (0, 0, 0, 0, true)) =
        crossingIsPos (D_s.getD r (0, 0, 0, 0, true))) ∧
    crossingIsPos (D_b.getD n (0, 0, 0, 0, true)) = sPos ∧
    M_b.cornerColor.take (4 * n) = M_s.cornerColor ∧
    M_b.portSurfComp.take (4 * n) = M_s.portSurfComp ∧
    ((1 ≤ M_s.numFree ∧
      M_b.numFree = M_s.numFree - 1 ∧
      M_b.freeRightColor = M_s.freeRightColor.take (M_s.numFree - 1) ∧
      M_b.freeSurfComp = M_s.freeSurfComp.take (M_s.numFree - 1) ∧
      M_b.portSurfComp.getD (4 * n) 0 = M_s.freeSurfComp.getD (M_s.numFree - 1) 0 ∧
      (∀ p < 4 * n, sigmaArcFlat D_b p = sigmaArcFlat D_s p) ∧
      sigmaArcFlat D_b (4 * n + 2) = (if sPos then 4 * n + 3 else 4 * n + 1) ∧
      sigmaArcFlat D_b (if sPos then 4 * n + 1 else 4 * n + 3) = 4 * n) ∨
     (1 ≤ n ∧
      M_b.numFree = M_s.numFree ∧
      M_b.freeRightColor = M_s.freeRightColor ∧
      M_b.freeSurfComp = M_s.freeSurfComp ∧
      ∃ (pOut : ℕ) (uFirst : Bool),
        pOut < 4 * n ∧
        refPortIn D_s pOut = false ∧
        let pIn := sigmaArcFlat D_s pOut
        let pU_in := 4 * n
        let pU_out := 4 * n + 2
        let pO_in := if sPos then 4 * n + 3 else 4 * n + 1
        let pO_out := if sPos then 4 * n + 1 else 4 * n + 3
        let e1_in := if uFirst then pU_in else pO_in
        let e1_out := if uFirst then pU_out else pO_out
        let e2_in := if uFirst then pO_in else pU_in
        let e2_out := if uFirst then pO_out else pU_out
        (∀ p < 4 * n, p ≠ pOut → p ≠ pIn → sigmaArcFlat D_b p = sigmaArcFlat D_s p) ∧
        sigmaArcFlat D_b pOut = e1_in ∧
        sigmaArcFlat D_b e1_out = e2_in ∧
        sigmaArcFlat D_b e2_out = pIn))


def IsDiscreteR2BigonInsert (L_s L_b : CheckerboardLink) : Prop :=
  ∃ (M_s M_b : CheckerboardLink) (oPosFirst uPosFirst : Bool),
    let n := M_s.crossings.length
    let D_s := M_s.crossings
    let D_b := M_b.crossings
    let pO := bigonPortO n oPosFirst
    let pU := bigonPortU n uPosFirst
    DiagramPermEquiv L_s M_s ∧
    DiagramPermEquiv L_b M_b ∧
    D_b.length = n + 2 ∧
    M_b.numSecondComps = M_s.numSecondComps ∧
    (∀ r < n,
      crossingIsPos (D_b.getD r (0, 0, 0, 0, true)) =
        crossingIsPos (D_s.getD r (0, 0, 0, 0, true))) ∧
    crossingIsPos (D_b.getD n (0, 0, 0, 0, true)) = true ∧
    crossingIsPos (D_b.getD (n + 1) (0, 0, 0, 0, true)) = false ∧
    M_b.cornerColor.take (4 * n) = M_s.cornerColor ∧
    M_b.portSurfComp.take (4 * n) = M_s.portSurfComp ∧
    sigmaArcFlat D_b pO.2.1 = pO.2.2.1 ∧
    sigmaArcFlat D_b pU.2.1 = pU.2.2.1 ∧
    ((1 ≤ n ∧
      M_b.numFree = M_s.numFree ∧
      M_b.freeRightColor = M_s.freeRightColor ∧
      M_b.freeSurfComp = M_s.freeSurfComp ∧
      ∃ pOut_O pOut_U : ℕ,
        pOut_O < 4 * n ∧ pOut_U < 4 * n ∧ pOut_O ≠ pOut_U ∧
        refPortIn D_s pOut_O = false ∧ refPortIn D_s pOut_U = false ∧
        let pIn_O := sigmaArcFlat D_s pOut_O
        let pIn_U := sigmaArcFlat D_s pOut_U
        (∀ p < 4 * n, p ∉ [pOut_O, pIn_O, pOut_U, pIn_U] →
          sigmaArcFlat D_b p = sigmaArcFlat D_s p) ∧
        sigmaArcFlat D_b pOut_O = pO.1 ∧
        sigmaArcFlat D_b pO.2.2.2 = pIn_O ∧
        sigmaArcFlat D_b pOut_U = pU.1 ∧
        sigmaArcFlat D_b pU.2.2.2 = pIn_U) ∨
     (1 ≤ n ∧
      M_b.numFree = M_s.numFree ∧
      M_b.freeRightColor = M_s.freeRightColor ∧
      M_b.freeSurfComp = M_s.freeSurfComp ∧
      ∃ (pOut : ℕ) (oBeforeU : Bool),
        pOut < 4 * n ∧ refPortIn D_s pOut = false ∧
        let pIn := sigmaArcFlat D_s pOut
        (∀ p < 4 * n, p ≠ pOut → p ≠ pIn → sigmaArcFlat D_b p = sigmaArcFlat D_s p) ∧
        (if oBeforeU then
           sigmaArcFlat D_b pOut = pO.1 ∧
           sigmaArcFlat D_b pO.2.2.2 = pU.1 ∧
           sigmaArcFlat D_b pU.2.2.2 = pIn
         else
           sigmaArcFlat D_b pOut = pU.1 ∧
           sigmaArcFlat D_b pU.2.2.2 = pO.1 ∧
           sigmaArcFlat D_b pO.2.2.2 = pIn)) ∨
     (1 ≤ n ∧ 1 ≤ M_s.numFree ∧
      M_b.numFree = M_s.numFree - 1 ∧
      M_b.freeRightColor = M_s.freeRightColor.take (M_s.numFree - 1) ∧
      M_b.freeSurfComp = M_s.freeSurfComp.take (M_s.numFree - 1) ∧
      ∃ (pOut : ℕ) (oIsFree : Bool),
        pOut < 4 * n ∧ refPortIn D_s pOut = false ∧
        let pIn := sigmaArcFlat D_s pOut
        (∀ p < 4 * n, p ≠ pOut → p ≠ pIn → sigmaArcFlat D_b p = sigmaArcFlat D_s p) ∧
        (if oIsFree then
           sigmaArcFlat D_b pO.2.2.2 = pO.1 ∧
           M_b.portSurfComp.getD pO.1 0 = M_s.freeSurfComp.getD (M_s.numFree - 1) 0 ∧
           sigmaArcFlat D_b pOut = pU.1 ∧
           sigmaArcFlat D_b pU.2.2.2 = pIn
         else
           sigmaArcFlat D_b pU.2.2.2 = pU.1 ∧
           M_b.portSurfComp.getD pU.1 0 = M_s.freeSurfComp.getD (M_s.numFree - 1) 0 ∧
           sigmaArcFlat D_b pOut = pO.1 ∧
           sigmaArcFlat D_b pO.2.2.2 = pIn)) ∨
     (2 ≤ M_s.numFree ∧
      M_b.numFree = M_s.numFree - 2 ∧
      M_b.freeRightColor = M_s.freeRightColor.take (M_s.numFree - 2) ∧
      M_b.freeSurfComp = M_s.freeSurfComp.take (M_s.numFree - 2) ∧
      (∀ p < 4 * n, sigmaArcFlat D_b p = sigmaArcFlat D_s p) ∧
      sigmaArcFlat D_b pO.2.2.2 = pO.1 ∧
      sigmaArcFlat D_b pU.2.2.2 = pU.1 ∧
      M_b.portSurfComp.getD pO.1 0 = M_s.freeSurfComp.getD (M_s.numFree - 2) 0 ∧
      M_b.portSurfComp.getD pU.1 0 = M_s.freeSurfComp.getD (M_s.numFree - 1) 0) ∨
     (1 ≤ M_s.numFree ∧
      M_b.numFree = M_s.numFree - 1 ∧
      M_b.freeRightColor = M_s.freeRightColor.take (M_s.numFree - 1) ∧
      M_b.freeSurfComp = M_s.freeSurfComp.take (M_s.numFree - 1) ∧
      (∀ p < 4 * n, sigmaArcFlat D_b p = sigmaArcFlat D_s p) ∧
      sigmaArcFlat D_b pO.2.2.2 = pU.1 ∧
      sigmaArcFlat D_b pU.2.2.2 = pO.1 ∧
      M_b.portSurfComp.getD pO.1 0 = M_s.freeSurfComp.getD (M_s.numFree - 1) 0))

def IsR3ShiftedSlot (i_val m : ℕ) (ck : ℕ × ℕ) (c k₂ : ℕ) : Prop :=
  if ck = (i_val, m) then c = i_val ∧ (k₂ = m ∨ k₂ = m + 1)
  else c = ck.1 ∧ k₂ = shiftTriEdge i_val m ck.1 ck.2


def HasR3StrandSlab (polys₁ _polys₂ : List (List R3)) (i : Fin polys₁.length) (m : ℕ)
    (T2D : Set (ℝ × ℝ)) (ck : ℕ × ℕ) (p₁ q₁ p₂ q₂ : ℝ) : Prop :=
  ck.1 < polys₁.length ∧
  ck.2 < (polys₁.getD ck.1 []).length ∧
  p₁ ≠ q₁ ∧ p₂ ≠ q₂ ∧
  (@decide (p₂ < q₂) (Classical.propDecidable _)) =
    !(@decide (p₁ < q₁) (Classical.propDecidable _)) ∧
  ((ck = (i.val, m) ∧
      p₁ ∈ Set.Ioo (m : ℝ) ((m : ℝ) + 1) ∧
      q₁ ∈ Set.Ioo (m : ℝ) ((m : ℝ) + 1) ∧
      p₂ ∈ Set.Ioo (m : ℝ) ((m : ℝ) + 2) ∧
      q₂ ∈ Set.Ioo (m : ℝ) ((m : ℝ) + 2)) ∨
   (IsNonIncBgEdgeIdx polys₁ i m ck.1 ck.2 ∧
      ∃ s_lo s_hi : ℝ,
        0 < s_lo ∧ s_lo < s_hi ∧ s_hi < 1 ∧
        p₁ ∈ Set.Icc ((ck.2 : ℝ) + s_lo) ((ck.2 : ℝ) + s_hi) ∧
        q₁ ∈ Set.Icc ((ck.2 : ℝ) + s_lo) ((ck.2 : ℝ) + s_hi) ∧
        let k' := shiftTriEdge i.val m ck.1 ck.2
        p₂ ∈ Set.Icc ((k' : ℝ) + s_lo) ((k' : ℝ) + s_hi) ∧
        q₂ ∈ Set.Icc ((k' : ℝ) + s_lo) ((k' : ℝ) + s_hi) ∧
        let P := polys₁.getD ck.1 []
        let a₀ := projXY (P.getD ck.2 0)
        let b₀ := projXY (P.getD ((ck.2 + 1) % P.length) 0)
        ∀ s ∈ Set.Icc (0 : ℝ) 1,
          (1 - s) • a₀ + s • b₀ ∈ T2D ↔ s ∈ Set.Icc s_lo s_hi))


noncomputable def r3F_T1 (T : R3LocalTriadData) : Bool :=
  @decide ((T.crTM₁.kO : ℝ) + T.crTM₁.sO < (T.crTB₁.kO : ℝ) + T.crTB₁.sO)
    (Classical.propDecidable _)


noncomputable def r3F_M1 (T : R3LocalTriadData) : Bool :=
  @decide ((T.crTM₁.kU : ℝ) + T.crTM₁.sU < (T.crMB₁.kO : ℝ) + T.crMB₁.sO)
    (Classical.propDecidable _)


noncomputable def r3F_B1 (T : R3LocalTriadData) : Bool :=
  @decide ((T.crTB₁.kU : ℝ) + T.crTB₁.sU < (T.crMB₁.kU : ℝ) + T.crMB₁.sU)
    (Classical.propDecidable _)


noncomputable def r3Corner0 (polys : List (List R3)) (cr : RawPolyCrossing) : Bool :=
  (CrossingCornerBlock polys cr).getD 0 false


def mkRawR3Side (base : CheckerboardLink) (posTM posTB posMB fT fM fB : Bool)
    (aT aM aB mT mM mB bT bM bB : ℕ) (c0Even : Bool) (sT sM sB : ℕ) : CheckerboardLink :=
  let (inT_TM, outT_TM, inT_TB, outT_TB) := if fT then (aT, mT, mT, bT) else (mT, bT, aT, mT)
  let (inM_TM, outM_TM, inM_MB, outM_MB) := if fM then (aM, mM, mM, bM) else (mM, bM, aM, mM)
  let (inB_TB, outB_TB, inB_MB, outB_MB) := if fB then (aB, mB, mB, bB) else (mB, bB, aB, mB)
  let (crTM, cbTM, scTM) := mkSingleCrossing inM_TM outM_TM inT_TM outT_TM posTM c0Even sM sT
  let (crTB, cbTB, scTB) := mkSingleCrossing inB_TB outB_TB inT_TB outT_TB posTB (!c0Even) sB sT
  let (crMB, cbMB, scMB) := mkSingleCrossing inB_MB outB_MB inM_MB outM_MB posMB c0Even sB sM
  { base with
    crossings := base.crossings ++ [crTM, crTB, crMB]
    cornerColor := base.cornerColor ++ cbTM ++ cbTB ++ cbMB
    portSurfComp := base.portSurfComp ++ scTM ++ scTB ++ scMB }


def R3LocalTriadSpec (polys₁ polys₂ : List (List R3))
    (i : Fin polys₁.length) (L₁ : List R3) (A B C : R3)
    (T : R3LocalTriadData) : Prop :=
  let m := L₁.length
  let T2D := triHull2D (projXY A, projXY B, projXY C)
  List.Nodup [T.ckT, T.ckM, T.ckB] ∧
  T.crTM₁ ∈ rawPolyCrossings polys₁ ∧
  T.crTB₁ ∈ rawPolyCrossings polys₁ ∧
  T.crMB₁ ∈ rawPolyCrossings polys₁ ∧
  T.crTM₁.pt ∈ T2D ∧ T.crTB₁.pt ∈ T2D ∧ T.crMB₁.pt ∈ T2D ∧
  List.Nodup [T.crTM₁.pt, T.crTB₁.pt, T.crMB₁.pt] ∧
  (∀ cr ∈ rawPolyCrossings polys₁, cr.pt ∈ T2D → cr ∈ [T.crTM₁, T.crTB₁, T.crMB₁]) ∧
  (T.crTM₁.cO, T.crTM₁.kO) = T.ckT ∧ (T.crTM₁.cU, T.crTM₁.kU) = T.ckM ∧
  (T.crTB₁.cO, T.crTB₁.kO) = T.ckT ∧ (T.crTB₁.cU, T.crTB₁.kU) = T.ckB ∧
  (T.crMB₁.cO, T.crMB₁.kO) = T.ckM ∧ (T.crMB₁.cU, T.crMB₁.kU) = T.ckB ∧
  T.crTM₂ ∈ rawPolyCrossings polys₂ ∧
  T.crTB₂ ∈ rawPolyCrossings polys₂ ∧
  T.crMB₂ ∈ rawPolyCrossings polys₂ ∧
  T.crTM₂.pt ∈ T2D ∧ T.crTB₂.pt ∈ T2D ∧ T.crMB₂.pt ∈ T2D ∧
  List.Nodup [T.crTM₂.pt, T.crTB₂.pt, T.crMB₂.pt] ∧
  (∀ cr ∈ rawPolyCrossings polys₂, cr.pt ∈ T2D → cr ∈ [T.crTM₂, T.crTB₂, T.crMB₂]) ∧
  T.crTM₂.isPos = T.crTM₁.isPos ∧
  T.crTB₂.isPos = T.crTB₁.isPos ∧
  T.crMB₂.isPos = T.crMB₁.isPos ∧
  IsR3ShiftedSlot i.val m T.ckT T.crTM₂.cO T.crTM₂.kO ∧
  IsR3ShiftedSlot i.val m T.ckM T.crTM₂.cU T.crTM₂.kU ∧
  IsR3ShiftedSlot i.val m T.ckT T.crTB₂.cO T.crTB₂.kO ∧
  IsR3ShiftedSlot i.val m T.ckB T.crTB₂.cU T.crTB₂.kU ∧
  IsR3ShiftedSlot i.val m T.ckM T.crMB₂.cO T.crMB₂.kO ∧
  IsR3ShiftedSlot i.val m T.ckB T.crMB₂.cU T.crMB₂.kU ∧
  HasR3StrandSlab polys₁ polys₂ i m T2D T.ckT
    ((T.crTM₁.kO : ℝ) + T.crTM₁.sO) ((T.crTB₁.kO : ℝ) + T.crTB₁.sO)
    ((T.crTM₂.kO : ℝ) + T.crTM₂.sO) ((T.crTB₂.kO : ℝ) + T.crTB₂.sO) ∧
  HasR3StrandSlab polys₁ polys₂ i m T2D T.ckM
    ((T.crTM₁.kU : ℝ) + T.crTM₁.sU) ((T.crMB₁.kO : ℝ) + T.crMB₁.sO)
    ((T.crTM₂.kU : ℝ) + T.crTM₂.sU) ((T.crMB₂.kO : ℝ) + T.crMB₂.sO) ∧
  HasR3StrandSlab polys₁ polys₂ i m T2D T.ckB
    ((T.crTB₁.kU : ℝ) + T.crTB₁.sU) ((T.crMB₁.kU : ℝ) + T.crMB₁.sU)
    ((T.crTB₂.kU : ℝ) + T.crTB₂.sU) ((T.crMB₂.kU : ℝ) + T.crMB₂.sU)

def DirectSubTriStep (polys₁ polys₂ : List (List R3)) : Prop :=
  ∃ (i : Fin polys₁.length) (L₁ : List R3) (A B C : R3) (L₂ : List R3),
    let T2D := triHull2D (projXY A, projXY B, projXY C)
    CommonTriRegular polys₁ polys₂ i L₁ A B C L₂ ∧
    polyEdgeSeg2D polys₁ i.val (L₁.length - 1) ∩ T2D = {projXY A} ∧
    polyEdgeSeg2D polys₁ i.val (L₁.length + 1) ∩ T2D = {projXY C} ∧
    ((∃ c_v k_v : ℕ,
        let Pv := polys₁.getD c_v []
        let k_in := (k_v + Pv.length - 1) % Pv.length
        c_v < polys₁.length ∧ k_v < Pv.length ∧
        projXY (Pv.getD k_v 0) ∈ triInt2D (projXY A, projXY B, projXY C) ∧
        IsNonIncBgEdgeIdx polys₁ i L₁.length c_v k_in ∧
        IsNonIncBgEdgeIdx polys₁ i L₁.length c_v k_v ∧
        projXY (Pv.getD k_in 0) ∉ T2D ∧
        projXY (Pv.getD ((k_v + 1) % Pv.length) 0) ∉ T2D ∧
        ∀ c k, IsNonIncBgEdgeIdx polys₁ i L₁.length c k →
          (c, k) ≠ (c_v, k_in) → (c, k) ≠ (c_v, k_v) →
          Disjoint (polyEdgeSeg2D polys₁ c k) T2D) ∨
     ((∀ c < polys₁.length, ∀ k < (polys₁.getD c []).length,
         (c, k) ≠ (i.val, L₁.length) → (c, k) ≠ (i.val, L₁.length + 1) →
         projXY ((polys₁.getD c []).getD k 0) ∉ T2D) ∧
      ((∀ c₁ k₁ c₂ k₂ : ℕ,
          IsNonIncBgEdgeIdx polys₁ i L₁.length c₁ k₁ →
          IsNonIncBgEdgeIdx polys₁ i L₁.length c₂ k₂ →
          (polyEdgeSeg2D polys₁ c₁ k₁ ∩ T2D).Nonempty →
          (polyEdgeSeg2D polys₁ c₂ k₂ ∩ T2D).Nonempty →
          (c₁, k₁) = (c₂, k₂)) ∨
       ((∀ c k : ℕ,
           IsNonIncBgEdgeIdx polys₁ i L₁.length c k →
           (polyEdgeSeg2D polys₁ c k ∩ T2D).Nonempty →
           (polyEdgeSeg2D polys₁ c k ∩ openSegment ℝ (projXY A) (projXY C)).Nonempty) ∧
        (∀ c₁ k₁ c₂ k₂ : ℕ,
           IsNonIncBgEdgeIdx polys₁ i L₁.length c₁ k₁ →
           IsNonIncBgEdgeIdx polys₁ i L₁.length c₂ k₂ →
           (c₁, k₁) ≠ (c₂, k₂) →
           Disjoint (polyEdgeSeg2D polys₁ c₁ k₁ ∩ T2D) (polyEdgeSeg2D polys₁ c₂ k₂ ∩ T2D))) ∨
       (∃ c₁ k₁ c₂ k₂ : ℕ,
          IsNonIncBgEdgeIdx polys₁ i L₁.length c₁ k₁ ∧
          IsNonIncBgEdgeIdx polys₁ i L₁.length c₂ k₂ ∧
          (c₁, k₁) ≠ (c₂, k₂) ∧
          (∃ x₁₂ ∈ triInt2D (projXY A, projXY B, projXY C),
            x₁₂ ∈ polyEdgeSeg2D polys₁ c₁ k₁ ∧ x₁₂ ∈ polyEdgeSeg2D polys₁ c₂ k₂) ∧
          (polyEdgeSeg2D polys₁ c₁ k₁ ∩ openSegment ℝ (projXY A) (projXY C)).Nonempty ∧
          (polyEdgeSeg2D polys₁ c₂ k₂ ∩ openSegment ℝ (projXY A) (projXY C)).Nonempty ∧
          (∀ c k : ℕ, IsNonIncBgEdgeIdx polys₁ i L₁.length c k →
            (c, k) ≠ (c₁, k₁) → (c, k) ≠ (c₂, k₂) →
            Disjoint (polyEdgeSeg2D polys₁ c k) T2D)))))


noncomputable def bary2DA (a b c p : ℝ × ℝ) : ℝ :=
  det2D (b - p) (c - p) / det2D (b - a) (c - a)


noncomputable def bary2DB (a b c p : ℝ × ℝ) : ℝ :=
  det2D (p - a) (c - a) / det2D (b - a) (c - a)


noncomputable def bary2DC (a b c p : ℝ × ℝ) : ℝ :=
  det2D (b - a) (p - a) / det2D (b - a) (c - a)


noncomputable def liftBary3D (A B C : R3) (p : ℝ × ℝ) : R3 :=
  let a := projXY A
  let b := projXY B
  let c := projXY C
  bary2DA a b c p • A + bary2DB a b c p • B + bary2DC a b c p • C


noncomputable def liftChainLink (polys₁ : List (List R3)) (i : Fin polys₁.length)
    (L₁ : List R3) (A B C : R3) (L₂ : List R3) (ch : List (ℝ × ℝ)) : List (List R3) :=
  polys₁.set i.val (L₁ ++ ch.map (liftBary3D A B C) ++ L₂)


def SegmentSimpleChain2D (ch : List (ℝ × ℝ)) : Prop :=
  2 ≤ ch.length ∧
  (∀ k : ℕ, ∀ hk : k + 1 < ch.length,
    ch[k]'(Nat.lt_of_succ_lt hk) ≠ ch[k + 1]'hk) ∧
  (∀ k j : ℕ, ∀ hk : k + 1 < ch.length, ∀ hj : j + 1 < ch.length,
    let sk := segment ℝ (ch[k]'(Nat.lt_of_succ_lt hk)) (ch[k + 1]'hk)
    let sj := segment ℝ (ch[j]'(Nat.lt_of_succ_lt hj)) (ch[j + 1]'hj)
    (k + 1 = j → sk ∩ sj = {ch[j]'(Nat.lt_of_succ_lt hj)}) ∧
    (k + 1 < j → Disjoint sk sj))


def Valid2DChain (a b c : ℝ × ℝ) (e₁ e₂ : (ℝ × ℝ) × (ℝ × ℝ))
    (ch : List (ℝ × ℝ)) : Prop :=
  let E₁ := segment ℝ e₁.1 e₁.2
  let E₂ := segment ℝ e₂.1 e₂.2
  SegmentSimpleChain2D ch ∧
  (∃ mid : List (ℝ × ℝ), ch = [a] ++ mid ++ [c] ∧
    ∀ v ∈ mid, (v = b ∨ v ∈ triInt2D (a, b, c)) ∧ v ∉ E₁ ∧ v ∉ E₂) ∧
  (∀ k : ℕ, ∀ hk : k + 1 < ch.length,
    let p := ch[k]'(Nat.lt_of_succ_lt hk)
    let q := ch[k + 1]'hk
    Disjoint (segment ℝ p q) (E₁ ∩ E₂) ∧
    ((segment ℝ p q ∩ E₁).Nonempty → det2D (q - p) (e₁.2 - e₁.1) ≠ 0) ∧
    ((segment ℝ p q ∩ E₂).Nonempty → det2D (q - p) (e₂.2 - e₂.1) ≠ 0))


def Valid2DSubTriStep (a b c : ℝ × ℝ) (e₁ e₂ : (ℝ × ℝ) × (ℝ × ℝ))
    (ch₁ ch₂ : List (ℝ × ℝ)) : Prop :=
  let E₁ := segment ℝ e₁.1 e₁.2
  let E₂ := segment ℝ e₂.1 e₂.2
  Valid2DChain a b c e₁ e₂ ch₁ ∧
  Valid2DChain a b c e₁ e₂ ch₂ ∧
  ∃ (pre suf : List (ℝ × ℝ)) (pA pB pC : ℝ × ℝ),
    let T' := triHull2D (pA, pB, pC)
    ch₁ = pre ++ [pA, pC] ++ suf ∧
    ch₂ = pre ++ [pA, pB, pC] ++ suf ∧
    det2D (pB - pA) (pC - pA) ≠ 0 ∧
    (∀ k : ℕ, ∀ hk : k + 1 < ch₁.length,
      let s := segment ℝ (ch₁[k]'(Nat.lt_of_succ_lt hk)) (ch₁[k + 1]'hk)
      (k + 1 = pre.length → s ∩ T' = {pA}) ∧
      (k = pre.length + 1 → s ∩ T' = {pC}) ∧
      (k + 1 < pre.length → Disjoint s T') ∧
      (pre.length + 1 < k → Disjoint s T')) ∧
    (((E₁ ∩ T').Nonempty → ¬ (E₂ ∩ T').Nonempty) ∨
     (((E₁ ∩ T').Nonempty → (E₁ ∩ openSegment ℝ pA pC).Nonempty) ∧
      ((E₂ ∩ T').Nonempty → (E₂ ∩ openSegment ℝ pA pC).Nonempty) ∧
      Disjoint (E₁ ∩ T') (E₂ ∩ T')) ∨
     ((∃ x₁₂ ∈ triInt2D (pA, pB, pC), x₁₂ ∈ E₁ ∧ x₁₂ ∈ E₂) ∧
      (E₁ ∩ openSegment ℝ pA pC).Nonempty ∧
      (E₂ ∩ openSegment ℝ pA pC).Nonempty))


def SymValid2DSubTriStep (a b c : ℝ × ℝ) (e₁ e₂ : (ℝ × ℝ) × (ℝ × ℝ))
    (ch₁ ch₂ : List (ℝ × ℝ)) : Prop :=
  Valid2DSubTriStep a b c e₁ e₂ ch₁ ch₂ ∨ Valid2DSubTriStep a b c e₁ e₂ ch₂ ch₁

def SubTriStep (X Y : List (List R3)) : Prop :=
  SymAtomicRegularStep X Y ∨ LocalSubTriExpand X Y ∨ LocalSubTriExpand Y X


def AllMidpointsCollinear (P : List R3) : Prop :=
  ∃ u v : ℝ × ℝ, u ≠ v ∧
    ∀ k < P.length,
      let a := projXY (P.getD k 0)
      let b := projXY (P.getD ((k + 1) % P.length) 0)
      det2D (v - u) (((a.1 + b.1) / 2, (a.2 + b.2) / 2) - u) = 0


noncomputable def baryCoordB (a b c p : ℝ × ℝ) : ℝ :=
  det2D (p - a) (c - a) / det2D (b - a) (c - a)


noncomputable def baryCoordC (a b c p : ℝ × ℝ) : ℝ :=
  det2D (b - a) (p - a) / det2D (b - a) (c - a)


noncomputable def baryCoordA (a b c p : ℝ × ℝ) : ℝ :=
  1 - baryCoordB a b c p - baryCoordC a b c p


noncomputable def gridPhi2D (K : ℕ) (a b c p : ℝ × ℝ) : ℝ :=
  (K : ℝ) * baryCoordB a b c p + 2 * (K : ℝ) * baryCoordC a b c p


noncomputable def liftTriPlane (A B C : R3) (p : ℝ × ℝ) : R3 :=
  baryCoordA (projXY A) (projXY B) (projXY C) p • A +
  baryCoordB (projXY A) (projXY B) (projXY C) p • B +
  baryCoordC (projXY A) (projXY B) (projXY C) p • C


def IsBgEdgeIdx (polys : List (List R3)) (i : Fin polys.length) (m c k : ℕ) : Prop :=
  c < polys.length ∧ k < (polys.getD c []).length ∧ (c, k) ≠ (i.val, m)


def IsBgVertOrB2D (polys₀ : List (List R3)) (bPt v : ℝ × ℝ) : Prop :=
  v = bPt ∨ ∃ c < polys₀.length, ∃ k < (polys₀.getD c []).length,
    v = projXY ((polys₀.getD c []).getD k 0)


def IsBgClearPt2D (polys₀ : List (List R3)) (i : Fin polys₀.length) (m : ℕ)
    (bPt q : ℝ × ℝ) : Prop :=
  ¬ IsBgVertOrB2D polys₀ bPt q ∧
  ∀ c k, IsBgEdgeIdx polys₀ i m c k →
    let P := polys₀.getD c []
    det2D (projXY (P.getD ((k + 1) % P.length) 0) - projXY (P.getD k 0))
          (q - projXY (P.getD k 0)) ≠ 0


def IsBgClearChord2D (polys₀ : List (List R3)) (i : Fin polys₀.length) (m : ℕ)
    (bPt q₁ q₂ : ℝ × ℝ) : Prop :=
  q₁ ≠ q₂ ∧
  (∀ v : ℝ × ℝ, IsBgVertOrB2D polys₀ bPt v → v ≠ q₁ → v ≠ q₂ →
    det2D (q₂ - q₁) (v - q₁) ≠ 0) ∧
  (∀ c k, IsBgEdgeIdx polys₀ i m c k →
    let P := polys₀.getD c []
    det2D (q₂ - q₁)
          (projXY (P.getD ((k + 1) % P.length) 0) - projXY (P.getD k 0)) ≠ 0) ∧
  (∀ c₁ k₁ c₂ k₂,
    IsBgEdgeIdx polys₀ i m c₁ k₁ → IsBgEdgeIdx polys₀ i m c₂ k₂ →
    (c₁, k₁) ≠ (c₂, k₂) →
    ∀ x : ℝ × ℝ, x ∈ polyEdgeSeg2D polys₀ c₁ k₁ → x ∈ polyEdgeSeg2D polys₀ c₂ k₂ →
      x ≠ q₁ → x ≠ q₂ → det2D (q₂ - q₁) (x - q₁) ≠ 0)


def LocalRadiusSpec (polys₀ : List (List R3)) (i : Fin polys₀.length) (m : ℕ)
    (bPt : ℝ × ℝ) (δ₀ : ℝ) : Prop :=
  0 < δ₀ ∧
  (∀ c₁ k₁ c₂ k₂ c₃ k₃,
    IsBgEdgeIdx polys₀ i m c₁ k₁ → IsBgEdgeIdx polys₀ i m c₂ k₂ →
    IsBgEdgeIdx polys₀ i m c₃ k₃ →
    (c₁, k₁) ≠ (c₂, k₂) → (c₁, k₁) ≠ (c₃, k₃) → (c₂, k₂) ≠ (c₃, k₃) →
    ∀ p₁ ∈ polyEdgeSeg2D polys₀ c₁ k₁,
    ∀ p₂ ∈ polyEdgeSeg2D polys₀ c₂ k₂,
    ∀ p₃ ∈ polyEdgeSeg2D polys₀ c₃ k₃,
      2 * δ₀ < ‖p₁ - p₂‖ + ‖p₂ - p₃‖) ∧
  (∀ v₁ v₂ : ℝ × ℝ,
    IsBgVertOrB2D polys₀ bPt v₁ → IsBgVertOrB2D polys₀ bPt v₂ → v₁ ≠ v₂ →
    2 * δ₀ < ‖v₁ - v₂‖) ∧
  (∀ c_v < polys₀.length, ∀ k_v < (polys₀.getD c_v []).length,
    2 * δ₀ < ‖projXY ((polys₀.getD c_v []).getD k_v 0) - bPt‖) ∧
  (∀ c_e k_e, IsBgEdgeIdx polys₀ i m c_e k_e →
    ∀ q ∈ polyEdgeSeg2D polys₀ c_e k_e, δ₀ < ‖q - bPt‖) ∧
  (∀ c_v < polys₀.length, ∀ k_v < (polys₀.getD c_v []).length,
    ∀ c_e k_e, IsBgEdgeIdx polys₀ i m c_e k_e →
      ¬ (c_v = c_e ∧ (k_v = k_e ∨ k_v = (k_e + 1) % (polys₀.getD c_e []).length)) →
      ∀ q ∈ polyEdgeSeg2D polys₀ c_e k_e,
        δ₀ < ‖q - projXY ((polys₀.getD c_v []).getD k_v 0)‖) ∧
  (∀ c < polys₀.length, c ≠ i.val →
    let Pc := polys₀.getD c []
    let q₀ := projXY (Pc.getD 0 0)
    let q₁ := projXY (Pc.getD 1 0)
    let q₂ := projXY (Pc.getD 2 0)
    2 * δ₀ < ‖((q₀.1 + q₁.1) / 2, (q₀.2 + q₁.2) / 2) -
              ((q₁.1 + q₂.1) / 2, (q₁.2 + q₂.2) / 2)‖)


def ValidSubTri3D (polys₀ : List (List R3)) (i : Fin polys₀.length) (m : ℕ)
    (bPt : ℝ × ℝ) (δ₀ : ℝ) (P_L P_M P_R : R3) : Prop :=
  det2XY P_L P_M P_R ≠ 0 ∧
  ‖projXY P_M - projXY P_L‖ ≤ δ₀ ∧
  ‖projXY P_R - projXY P_M‖ ≤ δ₀ ∧
  ‖projXY P_R - projXY P_L‖ ≤ δ₀ ∧
  IsBgClearChord2D polys₀ i m bPt (projXY P_L) (projXY P_M) ∧
  IsBgClearChord2D polys₀ i m bPt (projXY P_M) (projXY P_R) ∧
  IsBgClearChord2D polys₀ i m bPt (projXY P_L) (projXY P_R)


def ValidTriGrid3D (polys₀ : List (List R3)) (i : Fin polys₀.length) (M : List R3)
    (A B C : R3) (K : ℕ) (δ₀ : ℝ) (G : ℕ → ℕ → R3) : Prop :=
  3 ≤ K ∧
  G 0 0 = A ∧ G K 0 = B ∧ G 0 K = C ∧
  (∀ r c_idx : ℕ, r + c_idx ≤ K →
    G r c_idx ∈ convexHull ℝ ({A, B, C} : Set R3) ∧
    ((r, c_idx) ≠ (0, 0) → (r, c_idx) ≠ (K, 0) → (r, c_idx) ≠ (0, K) →
      IsBgClearPt2D polys₀ i M.length (projXY B) (projXY (G r c_idx))) ∧
    |gridPhi2D K (projXY A) (projXY B) (projXY C) (projXY (G r c_idx)) -
      ((r + 2 * c_idx : ℕ) : ℝ)| < 1 / 4) ∧
  (∀ r c_idx : ℕ, r + c_idx < K →
    ValidSubTri3D polys₀ i M.length (projXY B) δ₀
      (G r c_idx) (G (r + 1) c_idx) (G r (c_idx + 1))) ∧
  (∀ r c_idx : ℕ, 1 ≤ c_idx → r + c_idx < K →
    ValidSubTri3D polys₀ i M.length (projXY B) δ₀
      (G (r + 1) (c_idx - 1)) (G r c_idx) (G (r + 1) c_idx))

noncomputable def polyDiffCount (P Q : List R3) : ℕ :=
  ((List.range P.length).filter (fun k =>
    @decide (P.getD k 0 ≠ Q.getD k 0) (Classical.propDecidable _))).length


noncomputable def linkDiffCount (G H : List (List R3)) : ℕ :=
  ((List.range G.length).map (fun c => polyDiffCount (G.getD c []) (H.getD c []))).sum

def rotPoly (P : List R3) (k : ℕ) : List R3 :=
  P.drop k ++ P.take k


def rotLink (polys : List (List R3)) (rot : Fin polys.length → ℕ) : List (List R3) :=
  List.ofFn (fun c : Fin polys.length => rotPoly (polys[c.val]'c.isLt) (rot c))


noncomputable def polyEdgeMid2D (P : List R3) (k : ℕ) : ℝ × ℝ :=
  let a := projXY (P.getD k 0)
  let b := projXY (P.getD ((k + 1) % P.length) 0)
  ((a.1 + b.1) / 2, (a.2 + b.2) / 2)

def sliverStrip2D (u w v : ℝ × ℝ) (τ : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p ∈ triHull2D (u, w, v) ∧ baryCoordB u w v p ≤ τ}


def SliverStripClearSpec (polys : List (List R3)) (i : Fin polys.length)
    (L₁ : List R3) (U W V : R3) (K : ℕ)
    (τ_base M_slope : ℝ) (S_cross : Set ℝ) : Prop :=
  let u := projXY U
  let w := projXY W
  let v := projXY V
  let m_idx := L₁.length
  let Pi := polys[i.val]'i.isLt
  let u_prev := projXY (Pi.getD (m_idx - 1) 0)
  let v_next := projXY (Pi.getD ((m_idx + 2) % Pi.length) 0)
  0 < τ_base ∧
  0 < M_slope ∧
  S_cross.Finite ∧
  S_cross ⊆ Set.Ioo (0 : ℝ) 1 ∧
  (∀ c < polys.length, ∀ k < (polys.getD c []).length,
    (c, k) ≠ (i.val, m_idx) → (c, k) ≠ (i.val, m_idx + 1) →
    projXY ((polys.getD c []).getD k 0) ∉ sliverStrip2D u w v τ_base) ∧
  (u_prev ≠ u ∧
    ∀ p_b ∈ sliverStrip2D u w v τ_base,
      0 < baryCoordB u w v p_b →
      39 / (80 * (K : ℝ)) ≤ baryCoordC u w v p_b →
      segment ℝ u_prev u ∩ triHull2D (u, p_b, v) = {u}) ∧
  (∀ p_a ∈ sliverStrip2D u w v τ_base, ∀ p_b ∈ sliverStrip2D u w v τ_base,
    39 / (80 * (K : ℝ)) ≤ baryCoordC u w v p_a →
    39 / (80 * (K : ℝ)) ≤ baryCoordC u w v p_b →
    Disjoint (segment ℝ u_prev u) (triHull2D (p_a, p_b, v))) ∧
  (v_next ≠ v ∧
    ∀ p_a ∈ sliverStrip2D u w v τ_base, ∀ p_b ∈ sliverStrip2D u w v τ_base,
      0 < baryCoordB u w v p_b →
      39 / (80 * (K : ℝ)) ≤ baryCoordA u w v p_a →
      39 / (80 * (K : ℝ)) ≤ baryCoordA u w v p_b →
      segment ℝ v v_next ∩ triHull2D (p_a, p_b, v) = {v}) ∧
  (∀ c r : ℕ, IsNonIncBgEdgeIdx polys i m_idx c r →
    Disjoint (polyEdgeSeg2D polys c r) (sliverStrip2D u w v τ_base) ∨
    (∃ s_E ∈ S_cross, ∃ κ_E : ℝ,
      |κ_E| ≤ M_slope ∧
      (∀ x ∈ polyEdgeSeg2D polys c r ∩ sliverStrip2D u w v τ_base,
        baryCoordC u w v x = s_E + κ_E * baryCoordB u w v x) ∧
      (∀ y ∈ Set.Icc (0 : ℝ) τ_base,
        u + y • (w - u) + (s_E + κ_E * y) • (v - u) ∈ polyEdgeSeg2D polys c r))) ∧
  (∀ c₁ r₁ c₂ r₂ : ℕ,
    IsNonIncBgEdgeIdx polys i m_idx c₁ r₁ →
    IsNonIncBgEdgeIdx polys i m_idx c₂ r₂ →
    (c₁, r₁) ≠ (c₂, r₂) →
    Disjoint
      (polyEdgeSeg2D polys c₁ r₁ ∩ sliverStrip2D u w v τ_base)
      (polyEdgeSeg2D polys c₂ r₂ ∩ sliverStrip2D u w v τ_base))


noncomputable def sliverChainLink (polys : List (List R3)) (i : Fin polys.length)
    (L₁ L₂ : List R3) (V : R3) (pts : ℕ → R3) (m : ℕ) : List (List R3) :=
  polys.set i.val (L₁ ++ (List.range (m + 1)).map pts ++ [V] ++ L₂)


def ValidSliverPts (polys : List (List R3)) (i : Fin polys.length)
    (L₁ : List R3) (U W V : R3) (K : ℕ)
    (τ_base M_slope : ℝ) (S_cross : Set ℝ)
    (t : ℕ → ℝ) (μ η : ℝ) (pts : ℕ → R3) : Prop :=
  let u := projXY U
  let w := projXY W
  let v := projXY V
  let m_idx := L₁.length
  pts 0 = U ∧
  pts K = V ∧
  t 0 = 0 ∧
  t K = 1 ∧
  0 < μ ∧
  0 < η ∧
  2 * η ≤ τ_base ∧
  2 * η * M_slope < μ / 4 ∧
  (∀ s ∈ S_cross, ∀ k ≤ K, μ ≤ |s - t k|) ∧
  (∀ k : ℕ, k < K → t k < t (k + 1)) ∧
  (∀ k : ℕ, 1 ≤ k → k < K →
    pts k = liftTriPlane U W V (projXY (pts k)) ∧
    pts k ∈ convexHull ℝ ({U, W, V} : Set R3) ∧
    |baryCoordC u w v (projXY (pts k)) - t k| < min (1 / (80 * (K : ℝ))) (μ / 4) ∧
    |t k - (k : ℝ) / (K : ℝ)| < 1 / (80 * (K : ℝ)) ∧
    39 / (80 * (K : ℝ)) ≤ baryCoordC u w v (projXY (pts k)) ∧
    39 / (80 * (K : ℝ)) ≤ baryCoordA u w v (projXY (pts k)) ∧
    baryCoordB u w v (projXY (pts k)) ∈ Set.Ioo (0 : ℝ) η ∧
    IsBgClearPt2D polys i m_idx u (projXY (pts k))) ∧
  (∀ j : ℕ, j + 1 < K →
    baryCoordB u w v (projXY (pts j)) / (1 - baryCoordC u w v (projXY (pts j))) <
      baryCoordB u w v (projXY (pts (j + 1))) / (1 - baryCoordC u w v (projXY (pts (j + 1)))) ∧
    baryCoordB u w v (projXY (pts (j + 1))) / (1 - baryCoordC u w v (projXY (pts (j + 1)))) < η) ∧
  (∀ j₁ ≤ K, ∀ j₂ ≤ K,
    ((1 ≤ j₁ ∧ j₁ < K) ∨ (1 ≤ j₂ ∧ j₂ < K)) →
    projXY (pts j₁) ≠ projXY (pts j₂) →
    IsBgClearChord2D polys i m_idx u (projXY (pts j₁)) (projXY (pts j₂)))

def InPertBall (polys : List (List R3)) (r : ℝ) (polys' : List (List R3)) : Prop :=
  polys'.length = polys.length ∧
  (∀ c < polys.length, (polys'.getD c []).length = (polys.getD c []).length) ∧
  (∀ c < polys.length, ∀ k < (polys.getD c []).length,
    ‖(polys'.getD c []).getD k 0 - (polys.getD c []).getD k 0‖ < r)


noncomputable def pertPolyDiffCount (P Q : List R3) : ℕ :=
  ((List.range P.length).filter (fun k =>
    @decide (P.getD k 0 ≠ Q.getD k 0) (Classical.propDecidable _))).length


noncomputable def pertDiffCount (G H : List (List R3)) : ℕ :=
  ((List.range G.length).map (fun c => pertPolyDiffCount (G.getD c []) (H.getD c []))).sum


def RelRegularMask (polys : List (List R3)) (mask : ℕ → ℕ → Bool) : Prop :=
  (∀ i₁ : Fin polys.length, ∀ k₁ : Fin (polys[i₁.val]'i₁.isLt).length,
    mask i₁.val k₁.val = true →
    ∀ i₂ : Fin polys.length, ∀ k₂ : Fin (polys[i₂.val]'i₂.isLt).length,
      mask i₂.val k₂.val = true →
      projXY ((polys[i₁.val]'i₁.isLt)[k₁.val]'k₁.isLt) =
        projXY ((polys[i₂.val]'i₂.isLt)[k₂.val]'k₂.isLt) →
      i₁ = i₂ ∧ k₁.val = k₂.val) ∧
  (∀ i₁ : Fin polys.length, ∀ k₁ : Fin (polys[i₁.val]'i₁.isLt).length,
    mask i₁.val k₁.val = true →
    ∀ i₂ : Fin polys.length, ∀ k₂ : Fin (polys[i₂.val]'i₂.isLt).length,
      mask i₂.val k₂.val = true →
      mask i₂.val ((k₂.val + 1) % (polys[i₂.val]'i₂.isLt).length) = true →
      ∀ s₂ ∈ Set.Ico (k₂.val : ℝ) ((k₂.val : ℝ) + 1),
        projXY ((polys[i₁.val]'i₁.isLt)[k₁.val]'k₁.isLt) =
          projXY (plCurve (polys[i₂.val]'i₂.isLt) s₂) →
        i₁ = i₂ ∧ s₂ = (k₁.val : ℝ)) ∧
  (∀ i₁ i₂ : Fin polys.length,
    ∀ k₁ : Fin (polys[i₁.val]'i₁.isLt).length,
    ∀ k₂ : Fin (polys[i₂.val]'i₂.isLt).length,
    mask i₁.val k₁.val = true →
    mask i₁.val ((k₁.val + 1) % (polys[i₁.val]'i₁.isLt).length) = true →
    mask i₂.val k₂.val = true →
    mask i₂.val ((k₂.val + 1) % (polys[i₂.val]'i₂.isLt).length) = true →
    ∀ s₁ ∈ Set.Ioo (k₁.val : ℝ) ((k₁.val : ℝ) + 1),
    ∀ s₂ ∈ Set.Ioo (k₂.val : ℝ) ((k₂.val : ℝ) + 1),
      (i₁.val, s₁) ≠ (i₂.val, s₂) →
      projXY (plCurve (polys[i₁.val]'i₁.isLt) s₁) =
        projXY (plCurve (polys[i₂.val]'i₂.isLt) s₂) →
      let P₁ := polys[i₁.val]'i₁.isLt
      let P₂ := polys[i₂.val]'i₂.isLt
      let d₁ := projXY (P₁[(k₁.val + 1) % P₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₁.isLt))) -
                projXY (P₁[k₁.val]'k₁.isLt)
      let d₂ := projXY (P₂[(k₂.val + 1) % P₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₂.isLt))) -
                projXY (P₂[k₂.val]'k₂.isLt)
      d₁.1 * d₂.2 - d₁.2 * d₂.1 ≠ 0 ∧
      ∀ i₃ : Fin polys.length, ∀ k₃ : Fin (polys[i₃.val]'i₃.isLt).length,
        mask i₃.val k₃.val = true →
        mask i₃.val ((k₃.val + 1) % (polys[i₃.val]'i₃.isLt).length) = true →
        ∀ s₃ ∈ Set.Ico (k₃.val : ℝ) ((k₃.val : ℝ) + 1),
          projXY (plCurve (polys[i₃.val]'i₃.isLt) s₃) = projXY (plCurve P₁ s₁) →
          (i₃ = i₁ ∧ s₃ = s₁) ∨ (i₃ = i₂ ∧ s₃ = s₂))

def gridLinkAt (polys₀ : List (List R3)) (i : Fin polys₀.length) (M : List R3)
    (G : ℕ → ℕ → R3) (path : List (ℕ × ℕ)) : List (List R3) :=
  polys₀.set i.val (M ++ path.map (fun p => G p.1 p.2))


def ValidShellPath (polys₀ : List (List R3)) (i : Fin polys₀.length) (m K : ℕ)
    (bPt : ℝ × ℝ) (G : ℕ → ℕ → R3) (path : List (ℕ × ℕ)) : Prop :=
  2 ≤ path.length ∧
  path.getD 0 (0, 0) = (0, 0) ∧
  path.getD (path.length - 1) (0, 0) = (0, K) ∧
  (∀ p ∈ path, p.1 + p.2 ≤ K) ∧
  (∀ r : ℕ, r + 1 < path.length →
    let p := path.getD r (0, 0)
    let q := path.getD (r + 1) (0, 0)
    p.1 + 2 * p.2 < q.1 + 2 * q.2 ∧
    IsBgClearChord2D polys₀ i m bPt (projXY (G p.1 p.2)) (projXY (G q.1 q.2)))

noncomputable def extractFromCanCrossings (polys : List (List R3))
    (scs : List ℕ) (q : ℕ) (can : List RawPolyCrossing) : CheckerboardLink :=
  let n := can.length
  let freeComps := (List.range polys.length).filter (fun c =>
    (compCrossingEvents can c).isEmpty)
  let freeRightColor := freeComps.map (fun c => FreeEdge0RightGerm polys c)
  let freeSurfComp := freeComps.map (fun c => scs.getD c 0)
  let allDirArcs : List (ℕ × ℕ × ℕ) := (List.range polys.length).flatMap (fun c =>
    let evs := compCrossingEvents can c
    if evs.isEmpty then []
    else
      (List.range evs.length).map (fun idx =>
        let evOut := evs.getD idx (0, 0, 0, 0)
        let evIn := evs.getD ((idx + 1) % evs.length) (0, 0, 0, 0)
        (4 * evOut.2.1 + evOut.2.2.2, 4 * evIn.2.1 + evIn.2.2.1, scs.getD c 0)))
  let portArc := fun (p : ℕ) =>
    match (List.range allDirArcs.length).find? (fun k =>
      let e := allDirArcs.getD k (0, 0, 0)
      (e.1 == p) || (e.2.1 == p)) with
    | some k => k + 1
    | none => 0
  let portSurf := fun (p : ℕ) =>
    match allDirArcs.find? (fun e => (e.1 == p) || (e.2.1 == p)) with
    | some e => e.2.2
    | none => 0
  let crossings : PlanarDiagram := (List.range n).map (fun r =>
    let isPos := match can[r]? with | some cr => cr.isPos | none => true
    (portArc (4 * r), portArc (4 * r + 1), portArc (4 * r + 2), portArc (4 * r + 3), isPos))
  let portSurfComp := (List.range (4 * n)).map portSurf
  let cornerColor := can.flatMap (CrossingCornerBlock polys)
  { crossings := crossings
    numFree := freeComps.length
    cornerColor := cornerColor
    freeRightColor := freeRightColor
    numSecondComps := q
    portSurfComp := portSurfComp
    freeSurfComp := freeSurfComp }


def r3ItemPortTriple (extPos : List Bool) (posTM posTB posMB fT fM fB : Bool) :
    R3CompItem → ℕ × ℕ × ℕ
  | .ext r false => (r, 0, 2)
  | .ext r true =>
      let b := extPos.getD r true
      (r, if b then 3 else 1, if b then 1 else 3)
  | .loc .T isSec =>
      let eTM := (extPos.length, if posTM then 3 else 1, if posTM then 1 else 3)
      let eTB := (extPos.length + 1, if posTB then 3 else 1, if posTB then 1 else 3)
      let (fst, snd) := if fT then (eTM, eTB) else (eTB, eTM)
      if isSec then snd else fst
  | .loc .M isSec =>
      let eTM := (extPos.length, 0, 2)
      let eMB := (extPos.length + 2, if posMB then 3 else 1, if posMB then 1 else 3)
      let (fst, snd) := if fM then (eTM, eMB) else (eMB, eTM)
      if isSec then snd else fst
  | .loc .B isSec =>
      let eTB := (extPos.length + 1, 0, 2)
      let eMB := (extPos.length + 2, 0, 2)
      let (fst, snd) := if fB then (eTB, eMB) else (eMB, eTB)
      if isSec then snd else fst


def r3BuildCrossingsAndSurf (scs : List ℕ) (allPos : List Bool)
    (evTriples : List (List (ℕ × ℕ × ℕ))) : PlanarDiagram × List ℕ :=
  let n := allPos.length
  let allDirArcs : List (ℕ × ℕ × ℕ) := (List.range evTriples.length).flatMap (fun c =>
    let evs := evTriples.getD c []
    if evs.isEmpty then []
    else
      (List.range evs.length).map (fun idx =>
        let evOut := evs.getD idx (0, 0, 0)
        let evIn := evs.getD ((idx + 1) % evs.length) (0, 0, 0)
        (4 * evOut.1 + evOut.2.2, 4 * evIn.1 + evIn.2.1, scs.getD c 0)))
  let portArc := fun (p : ℕ) =>
    match (List.range allDirArcs.length).find? (fun k =>
      let e := allDirArcs.getD k (0, 0, 0)
      (e.1 == p) || (e.2.1 == p)) with
    | some k => k + 1
    | none => 0
  let portSurf := fun (p : ℕ) =>
    match allDirArcs.find? (fun e => (e.1 == p) || (e.2.1 == p)) with
    | some e => e.2.2
    | none => 0
  let crossings : PlanarDiagram := (List.range n).map (fun r =>
    (portArc (4 * r), portArc (4 * r + 1), portArc (4 * r + 2), portArc (4 * r + 3),
      allPos.getD r true))
  let portSurfComp := (List.range (4 * n)).map portSurf
  (crossings, portSurfComp)


def R3ItemTableSpec (extComps : List (ℕ × ℕ)) (extPos : List Bool)
    (cT cM cB : ℕ) (itemsList : List (List R3CompItem)) : Prop :=
  extComps.length = extPos.length ∧
  (∀ pair ∈ extComps, pair.1 < itemsList.length ∧ pair.2 < itemsList.length) ∧
  cT < itemsList.length ∧ cM < itemsList.length ∧ cB < itemsList.length ∧
  (∀ c < itemsList.length,
    let rawExt := (List.range extComps.length).flatMap (fun r =>
      let pair := extComps.getD r (0, 0)
      (if pair.1 == c then [R3CompItem.ext r false] else []) ++
      (if pair.2 == c then [R3CompItem.ext r true] else []))
    let rawLoc :=
      (if cT == c then [R3CompItem.loc .T false, R3CompItem.loc .T true] else []) ++
      (if cM == c then [R3CompItem.loc .M false, R3CompItem.loc .M true] else []) ++
      (if cB == c then [R3CompItem.loc .B false, R3CompItem.loc .B true] else [])
    (itemsList.getD c []).Perm (rawExt ++ rawLoc)) ∧
  (∀ X : R3StrandId,
    let cX := match X with | .T => cT | .M => cM | .B => cB
    ∃ idx : ℕ, ∃ h1 : idx + 1 < (itemsList.getD cX []).length,
      (itemsList.getD cX [])[idx]'(Nat.lt_of_succ_lt h1) = R3CompItem.loc X false ∧
      (itemsList.getD cX [])[idx + 1]'h1 = R3CompItem.loc X true)

def IsR1SubbranchPrev (polys₁ : List (List R3)) (i : Fin polys₁.length)
    (m : ℕ) (A B C : R3) : Prop :=
  let T2D := triHull2D (projXY A, projXY B, projXY C)
  polyEdgeSeg2D polys₁ i.val (m + 1) ∩ T2D = {projXY C} ∧
  projXY ((polys₁[i.val]'i.isLt).getD (m - 1) 0) ∉ T2D ∧
  (polyEdgeSeg2D polys₁ i.val (m - 1) ∩ openSegment ℝ (projXY B) (projXY C)).Nonempty


def IsR1SubbranchNext (polys₁ : List (List R3)) (i : Fin polys₁.length)
    (m : ℕ) (A B C : R3) : Prop :=
  let T2D := triHull2D (projXY A, projXY B, projXY C)
  polyEdgeSeg2D polys₁ i.val (m - 1) ∩ T2D = {projXY A} ∧
  projXY ((polys₁[i.val]'i.isLt).getD
    ((m + 2) % (polys₁[i.val]'i.isLt).length) 0) ∉ T2D ∧
  (polyEdgeSeg2D polys₁ i.val (m + 1) ∩ openSegment ℝ (projXY A) (projXY B)).Nonempty


def R1TwistCrossingSpec (polys₁ polys₂ : List (List R3))
    (i : Fin polys₁.length) (m : ℕ) (A B C : R3) : Prop :=
  let T2D := triHull2D (projXY A, projXY B, projXY C)
  (∀ cr₁ ∈ rawPolyCrossings polys₁, cr₁.pt ∉ T2D) ∧
  ∃ cr_new ∈ rawPolyCrossings polys₂,
    cr_new.pt ∈ T2D ∧
    (∀ cr₂ ∈ rawPolyCrossings polys₂, cr₂.pt ∈ T2D → cr₂ = cr_new) ∧
    cr_new.cU = i.val ∧
    cr_new.cO = i.val ∧
    cr_new.kU ≠ cr_new.kO ∧
    let tU := (cr_new.kU : ℝ) + cr_new.sU
    let tO := (cr_new.kO : ℝ) + cr_new.sO
    (∀ cr₁ ∈ rawPolyCrossings polys₁,
      (cr₁.cU = i.val →
        (cr₁.kU < m → (cr₁.kU : ℝ) + cr₁.sU < min tU tO) ∧
        (m < cr₁.kU → max tU tO < ((cr₁.kU + 1 : ℕ) : ℝ) + cr₁.sU)) ∧
      (cr₁.cO = i.val →
        (cr₁.kO < m → (cr₁.kO : ℝ) + cr₁.sO < min tU tO) ∧
        (m < cr₁.kO → max tU tO < ((cr₁.kO + 1 : ℕ) : ℝ) + cr₁.sO)))

def r2EventPortPair (rMap : ℕ → ℕ) (ev : ℝ × ℕ × ℕ × ℕ) : ℕ × ℕ :=
  (4 * rMap ev.2.1 + ev.2.2.1, 4 * rMap ev.2.1 + ev.2.2.2)


def IsCyclicPortRot (xs ys : List (ℕ × ℕ)) : Prop :=
  ∃ u v : List (ℕ × ℕ), xs = u ++ v ∧ ys = v ++ u


def R2BigonEventSync (polys_s polys_b : List (List R3)) : Prop :=
  let crs_s := rawPolyCrossings polys_s
  let n := crs_s.length
  let crs_b := rawPolyCrossings polys_b
  1 ≤ polys_s.length ∧
  polys_b.length = polys_s.length ∧
  RegularCrossingCatalog polys_s ∧
  RegularCrossingCatalog polys_b ∧
  (∀ c < polys_s.length, FreeEdge0RightGerm polys_b c = FreeEdge0RightGerm polys_s c) ∧
  ∃ (h_cr : crs_b.length = n + 2)
    (σ_cr : Equiv.Perm (Fin crs_b.length))
    (cO cU : ℕ)
    (oPosFirst uPosFirst : Bool),
    cO < polys_s.length ∧
    cU < polys_s.length ∧
    (∀ r : Fin n,
      let idx_b := σ_cr ⟨r.val, Nat.lt_of_lt_of_eq (Nat.lt_add_right 2 r.isLt) h_cr.symm⟩
      let cr_s := crs_s[r.val]'r.isLt
      let cr_b := crs_b[idx_b.val]'idx_b.isLt
      cr_b.isPos = cr_s.isPos ∧
      cr_b.cU = cr_s.cU ∧
      cr_b.cO = cr_s.cO ∧
      CrossingCornerBlock polys_b cr_b = CrossingCornerBlock polys_s cr_s) ∧
    (let idx_pos := σ_cr ⟨n, Nat.lt_of_lt_of_eq (Nat.lt_add_of_pos_right Nat.zero_lt_two) h_cr.symm⟩
     let cr_pos := crs_b[idx_pos.val]'idx_pos.isLt
     cr_pos.isPos = true ∧ cr_pos.cU = cU ∧ cr_pos.cO = cO) ∧
    (let idx_neg := σ_cr ⟨n + 1, Nat.lt_of_lt_of_eq (Nat.lt_succ_self (n + 1)) h_cr.symm⟩
     let cr_neg := crs_b[idx_neg.val]'idx_neg.isLt
     cr_neg.isPos = false ∧ cr_neg.cU = cU ∧ cr_neg.cO = cO) ∧
    (let rMap : ℕ → ℕ := fun r =>
       if hr : r < crs_b.length then (σ_cr.symm ⟨r, hr⟩).val else r
     let ports_s : ℕ → List (ℕ × ℕ) := fun c =>
       (compCrossingEvents crs_s c).map (r2EventPortPair id)
     let ports_b : ℕ → List (ℕ × ℕ) := fun c =>
       (compCrossingEvents crs_b c).map (r2EventPortPair rMap)
     let pO := bigonPortO n oPosFirst
     let pU := bigonPortU n uPosFirst
     let passO : List (ℕ × ℕ) := [(pO.1, pO.2.1), (pO.2.2.1, pO.2.2.2)]
     let passU : List (ℕ × ℕ) := [(pU.1, pU.2.1), (pU.2.2.1, pU.2.2.2)]
     (∀ c < polys_s.length, c ≠ cO → c ≠ cU → ports_b c = ports_s c) ∧
     ((cO ≠ cU ∧
       (∃ A B : List (ℕ × ℕ), ports_s cO = A ++ B ∧ IsCyclicPortRot (A ++ passO ++ B) (ports_b cO)) ∧
       (∃ A B : List (ℕ × ℕ), ports_s cU = A ++ B ∧ IsCyclicPortRot (A ++ passU ++ B) (ports_b cU))) ∨
      (cO = cU ∧
       ∃ A B C : List (ℕ × ℕ), ports_s cO = A ++ B ++ C ∧
         (IsCyclicPortRot (A ++ passO ++ B ++ passU ++ C) (ports_b cO) ∨
          IsCyclicPortRot (A ++ passU ++ B ++ passO ++ C) (ports_b cO)))))


noncomputable def r2TriBary (a b c x : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let D := det2D (b.1 - a.1, b.2 - a.2) (c.1 - a.1, c.2 - a.2)
  let β := det2D (x.1 - a.1, x.2 - a.2) (c.1 - a.1, c.2 - a.2) / D
  let γ := det2D (b.1 - a.1, b.2 - a.2) (x.1 - a.1, x.2 - a.2) / D
  (1 - β - γ, β, γ)


noncomputable def r2TriHeightGap (A B C X : R3) : ℝ :=
  let w := r2TriBary (projXY A) (projXY B) (projXY C) (projXY X)
  projZ X - (w.1 * projZ A + w.2.1 * projZ B + w.2.2 * projZ C)


def IsR2TriChordGeom (polys₁ : List (List R3)) (i : Fin polys₁.length)
    (L₁ : List R3) (A B C : R3) (c₀ k₀ : ℕ) : Prop :=
  let T2D := triHull2D (projXY A, projXY B, projXY C)
  let P₀ := polys₁.getD c₀ []
  polyEdgeSeg2D polys₁ i.val (L₁.length - 1) ∩ T2D = {projXY A} ∧
  polyEdgeSeg2D polys₁ i.val (L₁.length + 1) ∩ T2D = {projXY C} ∧
  IsNonIncBgEdgeIdx polys₁ i L₁.length c₀ k₀ ∧
  projXY (P₀.getD k₀ 0) ∉ T2D ∧
  projXY (P₀.getD ((k₀ + 1) % P₀.length) 0) ∉ T2D ∧
  Disjoint (polyEdgeSeg2D polys₁ c₀ k₀) (segment ℝ (projXY A) (projXY C)) ∧
  (polyEdgeSeg2D polys₁ c₀ k₀ ∩ openSegment ℝ (projXY A) (projXY B)).Nonempty ∧
  (polyEdgeSeg2D polys₁ c₀ k₀ ∩ openSegment ℝ (projXY B) (projXY C)).Nonempty ∧
  (∀ c k, IsNonIncBgEdgeIdx polys₁ i L₁.length c k → (c, k) ≠ (c₀, k₀) →
    Disjoint (polyEdgeSeg2D polys₁ c k) T2D)


def IsR2TriCornerBase (polys₁ : List (List R3)) (i : Fin polys₁.length)
    (L₁ : List R3) (A B C : R3) (c_v k_v : ℕ) : Prop :=
  let T2D := triHull2D (projXY A, projXY B, projXY C)
  let Pv := polys₁.getD c_v []
  let k_in := (k_v + Pv.length - 1) % Pv.length
  polyEdgeSeg2D polys₁ i.val (L₁.length - 1) ∩ T2D = {projXY A} ∧
  polyEdgeSeg2D polys₁ i.val (L₁.length + 1) ∩ T2D = {projXY C} ∧
  c_v < polys₁.length ∧ k_v < Pv.length ∧
  projXY (Pv.getD k_v 0) ∈ triInt2D (projXY A, projXY B, projXY C) ∧
  IsNonIncBgEdgeIdx polys₁ i L₁.length c_v k_in ∧
  IsNonIncBgEdgeIdx polys₁ i L₁.length c_v k_v ∧
  projXY (Pv.getD k_in 0) ∉ T2D ∧
  projXY (Pv.getD ((k_v + 1) % Pv.length) 0) ∉ T2D ∧
  (∀ c k, IsNonIncBgEdgeIdx polys₁ i L₁.length c k →
    (c, k) ≠ (c_v, k_in) → (c, k) ≠ (c_v, k_v) →
    Disjoint (polyEdgeSeg2D polys₁ c k) T2D)

def PreservingCornerCatalogSync (polys₁ polys₂ : List (List R3))
    (i : Fin polys₁.length) (L₁ : List R3) (_A _B _C : R3) : Prop :=
  let crs₁ := rawPolyCrossings polys₁
  let crs₂ := rawPolyCrossings polys₂
  let m := L₁.length
  ∃ (c_v k_v : ℕ) (branch1 : Bool) (s_in s_out u₁ u₂ : ℝ) (k_tri₂ : ℕ)
    (h_cr : crs₂.length = crs₁.length) (σ_cr : Equiv.Perm (Fin crs₁.length))
    (r_loc₁ : Fin crs₁.length) (r_loc₂ : Fin crs₂.length),
    let Pv₁ := polys₁.getD c_v []
    let Pv₂ := polys₂.getD c_v []
    let N₁ := Pv₁.length
    let N₂ := Pv₂.length
    let k_in := (k_v + N₁ - 1) % N₁
    let k_in' := shiftTriEdge i.val m c_v k_in
    let k_v' := shiftTriEdge i.val m c_v k_v
    let P_in := Pv₁.getD k_in 0
    let V := Pv₁.getD k_v 0
    let P_out := Pv₁.getD ((k_v + 1) % N₁) 0
    let k_cor₁ := if branch1 then k_in else k_v
    let s_cor₁ := if branch1 then s_in else s_out
    let k_cor₂ := if branch1 then k_v' else k_in'
    let s_cor₂ := if branch1 then s_out else s_in
    let cr_loc₁ := crs₁[r_loc₁.val]'r_loc₁.isLt
    let cr_loc₂ := crs₂[r_loc₂.val]'r_loc₂.isLt
    c_v < polys₁.length ∧ 3 ≤ N₁ ∧ k_v < N₁ ∧
    IsNonIncBgEdgeIdx polys₁ i m c_v k_in ∧
    IsNonIncBgEdgeIdx polys₁ i m c_v k_v ∧
    N₂ = (if c_v = i.val then N₁ + 1 else N₁) ∧
    (c_v = i.val → m + 2 ≤ N₁) ∧
    k_in' < N₂ ∧ k_v' < N₂ ∧ (k_in' + 1) % N₂ = k_v' ∧
    Pv₂.getD k_in' 0 = P_in ∧
    Pv₂.getD k_v' 0 = V ∧
    Pv₂.getD ((k_v' + 1) % N₂) 0 = P_out ∧
    0 < s_in ∧ s_in < 1 ∧ 0 < s_out ∧ s_out < 1 ∧
    0 < u₁ ∧ u₁ < 1 ∧ 0 < u₂ ∧ u₂ < 1 ∧
    (k_tri₂ = m ∨ k_tri₂ = m + 1) ∧
    (∀ α ∈ Set.Ioo (0 : ℝ) s_in,
      let x := (1 - α) • projXY P_in + α • projXY V
      let d_in := projXY V - projXY P_in
      rayGermColor polys₂ x (d_in.2, -d_in.1) = rayGermColor polys₁ x (d_in.2, -d_in.1)) ∧
    σ_cr ⟨r_loc₂.val, Nat.lt_of_lt_of_eq r_loc₂.isLt h_cr⟩ = r_loc₁ ∧
    cr_loc₂.isPos = cr_loc₁.isPos ∧
    (((cr_loc₁.cU, cr_loc₁.kU, cr_loc₁.sU) = (c_v, k_cor₁, s_cor₁) ∧
      (cr_loc₁.cO, cr_loc₁.kO, cr_loc₁.sO) = (i.val, m, u₁) ∧
      (cr_loc₂.cU, cr_loc₂.kU, cr_loc₂.sU) = (c_v, k_cor₂, s_cor₂) ∧
      (cr_loc₂.cO, cr_loc₂.kO, cr_loc₂.sO) = (i.val, k_tri₂, u₂)) ∨
     ((cr_loc₁.cU, cr_loc₁.kU, cr_loc₁.sU) = (i.val, m, u₁) ∧
      (cr_loc₁.cO, cr_loc₁.kO, cr_loc₁.sO) = (c_v, k_cor₁, s_cor₁) ∧
      (cr_loc₂.cU, cr_loc₂.kU, cr_loc₂.sU) = (i.val, k_tri₂, u₂) ∧
      (cr_loc₂.cO, cr_loc₂.kO, cr_loc₂.sO) = (c_v, k_cor₂, s_cor₂))) ∧
    (∀ r₂ : Fin crs₁.length, r₂.val ≠ r_loc₂.val →
      let cr₂ := crs₂[r₂.val]'(Nat.lt_of_lt_of_eq r₂.isLt h_cr.symm)
      let cr₁ := crs₁[(σ_cr r₂).val]'(σ_cr r₂).isLt
      (cr₁.cU, cr₁.kU) ≠ (i.val, m) ∧ (cr₁.cO, cr₁.kO) ≠ (i.val, m) ∧
      cr₂ = { cr₁ with kU := shiftTriEdge i.val m cr₁.cU cr₁.kU,
                       kO := shiftTriEdge i.val m cr₁.cO cr₁.kO } ∧
      CrossingCornerBlock polys₂ cr₂ = CrossingCornerBlock polys₁ cr₁ ∧
      (cr₁.cU = c_v ∧ cr₁.kU = k_in → cr₁.sU < s_in) ∧
      (cr₁.cO = c_v ∧ cr₁.kO = k_in → cr₁.sO < s_in) ∧
      (cr₁.cU = c_v ∧ cr₁.kU = k_v → s_out < cr₁.sU) ∧
      (cr₁.cO = c_v ∧ cr₁.kO = k_v → s_out < cr₁.sO))

def IsTriChordLocalPair (polys₁ : List (List R3)) (i : Fin polys₁.length) (m : ℕ)
    (T2D : Set (ℝ × ℝ)) (cr₁ cr₂ : RawPolyCrossing) : Prop :=
  cr₁.pt ∈ T2D ∧
  cr₂.pt ∈ T2D ∧
  cr₂.isPos = cr₁.isPos ∧
  (((cr₁.cU, cr₁.kU) = (i.val, m) ∧
    IsNonIncBgEdgeIdx polys₁ i m cr₁.cO cr₁.kO ∧
    cr₂.cU = i.val ∧ (cr₂.kU = m ∨ cr₂.kU = m + 1) ∧
    (cr₂.cO, cr₂.kO) = (cr₁.cO, shiftTriEdge i.val m cr₁.cO cr₁.kO) ∧
    let P := polys₁.getD cr₁.cO []
    let p₀ := projXY (P.getD cr₁.kO 0)
    let p₁ := projXY (P.getD ((cr₁.kO + 1) % P.length) 0)
    ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (1 - s) • p₀ + s • p₁ ∈ T2D ↔ s ∈ Set.Icc (min cr₁.sO cr₂.sO) (max cr₁.sO cr₂.sO)) ∨
   (IsNonIncBgEdgeIdx polys₁ i m cr₁.cU cr₁.kU ∧
    (cr₁.cO, cr₁.kO) = (i.val, m) ∧
    (cr₂.cU, cr₂.kU) = (cr₁.cU, shiftTriEdge i.val m cr₁.cU cr₁.kU) ∧
    cr₂.cO = i.val ∧ (cr₂.kO = m ∨ cr₂.kO = m + 1) ∧
    let P := polys₁.getD cr₁.cU []
    let p₀ := projXY (P.getD cr₁.kU 0)
    let p₁ := projXY (P.getD ((cr₁.kU + 1) % P.length) 0)
    ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (1 - s) • p₀ + s • p₁ ∈ T2D ↔ s ∈ Set.Icc (min cr₁.sU cr₂.sU) (max cr₁.sU cr₂.sU)))


noncomputable def triChordParam1 (i_val m : ℕ) (cr₁ : RawPolyCrossing) : ℝ :=
  if (cr₁.cU, cr₁.kU) = (i_val, m) then (m : ℝ) + cr₁.sU
  else (m : ℝ) + cr₁.sO


noncomputable def triChordParam2 (i_val m : ℕ) (cr₂ : RawPolyCrossing) : ℝ :=
  if cr₂.cU = i_val ∧ (cr₂.kU = m ∨ cr₂.kU = m + 1) then (cr₂.kU : ℝ) + cr₂.sU
  else (cr₂.kO : ℝ) + cr₂.sO


def PreservingChordsLocalSpec (polys₁ polys₂ : List (List R3))
    (i : Fin polys₁.length) (L₁ : List R3) (A B C : R3) : Prop :=
  let m := L₁.length
  let T2D := triHull2D (projXY A, projXY B, projXY C)
  let crs₁ := rawPolyCrossings polys₁
  let crs₂ := rawPolyCrossings polys₂
  (∀ cr₁ ∈ crs₁, cr₁.pt ∈ T2D →
    ∃ cr₂ ∈ crs₂, IsTriChordLocalPair polys₁ i m T2D cr₁ cr₂) ∧
  (∀ cr₂ ∈ crs₂, cr₂.pt ∈ T2D →
    ∃ cr₁ ∈ crs₁, IsTriChordLocalPair polys₁ i m T2D cr₁ cr₂) ∧
  (∀ cr₁ ∈ crs₁, ∀ cr₁' ∈ crs₁, cr₁.pt ∈ T2D → cr₁'.pt ∈ T2D →
    ∀ c k, IsNonIncBgEdgeIdx polys₁ i m c k →
      ((cr₁.cU, cr₁.kU) = (c, k) ∨ (cr₁.cO, cr₁.kO) = (c, k)) →
      ((cr₁'.cU, cr₁'.kU) = (c, k) ∨ (cr₁'.cO, cr₁'.kO) = (c, k)) →
      cr₁ = cr₁') ∧
  (∀ cr₂ ∈ crs₂, ∀ cr₂' ∈ crs₂, cr₂.pt ∈ T2D → cr₂'.pt ∈ T2D →
    ∀ c k, IsNonIncBgEdgeIdx polys₁ i m c k →
      let k' := shiftTriEdge i.val m c k
      ((cr₂.cU, cr₂.kU) = (c, k') ∨ (cr₂.cO, cr₂.kO) = (c, k')) →
      ((cr₂'.cU, cr₂'.kU) = (c, k') ∨ (cr₂'.cO, cr₂'.kO) = (c, k')) →
      cr₂ = cr₂') ∧
  (∀ cr₁ ∈ crs₁, ∀ cr₂ ∈ crs₂, ∀ cr₁' ∈ crs₁, ∀ cr₂' ∈ crs₂,
    IsTriChordLocalPair polys₁ i m T2D cr₁ cr₂ →
    IsTriChordLocalPair polys₁ i m T2D cr₁' cr₂' →
    triChordParam1 i.val m cr₁ < triChordParam1 i.val m cr₁' →
    triChordParam2 i.val m cr₂ < triChordParam2 i.val m cr₂')

noncomputable def c2AssembleLink (X : ℕ → R3 × ℝ)
    (R_mid : List (ℕ × ℕ)) (e_in e_out : ℕ × ℕ) (extCycs : List (List (ℕ × ℕ)))
    (t : ℝ) (qs : List R3) : List (List R3) :=
  ((R_mid.map (plLevelPt X t)) ++ [plLevelPt X t e_in] ++ qs ++ [plLevelPt X t e_out]) ::
    extCycs.map (fun cyc => cyc.map (plLevelPt X t))

def triMemStar (R a b c : ℕ) : Prop :=
  (a, b, c) ∈ hexPolarTriangles R ∨
  (b, c, a) ∈ hexPolarTriangles R ∨
  (c, a, b) ∈ hexPolarTriangles R


noncomputable def legCurlGadget (P_lo P_hi : R3) (δ : ℝ) : List R3 :=
  let dx := (projXY P_hi).1 - (projXY P_lo).1
  let dy := (projXY P_hi).2 - (projXY P_lo).2
  let mid := fun u : ℝ => ((1 - u) / 2) • P_lo + ((1 + u) / 2) • P_hi
  let e_n := BraidClosure.mkR3 (-dy) dx 0
  let e_z := BraidClosure.mkR3 0 0 1
  [P_lo,
   mid (-2 * δ) - δ • e_z,
   mid δ + δ • e_n - δ • e_z,
   mid 0 + (2 * δ) • e_n,
   mid (-δ) + δ • e_n + δ • e_z,
   mid (2 * δ) + δ • e_z,
   P_hi]


def LegCurlGadgetSpec : Prop :=
  ∀ (P_lo P_hi : R3) (δ : ℝ),
    projXY P_hi ≠ projXY P_lo →
    δ ∈ Set.Ioo (0 : ℝ) (1 / 8) →
    let G := legCurlGadget P_lo P_hi δ
    let d_xy := projXY P_hi - projXY P_lo
    let mid_xy := (1 / 2 : ℝ) • projXY P_lo + (1 / 2 : ℝ) • projXY P_hi
    let cr_pt := (mid_xy.1 - (2 * δ / 3) * d_xy.2, mid_xy.2 + (2 * δ / 3) * d_xy.1)
    G.length = 7 ∧
    G.getD 0 0 = P_lo ∧
    G.getD 6 0 = P_hi ∧
    projXY (G.getD 1 0) = ((1 + 2 * δ) / 2) • projXY P_lo + ((1 - 2 * δ) / 2) • projXY P_hi ∧
    projXY (G.getD 5 0) = ((1 - 2 * δ) / 2) • projXY P_lo + ((1 + 2 * δ) / 2) • projXY P_hi ∧
    (∀ m : ℕ, 1 ≤ m → m ≤ 5 →
      dist (projXY (G.getD m 0)) mid_xy ≤ 3 * δ * dist (projXY P_hi) (projXY P_lo) ∧
      ‖G.getD m 0 - ((1 / 2 : ℝ) • P_lo + (1 / 2 : ℝ) • P_hi)‖ ≤
        3 * δ * (‖P_hi - P_lo‖ + 1)) ∧
    (∀ m₁ < 7, ∀ m₂ < 7, projXY (G.getD m₁ 0) = projXY (G.getD m₂ 0) → m₁ = m₂) ∧
    (∀ m < 7, ∀ k < 6, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      projXY (G.getD m 0) = (1 - s) • projXY (G.getD k 0) + s • projXY (G.getD (k + 1) 0) →
      (m = k ∧ s = 0) ∨ (m = k + 1 ∧ s = 1)) ∧
    (∀ k₁ < 6, ∀ k₂ < 6, ∀ s₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ s₂ ∈ Set.Ioo (0 : ℝ) 1,
      (k₁, s₁) ≠ (k₂, s₂) →
      (1 - s₁) • projXY (G.getD k₁ 0) + s₁ • projXY (G.getD (k₁ + 1) 0) =
        (1 - s₂) • projXY (G.getD k₂ 0) + s₂ • projXY (G.getD (k₂ + 1) 0) →
      (k₁ = 1 ∧ k₂ = 4 ∧ s₁ = 2 / 3 ∧ s₂ = 1 / 3) ∨
      (k₁ = 4 ∧ k₂ = 1 ∧ s₁ = 1 / 3 ∧ s₂ = 2 / 3)) ∧
    (∀ (polys : List (List R3)) (c off : ℕ),
      c < polys.length →
      off + 6 < (polys.getD c []).length →
      (∀ m < 7, (polys.getD c []).getD (off + m) 0 = G.getD m 0) →
      (∀ kU < 6, ∀ kO < 6, (kU, kO) ≠ (1, 4) →
        edgePairCrossingOpt polys c (off + kU) c (off + kO) = none) ∧
      (∃ cr : RawPolyCrossing,
        edgePairCrossingOpt polys c (off + 1) c (off + 4) = some cr ∧
        cr.sU = 2 / 3 ∧ cr.sO = 1 / 3 ∧ cr.isPos = true ∧ cr.pt = cr_pt)) ∧
    (∀ (polys : List (List R3)) (i : Fin polys.length) (L₁ L₂ : List R3) (r_clr η_cor : ℝ),
      IsEmbeddedPolygonalLink polys →
      polys[i.val]'i.isLt = L₁ ++ [P_lo, P_hi] ++ L₂ →
      0 < r_clr → 0 < η_cor →
      (∀ (j : Fin polys.length) (k : Fin (polys[j.val]'j.isLt).length),
        let Pj := polys[j.val]'j.isLt
        let A := Pj[k.val]'k.isLt
        let B := Pj[(k.val + 1) % Pj.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
        (j.val, k.val) ≠ (i.val, L₁.length) →
        (B = P_lo →
          η_cor ≤ ‖(1 / ‖A - P_lo‖) • (A - P_lo) - (1 / ‖P_hi - P_lo‖) • (P_hi - P_lo)‖) ∧
        (A = P_hi →
          η_cor ≤ ‖(1 / ‖B - P_hi‖) • (B - P_hi) - (1 / ‖P_lo - P_hi‖) • (P_lo - P_hi)‖) ∧
        (B ≠ P_lo → A ≠ P_hi →
          ∀ x ∈ segment ℝ A B, ∀ y ∈ segment ℝ P_lo P_hi, r_clr ≤ ‖x - y‖)) →
      δ < r_clr / (8 * (‖P_hi - P_lo‖ + 1)) →
      δ < η_cor * ‖P_hi - P_lo‖ / (32 * (‖P_hi - P_lo‖ + 1)) →
      let polys' := polys.set i.val (L₁ ++ G ++ L₂)
      IsEmbeddedPolygonalLink polys' ∧ PLLinkIsotopic polys polys')


def SaddleVertexSliceSpec (R : ℕ) (X : ℕ → R3 × ℝ) (v₀ k : ℕ) (δ_win : ℝ) : Prop :=
  let tStar := (X v₀).2
  ∃ (hk : k = 2 ∨ k = 3),
  2 * k = plSignChanges R X v₀ ∧
  ∃ (bdyEdges : Fin (2 * k) → ℕ × ℕ)
    (lowRuns highRuns : Fin k → List ℕ)
    (nextIn : Equiv.Perm (Fin k))
    (extChains : Fin k → List (ℕ × ℕ))
    (bgCycles : List (List (ℕ × ℕ)))
    (q_m : ℕ) (inSurf_m : Fin k → ℕ) (bgScs_m : List ℕ),
    Function.Injective bdyEdges ∧
    (∀ s : Fin (2 * k),
      (bdyEdges s).1 < hexPolarNumVerts R ∧ (bdyEdges s).2 < hexPolarNumVerts R ∧
      (bdyEdges s).1 ≠ v₀ ∧ (bdyEdges s).2 ≠ v₀ ∧
      tStar < (X (bdyEdges s).1).2 ∧ (X (bdyEdges s).2).2 < tStar) ∧
    (∀ j : Fin k,
      1 ≤ (lowRuns j).length ∧ 1 ≤ (highRuns j).length ∧
      (k = 3 → (lowRuns j).length = 1 ∧ (highRuns j).length = 1) ∧
      (∀ u ∈ lowRuns j, u ∈ hexPolarLink R v₀ ∧ u < hexPolarNumVerts R ∧ u ≠ v₀ ∧ (X u).2 < tStar) ∧
      (∀ w ∈ highRuns j, w ∈ hexPolarLink R v₀ ∧ w < hexPolarNumVerts R ∧ w ≠ v₀ ∧ tStar < (X w).2)) ∧
    (∀ j₁ j₂ : Fin k, j₁ ≠ j₂ →
      List.Disjoint (lowRuns j₁) (lowRuns j₂) ∧ List.Disjoint (highRuns j₁) (highRuns j₂)) ∧
    (∀ j : Fin k,
      let eIn := bdyEdges ⟨2 * j.val, by omega⟩
      let eOut := bdyEdges ⟨2 * j.val + 1, by omega⟩
      let jNext : Fin k := ⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩
      let eInNext := bdyEdges ⟨2 * jNext.val, by omega⟩
      (lowRuns j).Nodup ∧ (highRuns j).Nodup ∧
      (lowRuns j).getD 0 0 = eIn.2 ∧
      (lowRuns j).getD ((lowRuns j).length - 1) 0 = eOut.2 ∧
      (highRuns j).getD 0 0 = eOut.1 ∧
      (highRuns j).getD ((highRuns j).length - 1) 0 = eInNext.1 ∧
      triMemStar R v₀ eIn.1 ((lowRuns j).getD 0 0) ∧
      triMemStar R v₀ ((lowRuns j).getD ((lowRuns j).length - 1) 0) eOut.1 ∧
      triMemStar R v₀ ((highRuns j).getD ((highRuns j).length - 1) 0) eInNext.2 ∧
      (∀ r : ℕ, r + 1 < (lowRuns j).length →
        triMemStar R v₀ ((lowRuns j).getD r 0) ((lowRuns j).getD (r + 1) 0)) ∧
      (∀ r : ℕ, r + 1 < (highRuns j).length →
        triMemStar R v₀ ((highRuns j).getD r 0) ((highRuns j).getD (r + 1) 0))) ∧
    (∀ j : Fin k,
      2 ≤ (extChains j).length ∧
      (extChains j).getD 0 (0, 0) = bdyEdges ⟨2 * j.val + 1, by omega⟩ ∧
      (extChains j).getD ((extChains j).length - 1) (0, 0) =
        bdyEdges ⟨2 * (nextIn j).val, by omega⟩ ∧
      (∀ idx : ℕ, idx < (extChains j).length →
        let e := (extChains j).getD idx (0, 0)
        e.1 < hexPolarNumVerts R ∧ e.2 < hexPolarNumVerts R ∧
        v₀ ∉ [e.1, e.2] ∧ tStar < (X e.1).2 ∧ (X e.2).2 < tStar ∧
        (0 < idx → idx + 1 < (extChains j).length → ∀ s : Fin (2 * k), e ≠ bdyEdges s)) ∧
      (∀ idx : ℕ, idx + 1 < (extChains j).length →
        ∃ T ∈ hexPolarTriangles R, v₀ ∉ [T.1, T.2.1, T.2.2] ∧
          ((extChains j).getD idx (0, 0)).1 ∈ [T.1, T.2.1, T.2.2] ∧
          ((extChains j).getD idx (0, 0)).2 ∈ [T.1, T.2.1, T.2.2] ∧
          ((extChains j).getD (idx + 1) (0, 0)).1 ∈ [T.1, T.2.1, T.2.2] ∧
          ((extChains j).getD (idx + 1) (0, 0)).2 ∈ [T.1, T.2.1, T.2.2])) ∧
    bgScs_m.length = bgCycles.length ∧
    (∀ cyc ∈ bgCycles,
      3 ≤ cyc.length ∧ cyc.Nodup ∧
      (∀ e ∈ cyc, e.1 < hexPolarNumVerts R ∧ e.2 < hexPolarNumVerts R ∧
        v₀ ∉ [e.1, e.2] ∧ tStar < (X e.1).2 ∧ (X e.2).2 < tStar ∧
        ∀ s : Fin (2 * k), e ≠ bdyEdges s) ∧
      (∀ idx : ℕ, idx < cyc.length →
        ∃ T ∈ hexPolarTriangles R, v₀ ∉ [T.1, T.2.1, T.2.2] ∧
          (cyc.getD idx (0, 0)).1 ∈ [T.1, T.2.1, T.2.2] ∧
          (cyc.getD idx (0, 0)).2 ∈ [T.1, T.2.1, T.2.2] ∧
          (cyc.getD ((idx + 1) % cyc.length) (0, 0)).1 ∈ [T.1, T.2.1, T.2.2] ∧
          (cyc.getD ((idx + 1) % cyc.length) (0, 0)).2 ∈ [T.1, T.2.1, T.2.2])) ∧
    (∀ j₁ j₂ : Fin k, ∀ idx₁ < (extChains j₁).length, ∀ idx₂ < (extChains j₂).length,
      (extChains j₁).getD idx₁ (0, 0) = (extChains j₂).getD idx₂ (0, 0) →
      j₁ = j₂ ∧ idx₁ = idx₂) ∧
    (∀ j : Fin k, ∀ e ∈ extChains j, ∀ cyc ∈ bgCycles, e ∉ cyc) ∧
    (∀ c₁ < bgCycles.length, ∀ c₂ < bgCycles.length, c₁ ≠ c₂ →
      List.Disjoint (bgCycles.getD c₁ []) (bgCycles.getD c₂ [])) ∧
    (∀ j : Fin k, inSurf_m (nextIn j) = inSurf_m j) ∧
    (∀ (orb_m : List (List (Fin k))) (orb_p : List (List (Fin k))),
      (∀ L ∈ orb_m, 1 ≤ L.length ∧ L.Nodup ∧
        ∀ idx < L.length, L.getD ((idx + 1) % L.length) ⟨0, by omega⟩ =
          nextIn (L.getD idx ⟨0, by omega⟩)) →
      (∀ j : Fin k, ∃! c : Fin orb_m.length, j ∈ orb_m[c.val]'c.isLt) →
      (∀ L ∈ orb_p, 1 ≤ L.length ∧ L.Nodup ∧
        ∀ idx < L.length, L.getD ((idx + 1) % L.length) ⟨0, by omega⟩ =
          nextIn ⟨((L.getD idx ⟨0, by omega⟩).val + k - 1) % k, Nat.mod_lt _ (by omega)⟩) →
      (∀ j : Fin k, ∃! c : Fin orb_p.length, j ∈ orb_p[c.val]'c.isLt) →
      let cycs_m_mod : List (List (ℕ × ℕ)) :=
        (orb_m.map (fun L => L.flatMap (fun j =>
          ((lowRuns j).map (fun u => (v₀, u))) ++ extChains j))) ++ bgCycles
      let scs_m_mod : List ℕ :=
        (orb_m.map (fun L => inSurf_m (L.getD 0 ⟨0, by omega⟩))) ++ bgScs_m
      let step1 := fun β : ℕ =>
        if inSurf_m ⟨0, by omega⟩ = inSurf_m ⟨1 % k, Nat.mod_lt _ (by omega)⟩ then β
        else mergeSurfIdx (inSurf_m ⟨0, by omega⟩) (inSurf_m ⟨1 % k, Nat.mod_lt _ (by omega)⟩) β
      let q_mid :=
        if inSurf_m ⟨0, by omega⟩ = inSurf_m ⟨1 % k, Nat.mod_lt _ (by omega)⟩ then q_m else q_m - 1
      let step2 := fun β : ℕ =>
        if k = 2 then step1 β
        else
          let b0 := step1 (inSurf_m ⟨0, by omega⟩)
          let b2 := step1 (inSurf_m ⟨2 % k, Nat.mod_lt _ (by omega)⟩)
          if b0 = b2 then step1 β else mergeSurfIdx b0 b2 (step1 β)
      let q_end :=
        if k = 2 then q_mid
        else
          let b0 := step1 (inSurf_m ⟨0, by omega⟩)
          let b2 := step1 (inSurf_m ⟨2 % k, Nat.mod_lt _ (by omega)⟩)
          if b0 = b2 then q_mid else q_mid - 1
      let cycs_p_mod : List (List (ℕ × ℕ)) :=
        (orb_p.map (fun L => L.flatMap (fun j_in =>
          let j_hi : Fin k := ⟨(j_in.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩
          ((highRuns j_hi).reverse.map (fun w => (w, v₀))) ++ extChains j_hi))) ++ bgCycles
      let scs_p_mod : List ℕ :=
        (orb_p.map (fun L => step2 (inSurf_m (L.getD 0 ⟨0, by omega⟩)))) ++ bgScs_m.map step2
      ∀ η ∈ Set.Ioo (0 : ℝ) δ_win,
        let tm := tStar - η
        let tp := tStar + η
        rawSliceNumSecond R X tm = q_m ∧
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


def IsLocalTwoChordSaddle
    (polys₁ : List (List R3)) (scs₁ : List ℕ) (q₁ : ℕ)
    (polys₂ : List (List R3)) (scs₂ : List ℕ) (q₂ : ℕ) : Prop :=
  ∃ (isMerge : Bool)
    (extA extB chAB chCD chAD chCB : List R3)
    (bgPolys : List (List R3))
    (p₀ : ℝ × ℝ) (r₀ : ℝ)
    (cr_a cr_b cr_c cr_d : RawPolyCrossing),
    0 < r₀ ∧
    7 ≤ extA.length ∧ 7 ≤ extB.length ∧
    1 ≤ chAB.length ∧ 1 ≤ chCD.length ∧ 1 ≤ chAD.length ∧ 1 ≤ chCB.length ∧
    let c_a : ℕ := 0
    let k_a : ℕ :=
      if isMerge then extA.length - 3
      else extA.length + chCD.length + extB.length - 3
    let c_b : ℕ := 0
    let k_b : ℕ := 1
    let c_c : ℕ := if isMerge then 1 else 0
    let k_c : ℕ := if isMerge then extB.length - 3 else extA.length - 3
    let c_d : ℕ := if isMerge then 1 else 0
    let k_d : ℕ := if isMerge then 1 else extA.length + chCD.length + 1
    ((isMerge = true ∧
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
        scs₂ = [α, α] ++ bgScs)) ∧
    (∀ v ∈ [extA.getD 0 0, extA.getD (extA.length - 1) 0,
            extB.getD 0 0, extB.getD (extB.length - 1) 0] ++
             chAB ++ chCD ++ chAD ++ chCB,
      projXY v ∈ Metric.closedBall p₀ r₀) ∧
    (∀ cr ∈ rawPolyCrossings polys₁, cr.pt ∉ Metric.closedBall p₀ r₀) ∧
    (∀ cr ∈ rawPolyCrossings polys₂, cr.pt ∉ Metric.closedBall p₀ r₀) ∧
    (∀ c < polys₁.length,
      (compCrossingEvents (rawPolyCrossings polys₁) c).isEmpty = true →
      let P := polys₁.getD c []
      let a := projXY (P.getD 0 0)
      let b := projXY (P.getD 1 0)
      ((a.1 + b.1) / 2, (a.2 + b.2) / 2) ∉ Metric.closedBall p₀ r₀) ∧
    (∀ cr ∈ rawPolyCrossings polys₁,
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
            cr.kO < extA.length + chCD.length + extB.length - 2)))) ∧
    (∀ cr ∈ rawPolyCrossings polys₂,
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
        (cr.cO = 1 → 1 ≤ cr.kO ∧ cr.kO < extB.length - 2))) ∧
    cr_a ∈ rawPolyCrossings polys₁ ∧ cr_a.cO = c_a ∧ cr_a.kO = k_a ∧ cr_a.isPos = true ∧
      (∀ cr ∈ rawPolyCrossings polys₁,
        ((cr.cU = c_a ∧ cr.kU = k_a) ∨ (cr.cO = c_a ∧ cr.kO = k_a)) →
        cr = cr_a ∧ ¬ (cr.cU = c_a ∧ cr.kU = k_a)) ∧
    cr_b ∈ rawPolyCrossings polys₁ ∧ cr_b.cU = c_b ∧ cr_b.kU = k_b ∧
      (∀ cr ∈ rawPolyCrossings polys₁,
        ((cr.cU = c_b ∧ cr.kU = k_b) ∨ (cr.cO = c_b ∧ cr.kO = k_b)) →
        cr = cr_b ∧ ¬ (cr.cO = c_b ∧ cr.kO = k_b)) ∧
    cr_c ∈ rawPolyCrossings polys₁ ∧ cr_c.cO = c_c ∧ cr_c.kO = k_c ∧ cr_c.isPos = true ∧
      (∀ cr ∈ rawPolyCrossings polys₁,
        ((cr.cU = c_c ∧ cr.kU = k_c) ∨ (cr.cO = c_c ∧ cr.kO = k_c)) →
        cr = cr_c ∧ ¬ (cr.cU = c_c ∧ cr.kU = k_c)) ∧
    cr_d ∈ rawPolyCrossings polys₁ ∧ cr_d.cU = c_d ∧ cr_d.kU = k_d ∧
      (∀ cr ∈ rawPolyCrossings polys₁,
        ((cr.cU = c_d ∧ cr.kU = k_d) ∨ (cr.cO = c_d ∧ cr.kO = k_d)) →
        cr = cr_d ∧ ¬ (cr.cO = c_d ∧ cr.kO = k_d)) ∧
    List.Nodup [cr_a.pt, cr_b.pt, cr_c.pt, cr_d.pt] ∧
    (let Z_a := if isMerge then extA.getD (extA.length - 1) 0 else extB.getD (extB.length - 1) 0
     let S_a := chAB.getD 0 0
     let Z_c := if isMerge then extB.getD (extB.length - 1) 0 else extA.getD (extA.length - 1) 0
     let S_c := chCD.getD 0 0
     let d_a := projXY S_a - projXY Z_a
     let d_c := projXY S_c - projXY Z_c
     rayGermColor polys₁ ((1 / 2 : ℝ) • projXY Z_a + (1 / 2 : ℝ) • projXY S_a) (d_a.2, -d_a.1) =
       rayGermColor polys₁ ((1 / 2 : ℝ) • projXY Z_c + (1 / 2 : ℝ) • projXY S_c) (d_c.2, -d_c.1))

def cgs_horizFrom (r c : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | n + 1 => (r, c) :: cgs_horizFrom r (c + 1) n


def cgs_diagTail : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | r + 1, c => (r, c + 1) :: cgs_diagTail r (c + 1)


def cgs_htdTail (r c : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => cgs_diagTail r c
  | d + 1 => (r, c + 1) :: cgs_htdTail r (c + 1) d


def cgs_IsWalkSeg (E : (ℕ × ℕ) → (ℕ × ℕ) → Prop) (u v : ℕ × ℕ) : List (ℕ × ℕ) → Prop
  | [] => False
  | [x] => x = u ∧ x = v
  | x :: y :: rest => x = u ∧ E x y ∧ cgs_IsWalkSeg E y v (y :: rest)

noncomputable def r3TriBaryBeta (a b c p : ℝ × ℝ) : ℝ :=
  det2D (p - a) (c - a) / det2D (b - a) (c - a)


noncomputable def r3TriBaryGamma (a b c p : ℝ × ℝ) : ℝ :=
  det2D (b - a) (p - a) / det2D (b - a) (c - a)


noncomputable def r3TriBaryAlpha (a b c p : ℝ × ℝ) : ℝ :=
  1 - r3TriBaryBeta a b c p - r3TriBaryGamma a b c p


noncomputable def r3TriLift3D (A B C : R3) (p : ℝ × ℝ) : R3 :=
  let a := projXY A
  let b := projXY B
  let c := projXY C
  r3TriBaryAlpha a b c p • A + r3TriBaryBeta a b c p • B + r3TriBaryGamma a b c p • C


noncomputable def r3TriChainPt (a b c : ℝ × ℝ) (τ : ℝ) : ℝ × ℝ :=
  if τ ≤ 1 then (1 - τ) • a + τ • b else (2 - τ) • b + (τ - 1) • c


def R3BgChordSpec (A B C P₀ P₁ : R3)
    (s_int s_ac s_exit u v : ℝ) (exitAB : Bool) : Prop :=
  let a := projXY A
  let b := projXY B
  let c := projXY C
  let p₀ := projXY P₀
  let p₁ := projXY P₁
  let d := p₁ - p₀
  let T2D := triHull2D (a, b, c)
  let q := (1 - s_ac) • p₀ + s_ac • p₁
  let w := (1 - s_exit) • p₀ + s_exit • p₁
  let x_int := (1 - s_int) • p₀ + s_int • p₁
  let zBg := fun s : ℝ => (1 - s) * projZ P₀ + s * projZ P₁
  let zTri := fun s : ℝ => projZ (r3TriLift3D A B C ((1 - s) • p₀ + s • p₁))
  0 < s_ac ∧ s_ac < 1 ∧
  0 < s_exit ∧ s_exit < 1 ∧
  0 < u ∧ u < 1 ∧
  0 < v ∧ v < 1 ∧
  ((s_ac < s_int ∧ s_int < s_exit) ∨ (s_exit < s_int ∧ s_int < s_ac)) ∧
  x_int ∈ openSegment ℝ q w ∧
  q = (1 - u) • a + u • c ∧
  q ∈ T2D ∧ w ∈ T2D ∧
  det2D (c - a) d ≠ 0 ∧
  (∀ s ∈ Set.Icc (0 : ℝ) 1,
    (1 - s) • p₀ + s • p₁ ∈ T2D ↔ s ∈ Set.Icc (min s_ac s_exit) (max s_ac s_exit)) ∧
  (if exitAB then
     w = (1 - v) • a + v • b ∧
     (∀ s ∈ Set.Icc (0 : ℝ) 1, (1 - s) • p₀ + s • p₁ ∉ segment ℝ b c) ∧
     det2D (b - a) d ≠ 0 ∧
     u * det2D (c - a) d = v * det2D (b - a) d
   else
     w = (1 - v) • b + v • c ∧
     (∀ s ∈ Set.Icc (0 : ℝ) 1, (1 - s) • p₀ + s • p₁ ∉ segment ℝ a b) ∧
     det2D (c - b) d ≠ 0 ∧
     (1 - u) * det2D (c - a) d = (1 - v) * det2D (c - b) d) ∧
  zBg s_int ≠ zTri s_int ∧
  zBg s_ac ≠ zTri s_ac ∧
  zBg s_exit ≠ zTri s_exit ∧
  (zBg s_ac < zTri s_ac ↔ zBg s_int < zTri s_int) ∧
  (zBg s_exit < zTri s_exit ↔ zBg s_int < zTri s_int) ∧
  zTri s_ac = (1 - u) * projZ A + u * projZ C ∧
  zTri s_exit = (if exitAB then (1 - v) * projZ A + v * projZ B
                 else (1 - v) * projZ B + v * projZ C)

def PLLinkMoveToolkit : Prop :=
  (∀ {A B : List (List R3)}, PLLinkIsotopic A B → PLLinkIsotopic B A) ∧
  (∀ {A B C : List (List R3)}, PLLinkIsotopic A B → PLLinkIsotopic B C → PLLinkIsotopic A C) ∧
  (∀ {A B : List (List R3)}, PLLinkIsotopic A B → A.length = B.length) ∧
  (∀ {A B : List (List R3)}, IsEmbeddedPolygonalLink A → PLLinkIsotopic A B → IsEmbeddedPolygonalLink B) ∧
  (∀ (X Y : List R3), Relation.ReflTransGen CyclicShiftStep (X ++ Y) (Y ++ X)) ∧
  (∀ (A B : List (List R3)),
    IsEmbeddedPolygonalLink A →
    B.length = A.length →
    (∀ i : Fin A.length, ∀ hiB : i.val < B.length,
      Relation.ReflTransGen CyclicShiftStep (A[i.val]'i.isLt) (B[i.val]'hiB)) →
    IsEmbeddedPolygonalLink B ∧ PLLinkIsotopic A B) ∧
  (∀ (polys : List (List R3)) (i : Fin polys.length) (L₁ L₂ : List R3) (A C : R3) (α : ℝ),
    IsEmbeddedPolygonalLink polys →
    polys[i.val]'i.isLt = L₁ ++ [A, C] ++ L₂ →
    α ∈ Set.Ioo (0 : ℝ) 1 →
    let B := (1 - α) • A + α • C
    IsEmbeddedPolygonalLink (polys.set i.val (L₁ ++ [A, B, C] ++ L₂)) ∧
      PLLinkIsotopic polys (polys.set i.val (L₁ ++ [A, B, C] ++ L₂))) ∧
  (∀ (polys : List (List R3)) (i : Fin polys.length) (L₁ L₂ : List R3) (A B C N : R3),
    IsEmbeddedPolygonalLink polys →
    polys[i.val]'i.isLt = L₁ ++ [A, C] ++ L₂ →
    inner ℝ N (C - A) = 0 →
    inner ℝ N (B - A) ≠ 0 →
    plPolyImage (polys[i.val]'i.isLt) ∩ convexHull ℝ ({A, B, C} : Set R3) = segment ℝ A C →
    (∀ j : Fin polys.length, j ≠ i →
      Disjoint (plPolyImage (polys[j.val]'j.isLt)) (convexHull ℝ ({A, B, C} : Set R3))) →
    IsEmbeddedPolygonalLink (polys.set i.val (L₁ ++ [A, B, C] ++ L₂)) ∧
      PLLinkIsotopic polys (polys.set i.val (L₁ ++ [A, B, C] ++ L₂))) ∧
  (∀ (polys : List (List R3)) (i : Fin polys.length) (L₁ L₂ : List R3) (A B C : R3),
    IsEmbeddedPolygonalLink polys →
    polys[i.val]'i.isLt = L₁ ++ [A, B, C] ++ L₂ →
    1 ≤ L₁.length + L₂.length →
    A ≠ C →
    (∀ idx : Fin (polys[i.val]'i.isLt).length,
      idx.val ≠ L₁.length → idx.val ≠ L₁.length + 1 →
      let P := polys[i.val]'i.isLt
      let U := P[idx.val]'idx.isLt
      let W := P[(idx.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt))
      if idx.val = (L₁.length + P.length - 1) % P.length then
        segment ℝ U W ∩ convexHull ℝ ({A, B, C} : Set R3) ⊆ {A}
      else if idx.val = L₁.length + 2 then
        segment ℝ U W ∩ convexHull ℝ ({A, B, C} : Set R3) ⊆ {C}
      else
        Disjoint (segment ℝ U W) (convexHull ℝ ({A, B, C} : Set R3))) →
    (∀ j : Fin polys.length, j ≠ i →
      Disjoint (plPolyImage (polys[j.val]'j.isLt)) (convexHull ℝ ({A, B, C} : Set R3))) →
    IsEmbeddedPolygonalLink (polys.set i.val (L₁ ++ [A, C] ++ L₂)) ∧
      PLLinkIsotopic polys (polys.set i.val (L₁ ++ [A, C] ++ L₂)))


def assembleCollarOrbit {k : ℕ} (jDef : Fin k)
    (strand : Fin k → List R3) (chord : Fin k → List R3)
    (js : List (Fin k)) : List R3 :=
  (List.range js.length).flatMap (fun idx =>
    strand (js.getD idx jDef) ++ chord (js.getD ((idx + 1) % js.length) jDef))


def assembleCollarFrame {k : ℕ} (jDef : Fin k)
    (strand : Fin k → List R3) (chord : Fin k → List R3)
    (bgPolys : List (List R3)) (orbs : List (List (Fin k))) : List (List R3) :=
  (orbs.map (assembleCollarOrbit jDef strand chord)) ++ bgPolys


def ValidOrbitPair {R : ℕ} {X : ℕ → R3 × ℝ} {v₀ k : ℕ}
    (C : StarCollarData R X v₀ k)
    (orb_m orb_p : List (List (Fin k))) : Prop :=
  have hk_pos : 0 < k := by cases C.hk <;> omega
  let j0 : Fin k := ⟨0, hk_pos⟩
  (∀ L ∈ orb_m, 1 ≤ L.length ∧ L.Nodup ∧
    ∀ idx < L.length, L.getD ((idx + 1) % L.length) j0 = C.nextIn (L.getD idx j0)) ∧
  (∀ j : Fin k, ∃! c : Fin orb_m.length, j ∈ orb_m[c.val]'c.isLt) ∧
  (∀ L ∈ orb_p, 1 ≤ L.length ∧ L.Nodup ∧
    ∀ idx < L.length, L.getD ((idx + 1) % L.length) j0 =
      C.nextIn ⟨((L.getD idx j0).val + k - 1) % k, Nat.mod_lt _ hk_pos⟩) ∧
  (∀ j : Fin k, ∃! c : Fin orb_p.length, j ∈ orb_p[c.val]'c.isLt)


noncomputable def ValidStarCollarData (R : ℕ) (X : ℕ → R3 × ℝ) (v₀ k : ℕ)
    (C : StarCollarData R X v₀ k) : Prop :=
  have hk_pos : 0 < k := by cases C.hk <;> omega
  have h2k_pos : 0 < 2 * k := by omega
  let tStar := (X v₀).2
  let VStar := (X v₀).1
  let pStar := projXY VStar
  let r_mid := C.ρ_out * C.r_ext
  let Q_star := fun s : Fin (2 * k) => plLevelPt X tStar (C.bdyEdges s)
  let W_pt := fun s : Fin (2 * k) => (1 - C.ρ_out) • VStar + C.ρ_out • Q_star s
  let Z_pt := fun s : Fin (2 * k) => (1 - C.ρ_in) • VStar + C.ρ_in • Q_star s
  let S_pt := fun u : ℕ => (1 - C.ρ_in / 2) • VStar + (C.ρ_in / 2) • (X u).1
  0 < C.r_ext ∧
  0 < C.ρ_out ∧ C.ρ_out < 1 / 8 ∧
  0 < C.ρ_in ∧ C.ρ_in < C.ρ_out / 4 ∧
  (∀ t ∈ hexPolarTriangles R, v₀ ∈ [t.1, t.2.1, t.2.2] →
    0 < C.sv * det2XY (X t.1).1 (X t.2.1).1 (X t.2.2).1) ∧
  (∀ t₁ ∈ hexPolarTriangles R, v₀ ∈ [t₁.1, t₁.2.1, t₁.2.2] → ∀ w₁ : ℝ × ℝ × ℝ, IsBarycentric3 w₁ →
    ∀ t₂ ∈ hexPolarTriangles R, v₀ ∈ [t₂.1, t₂.2.1, t₂.2.2] → ∀ w₂ : ℝ × ℝ × ℝ, IsBarycentric3 w₂ →
      projXY (plEvalTri X t₁ w₁).1 = projXY (plEvalTri X t₂ w₂).1 →
      ∀ u : ℕ, plTriWeight t₁ w₁ u = plTriWeight t₂ w₂ u) ∧
  Function.Injective C.bdyEdges ∧
  (∀ s : Fin (2 * k),
    (C.bdyEdges s).1 < hexPolarNumVerts R ∧ (C.bdyEdges s).2 < hexPolarNumVerts R ∧
    (C.bdyEdges s).1 ≠ v₀ ∧ (C.bdyEdges s).2 ≠ v₀ ∧
    tStar < (X (C.bdyEdges s).1).2 ∧ (X (C.bdyEdges s).2).2 < tStar) ∧
  (∀ j : Fin k,
    1 ≤ (C.lowRuns j).length ∧ 1 ≤ (C.highRuns j).length ∧
    (k = 3 → (C.lowRuns j).length = 1 ∧ (C.highRuns j).length = 1) ∧
    (∀ u ∈ C.lowRuns j, u ∈ hexPolarLink R v₀ ∧ u < hexPolarNumVerts R ∧ u ≠ v₀ ∧ (X u).2 < tStar) ∧
    (∀ w ∈ C.highRuns j, w ∈ hexPolarLink R v₀ ∧ w < hexPolarNumVerts R ∧ w ≠ v₀ ∧ tStar < (X w).2)) ∧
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
  (∀ j : Fin k, 2 ≤ (C.extChains j).length ∧
    (C.extChains j).getD 0 (0, 0) = C.bdyEdges ⟨2 * j.val + 1, by omega⟩ ∧
    (C.extChains j).getD ((C.extChains j).length - 1) (0, 0) =
      C.bdyEdges ⟨2 * (C.nextIn j).val, by omega⟩) ∧
  C.bgScs_m.length = C.bgCycles.length ∧
  (∀ cyc ∈ C.bgCycles, 3 ≤ cyc.length) ∧
  (∀ j : Fin k, C.inSurf_m (C.nextIn j) = C.inSurf_m j) ∧
  (∀ s : Fin (2 * k),
    4 * C.r_ext ≤ polarRadius (projXY (Q_star s) - pStar) ∧
    4 * r_mid ≤ polarRadius (projXY (W_pt s) - pStar) ∧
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
      4 * C.r_ext ≤ polarRadius (x - pStar)) ∧
  (let j0 : Fin k := ⟨0, hk_pos⟩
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
     IsEmbeddedPolygonalLink (assembleCollarFrame j0 uncurlStrand chFn bgBase orbs))


noncomputable def ValidCurledCollarData (R : ℕ) (X : ℕ → R3 × ℝ) (v₀ k : ℕ)
    (C : StarCollarData R X v₀ k)
    (δ_curl : ℝ) (extRegPts : Fin k → List R3) (bgRegPolys : List (List R3)) : Prop :=
  have hk_pos : 0 < k := by cases C.hk <;> omega
  let VStar := (X v₀).1
  let pStar := projXY VStar
  let r_mid := C.ρ_out * C.r_ext
  let W_pt := fun s : Fin (2 * k) =>
    (1 - C.ρ_out) • VStar + C.ρ_out • plLevelPt X (X v₀).2 (C.bdyEdges s)
  let Z_pt := fun s : Fin (2 * k) =>
    (1 - C.ρ_in) • VStar + C.ρ_in • plLevelPt X (X v₀).2 (C.bdyEdges s)
  let S_pt := fun u : ℕ => (1 - C.ρ_in / 2) • VStar + (C.ρ_in / 2) • (X u).1
  let inLeg := fun j : Fin k =>
    legCurlGadget (W_pt ⟨2 * j.val, by omega⟩) (Z_pt ⟨2 * j.val, by omega⟩) δ_curl
  let outLeg := fun j : Fin k =>
    legCurlGadget (Z_pt ⟨2 * j.val + 1, by omega⟩) (W_pt ⟨2 * j.val + 1, by omega⟩) δ_curl
  let curledStrand := fun j : Fin k => outLeg j ++ extRegPts j ++ inLeg (C.nextIn j)
  δ_curl ∈ Set.Ioo (0 : ℝ) (1 / 8) ∧
  (∀ j : Fin k, (extRegPts j).length = (C.extChains j).length) ∧
  bgRegPolys.length = C.bgCycles.length ∧
  (∀ idx < C.bgCycles.length,
    (bgRegPolys.getD idx []).length = (C.bgCycles.getD idx []).length) ∧
  (∀ j : Fin k, ∀ idx : ℕ, idx + 1 < (curledStrand j).length →
    let a := projXY ((curledStrand j).getD idx 0)
    let b := projXY ((curledStrand j).getD (idx + 1) 0)
    (idx = 0 → ∀ x ∈ segment ℝ a b,
      x ∈ segment ℝ (projXY (Z_pt ⟨2 * j.val + 1, by omega⟩)) (projXY (W_pt ⟨2 * j.val + 1, by omega⟩))) ∧
    (idx = (curledStrand j).length - 2 → ∀ x ∈ segment ℝ a b,
      x ∈ segment ℝ (projXY (W_pt ⟨2 * (C.nextIn j).val, by omega⟩))
                    (projXY (Z_pt ⟨2 * (C.nextIn j).val, by omega⟩))) ∧
    (idx ≠ 0 → idx ≠ (curledStrand j).length - 2 →
      ∀ x ∈ segment ℝ a b, x ∉ Metric.closedBall pStar r_mid)) ∧
  (∀ P ∈ bgRegPolys, ∀ idx < P.length,
    ∀ x ∈ segment ℝ (projXY (P.getD idx 0)) (projXY (P.getD ((idx + 1) % P.length) 0)),
      x ∉ Metric.closedBall pStar r_mid) ∧
  (∀ (polys : List (List R3)) (starComps : List (List R3)),
    polys = starComps ++ bgRegPolys →
    (∃ (orbs : List (List (Fin k))) (chFn : Fin k → List R3) (inOf : Fin k → Fin k),
      Function.Bijective inOf ∧
      (∀ L ∈ orbs, 1 ≤ L.length ∧ L.Nodup ∧
        ∀ idx < L.length,
          inOf (L.getD ((idx + 1) % L.length) ⟨0, hk_pos⟩) =
            C.nextIn (L.getD idx ⟨0, hk_pos⟩)) ∧
      (∀ j : Fin k, ∃! c : Fin orbs.length, j ∈ orbs[c.val]'c.isLt) ∧
      starComps = orbs.map (assembleCollarOrbit ⟨0, hk_pos⟩ curledStrand chFn) ∧
      ((∀ j : Fin k, inOf j = j ∧ chFn j = (C.lowRuns j).map S_pt) ∨
       (∀ j : Fin k, inOf j = ⟨(j.val + 1) % k, Nat.mod_lt _ hk_pos⟩ ∧
         chFn j = ((C.highRuns j).reverse).map S_pt) ∨
       (k = 3 ∧
         inOf ⟨1 % k, Nat.mod_lt _ hk_pos⟩ = ⟨0, hk_pos⟩ ∧
         chFn ⟨1 % k, Nat.mod_lt _ hk_pos⟩ = [VStar] ∧
         inOf ⟨0, hk_pos⟩ = ⟨1 % k, Nat.mod_lt _ hk_pos⟩ ∧
         chFn ⟨0, hk_pos⟩ = ((C.highRuns ⟨0, hk_pos⟩).reverse).map S_pt ∧
         inOf ⟨2 % k, Nat.mod_lt _ hk_pos⟩ = ⟨2 % k, Nat.mod_lt _ hk_pos⟩ ∧
         chFn ⟨2 % k, Nat.mod_lt _ hk_pos⟩ = (C.lowRuns ⟨2 % k, Nat.mod_lt _ hk_pos⟩).map S_pt))) →
    IsRegularPolygonalLink polys ∧
    (∀ cr ∈ rawPolyCrossings polys, cr.pt ∉ Metric.closedBall pStar r_mid) ∧
    (∀ c < starComps.length, (compCrossingEvents (rawPolyCrossings polys) c).isEmpty = false) ∧
    (∀ (c off : ℕ) (s : Fin (2 * k)),
      c < starComps.length →
      off + 6 < (polys.getD c []).length →
      (let G := if s.val % 2 = 0 then inLeg ⟨s.val / 2, by omega⟩ else outLeg ⟨s.val / 2, by omega⟩
       ∀ m < 7, (polys.getD c []).getD (off + m) 0 = G.getD m 0) →
      (∀ cr ∈ rawPolyCrossings polys,
        (cr.cU = c → cr.kU ≠ off ∧ cr.kU ≠ off + 5) ∧
        (cr.cO = c → cr.kO ≠ off ∧ cr.kO ≠ off + 5)) ∧
      (∃! cr : RawPolyCrossing, cr ∈ rawPolyCrossings polys ∧
        ((cr.cU = c ∧ cr.kU = off + 1) ∨ (cr.cO = c ∧ cr.kO = off + 1) ∨
         (cr.cU = c ∧ cr.kU = off + 4) ∨ (cr.cO = c ∧ cr.kO = off + 4))) ∧
      (∃ cr ∈ rawPolyCrossings polys,
        cr.cU = c ∧ cr.kU = off + 1 ∧ cr.cO = c ∧ cr.kO = off + 4 ∧ cr.isPos = true ∧
        let P_lo := if s.val % 2 = 0 then W_pt s else Z_pt s
        let P_hi := if s.val % 2 = 0 then Z_pt s else W_pt s
        let d_xy := projXY P_hi - projXY P_lo
        let mid_xy := (1 / 2 : ℝ) • projXY P_lo + (1 / 2 : ℝ) • projXY P_hi
        cr.pt = (mid_xy.1 - (2 * δ_curl / 3) * d_xy.2, mid_xy.2 + (2 * δ_curl / 3) * d_xy.1))))

def saddleMapSlot (isMerge : Bool) (nA mCD mAD : ℕ) (c k : ℕ) : ℕ × ℕ :=
  if isMerge then
    if c = 0 then (0, k)
    else if c = 1 then (0, nA + mAD + k)
    else (c - 1, k)
  else
    if c = 0 then
      if k < nA then (0, k) else (1, k - (nA + mCD))
    else (c + 1, k)


def saddleMapCr (isMerge : Bool) (nA mCD mAD : ℕ) (cr : RawPolyCrossing) : RawPolyCrossing :=
  let u := saddleMapSlot isMerge nA mCD mAD cr.cU cr.kU
  let o := saddleMapSlot isMerge nA mCD mAD cr.cO cr.kO
  { cr with cU := u.1, kU := u.2, cO := o.1, kO := o.2 }

noncomputable def orthoNudgePt (U_s V_s : R3) (τ σ : ℝ) : R3 :=
  let d := projXY V_s - projXY U_s
  (1 / 2 - τ) • U_s + (1 / 2 + τ) • V_s + σ • BraidClosure.mkR3 (-d.2) d.1 0

noncomputable def ValidCollarWiring {R : ℕ} {X : ℕ → R3 × ℝ} {v₀ k : ℕ}
    (C : StarCollarData R X v₀ k)
    (orbs : List (List (Fin k))) (chFn : Fin k → List R3) (inOf : Fin k → Fin k) : Prop :=
  let hk_pos := Nat.pos_of_ne_zero (by cases C.hk <;> omega)
  let VStar := (X v₀).1
  let S_pt := fun u : ℕ => (1 - C.ρ_in / 2) • VStar + (C.ρ_in / 2) • (X u).1
  Function.Bijective inOf ∧
  (∀ L ∈ orbs, 1 ≤ L.length ∧ L.Nodup ∧
    ∀ idx < L.length,
      inOf (L.getD ((idx + 1) % L.length) ⟨0, hk_pos⟩) =
        C.nextIn (L.getD idx ⟨0, hk_pos⟩)) ∧
  (∀ j : Fin k, ∃! c : Fin orbs.length, j ∈ orbs[c.val]'c.isLt) ∧
  ((∀ j : Fin k, inOf j = j ∧ chFn j = (C.lowRuns j).map S_pt) ∨
   (∀ j : Fin k, inOf j = ⟨(j.val + 1) % k, Nat.mod_lt _ hk_pos⟩ ∧
     chFn j = ((C.highRuns j).reverse).map S_pt) ∨
   (k = 3 ∧
     inOf ⟨1 % k, Nat.mod_lt _ hk_pos⟩ = ⟨0, hk_pos⟩ ∧
     chFn ⟨1 % k, Nat.mod_lt _ hk_pos⟩ = [VStar] ∧
     inOf ⟨0, hk_pos⟩ = ⟨1 % k, Nat.mod_lt _ hk_pos⟩ ∧
     chFn ⟨0, hk_pos⟩ = ((C.highRuns ⟨0, hk_pos⟩).reverse).map S_pt ∧
     inOf ⟨2 % k, Nat.mod_lt _ hk_pos⟩ = ⟨2 % k, Nat.mod_lt _ hk_pos⟩ ∧
     chFn ⟨2 % k, Nat.mod_lt _ hk_pos⟩ = (C.lowRuns ⟨2 % k, Nat.mod_lt _ hk_pos⟩).map S_pt))


noncomputable def CollarSaddleTemplate {R : ℕ} {X : ℕ → R3 × ℝ} {v₀ k : ℕ}
    (C : StarCollarData R X v₀ k)
    (δ_curl : ℝ) (extRegPts : Fin k → List R3) (bgRegPolys : List (List R3))
    (isSecondSaddle : Bool)
    (polys₁ : List (List R3)) (scs₁ : List ℕ) (q₁ : ℕ)
    (polys₂ : List (List R3)) (scs₂ : List ℕ) (q₂ : ℕ) : Prop :=
  let hk_pos := Nat.pos_of_ne_zero (by cases C.hk <;> omega)
  let j0 : Fin k := ⟨0, hk_pos⟩
  let VStar := (X v₀).1
  let W_pt := fun s : Fin (2 * k) =>
    (1 - C.ρ_out) • VStar + C.ρ_out • plLevelPt X (X v₀).2 (C.bdyEdges s)
  let Z_pt := fun s : Fin (2 * k) =>
    (1 - C.ρ_in) • VStar + C.ρ_in • plLevelPt X (X v₀).2 (C.bdyEdges s)
  let S_pt := fun u : ℕ => (1 - C.ρ_in / 2) • VStar + (C.ρ_in / 2) • (X u).1
  let inLeg := fun j : Fin k =>
    legCurlGadget (W_pt ⟨2 * j.val, by omega⟩) (Z_pt ⟨2 * j.val, by omega⟩) δ_curl
  let outLeg := fun j : Fin k =>
    legCurlGadget (Z_pt ⟨2 * j.val + 1, by omega⟩) (W_pt ⟨2 * j.val + 1, by omega⟩) δ_curl
  let curledStrand := fun j : Fin k => outLeg j ++ extRegPts j ++ inLeg (C.nextIn j)
  (∃ (orbs₁ orbs₂ : List (List (Fin k))) (chFn₁ chFn₂ : Fin k → List R3) (inOf₁ inOf₂ : Fin k → Fin k),
    ValidCollarWiring C orbs₁ chFn₁ inOf₁ ∧
    ValidCollarWiring C orbs₂ chFn₂ inOf₂ ∧
    polys₁ = assembleCollarFrame j0 curledStrand chFn₁ bgRegPolys orbs₁ ∧
    polys₂ = assembleCollarFrame j0 curledStrand chFn₂ bgRegPolys orbs₂ ∧
    (if isSecondSaddle then
       k = 3 ∧
       inOf₁ ⟨1 % k, Nat.mod_lt _ hk_pos⟩ = j0 ∧
       chFn₁ ⟨1 % k, Nat.mod_lt _ hk_pos⟩ = [VStar] ∧
       inOf₁ j0 = ⟨1 % k, Nat.mod_lt _ hk_pos⟩ ∧
       chFn₁ j0 = ((C.highRuns j0).reverse).map S_pt ∧
       inOf₁ ⟨2 % k, Nat.mod_lt _ hk_pos⟩ = ⟨2 % k, Nat.mod_lt _ hk_pos⟩ ∧
       chFn₁ ⟨2 % k, Nat.mod_lt _ hk_pos⟩ = (C.lowRuns ⟨2 % k, Nat.mod_lt _ hk_pos⟩).map S_pt
     else
       ∀ j : Fin k, inOf₁ j = j ∧ chFn₁ j = (C.lowRuns j).map S_pt)) ∧
  ∃ (isMerge : Bool)
    (extA extB midA midB chAB chCD chAD chCB : List R3)
    (idleStar : List (List R3))
    (jA_out jA_in jB_out jB_in : Fin k),
    extA = outLeg jA_out ++ midA ++ inLeg jA_in ∧
    extB = outLeg jB_out ++ midB ++ inLeg jB_in ∧
    2 ≤ midA.length ∧ 2 ≤ midB.length ∧
    1 ≤ chAB.length ∧ 1 ≤ chCD.length ∧ 1 ≤ chAD.length ∧ 1 ≤ chCB.length ∧
    (∀ v ∈ chAB ++ chCD ++ chAD ++ chCB,
      v = VStar ∨ ∃ u ∈ hexPolarLink R v₀, v = S_pt u) ∧
    ((isMerge = true ∧
      ∃ (α₁ α₂ : ℕ) (bgScs : List ℕ),
        polys₁ = [extA ++ chAB, extB ++ chCD] ++ (idleStar ++ bgRegPolys) ∧
        polys₂ = [extA ++ chAD ++ extB ++ chCB] ++ (idleStar ++ bgRegPolys) ∧
        scs₁ = [α₁, α₂] ++ bgScs ∧
        (if α₁ = α₂ then
           q₂ = q₁ ∧ scs₂ = [α₁] ++ bgScs
         else
           q₂ = q₁ - 1 ∧
           scs₂ = [mergeSurfIdx α₁ α₂ α₁] ++ bgScs.map (mergeSurfIdx α₁ α₂))) ∨
     (isMerge = false ∧
      ∃ (α : ℕ) (bgScs : List ℕ),
        polys₁ = [extA ++ chCD ++ extB ++ chAB] ++ (idleStar ++ bgRegPolys) ∧
        polys₂ = [extA ++ chCB, extB ++ chAD] ++ (idleStar ++ bgRegPolys) ∧
        scs₁ = [α] ++ bgScs ∧
        q₂ = q₁ ∧
        scs₂ = [α, α] ++ bgScs)) ∧
    (let j_a_in := if isMerge then jA_in else jB_in
     let j_c_in := if isMerge then jB_in else jA_in
     if isSecondSaddle then
       k = 3 ∧
       j_a_in = j0 ∧ chAB.getD 0 0 = VStar ∧
       j_c_in = ⟨2 % k, Nat.mod_lt _ hk_pos⟩ ∧
       chCD.getD 0 0 = S_pt ((C.lowRuns ⟨2 % k, Nat.mod_lt _ hk_pos⟩).getD 0 0)
     else
       j_a_in = j0 ∧ chAB.getD 0 0 = S_pt ((C.lowRuns j0).getD 0 0) ∧
       j_c_in = ⟨1 % k, Nat.mod_lt _ hk_pos⟩ ∧
       chCD.getD 0 0 = S_pt ((C.lowRuns ⟨1 % k, Nat.mod_lt _ hk_pos⟩).getD 0 0))

noncomputable def StarInnerAndRayGeometry (R : ℕ) (X : ℕ → R3 × ℝ) (v₀ k : ℕ)
    (C : StarCollarData R X v₀ k) (d_sep : ℝ) : Prop :=
  have hk_pos : 0 < k := by cases C.hk <;> omega
  let VStar := (X v₀).1
  let pStar := projXY VStar
  let r_mid := C.ρ_out * C.r_ext
  let Q_star := fun s : Fin (2 * k) => plLevelPt X (X v₀).2 (C.bdyEdges s)
  let W_pt := fun s : Fin (2 * k) => (1 - C.ρ_out) • VStar + C.ρ_out • Q_star s
  let Z_pt := fun s : Fin (2 * k) => (1 - C.ρ_in) • VStar + C.ρ_in • Q_star s
  let S_pt := fun u : ℕ => (1 - C.ρ_in / 2) • VStar + (C.ρ_in / 2) • (X u).1
  0 < d_sep ∧
  (∀ s : Fin (2 * k), projXY (W_pt s) ≠ projXY (Z_pt s)) ∧
  (∀ s₁ s₂ : Fin (2 * k), projXY (Z_pt s₁) = projXY (Z_pt s₂) → s₁ = s₂) ∧
  (∀ s₁ s₂ : Fin (2 * k), s₁ ≠ s₂ →
    (∀ x ∈ segment ℝ (projXY (W_pt s₁)) (projXY (Z_pt s₁)),
      ∀ y ∈ segment ℝ (projXY (W_pt s₂)) (projXY (Z_pt s₂)), d_sep ≤ dist x y) ∧
    (∀ x ∈ segment ℝ (projXY (W_pt s₁)) (projXY (Z_pt s₁)),
      ∀ y ∈ segment ℝ (projXY (W_pt s₂)) (projXY (Q_star s₂)), d_sep ≤ dist x y)) ∧
  (∀ (chFn : Fin k → List R3) (inOf : Fin k → Fin k),
    Function.Bijective inOf →
    ((∀ j : Fin k, inOf j = j ∧ chFn j = (C.lowRuns j).map S_pt) ∨
     (∀ j : Fin k, inOf j = ⟨(j.val + 1) % k, Nat.mod_lt _ hk_pos⟩ ∧
       chFn j = ((C.highRuns j).reverse).map S_pt) ∨
     (k = 3 ∧
       inOf ⟨1 % k, Nat.mod_lt _ hk_pos⟩ = ⟨0, hk_pos⟩ ∧
       chFn ⟨1 % k, Nat.mod_lt _ hk_pos⟩ = [VStar] ∧
       inOf ⟨0, hk_pos⟩ = ⟨1 % k, Nat.mod_lt _ hk_pos⟩ ∧
       chFn ⟨0, hk_pos⟩ = ((C.highRuns ⟨0, hk_pos⟩).reverse).map S_pt ∧
       inOf ⟨2 % k, Nat.mod_lt _ hk_pos⟩ = ⟨2 % k, Nat.mod_lt _ hk_pos⟩ ∧
       chFn ⟨2 % k, Nat.mod_lt _ hk_pos⟩ = (C.lowRuns ⟨2 % k, Nat.mod_lt _ hk_pos⟩).map S_pt)) →
    let chChain := fun j : Fin k =>
      [Z_pt ⟨2 * (inOf j).val, by omega⟩] ++ chFn j ++ [Z_pt ⟨2 * j.val + 1, by omega⟩]
    (∀ j : Fin k, 1 ≤ (chFn j).length) ∧
    (∀ j : Fin k, ∀ r : ℕ, r + 1 < (chChain j).length →
      projXY ((chChain j).getD (r + 1) 0) ≠ projXY ((chChain j).getD r 0) ∧
      ∀ x ∈ segment ℝ (projXY ((chChain j).getD r 0)) (projXY ((chChain j).getD (r + 1) 0)),
        x ∈ Metric.closedBall pStar ((3 / 4) * r_mid)) ∧
    (∀ j₁ j₂ : Fin k, ∀ m₁ < (chChain j₁).length, ∀ r₂ : ℕ, r₂ + 1 < (chChain j₂).length →
      ∀ α ∈ Set.Icc (0 : ℝ) 1,
        projXY ((chChain j₁).getD m₁ 0) =
          (1 - α) • projXY ((chChain j₂).getD r₂ 0) + α • projXY ((chChain j₂).getD (r₂ + 1) 0) →
        j₁ = j₂ ∧ ((m₁ = r₂ ∧ α = 0) ∨ (m₁ = r₂ + 1 ∧ α = 1))) ∧
    (∀ j₁ j₂ : Fin k, ∀ r₁ r₂ : ℕ,
      r₁ + 1 < (chChain j₁).length → r₂ + 1 < (chChain j₂).length →
      ∀ α₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ α₂ ∈ Set.Ioo (0 : ℝ) 1,
        (1 - α₁) • projXY ((chChain j₁).getD r₁ 0) + α₁ • projXY ((chChain j₁).getD (r₁ + 1) 0) =
          (1 - α₂) • projXY ((chChain j₂).getD r₂ 0) + α₂ • projXY ((chChain j₂).getD (r₂ + 1) 0) →
        j₁ = j₂ ∧ r₁ = r₂ ∧ α₁ = α₂) ∧
    (∀ (s : Fin (2 * k)) (j : Fin k) (r : ℕ), r + 1 < (chChain j).length →
      ∀ x ∈ segment ℝ (projXY (Z_pt s)) (projXY (W_pt s)),
      ∀ y ∈ segment ℝ (projXY ((chChain j).getD r 0)) (projXY ((chChain j).getD (r + 1) 0)),
        x = y →
        x = projXY (Z_pt s) ∧
        ((s.val = 2 * (inOf j).val ∧ r = 0) ∨ (s.val = 2 * j.val + 1 ∧ r = (chFn j).length))))


noncomputable def CurledZoneIsolation (R : ℕ) (X : ℕ → R3 × ℝ) (v₀ k : ℕ)
    (C : StarCollarData R X v₀ k)
    (δ_curl : ℝ) (extRegPts : Fin k → List R3) (bgRegPolys : List (List R3)) : Prop :=
  have hk_pos : 0 < k := by cases C.hk <;> omega
  let VStar := (X v₀).1
  let pStar := projXY VStar
  let r_mid := C.ρ_out * C.r_ext
  let W_pt := fun s : Fin (2 * k) =>
    (1 - C.ρ_out) • VStar + C.ρ_out • plLevelPt X (X v₀).2 (C.bdyEdges s)
  let Z_pt := fun s : Fin (2 * k) =>
    (1 - C.ρ_in) • VStar + C.ρ_in • plLevelPt X (X v₀).2 (C.bdyEdges s)
  let inLeg := fun j : Fin k =>
    legCurlGadget (W_pt ⟨2 * j.val, by omega⟩) (Z_pt ⟨2 * j.val, by omega⟩) δ_curl
  let outLeg := fun j : Fin k =>
    legCurlGadget (Z_pt ⟨2 * j.val + 1, by omega⟩) (W_pt ⟨2 * j.val + 1, by omega⟩) δ_curl
  let gadOf := fun s : Fin (2 * k) =>
    if s.val % 2 = 0 then inLeg ⟨s.val / 2, by omega⟩ else outLeg ⟨s.val / 2, by omega⟩
  let curledStrand := fun j : Fin k => outLeg j ++ extRegPts j ++ inLeg (C.nextIn j)
  δ_curl ∈ Set.Ioo (0 : ℝ) (1 / 8) ∧
  (∀ j : Fin k, (extRegPts j).length = (C.extChains j).length) ∧
  bgRegPolys.length = C.bgCycles.length ∧
  (∀ idx < C.bgCycles.length,
    (bgRegPolys.getD idx []).length = (C.bgCycles.getD idx []).length) ∧
  (∀ j : Fin k, ∀ idx : ℕ, idx + 1 < (curledStrand j).length →
    let a := projXY ((curledStrand j).getD idx 0)
    let b := projXY ((curledStrand j).getD (idx + 1) 0)
    (idx = 0 → ∀ x ∈ segment ℝ a b,
      x ∈ segment ℝ (projXY (Z_pt ⟨2 * j.val + 1, by omega⟩)) (projXY (W_pt ⟨2 * j.val + 1, by omega⟩))) ∧
    (idx = (curledStrand j).length - 2 → ∀ x ∈ segment ℝ a b,
      x ∈ segment ℝ (projXY (W_pt ⟨2 * (C.nextIn j).val, by omega⟩))
                    (projXY (Z_pt ⟨2 * (C.nextIn j).val, by omega⟩))) ∧
    (idx ≠ 0 → idx ≠ (curledStrand j).length - 2 →
      ∀ x ∈ segment ℝ a b, x ∉ Metric.closedBall pStar r_mid)) ∧
  (∀ P ∈ bgRegPolys, ∀ idx < P.length,
    ∀ x ∈ segment ℝ (projXY (P.getD idx 0)) (projXY (P.getD ((idx + 1) % P.length) 0)),
      x ∉ Metric.closedBall pStar r_mid) ∧
  (∀ (s : Fin (2 * k)) (m : ℕ), m < 6 →
    let segG := segment ℝ (projXY ((gadOf s).getD m 0)) (projXY ((gadOf s).getD (m + 1) 0))
    (∀ (s' : Fin (2 * k)) (m' : ℕ), s' ≠ s → m' < 6 →
      Disjoint segG (segment ℝ (projXY ((gadOf s').getD m' 0)) (projXY ((gadOf s').getD (m' + 1) 0)))) ∧
    (∀ P ∈ bgRegPolys, ∀ idx < P.length,
      Disjoint segG (segment ℝ (projXY (P.getD idx 0)) (projXY (P.getD ((idx + 1) % P.length) 0)))) ∧
    (∀ (j : Fin k) (idx : ℕ), idx + 1 < (extRegPts j).length →
      Disjoint segG (segment ℝ (projXY ((extRegPts j).getD idx 0)) (projXY ((extRegPts j).getD (idx + 1) 0)))) ∧
    (∀ j : Fin k,
      let connOut := segment ℝ (projXY (W_pt ⟨2 * j.val + 1, by omega⟩)) (projXY ((extRegPts j).getD 0 0))
      if s.val = 2 * j.val + 1 ∧ m = 5 then
        segG ∩ connOut ⊆ {projXY (W_pt ⟨2 * j.val + 1, by omega⟩)}
      else
        Disjoint segG connOut) ∧
    (∀ j : Fin k,
      let connIn := segment ℝ (projXY ((extRegPts j).getD ((extRegPts j).length - 1) 0))
                              (projXY (W_pt ⟨2 * (C.nextIn j).val, by omega⟩))
      if s.val = 2 * (C.nextIn j).val ∧ m = 0 then
        segG ∩ connIn ⊆ {projXY (W_pt ⟨2 * (C.nextIn j).val, by omega⟩)}
      else
        Disjoint segG connIn))

def collarKeepOrbit {R : ℕ} {X : ℕ → R3 × ℝ} {v₀ k : ℕ}
    (C : StarCollarData R X v₀ k) (jDef : Fin k) (js : List (Fin k)) : List Bool :=
  (List.range js.length).flatMap (fun idx =>
    let j := js.getD idx jDef
    let jNext := js.getD ((idx + 1) % js.length) jDef
    (List.replicate 7 true ++ List.replicate (C.extChains j).length false ++ List.replicate 7 true) ++
    List.replicate (C.lowRuns jNext).length true)


def collarKeepFrame {R : ℕ} {X : ℕ → R3 × ℝ} {v₀ k : ℕ}
    (C : StarCollarData R X v₀ k) (jDef : Fin k) (orb_m : List (List (Fin k))) : List (List Bool) :=
  (orb_m.map (collarKeepOrbit C jDef)) ++
  (C.bgCycles.map (fun cyc => List.replicate cyc.length false))


def collarKeepMask {R : ℕ} {X : ℕ → R3 × ℝ} {v₀ k : ℕ}
    (C : StarCollarData R X v₀ k) (jDef : Fin k) (orb_m : List (List (Fin k)))
    (c v : ℕ) : Bool :=
  ((collarKeepFrame C jDef orb_m).getD c []).getD v false


def CurlGadgetStaticZones (R : ℕ) (X : ℕ → R3 × ℝ) (v₀ k : ℕ)
    (C : StarCollarData R X v₀ k) (d_sep δ_curl : ℝ) : Prop :=
  let VStar := (X v₀).1
  let pStar := projXY VStar
  let r_mid := C.ρ_out * C.r_ext
  let Q_star := fun s : Fin (2 * k) => plLevelPt X (X v₀).2 (C.bdyEdges s)
  let W_pt := fun s : Fin (2 * k) => (1 - C.ρ_out) • VStar + C.ρ_out • Q_star s
  let Z_pt := fun s : Fin (2 * k) => (1 - C.ρ_in) • VStar + C.ρ_in • Q_star s
  let inLeg := fun j : Fin k =>
    legCurlGadget (W_pt ⟨2 * j.val, by omega⟩) (Z_pt ⟨2 * j.val, by omega⟩) δ_curl
  let outLeg := fun j : Fin k =>
    legCurlGadget (Z_pt ⟨2 * j.val + 1, by omega⟩) (W_pt ⟨2 * j.val + 1, by omega⟩) δ_curl
  let gadOf := fun s : Fin (2 * k) =>
    if s.val % 2 = 0 then inLeg ⟨s.val / 2, by omega⟩ else outLeg ⟨s.val / 2, by omega⟩
  (∀ s : Fin (2 * k),
    (gadOf s).length = 7 ∧
    (if s.val % 2 = 0 then
       (gadOf s).getD 0 0 = W_pt s ∧ (gadOf s).getD 6 0 = Z_pt s
     else
       (gadOf s).getD 0 0 = Z_pt s ∧ (gadOf s).getD 6 0 = W_pt s)) ∧
  (∀ s : Fin (2 * k),
    (∀ x ∈ segment ℝ (projXY ((gadOf s).getD (if s.val % 2 = 0 then 5 else 0) 0))
                     (projXY ((gadOf s).getD (if s.val % 2 = 0 then 6 else 1) 0)),
      x ∈ segment ℝ (projXY (W_pt s)) (projXY (Z_pt s))) ∧
    (∀ m < 6, m ≠ (if s.val % 2 = 0 then 5 else 0) →
      ∀ x ∈ segment ℝ (projXY ((gadOf s).getD m 0)) (projXY ((gadOf s).getD (m + 1) 0)),
        r_mid < dist x pStar) ∧
    (∀ m < 7, m ≠ (if s.val % 2 = 0 then 6 else 0) →
      r_mid < dist (projXY ((gadOf s).getD m 0)) pStar)) ∧
  (∀ (s : Fin (2 * k)) (m : ℕ), m < 6 →
    ∀ x ∈ segment ℝ (projXY ((gadOf s).getD m 0)) (projXY ((gadOf s).getD (m + 1) 0)),
      polarRadius (x - pStar) ≤ C.r_ext ∧
      ∃ x₀ ∈ segment ℝ (projXY (W_pt s)) (projXY (Z_pt s)), dist x x₀ < d_sep / 3) ∧
  (∀ (s₁ s₂ : Fin (2 * k)), s₁ ≠ s₂ →
    (∀ m₁ < 6, ∀ m₂ < 6,
      Disjoint
        (segment ℝ (projXY ((gadOf s₁).getD m₁ 0)) (projXY ((gadOf s₁).getD (m₁ + 1) 0)))
        (segment ℝ (projXY ((gadOf s₂).getD m₂ 0)) (projXY ((gadOf s₂).getD (m₂ + 1) 0)))) ∧
    (∀ m₁ < 7, ∀ m₂ < 6,
      projXY ((gadOf s₁).getD m₁ 0) ∉
        segment ℝ (projXY ((gadOf s₂).getD m₂ 0)) (projXY ((gadOf s₂).getD (m₂ + 1) 0)))) ∧
  (∀ s : Fin (2 * k),
    (∀ m₁ < 7, ∀ m₂ < 7, projXY ((gadOf s).getD m₁ 0) = projXY ((gadOf s).getD m₂ 0) → m₁ = m₂) ∧
    (∀ m < 7, ∀ r < 6, ∀ α ∈ Set.Icc (0 : ℝ) 1,
      projXY ((gadOf s).getD m 0) =
        (1 - α) • projXY ((gadOf s).getD r 0) + α • projXY ((gadOf s).getD (r + 1) 0) →
      (m = r ∧ α = 0) ∨ (m = r + 1 ∧ α = 1)) ∧
    (∀ r₁ < 6, ∀ r₂ < 6, ∀ α₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ α₂ ∈ Set.Ioo (0 : ℝ) 1,
      (r₁, α₁) ≠ (r₂, α₂) →
      (1 - α₁) • projXY ((gadOf s).getD r₁ 0) + α₁ • projXY ((gadOf s).getD (r₁ + 1) 0) =
        (1 - α₂) • projXY ((gadOf s).getD r₂ 0) + α₂ • projXY ((gadOf s).getD (r₂ + 1) 0) →
      ((r₁ = 1 ∧ r₂ = 4 ∧ α₁ = 2 / 3 ∧ α₂ = 1 / 3) ∨
       (r₁ = 4 ∧ r₂ = 1 ∧ α₁ = 1 / 3 ∧ α₂ = 2 / 3)) ∧
      (let d₁ := projXY ((gadOf s).getD (r₁ + 1) 0) - projXY ((gadOf s).getD r₁ 0)
       let d₂ := projXY ((gadOf s).getD (r₂ + 1) 0) - projXY ((gadOf s).getD r₂ 0)
       d₁.1 * d₂.2 - d₁.2 * d₂.1 ≠ 0))) ∧
  (∀ s : Fin (2 * k),
    let q := projXY (Q_star s) - pStar
    let L_q := q.1 ^ 2 + q.2 ^ 2
    let f_s := fun p : ℝ × ℝ => (p.1 - pStar.1) * q.1 + (p.2 - pStar.2) * q.2
    16 * C.r_ext ^ 2 ≤ L_q ∧
    f_s (projXY (W_pt s)) = C.ρ_out * L_q ∧
    ∀ m < 7,
      if m = (if s.val % 2 = 0 then 0 else 6) then
        (gadOf s).getD m 0 = W_pt s
      else
        f_s (projXY ((gadOf s).getD m 0)) < C.ρ_out * L_q)


def CollarKeepAnatomy (R : ℕ) (X : ℕ → R3 × ℝ) (v₀ k : ℕ)
    (C : StarCollarData R X v₀ k) (orb_m : List (List (Fin k))) (δ_curl : ℝ) : Prop :=
  have hk_pos : 0 < k := by cases C.hk <;> omega
  let j0 : Fin k := ⟨0, hk_pos⟩
  let VStar := (X v₀).1
  let Q_star := fun s : Fin (2 * k) => plLevelPt X (X v₀).2 (C.bdyEdges s)
  let W_pt := fun s : Fin (2 * k) => (1 - C.ρ_out) • VStar + C.ρ_out • Q_star s
  let Z_pt := fun s : Fin (2 * k) => (1 - C.ρ_in) • VStar + C.ρ_in • Q_star s
  let S_pt := fun u : ℕ => (1 - C.ρ_in / 2) • VStar + (C.ρ_in / 2) • (X u).1
  let inLeg := fun j : Fin k =>
    legCurlGadget (W_pt ⟨2 * j.val, by omega⟩) (Z_pt ⟨2 * j.val, by omega⟩) δ_curl
  let outLeg := fun j : Fin k =>
    legCurlGadget (Z_pt ⟨2 * j.val + 1, by omega⟩) (W_pt ⟨2 * j.val + 1, by omega⟩) δ_curl
  let gadOf := fun s : Fin (2 * k) =>
    if s.val % 2 = 0 then inLeg ⟨s.val / 2, by omega⟩ else outLeg ⟨s.val / 2, by omega⟩
  let extBase := fun j : Fin k => (C.extChains j).map (plLevelPt X (X v₀).2)
  let bgBase := C.bgCycles.map (fun cyc => cyc.map (plLevelPt X (X v₀).2))
  let preStrand := fun j : Fin k => outLeg j ++ extBase j ++ inLeg (C.nextIn j)
  let lowCh := fun j : Fin k => (C.lowRuns j).map S_pt
  let chChainLow := fun j : Fin k =>
    [Z_pt ⟨2 * j.val, by omega⟩] ++ lowCh j ++ [Z_pt ⟨2 * j.val + 1, by omega⟩]
  let polys := assembleCollarFrame j0 preStrand lowCh bgBase orb_m
  let keep := collarKeepMask C j0 orb_m
  (∀ (P : List R3) (v : Fin P.length) (t : ℝ),
    t ∈ Set.Ico (v.val : ℝ) ((v.val : ℝ) + 1) →
    plCurve P t =
      (1 - (t - (v.val : ℝ))) • P[v.val]'v.isLt +
        (t - (v.val : ℝ)) • P[(v.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt v.isLt))) ∧
  ∃ (vTag eTag : ℕ → ℕ → (Fin (2 * k) × ℕ) ⊕ (Fin k × ℕ)),
    (∀ i₁ : Fin polys.length, ∀ v₁ : Fin (polys[i₁.val]'i₁.isLt).length,
      keep i₁.val v₁.val = true →
      ∀ i₂ : Fin polys.length, ∀ v₂ : Fin (polys[i₂.val]'i₂.isLt).length,
        keep i₂.val v₂.val = true →
        vTag i₁.val v₁.val = vTag i₂.val v₂.val →
        i₁ = i₂ ∧ v₁.val = v₂.val) ∧
    (∀ i : Fin polys.length, ∀ v : Fin (polys[i.val]'i.isLt).length,
      keep i.val v.val = true →
      match vTag i.val v.val with
      | Sum.inl (s, m) =>
          m < 7 ∧ (polys[i.val]'i.isLt)[v.val]'v.isLt = (gadOf s).getD m 0
      | Sum.inr (j, r) =>
          r < (C.lowRuns j).length ∧
            (polys[i.val]'i.isLt)[v.val]'v.isLt = (chChainLow j).getD (r + 1) 0) ∧
    (∀ i₁ : Fin polys.length, ∀ v₁ : Fin (polys[i₁.val]'i₁.isLt).length,
      keep i₁.val v₁.val = true →
      keep i₁.val ((v₁.val + 1) % (polys[i₁.val]'i₁.isLt).length) = true →
      ∀ i₂ : Fin polys.length, ∀ v₂ : Fin (polys[i₂.val]'i₂.isLt).length,
        keep i₂.val v₂.val = true →
        keep i₂.val ((v₂.val + 1) % (polys[i₂.val]'i₂.isLt).length) = true →
        eTag i₁.val v₁.val = eTag i₂.val v₂.val →
        i₁ = i₂ ∧ v₁.val = v₂.val) ∧
    (∀ i : Fin polys.length, ∀ v : Fin (polys[i.val]'i.isLt).length,
      keep i.val v.val = true →
      keep i.val ((v.val + 1) % (polys[i.val]'i.isLt).length) = true →
      let P := polys[i.val]'i.isLt
      let A := P[v.val]'v.isLt
      let B := P[(v.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt v.isLt))
      match eTag i.val v.val with
      | Sum.inl (s, m) =>
          m < 6 ∧ A = (gadOf s).getD m 0 ∧ B = (gadOf s).getD (m + 1) 0
      | Sum.inr (j, r) =>
          r < (C.lowRuns j).length + 1 ∧
            A = (chChainLow j).getD r 0 ∧ B = (chChainLow j).getD (r + 1) 0)

def CurledTemplateGadgetBlockSpec (polys : List (List R3)) (cBound : ℕ) (fullSpec : Bool) (G : List R3) : Prop :=
  G.length = 7 ∧
  ∀ (c off : ℕ),
    c < cBound →
    off + 6 < (polys.getD c []).length →
    (∀ m < 7, (polys.getD c []).getD (off + m) 0 = G.getD m 0) →
    (∀ cr ∈ rawPolyCrossings polys,
      (cr.cU = c → cr.kU ≠ off ∧ cr.kU ≠ off + 5) ∧
      (cr.cO = c → cr.kO ≠ off ∧ cr.kO ≠ off + 5)) ∧
    (fullSpec = true →
      (∃! cr : RawPolyCrossing, cr ∈ rawPolyCrossings polys ∧
        ((cr.cU = c ∧ cr.kU = off + 1) ∨ (cr.cO = c ∧ cr.kO = off + 1) ∨
         (cr.cU = c ∧ cr.kU = off + 4) ∨ (cr.cO = c ∧ cr.kO = off + 4))) ∧
      (∃ cr ∈ rawPolyCrossings polys,
        cr.cU = c ∧ cr.kU = off + 1 ∧ cr.cO = c ∧ cr.kO = off + 4 ∧ cr.isPos = true))
