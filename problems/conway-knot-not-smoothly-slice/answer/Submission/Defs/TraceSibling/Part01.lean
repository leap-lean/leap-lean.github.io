import ChallengeDeps
import Mathlib
import Submission.Defs.Shared.Part

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

def mirrorConwayDiagram : PlanarDiagram :=
  [(18, 2, 19, 1, true),   (2, 20, 3, 19, true),   (20, 13, 21, 14, false),
   (14, 4, 15, 3, true),   (4, 21, 5, 22, false),  (22, 16, 1, 15, true),
   (5, 8, 6, 9, false),    (9, 17, 10, 16, true),  (17, 11, 18, 10, true),
   (11, 6, 12, 7, false),  (7, 12, 8, 13, false)]


def rbgHalf4 : Set (R3 × ℝ) :=
  {q | q.2 < 0 ∧ ∀ u ∈ disk2,
    (1 / 256 : ℝ) <
      (q.1 0 - u.1) ^ 2 + (q.1 1 - u.2) ^ 2 + (q.1 2) ^ 2 +
        (q.2 + 64 * (1 - u.1 ^ 2 - u.2 ^ 2)) ^ 2}


def rbgInitAvoid3 : Set R3 :=
  rbgTorus3 ∪ {x | (x 0 - 1) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 ≤ (3 / 8 : ℝ) ^ 2}


def IsStdMeridian (G : Knot) : Prop :=
  ∀ θ : ℝ, G.curve θ =
    BraidClosure.mkR3 (1 + (1 / 4) * Real.cos θ) 0 ((1 / 4) * Real.sin θ)


def RBGTraceEmbedsInR4 (B : Knot) (b : ℤ) (G : Knot) (g : ℤ) : Prop :=
  ∃ τ_B τ_G : ℝ × (ℝ × ℝ) → R3,
  ∃ f₀ : R3 × ℝ → R3 × ℝ,
  ∃ f_B f_G : (ℝ × ℝ) × (ℝ × ℝ) → R3 × ℝ,
    IsFramedTube B b τ_B ∧
    IsFramedTube G g τ_G ∧
    Disjoint (τ_B '' Set.prod Set.univ (openDisk2 1)) rbgTorus3 ∧
    Disjoint (τ_G '' Set.prod Set.univ (openDisk2 1)) rbgTorus3 ∧
    Disjoint (τ_B '' Set.prod Set.univ (openDisk2 1))
      (τ_G '' Set.prod Set.univ (openDisk2 1)) ∧
    (ContDiffOn ℝ (⊤ : ℕ∞) f₀ rbgHalf4 ∧
      Set.InjOn f₀ rbgHalf4 ∧
      ∀ q ∈ rbgHalf4, DifferentiableAt ℝ f₀ q ∧ Function.Bijective (fderiv ℝ f₀ q)) ∧
    (ContDiffOn ℝ (⊤ : ℕ∞) f_B handle2 ∧
      Set.InjOn f_B handle2 ∧
      ∀ p ∈ handle2, DifferentiableAt ℝ f_B p ∧ Function.Bijective (fderiv ℝ f_B p)) ∧
    (ContDiffOn ℝ (⊤ : ℕ∞) f_G handle2 ∧
      Set.InjOn f_G handle2 ∧
      ∀ p ∈ handle2, DifferentiableAt ℝ f_G p ∧ Function.Bijective (fderiv ℝ f_G p)) ∧
    (∀ θ : ℝ, ∀ r ∈ Set.Ioo (1 : ℝ) 2, ∀ w ∈ openDisk2 (1 / 2),
      f_B ((r * Real.cos θ, r * Real.sin θ), w) = f₀ (τ_B (θ, w), 1 - r) ∧
      f_G ((r * Real.cos θ, r * Real.sin θ), w) = f₀ (τ_G (θ, w), 1 - r)) ∧
    (∀ q ∈ rbgHalf4, ∀ p ∈ handle2, f₀ q = f_B p → 1 < p.1.1 ^ 2 + p.1.2 ^ 2) ∧
    (∀ q ∈ rbgHalf4, ∀ p ∈ handle2, f₀ q = f_G p → 1 < p.1.1 ^ 2 + p.1.2 ^ 2) ∧
    Disjoint (f_B '' handle2) (f_G '' handle2)


def ProjectsDirectlyWith (K : Knot) (D : PlanarDiagram) (τ : ℤ → ℝ) : Prop :=
  isSingleKnotDiagramBool D = true ∧
  (∀ t : ℝ, deriv (projXY ∘ K.curve) t ≠ 0) ∧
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


def IsEastRayAlignedMirrorKnot (K : Knot) : Prop :=
  ∃ τ : ℤ → ℝ, ∃ δ_arc η_strip r_loc : ℝ,
    ProjectsDirectlyWith K mirrorConwayDiagram τ ∧
    0 < δ_arc ∧ 0 < η_strip ∧ 0 < r_loc ∧
    let t_mid := (τ 1 + τ 2) / 2
    τ 1 + 2 * δ_arc < t_mid ∧ t_mid + 2 * δ_arc < τ 2 ∧
    projXY (K.curve t_mid) = (0, 0) ∧
    (∀ t ∈ Set.Icc (t_mid - δ_arc) (t_mid + δ_arc),
      (deriv (projXY ∘ K.curve) t).2 < 0 ∧
      |(projXY (K.curve t)).1| < r_loc / 2) ∧
    (projXY (K.curve (t_mid + δ_arc))).2 < -2 * η_strip ∧
    2 * η_strip < (projXY (K.curve (t_mid - δ_arc))).2 ∧
    (∀ s ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
      (projXY (K.curve s)).2 ∈ Set.Icc (-2 * η_strip) (2 * η_strip) →
      -r_loc ≤ (projXY (K.curve s)).1 →
      ∃ m : ℤ, s + (m : ℝ) * (2 * Real.pi) ∈ Set.Ioo (t_mid - δ_arc) (t_mid + δ_arc))


def ProjectsPolygonalWith (V : List R3) (D : PlanarDiagram) (τ : ℤ → ℝ) : Prop :=
  3 ≤ V.length ∧
  isSingleKnotDiagramBool D = true ∧
  (∀ k : Fin V.length,
    projXY (V[(k.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) ≠
      projXY (V[k.val]'k.isLt)) ∧
  (∀ j : ℤ, ∀ t : ℝ,
    projXY (plCurve V (j : ℝ)) = projXY (plCurve V t) →
    ∃ m : ℤ, (j : ℝ) - t = (m : ℝ) * (V.length : ℝ)) ∧
  StrictMono τ ∧
  (∀ k : ℤ, τ (k + (2 * D.length : ℕ)) = τ k + (V.length : ℝ)) ∧
  (∀ k j : ℤ, τ k ≠ (j : ℝ)) ∧
  (∀ j k : ℤ, ∀ s ∈ Set.Ioo (τ j) (τ (j + 1)), ∀ t ∈ Set.Ioo (τ k) (τ (k + 1)),
    projXY (plCurve V s) = projXY (plCurve V t) →
    ∃ m : ℤ, s - t = (m : ℝ) * (V.length : ℝ)) ∧
  (∀ j k : ℤ, ∀ s ∈ Set.Ioo (τ j) (τ (j + 1)),
    projXY (plCurve V s) ≠ projXY (plCurve V (τ k))) ∧
  (∀ r : Fin D.length,
    let c := D[r.val]'r.isLt
    let u := τ (c.1 : ℤ)
    let o := τ (crossingOverIn c : ℤ)
    let vo := deriv (projXY ∘ plCurve V) o
    let vu := deriv (projXY ∘ plCurve V) u
    let det := vo.1 * vu.2 - vo.2 * vu.1
    projXY (plCurve V u) = projXY (plCurve V o) ∧
    projZ (plCurve V u) < projZ (plCurve V o) ∧
    (∀ r' : Fin D.length, r' ≠ r →
      projXY (plCurve V u) ≠ projXY (plCurve V (τ ((D[r'.val]'r'.isLt).1 : ℤ)))) ∧
    (if crossingIsPos c then 0 < det else det < 0))


def IsNormalizedMirrorPolygon (P : PLKnot) : Prop :=
  let N := P.vertices.length
  P.IsSimple ∧
  100 ≤ N ∧
  ∃ τ : ℤ → ℝ, ∃ k_ray : ℕ, ∃ η_ray : ℝ,
    ProjectsPolygonalWith P.vertices mirrorConwayDiagram τ ∧
    (∀ k : ℤ, Int.floor (τ k) + 8 ≤ Int.floor (τ (k + 1))) ∧
    (∀ i : Fin N,
      projZ (P.vertices[i.val]'i.isLt) =
        if ∃ r : Fin 11,
          let c := mirrorConwayDiagram[r.val]'r.isLt
          let m_r := ((Int.floor (τ (crossingOverIn c : ℤ))) % (N : ℤ)).toNat
          i.val = m_r ∨ i.val = (m_r + 1) % N
        then 1 else 0) ∧
    τ 1 + 3 < (k_ray : ℝ) ∧ (k_ray : ℝ) + 3 < τ 2 ∧
    0 < η_ray ∧
    let p_top := projXY (plCurve P.vertices (k_ray : ℝ))
    let p_bot := projXY (plCurve P.vertices ((k_ray : ℝ) + 1))
    p_bot.2 < -η_ray ∧ η_ray < p_top.2 ∧
    (∀ α ∈ Set.Icc (0 : ℝ) 1,
      let q := (1 - α) • p_top + α • p_bot
      q.2 ∈ Set.Icc (-η_ray) η_ray →
      ∀ x : ℝ, q.1 < x → (x, q.2) ∉ projXY '' P.image)

noncomputable def shiftedInscribedVertices (K : Knot) (θ₀ : ℝ) (N : ℕ) : List R3 :=
  List.ofFn (fun m : Fin N => K.curve (θ₀ + 2 * Real.pi * (m.val : ℝ) / (N : ℝ)))

def rbgClosedDisk2 (R : ℝ) : Set (ℝ × ℝ) :=
  {w | w.1 ^ 2 + w.2 ^ 2 ≤ R ^ 2}


def RBGGaussHomotopyInv : Prop :=
  ∀ γ₁ γ₂ : ℝ × ℝ → R3,
    ContDiff ℝ (⊤ : ℕ∞) γ₁ →
    (∀ u s : ℝ, γ₁ (u, s + 2 * Real.pi) = γ₁ (u, s)) →
    ContDiff ℝ (⊤ : ℕ∞) γ₂ →
    (∀ u t : ℝ, γ₂ (u, t + 2 * Real.pi) = γ₂ (u, t)) →
    (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ s t : ℝ, γ₁ (u, s) ≠ γ₂ (u, t)) →
    gaussLinking (fun s => γ₁ (1, s)) (fun t => γ₂ (1, t)) =
      gaussLinking (fun s => γ₁ (0, s)) (fun t => γ₂ (0, t))


def HasRBGHandle (K : Knot) (m : ℤ)
    (τ : ℝ × (ℝ × ℝ) → R3)
    (f₀ : R3 × ℝ → R3 × ℝ)
    (f₂ : (ℝ × ℝ) × (ℝ × ℝ) → R3 × ℝ) : Prop :=
  IsFramedTube K m τ ∧
  Disjoint (τ '' Set.prod Set.univ (openDisk2 1)) rbgTorus3 ∧
  (ContDiffOn ℝ (⊤ : ℕ∞) f₀ rbgHalf4 ∧
    Set.InjOn f₀ rbgHalf4 ∧
    ∀ q ∈ rbgHalf4, DifferentiableAt ℝ f₀ q ∧ Function.Bijective (fderiv ℝ f₀ q)) ∧
  (ContDiffOn ℝ (⊤ : ℕ∞) f₂ handle2 ∧
    Set.InjOn f₂ handle2 ∧
    ∀ p ∈ handle2, DifferentiableAt ℝ f₂ p ∧ Function.Bijective (fderiv ℝ f₂ p)) ∧
  (∀ θ : ℝ, ∀ r ∈ Set.Ioo (1 : ℝ) 2, ∀ w ∈ openDisk2 (1 / 2),
    f₂ ((r * Real.cos θ, r * Real.sin θ), w) = f₀ (τ (θ, w), 1 - r)) ∧
  (∀ q ∈ rbgHalf4, ∀ p ∈ handle2, f₀ q = f₂ p → 1 < p.1.1 ^ 2 + p.1.2 ^ 2)


def IsRBGBandSumTubes (K₁ : Knot) (m₁ : ℤ) (K₂ : Knot) (m₂ : ℤ)
    (K_sum : Knot) (m_sum : ℤ) (avoid : Set R3)
    (τ₁ τ₂ τ_sum : ℝ × (ℝ × ℝ) → R3) : Prop :=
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

def NormalizedMirrorData (P : PLKnot) (τ : ℤ → ℝ) (k_ray : ℕ) (η_ray : ℝ) : Prop :=
  let N := P.vertices.length
  P.IsSimple ∧
  100 ≤ N ∧
  ProjectsPolygonalWith P.vertices mirrorConwayDiagram τ ∧
  (∀ k : ℤ, Int.floor (τ k) + 8 ≤ Int.floor (τ (k + 1))) ∧
  (∀ i : Fin N,
    projZ (P.vertices[i.val]'i.isLt) =
      if ∃ r : Fin 11,
        let c := mirrorConwayDiagram[r.val]'r.isLt
        let m_r := ((Int.floor (τ (crossingOverIn c : ℤ))) % (N : ℤ)).toNat
        i.val = m_r ∨ i.val = (m_r + 1) % N
      then 1 else 0) ∧
  τ 1 + 3 < (k_ray : ℝ) ∧ (k_ray : ℝ) + 3 < τ 2 ∧
  0 < η_ray ∧
  let p_top := projXY (plCurve P.vertices (k_ray : ℝ))
  let p_bot := projXY (plCurve P.vertices ((k_ray : ℝ) + 1))
  p_bot.2 < -η_ray ∧ η_ray < p_top.2 ∧
  (∀ α ∈ Set.Icc (0 : ℝ) 1,
    let q := (1 - α) • p_top + α • p_bot
    q.2 ∈ Set.Icc (-η_ray) η_ray →
    ∀ x : ℝ, q.1 < x → (x, q.2) ∉ projXY '' P.image)


abbrev TargetCounts : Type := (ℕ × ℕ) × (Fin 22 → ℕ)


def ValidPosTarget (tc : TargetCounts) : Prop :=
  1 ≤ tc.1.1 ∧ 1 ≤ tc.1.2 ∧ ∀ a : Fin 22, 1 ≤ tc.2 a


def mirrorOverInList : List ℕ :=
  [1, 3, 6, 8, 10, 12, 13, 15, 16, 19, 21]


def arcStartIsOver (a : ℕ) : Bool :=
  mirrorOverInList.contains (if a == 1 then 22 else a - 1)


def arcEndIsOver (a : ℕ) : Bool :=
  mirrorOverInList.contains a


def arcEndCrossing (a : ℕ) : Fin 11 :=
  ((List.finRange 11).find? (fun r =>
    let c := mirrorConwayDiagram[r.val]'r.isLt
    (c.1 == a) || (crossingOverIn c == a))).getD ⟨0, by decide⟩


def arcStartCrossing (a : ℕ) : Fin 11 :=
  arcEndCrossing (if a == 1 then 22 else a - 1)


def arcTotalSegs (tc : TargetCounts) (a : ℕ) : ℕ :=
  (if arcStartIsOver a then 2 else 0) +
  (if a == 2 then tc.1.1 + 1 + tc.1.2
   else if h : a - 1 < 22 then tc.2 ⟨a - 1, h⟩ else 1) +
  (if arcEndIsOver a then 2 else 0)


def arc2QaIdx (tc : TargetCounts) : ℕ :=
  2 + tc.1.1


def arc2QbIdx (tc : TargetCounts) : ℕ :=
  3 + tc.1.1


def ValidSkelVert (tc : TargetCounts) : SkelVert → Prop
  | SkelVert.crossing _ => True
  | SkelVert.arcInt a k => 1 ≤ a ∧ a ≤ 22 ∧ 1 ≤ k ∧ k < arcTotalSegs tc a
  | SkelVert.box _ => True


def arcVertIDs (tc : TargetCounts) (a : ℕ) : List SkelVert :=
  [SkelVert.crossing (arcStartCrossing a)] ++
  ((List.range (arcTotalSegs tc a - 1)).map (fun j => SkelVert.arcInt a (j + 1))) ++
  [SkelVert.crossing (arcEndCrossing a)]


def chainAdjPairs {α : Type*} (L : List α) : List (α × α) :=
  (List.range (L.length - 1)).filterMap (fun k =>
    match L[k]?, L[k + 1]? with
    | some u, some v => some (u, v)
    | _, _ => none)


def skelKnotEdgeIDs (tc : TargetCounts) : List (SkelVert × SkelVert) :=
  ((List.range 22).map (· + 1)).flatMap (fun a => chainAdjPairs (arcVertIDs tc a))


def skelCollarEdgeIDs (tc : TargetCounts) : List (SkelVert × SkelVert) :=
  [(SkelVert.arcInt 2 (arc2QaIdx tc), SkelVert.box ⟨0, by decide⟩),
   (SkelVert.arcInt 2 (arc2QbIdx tc), SkelVert.box ⟨5, by decide⟩),
   (SkelVert.box ⟨5, by decide⟩, SkelVert.box ⟨0, by decide⟩),
   (SkelVert.box ⟨0, by decide⟩, SkelVert.box ⟨1, by decide⟩),
   (SkelVert.box ⟨1, by decide⟩, SkelVert.box ⟨2, by decide⟩),
   (SkelVert.box ⟨2, by decide⟩, SkelVert.box ⟨3, by decide⟩),
   (SkelVert.box ⟨3, by decide⟩, SkelVert.box ⟨4, by decide⟩),
   (SkelVert.box ⟨4, by decide⟩, SkelVert.box ⟨5, by decide⟩)]


def skelEdgeIDs (tc : TargetCounts) : List (SkelVert × SkelVert) :=
  skelKnotEdgeIDs tc ++ skelCollarEdgeIDs tc


def mirrorFacePorts (h : Fin 13) : List ℕ :=
  match h.val with
  | 0  => [4, 0, 33, 39, 43, 8]
  | 1  => [1, 7]
  | 2  => [2, 6, 14, 22]
  | 3  => [3, 21, 30, 34]
  | 4  => [5, 11, 15]
  | 5  => [9, 42, 24, 17]
  | 6  => [10, 16, 12]
  | 7  => [23, 13, 19]
  | 8  => [20, 18, 27, 31]
  | 9  => [37, 25, 41]
  | 10 => [32, 28, 26, 36]
  | 11 => [35, 29]
  | _  => [38, 40]


def rawFaceVertIDs (tc : TargetCounts) (h : Fin 13) : List SkelVert :=
  (mirrorFacePorts h).flatMap (fun p =>
    let a := (diagramAllArcsFlat mirrorConwayDiagram).getD p 0
    let ch := arcVertIDs tc a
    let dirCh := if refPortIn mirrorConwayDiagram p then ch.reverse else ch
    dirCh.dropLast)


def polyVertIDs (tc : TargetCounts) (f : Fin 14) : List SkelVert :=
  if f.val = 0 then
    rawFaceVertIDs tc ⟨0, by decide⟩
  else if h : f.val ≤ 11 then
    rawFaceVertIDs tc ⟨f.val + 1, by omega⟩
  else if f.val = 12 then
    [SkelVert.arcInt 2 (arc2QaIdx tc),
     SkelVert.arcInt 2 (arc2QbIdx tc),
     SkelVert.box ⟨5, by decide⟩,
     SkelVert.box ⟨0, by decide⟩]
  else
    let f1 := rawFaceVertIDs tc ⟨1, by decide⟩
    f1.drop (arc2QbIdx tc) ++ f1.take (arc2QaIdx tc + 1) ++
      [SkelVert.box ⟨0, by decide⟩, SkelVert.box ⟨1, by decide⟩,
       SkelVert.box ⟨2, by decide⟩, SkelVert.box ⟨3, by decide⟩,
       SkelVert.box ⟨4, by decide⟩, SkelVert.box ⟨5, by decide⟩]


def CombinatorialCellSpec (tc : TargetCounts) : Prop :=
  (∀ e ∈ skelEdgeIDs tc, ValidSkelVert tc e.1 ∧ ValidSkelVert tc e.2 ∧ e.1 ≠ e.2) ∧
  (∀ i₁ i₂ : Fin (skelEdgeIDs tc).length,
    let e₁ := (skelEdgeIDs tc)[i₁.val]'i₁.isLt
    let e₂ := (skelEdgeIDs tc)[i₂.val]'i₂.isLt
    (e₁ = e₂ ∨ e₁ = (e₂.2, e₂.1)) → i₁ = i₂) ∧
  (∀ f : Fin 14,
    3 ≤ (polyVertIDs tc f).length ∧
    (polyVertIDs tc f).Nodup ∧
    (∀ v ∈ polyVertIDs tc f, ValidSkelVert tc v) ∧
    ∀ i : Fin (polyVertIDs tc f).length,
      let u := (polyVertIDs tc f)[i.val]'i.isLt
      let v := (polyVertIDs tc f)[(i.val + 1) % (polyVertIDs tc f).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
      (u, v) ∈ skelEdgeIDs tc ∨ (v, u) ∈ skelEdgeIDs tc) ∧
  (∀ e ∈ skelEdgeIDs tc,
    ∃ f : Fin 14, ∃ i : Fin (polyVertIDs tc f).length,
      let u := (polyVertIDs tc f)[i.val]'i.isLt
      let v := (polyVertIDs tc f)[(i.val + 1) % (polyVertIDs tc f).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
      e = (u, v) ∨ e = (v, u))


def allKnotSegZPairs (tc : TargetCounts) : List (ℝ × ℝ) :=
  ((List.range 22).map (· + 1)).flatMap (fun a =>
    (if arcStartIsOver a then [(1, 1), (1, 0)] else []) ++
    List.replicate
      (if a == 2 then tc.1.1 + 1 + tc.1.2
       else if h : a - 1 < 22 then tc.2 ⟨a - 1, h⟩ else 1)
      ((0 : ℝ), (0 : ℝ)) ++
    (if arcEndIsOver a then [(0, 1), (1, 1)] else []))


noncomputable def baseZ0CountStd (τ : ℤ → ℝ) (a : ℕ) : ℕ :=
  let m₀ : ℤ := Int.floor (τ ((a : ℤ) - 1))
  let m₁ : ℤ := Int.floor (τ (a : ℤ))
  let firstInt : ℤ := if arcStartIsOver a then m₀ + 3 else m₀ + 1
  let lastInt : ℤ := if arcEndIsOver a then m₁ - 2 else m₁
  (lastInt + 1 - firstInt).toNat + 1


noncomputable def baseZ0CountsArc2 (τ : ℤ → ℝ) (k_ray : ℕ) : ℕ × ℕ :=
  let m₀ : ℤ := Int.floor (τ 1)
  let m₁ : ℤ := Int.floor (τ 2)
  (((k_ray : ℤ) + 1 - (m₀ + 3)).toNat + 1,
   (m₁ + 1 - ((k_ray : ℤ) + 1)).toNat + 1)


def ValidTargetFor (τ : ℤ → ℝ) (k_ray : ℕ) (tc : TargetCounts) : Prop :=
  ValidPosTarget tc ∧
  (baseZ0CountsArc2 τ k_ray).1 ≤ tc.1.1 ∧
  (baseZ0CountsArc2 τ k_ray).2 ≤ tc.1.2 ∧
  ∀ idx : Fin 22, baseZ0CountStd τ (idx.val + 1) ≤ tc.2 idx


noncomputable def subdivHeadParams (pts : List ℝ) (targetSegs : ℕ) : List ℝ :=
  match pts with
  | s₀ :: s₁ :: rest =>
      let curSegs := rest.length + 1
      let d := targetSegs - curSegs
      (List.ofFn (fun j : Fin (d + 1) =>
        s₀ + ((j.val : ℝ) / ((d + 1 : ℕ) : ℝ)) * (s₁ - s₀))) ++ (s₁ :: rest)
  | _ => pts


noncomputable def arc2ParamQaQb (P : PLKnot) (k_ray : ℕ) (η_ray : ℝ) : ℝ × ℝ :=
  let p_top := projXY (plCurve P.vertices (k_ray : ℝ))
  let p_bot := projXY (plCurve P.vertices ((k_ray : ℝ) + 1))
  let α_a := (p_top.2 - η_ray / 2) / (p_top.2 - p_bot.2)
  let α_b := (p_top.2 + η_ray / 2) / (p_top.2 - p_bot.2)
  ((k_ray : ℝ) + α_a, (k_ray : ℝ) + α_b)


noncomputable def arcParamList (P : PLKnot) (τ : ℤ → ℝ) (k_ray : ℕ) (η_ray : ℝ)
    (tc : TargetCounts) (a : ℕ) : List ℝ :=
  let t₀ := τ ((a : ℤ) - 1)
  let t₁ := τ (a : ℤ)
  let m₀ : ℤ := Int.floor t₀
  let m₁ : ℤ := Int.floor t₁
  let pre : List ℝ := if arcStartIsOver a then [t₀, ((m₀ + 1 : ℤ) : ℝ)] else []
  let suf : List ℝ := if arcEndIsOver a then [(m₁ : ℝ), t₁] else []
  if a == 2 then
    let qab := arc2ParamQaQb P k_ray η_ray
    let intsA := List.ofFn (fun j : Fin (((k_ray : ℤ) + 1 - (m₀ + 3)).toNat) =>
      ((m₀ + 3 + (j.val : ℤ) : ℤ) : ℝ))
    let intsB := List.ofFn (fun j : Fin ((m₁ + 1 - ((k_ray : ℤ) + 1)).toNat) =>
      (((k_ray : ℤ) + 1 + (j.val : ℤ) : ℤ) : ℝ))
    let baseA := [((m₀ + 2 : ℤ) : ℝ)] ++ intsA ++ [qab.1]
    let baseB := [qab.2] ++ intsB ++ [t₁]
    pre ++ subdivHeadParams baseA tc.1.1 ++ subdivHeadParams baseB tc.1.2
  else
    let s_lo : ℝ := if arcStartIsOver a then ((m₀ + 2 : ℤ) : ℝ) else t₀
    let s_hi : ℝ := if arcEndIsOver a then ((m₁ - 1 : ℤ) : ℝ) else t₁
    let firstInt : ℤ := if arcStartIsOver a then m₀ + 3 else m₀ + 1
    let lastInt : ℤ := if arcEndIsOver a then m₁ - 2 else m₁
    let intsM := List.ofFn (fun j : Fin ((lastInt + 1 - firstInt).toNat) =>
      ((firstInt + (j.val : ℤ) : ℤ) : ℝ))
    let baseM := [s_lo] ++ intsM ++ [s_hi]
    let targ := if h : a - 1 < 22 then tc.2 ⟨a - 1, h⟩ else 1
    pre ++ subdivHeadParams baseM targ ++ suf


noncomputable def evalBoxVert (R η_ray : ℝ) (b : Fin 6) : ℝ × ℝ :=
  match b.val with
  | 0 => (R, η_ray / 2)
  | 1 => (R, R)
  | 2 => (-R, R)
  | 3 => (-R, -R)
  | 4 => (R, -R)
  | _ => (R, -(η_ray / 2))


noncomputable def evalSkelVert (P : PLKnot) (τ : ℤ → ℝ) (k_ray : ℕ) (η_ray R : ℝ)
    (tc : TargetCounts) : SkelVert → ℝ × ℝ
  | SkelVert.crossing r =>
      let c := mirrorConwayDiagram[r.val]'r.isLt
      projXY (plCurve P.vertices (τ (c.1 : ℤ)))
  | SkelVert.arcInt a k =>
      projXY (plCurve P.vertices ((arcParamList P τ k_ray η_ray tc a).getD k 0))
  | SkelVert.box b =>
      evalBoxVert R η_ray b


noncomputable def singleKnotEdges3D (P : PLKnot) (τ : ℤ → ℝ) (k_ray : ℕ) (η_ray : ℝ)
    (tc : TargetCounts) : List (R3 × R3) :=
  ((List.range 22).map (· + 1)).flatMap (fun a =>
    chainAdjPairs ((arcParamList P τ k_ray η_ray tc a).map (plCurve P.vertices)))


noncomputable def singleFacePoly2D (P : PLKnot) (τ : ℤ → ℝ) (k_ray : ℕ) (η_ray R : ℝ)
    (tc : TargetCounts) (f : Fin 14) : List (ℝ × ℝ) :=
  (polyVertIDs tc f).map (evalSkelVert P τ k_ray η_ray R tc)


def ArcParamSpec (P : PLKnot) (τ : ℤ → ℝ) (k_ray : ℕ) (η_ray R : ℝ)
    (tc : TargetCounts) : Prop :=
  (let qab := arc2ParamQaQb P k_ray η_ray
   (k_ray : ℝ) < qab.1 ∧ qab.1 < qab.2 ∧ qab.2 < (k_ray : ℝ) + 1 ∧
   (arcParamList P τ k_ray η_ray tc 2).getD (arc2QaIdx tc) 0 = qab.1 ∧
   (arcParamList P τ k_ray η_ray tc 2).getD (arc2QbIdx tc) 0 = qab.2) ∧
  ∀ a : ℕ, 1 ≤ a → a ≤ 22 →
    let pts := arcParamList P τ k_ray η_ray tc a
    pts.length = arcTotalSegs tc a + 1 ∧
    (arcVertIDs tc a).map (evalSkelVert P τ k_ray η_ray R tc) =
      pts.map (projXY ∘ plCurve P.vertices) ∧
    (∀ h0 : 0 < pts.length, pts[0]'h0 = τ ((a : ℤ) - 1)) ∧
    (∀ hL : arcTotalSegs tc a < pts.length, pts[arcTotalSegs tc a]'hL = τ (a : ℤ)) ∧
    (∀ i : ℕ, ∀ hi1 : i + 1 < pts.length,
      let s₀ := pts[i]'(Nat.lt_of_succ_lt hi1)
      let s₁ := pts[i + 1]'hi1
      s₀ < s₁ ∧ ∃ m : ℤ, (m : ℝ) ≤ s₀ ∧ s₁ ≤ (m : ℝ) + 1) ∧
    (⋃ uv ∈ chainAdjPairs (arcVertIDs tc a),
      segment ℝ (evalSkelVert P τ k_ray η_ray R tc uv.1)
        (evalSkelVert P τ k_ray η_ray R tc uv.2)) =
      (projXY ∘ plCurve P.vertices) '' Set.Icc (τ ((a : ℤ) - 1)) (τ (a : ℤ))

def frame8BlueQ64 : List (ℤ × ℤ × ℤ) :=
  [(-77, 1, -16), (-41, 0, -16), (17, -9, 32), (19, -10, 32), (20, -11, 32),
   (22, -12, 32), (21, -16, 32), (15, -17, 16), (-83, -8, 32)]


def frame8GreenQ64 : List (ℤ × ℤ × ℤ) :=
  [(37, -4, 32), (90, -6, 32), (98, -3, 32), (99, 77, 32), (91, 80, 32),
   (-38, 82, 32), (-46, 65, 32), (-46, 65, -16), (-20, 34, -16), (18, 40, 32),
   (100, -6, 16), (86, -50, 32), (39, -74, 32), (39, -74, -16), (12, -35, -16),
   (31, -37, 32), (40, -44, 32), (48, -51, 32), (55, -55, 32), (73, -52, 32),
   (74, -35, 32), (74, -35, -16), (35, -18, -16), (20, -12, 16), (20, -12, 32),
   (19, -12, 32), (17, -13, 32), (15, -15, 32), (20, -18, 32), (34, -21, -16),
   (72, -40, -16), (72, -40, 32), (58, -51, 32), (50, -47, 32), (42, -41, 32),
   (33, -34, 32), (7, -31, 32), (7, -37, -16), (30, -78, -16), (92, -56, 32),
   (107, 16, 16), (15, 47, 32), (-17, 36, -16), (-36, 72, -16), (-36, 72, 32),
   (88, 76, 32), (96, 3, 32), (81, -2, 32), (81, -2, -16), (41, -3, -16)]


noncomputable def frame8BlueVerts : List R3 :=
  frame8BlueQ64.map q64ToR3


noncomputable def frame8GreenVerts : List R3 :=
  frame8GreenQ64.map q64ToR3


def IsFrame8Checkpoint (B₈ G₈ : Knot) : Prop :=
  B₈.curve = smoothCornerRound frame8BlueVerts (1 / 1024 : ℝ) ∧
  G₈.curve = smoothCornerRound frame8GreenVerts (1 / 1024 : ℝ)


def AvoidElementaryExpand (avoid : Set R3) (V₁ V₂ : List R3) : Prop :=
  ∃ L₁ : List R3, ∃ A B C : R3, ∃ L₂ : List R3,
    V₁ = L₁ ++ [A, C] ++ L₂ ∧
    V₂ = L₁ ++ [A, B, C] ++ L₂ ∧
    ¬ Collinear ℝ ({A, B, C} : Set R3) ∧
    plPolyImage V₁ ∩ convexHull ℝ ({A, B, C} : Set R3) = segment ℝ A C ∧
    Disjoint (convexHull ℝ ({A, B, C} : Set R3)) avoid


def AvoidCollinearSubdiv (V₁ V₂ : List R3) : Prop :=
  ∃ L₁ : List R3, ∃ A C : R3, ∃ L₂ : List R3,
    V₁ = L₁ ++ [A, C] ++ L₂ ∧
    V₂ = L₁ ++ [A, (1 / 2 : ℝ) • (A + C), C] ++ L₂


def AvoidPLStep (avoid : Set R3) (V₁ V₂ : List R3) : Prop :=
  IsSimplePoly V₁ ∧ IsSimplePoly V₂ ∧
  Disjoint (plPolyImage V₁) avoid ∧ Disjoint (plPolyImage V₂) avoid ∧
  (CyclicShiftStep V₁ V₂ ∨ ReverseStep V₁ V₂ ∨
   AvoidCollinearSubdiv V₁ V₂ ∨ AvoidCollinearSubdiv V₂ V₁ ∨
   AvoidElementaryExpand avoid V₁ V₂ ∨ AvoidElementaryExpand avoid V₂ V₁)


def AvoidPLChainIsoProp : Prop :=
  ∀ (avoid : Set R3), IsClosed avoid →
  ∀ (P₁ P₂ : PLKnot), P₁.IsSimple → P₂.IsSimple →
    Disjoint (plPolyImage P₁.vertices) avoid →
    Relation.ReflTransGen (AvoidPLStep avoid) P₁.vertices P₂.vertices →
    ∀ (ε₁ ε₂ : ℝ),
      ValidRoundingRadius P₁.vertices ε₁ →
      ValidRoundingRadius P₂.vertices ε₂ →
      (∀ k : Fin P₁.vertices.length, Disjoint (cornerTri P₁.vertices ε₁ k) avoid) →
      (∀ k : Fin P₂.vertices.length, Disjoint (cornerTri P₂.vertices ε₂ k) avoid) →
      ∀ (K₁ K₂ : Knot),
        K₁.curve = smoothCornerRound P₁.vertices ε₁ →
        K₂.curve = smoothCornerRound P₂.vertices ε₂ →
        ∃ Ψ : AmbientIsotopy,
          (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ avoid, Ψ.H t x = x) ∧
          Ψ.H 1 '' Set.range K₁.curve = Set.range K₂.curve

noncomputable def rbgTauRin (p : ℝ × (ℝ × ℝ)) : R3 :=
  BraidClosure.mkR3
    ((3 / 4 + (1 / 1024 : ℝ) * p.2.1) * Real.cos p.1)
    ((3 / 4 + (1 / 1024 : ℝ) * p.2.1) * Real.sin p.1)
    (-(1 / 1024 : ℝ) * p.2.2)

def portStepVert (tc : TargetCounts) (p : ℕ) : SkelVert :=
  let a := (diagramAllArcsFlat mirrorConwayDiagram).getD p 0
  let ch := arcVertIDs tc a
  let dirCh := if refPortIn mirrorConwayDiagram p then ch.reverse else ch
  dirCh.getD 1 (SkelVert.crossing ⟨0, by decide⟩)


def mirrorWitnessPorts (h : Fin 13) : List ℕ :=
  match h.val with
  | 2  => [1]
  | 3  => [1]
  | 4  => [4]
  | 5  => [4, 8]
  | 6  => [4, 8]
  | 7  => [1, 22]
  | 8  => [1, 22]
  | 9  => [1, 34, 36]
  | 10 => [1, 34]
  | 11 => [1, 34]
  | 12 => [1, 34, 36]
  | _  => []


noncomputable def portRayVec (V : List R3) (τ : ℤ → ℝ) (r : Fin 11) (j : ℕ) : ℝ × ℝ :=
  let c := mirrorConwayDiagram[r.val]'r.isLt
  let u := τ (c.1 : ℤ)
  let o := τ (crossingOverIn c : ℤ)
  let vu := deriv (projXY ∘ plCurve V) u
  let vo := deriv (projXY ∘ plCurve V) o
  match j % 4 with
  | 0 => -vu
  | 1 => if crossingIsPos c then vo else -vo
  | 2 => vu
  | _ => if crossingIsPos c then -vo else vo

noncomputable def rbgTrap (x : ℝ) : ℝ :=
  (8 / 7 : ℝ) *
    intervalIntegral (fun t => symmStep (8 * t) * symmStep (8 * (1 - t))) 0 x MeasureTheory.volume


noncomputable def rbgWaistCap (φ : ℝ) : ℝ :=
  let s2 := (Real.sin φ) ^ 2
  let w := rbgTrap ((s2 - 1 / 2) / (1 / 4))
  (3 / 4 : ℝ) / Real.sqrt ((1 - w) + w * s2)


def rbgDiskShift2 (c R : ℝ) : Set (ℝ × ℝ) :=
  {w | (w.1 - c) ^ 2 + w.2 ^ 2 ≤ R ^ 2}


def rbgBandCore3 (τ₁ τ₂ β_box : ℝ × (ℝ × ℝ) → R3) : Set R3 :=
  (τ₁ '' Set.prod (Set.Icc 0 (2 * Real.pi)) (rbgClosedDisk2 (1 / 2))) ∪
  (τ₂ '' Set.prod (Set.Icc 0 (2 * Real.pi)) (rbgDiskShift2 (1 / 4) (1 / 16))) ∪
  (β_box '' Set.prod (Set.Icc (-9 / 8 : ℝ) (9 / 8))
    (Set.prod (Set.Icc (-27 / 32 : ℝ) (27 / 32)) (Set.Icc (-1 / 4 : ℝ) (1 / 4))))


def rbgBandSupp3 (τ₁ τ₂ β_box : ℝ × (ℝ × ℝ) → R3) : Set R3 :=
  (τ₁ '' Set.prod (Set.Icc 0 (2 * Real.pi)) (rbgClosedDisk2 (3 / 4))) ∪
  (τ₂ '' Set.prod (Set.Icc 0 (2 * Real.pi)) (rbgDiskShift2 (1 / 4) (1 / 8))) ∪
  (β_box '' Set.prod (Set.Icc (-5 / 4 : ℝ) (5 / 4))
    (Set.prod (Set.Icc (-7 / 8 : ℝ) (7 / 8)) (Set.Icc (-1 / 2 : ℝ) (1 / 2))))


def IsRBGBandSumWitness (K₁ : Knot) (m₁ : ℤ) (K₂ : Knot) (m₂ : ℤ)
    (K_sum : Knot) (m_sum : ℤ) (avoid : Set R3)
    (τ₁ τ₂ τ_sum : ℝ × (ℝ × ℝ) → R3)
    (ε : ℝ) (β_box : ℝ × (ℝ × ℝ) → R3)
    (δ₁ δ₂ θ_b θ_c θ_d : ℝ) (σ₁ σ₂ : ℝ → ℝ) (γ₁ γ₂ : ℝ → ℝ × ℝ) : Prop :=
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


def IsPlanarDogBoneSpec (U_DB Ω_DB : Set (ℝ × ℝ))
    (R_R R_L R_bulb : ℝ → ℝ) (γ_bdry : ℝ × ℝ → ℝ × ℝ) : Prop :=
  IsOpen U_DB ∧ Ω_DB ⊆ U_DB ∧
  ContDiff ℝ (⊤ : ℕ∞) R_R ∧ (∀ φ, R_R (φ + 2 * Real.pi) = R_R φ) ∧ (∀ φ, 0 < R_R φ) ∧
  ContDiff ℝ (⊤ : ℕ∞) R_L ∧ (∀ φ, R_L (φ + 2 * Real.pi) = R_L φ) ∧ (∀ φ, 0 < R_L φ) ∧
  ContDiff ℝ (⊤ : ℕ∞) R_bulb ∧ (∀ ψ, R_bulb (ψ + 2 * Real.pi) = R_bulb ψ) ∧ (∀ ψ, 0 < R_bulb ψ) ∧
  (∀ φ : ℝ, Real.cos φ ≤ 0 →
    ((R_R φ * Real.cos φ) / (15 / 16)) ^ 16 + ((R_R φ * Real.sin φ) / (98 / 128)) ^ 16 < 3 / 4) ∧
  (∀ φ : ℝ, 0 ≤ Real.cos φ → R_R φ = rbgWaistCap φ) ∧
  (∀ φ : ℝ, 0 ≤ Real.cos φ →
    ((R_L φ * Real.cos φ) / (15 / 16)) ^ 16 + ((R_L φ * Real.sin φ) / (98 / 128)) ^ 16 < 3 / 4) ∧
  (∀ φ : ℝ, Real.cos φ ≤ 0 → R_L φ = rbgWaistCap φ) ∧
  (∀ ψ : ℝ, 0 < Real.cos ψ → |Real.sin ψ| ≤ (9 / 2) * Real.cos ψ →
    R_bulb ψ = (1 / 4) / Real.cos ψ) ∧
  (∀ ψ : ℝ, -1 + R_bulb ψ * Real.cos ψ ≤ -3 / 4 ∧
    ((-R_bulb ψ * Real.sin ψ) / 9) ^ 2 + ((-1 + R_bulb ψ * Real.cos ψ + 9 / 5) / (29 / 20)) ^ 2 < 4 / 5) ∧
  (Ω_DB =
    {p : ℝ × ℝ | |p.2| ≤ 3 / 4 ∧ |p.1| ≤ 1 ∧
      R_R (polarAngle (p.1 - 1, p.2)) ^ 2 ≤ (p.1 - 1) ^ 2 + p.2 ^ 2 ∧
      R_L (polarAngle (p.1 + 1, p.2)) ^ 2 ≤ (p.1 + 1) ^ 2 + p.2 ^ 2} ∪
    {p : ℝ × ℝ | p.2 ≤ -3 / 4 ∧ p.1 ^ 2 + (p.2 + 1) ^ 2 ≤ R_bulb (polarAngle (p.2 + 1, -p.1)) ^ 2} ∪
    {p : ℝ × ℝ | 3 / 4 ≤ p.2 ∧ p.1 ^ 2 + (p.2 - 1) ^ 2 ≤ R_bulb (polarAngle (1 - p.2, p.1)) ^ 2}) ∧
  ContDiff ℝ (⊤ : ℕ∞) γ_bdry ∧
  (∀ θ t, γ_bdry (θ + 2 * Real.pi, t) = γ_bdry (θ, t)) ∧
  Set.InjOn γ_bdry (Set.prod (Set.Ico 0 (2 * Real.pi)) (Set.Ioo (-1 / 64 : ℝ) (1 / 8))) ∧
  (∀ θ : ℝ, ∀ t ∈ Set.Ioo (-1 / 64 : ℝ) (1 / 8),
    γ_bdry (θ, t) ∈ U_DB ∧
    0 < det2Linear (fderiv ℝ γ_bdry (θ, t)) ∧
    (0 ≤ t ↔ γ_bdry (θ, t) ∈ Ω_DB) ∧
    (t = 0 ↔ γ_bdry (θ, t) ∈ frontier Ω_DB))


def IsAlignedRibbonDiskChart (ε : ℝ) (τ₁ τ₂ β_box τ_sum : ℝ × (ℝ × ℝ) → R3)
    (r_col c₀ : ℝ) (V₁ V₂ : Set (ℝ × ℝ)) (ψ₁ ψ₂ : ℝ × ℝ → ℝ × ℝ)
    (Sigma_disk : (ℝ × ℝ) × ℝ → R3) : Prop :=
  r_col ∈ Set.Ioo (1 / 2 : ℝ) (3 / 4) ∧
  c₀ ∈ Set.Ioo (0 : ℝ) (1 / 8) ∧
  IsOpen V₁ ∧ IsOpen V₂ ∧ Disjoint V₁ V₂ ∧
  V₁ ⊆ openDisk2 r_col ∧ V₂ ⊆ openDisk2 r_col ∧
  ContDiffOn ℝ (⊤ : ℕ∞) ψ₁ V₁ ∧ Set.BijOn ψ₁ V₁ (openDisk2 (7 / 4)) ∧
  (∀ z ∈ V₁, DifferentiableAt ℝ ψ₁ z ∧ Function.Bijective (fderiv ℝ ψ₁ z)) ∧
  ContDiffOn ℝ (⊤ : ℕ∞) ψ₂ V₂ ∧ Set.BijOn ψ₂ V₂ (openDisk2 (7 / 4)) ∧
  (∀ z ∈ V₂, DifferentiableAt ℝ ψ₂ z ∧ Function.Bijective (fderiv ℝ ψ₂ z)) ∧
  let C₁_unit := {z ∈ V₁ | z ∈ ψ₁ ⁻¹' rbgClosedDisk2 1}
  let C₂_unit := {z ∈ V₂ | z ∈ ψ₂ ⁻¹' rbgClosedDisk2 1}
  let U_pants := openDisk2 ((3 / 4 + 7 / 8) / 2) \ (C₁_unit ∪ C₂_unit)
  IsClosed C₁_unit ∧ IsClosed C₂_unit ∧
  ContDiffOn ℝ (⊤ : ℕ∞) Sigma_disk (Set.prod U_pants (Set.Ioo (-1 / 2 : ℝ) (1 / 2))) ∧
  Set.InjOn Sigma_disk (Set.prod U_pants (Set.Ioo (-1 / 2 : ℝ) (1 / 2))) ∧
  (∀ p ∈ Set.prod U_pants (Set.Ioo (-1 / 2 : ℝ) (1 / 2)),
    DifferentiableAt ℝ Sigma_disk p ∧
    Function.Bijective (fderiv ℝ Sigma_disk p) ∧
    Sigma_disk p ∈ rbgBandCore3 τ₁ τ₂ β_box) ∧
  (∀ z ∈ V₁, ∀ r₁ ∈ Set.Ioo (1 : ℝ) (7 / 4), ∀ α : ℝ,
    ψ₁ z = (r₁ * Real.cos α, r₁ * Real.sin α) →
    ∀ z_n ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
      Sigma_disk (z, z_n) = τ₁ (α, (-3 / 16 + (1 / 8) * (r₁ - 6 / 5), (1 / 2) * z_n))) ∧
  (∀ z ∈ V₂, ∀ r₂ ∈ Set.Ioo (1 : ℝ) (7 / 4), ∀ β : ℝ,
    ψ₂ z = (r₂ * Real.cos β, r₂ * Real.sin β) →
    ∀ z_n ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
      Sigma_disk (z, z_n) =
        τ₂ (ε * β, (1 / 4 + (1 / 8) * (-3 / 16 + (1 / 8) * (r₂ - 6 / 5)), (1 / 16) * ε * z_n))) ∧
  (∀ r ∈ Set.Ioo r_col ((3 / 4 + 7 / 8) / 2), ∀ θ : ℝ,
    ∀ z_n ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
      Sigma_disk ((r * Real.cos θ, r * Real.sin θ), z_n) =
        τ_sum (θ, (-c₀ * (3 / 4 - r), z_n)))

def IsRBGFlatBulbBase (R_bulb ρ_lobe : ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) R_bulb ∧
  (∀ ψ : ℝ, R_bulb (ψ + 2 * Real.pi) = R_bulb ψ) ∧
  (∀ ψ : ℝ, 0 < R_bulb ψ) ∧
  (∀ ψ : ℝ, 0 < Real.cos ψ → |Real.sin ψ| ≤ (9 / 2) * Real.cos ψ →
    R_bulb ψ = (1 / 4) / Real.cos ψ) ∧
  (∀ ψ : ℝ, -1 + R_bulb ψ * Real.cos ψ ≤ -3 / 4 ∧
    ((-R_bulb ψ * Real.sin ψ) / 9) ^ 2 +
      ((-1 + R_bulb ψ * Real.cos ψ + 9 / 5) / (29 / 20)) ^ 2 < 4 / 5) ∧
  ContDiff ℝ (⊤ : ℕ∞) ρ_lobe ∧
  (∀ r : ℝ, 1 / 8 ≤ deriv ρ_lobe r) ∧
  StrictMono ρ_lobe ∧
  (∀ r : ℝ, r ≤ 7 / 4 → ρ_lobe r = -3 / 16 + (1 / 8) * (r - 6 / 5)) ∧
  (∀ r : ℝ, 48 / 25 ≤ r → ρ_lobe r = r - 2) ∧
  (∀ r ∈ Set.Ioo (1 : ℝ) (101 / 50), |ρ_lobe r| ≤ 17 / 80)


def IsRBGFlatBulbChart (δ : ℝ) (R_bulb : ℝ → ℝ) (G φ : ℝ × ℝ → ℝ × ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) G ∧
  ContDiff ℝ (⊤ : ℕ∞) φ ∧
  (∀ z : ℝ × ℝ, φ (G z) = z) ∧
  (∀ p : ℝ × ℝ, G (φ p) = p) ∧
  (∀ z : ℝ × ℝ, 0 < det2Linear (fderiv ℝ G z) ∧ Function.Bijective (fderiv ℝ G z)) ∧
  (∀ p : ℝ × ℝ, 0 < det2Linear (fderiv ℝ φ p) ∧ Function.Bijective (fderiv ℝ φ p)) ∧
  G '' rbgClosedDisk2 2 =
    {p : ℝ × ℝ | p.2 ≤ -3 / 4 ∧ p.1 ^ 2 + (p.2 + 1) ^ 2 ≤ R_bulb (polarAngle (p.2 + 1, -p.1)) ^ 2} ∧
  (∀ z ∈ openDisk2 (101 / 50), (G z).2 < -299 / 400) ∧
  (∀ z ∈ rbgClosedDisk2 (7 / 4), (G z).2 ≤ -25 / 32) ∧
  (∀ r ∈ Set.Ico (48 / 25 : ℝ) (101 / 50),
    ∀ α ∈ Set.Icc (-(9 / 8) * δ) ((9 / 8) * δ),
      G (r * Real.cos α, r * Real.sin α) = (-α / δ, -3 / 4 + (1 / 8) * (r - 2))) ∧
  (∀ z ∈ openDisk2 (101 / 50),
    |(G z).1| < 9 / 8 → -19 / 25 < (G z).2 →
    ∃ r ∈ Set.Ioo (48 / 25 : ℝ) (101 / 50),
      ∃ α ∈ Set.Ioo (-(9 / 8) * δ) ((9 / 8) * δ),
        z = (r * Real.cos α, r * Real.sin α)) ∧
  (∀ r ∈ Set.Ioo (2 : ℝ) (101 / 50),
    ∀ α ∈ Set.Ioo δ (2 * Real.pi - δ),
      1 < |(G (r * Real.cos α, r * Real.sin α)).1| ∨
      (G (r * Real.cos α, r * Real.sin α)).2 < -3 / 4)


def IsRBGWaistProfilePair (θ_b θ_c θ_d : ℝ) (γ₁ γ₂ : ℝ → ℝ × ℝ)
    (R_R R_L : ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) R_R ∧ (∀ φ, R_R (φ + 2 * Real.pi) = R_R φ) ∧
  (∀ φ, 0 < R_R φ ∧ R_R φ < 5 / 4) ∧
  ContDiff ℝ (⊤ : ℕ∞) R_L ∧ (∀ φ, R_L (φ + 2 * Real.pi) = R_L φ) ∧
  (∀ φ, 0 < R_L φ ∧ R_L φ < 5 / 4) ∧
  (∀ φ : ℝ, Real.cos φ ≤ 0 →
    ((R_R φ * Real.cos φ) / (15 / 16)) ^ 16 + ((R_R φ * Real.sin φ) / (98 / 128)) ^ 16 < 3 / 4) ∧
  (∀ φ : ℝ, 0 ≤ Real.cos φ → R_R φ = rbgWaistCap φ) ∧
  (∀ φ : ℝ, 0 ≤ Real.cos φ →
    ((R_L φ * Real.cos φ) / (15 / 16)) ^ 16 + ((R_L φ * Real.sin φ) / (98 / 128)) ^ 16 < 3 / 4) ∧
  (∀ φ : ℝ, Real.cos φ ≤ 0 → R_L φ = rbgWaistCap φ) ∧
  (∀ θ ∈ Set.Icc θ_b θ_c,
    (-(γ₁ θ).1 - 1) ^ 2 + (γ₁ θ).2 ^ 2 = R_R (polarAngle (-(γ₁ θ).1 - 1, (γ₁ θ).2)) ^ 2) ∧
  (∀ φ : ℝ, Real.cos φ ≤ 0 →
    ∃ θ ∈ Set.Icc θ_b θ_c,
      (1 + R_R φ * Real.cos φ, R_R φ * Real.sin φ) = (-(γ₁ θ).1, (γ₁ θ).2)) ∧
  (∀ θ ∈ Set.Icc θ_d (2 * Real.pi),
    (-(γ₂ θ).1 + 1) ^ 2 + (γ₂ θ).2 ^ 2 = R_L (polarAngle (-(γ₂ θ).1 + 1, (γ₂ θ).2)) ^ 2) ∧
  (∀ φ : ℝ, 0 ≤ Real.cos φ →
    ∃ θ ∈ Set.Icc θ_d (2 * Real.pi),
      (-1 + R_L φ * Real.cos φ, R_L φ * Real.sin φ) = (-(γ₂ θ).1, (γ₂ θ).2))


def IsRBGThickenedRibbon3D (ε : ℝ) (τ₁ τ₂ β_box : ℝ × (ℝ × ℝ) → R3)
    (ρ_lobe : ℝ → ℝ) (G₁ φ₁ G₂ φ₂ : ℝ × ℝ → ℝ × ℝ)
    (U_DB : Set (ℝ × ℝ)) (Sigma_3D : (ℝ × ℝ) × ℝ → R3) : Prop :=
  let W₁ := G₁ '' openDisk2 (7 / 4)
  let W₂ := G₂ '' openDisk2 (7 / 4)
  let K₁_u := {p ∈ W₁ | p ∈ φ₁ ⁻¹' rbgClosedDisk2 1}
  let K₂_u := {p ∈ W₂ | p ∈ φ₂ ⁻¹' rbgClosedDisk2 1}
  U_DB =
    (G₁ '' openDisk2 (101 / 50)) ∪
    (Set.Ioo (-9 / 8 : ℝ) (9 / 8) ×ˢ Set.Ioo (-19 / 25 : ℝ) (19 / 25)) ∪
    (G₂ '' openDisk2 (101 / 50)) ∧
  IsOpen U_DB ∧ IsOpen W₁ ∧ IsOpen W₂ ∧ Disjoint W₁ W₂ ∧
  IsClosed K₁_u ∧ IsClosed K₂_u ∧
  ContDiffOn ℝ (⊤ : ℕ∞) Sigma_3D
    (Set.prod (U_DB \ (K₁_u ∪ K₂_u)) (Set.Ioo (-1 / 2 : ℝ) (1 / 2))) ∧
  Set.InjOn Sigma_3D
    (Set.prod (U_DB \ (K₁_u ∪ K₂_u)) (Set.Ioo (-1 / 2 : ℝ) (1 / 2))) ∧
  (∀ q ∈ Set.prod (U_DB \ (K₁_u ∪ K₂_u)) (Set.Ioo (-1 / 2 : ℝ) (1 / 2)),
    DifferentiableAt ℝ Sigma_3D q ∧
    Function.Bijective (fderiv ℝ Sigma_3D q) ∧
    det3Vec (fderiv ℝ Sigma_3D q ((1, 0), 0))
            (fderiv ℝ Sigma_3D q ((0, 1), 0))
            (fderiv ℝ Sigma_3D q ((0, 0), 1)) < 0 ∧
    Sigma_3D q ∈ rbgBandCore3 τ₁ τ₂ β_box) ∧
  (∀ r₁ ∈ Set.Ioo (1 : ℝ) (101 / 50), ∀ α : ℝ,
    ∀ z_n ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
      Sigma_3D (G₁ (r₁ * Real.cos α, r₁ * Real.sin α), z_n) =
        τ₁ (α, (ρ_lobe r₁, (1 / 2) * z_n))) ∧
  (∀ p ∈ Set.Ioo (-9 / 8 : ℝ) (9 / 8) ×ˢ Set.Ioo (-19 / 25 : ℝ) (19 / 25),
    ∀ z_n ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
      Sigma_3D (p, z_n) = β_box (-p.1, (p.2, (1 / 16) * z_n))) ∧
  (∀ r₂ ∈ Set.Ioo (1 : ℝ) (101 / 50), ∀ β : ℝ,
    ∀ z_n ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
      Sigma_3D (G₂ (r₂ * Real.cos β, r₂ * Real.sin β), z_n) =
        τ₂ (ε * β, (1 / 4 + (1 / 8) * ρ_lobe r₂, (1 / 16) * ε * z_n)))

def IsGlobalPosDiffeo2 (F : ℝ × ℝ → ℝ × ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) F ∧
  Function.Bijective F ∧
  ∀ z : ℝ × ℝ, 0 < det2Linear (fderiv ℝ F z)


def rbgDogBoneSet (R_R R_L R_bulb : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | |p.2| ≤ 3 / 4 ∧ |p.1| ≤ 1 ∧
    R_R (polarAngle (p.1 - 1, p.2)) ^ 2 ≤ (p.1 - 1) ^ 2 + p.2 ^ 2 ∧
    R_L (polarAngle (p.1 + 1, p.2)) ^ 2 ≤ (p.1 + 1) ^ 2 + p.2 ^ 2} ∪
  {p : ℝ × ℝ | p.2 ≤ -3 / 4 ∧ p.1 ^ 2 + (p.2 + 1) ^ 2 ≤ R_bulb (polarAngle (p.2 + 1, -p.1)) ^ 2} ∪
  {p : ℝ × ℝ | 3 / 4 ≤ p.2 ∧ p.1 ^ 2 + (p.2 - 1) ^ 2 ≤ R_bulb (polarAngle (1 - p.2, p.1)) ^ 2}


def IsBoundedDogBoneProfiles (R_R R_L R_bulb : ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) R_R ∧ (∀ φ, R_R (φ + 2 * Real.pi) = R_R φ) ∧ (∀ φ, 0 < R_R φ) ∧
  ContDiff ℝ (⊤ : ℕ∞) R_L ∧ (∀ φ, R_L (φ + 2 * Real.pi) = R_L φ) ∧ (∀ φ, 0 < R_L φ) ∧
  ContDiff ℝ (⊤ : ℕ∞) R_bulb ∧ (∀ ψ, R_bulb (ψ + 2 * Real.pi) = R_bulb ψ) ∧ (∀ ψ, 0 < R_bulb ψ) ∧
  (∀ φ : ℝ, Real.cos φ ≤ 0 →
    |R_R φ * Real.sin φ| ≤ 3 / 4 ∧
    ((R_R φ * Real.cos φ) / (15 / 16)) ^ 16 + ((R_R φ * Real.sin φ) / (98 / 128)) ^ 16 < 3 / 4) ∧
  (∀ φ : ℝ, 0 ≤ Real.cos φ → R_R φ = rbgWaistCap φ) ∧
  (∀ φ : ℝ, 0 ≤ Real.cos φ →
    |R_L φ * Real.sin φ| ≤ 3 / 4 ∧
    ((R_L φ * Real.cos φ) / (15 / 16)) ^ 16 + ((R_L φ * Real.sin φ) / (98 / 128)) ^ 16 < 3 / 4) ∧
  (∀ φ : ℝ, Real.cos φ ≤ 0 → R_L φ = rbgWaistCap φ) ∧
  (∀ ψ : ℝ, 0 < Real.cos ψ → |Real.sin ψ| ≤ (9 / 2) * Real.cos ψ →
    R_bulb ψ = (1 / 4) / Real.cos ψ) ∧
  (∀ ψ : ℝ, -1 + R_bulb ψ * Real.cos ψ ≤ -3 / 4 ∧
    ((-R_bulb ψ * Real.sin ψ) / 9) ^ 2 +
      ((-1 + R_bulb ψ * Real.cos ψ + 9 / 5) / (29 / 20)) ^ 2 < 4 / 5)

noncomputable def q1024ToR3 (q : ℤ × ℤ × ℤ) : R3 :=
  BraidClosure.mkR3 ((q.1 : ℝ) / 1024) ((q.2.1 : ℝ) / 1024) ((q.2.2 : ℝ) / 1024)


def frame10BlueQ64 : List (ℤ × ℤ × ℤ) :=
  [(-75, -12, -16), (-41, -12, -16), (-36, -16, 16), (-47, -22, 16), (-35, -39, 16), (-17, -49, 16),
   (3, -52, 16), (23, -47, 16), (39, -34, 16), (49, -16, 16), (52, 5, 16), (46, 24, 16),
   (33, 40, 16), (15, 50, 16), (-6, 52, 16), (-25, 45, 16), (-41, 32, 16), (-50, 13, 16),
   (-75, 10, 64), (-75, 4, -26), (-75, 1, -26), (-75, -1, 64), (-75, -4, 64)]


def frame10GreenQ64 : List (ℤ × ℤ × ℤ) :=
  [(37, -4, 64), (90, -6, 64), (98, -3, 64), (99, 77, 64), (91, 80, 64), (-38, 82, 64),
   (-46, 65, 64), (-46, 65, -16), (-20, 34, -16), (18, 40, 64), (100, -6, 32), (86, -50, 64),
   (39, -74, 64), (39, -74, -16), (12, -35, -16), (31, -37, 64), (40, -44, 64), (48, -51, 64),
   (55, -55, 64), (73, -52, 64), (74, -35, 64), (74, -35, -22), (63, -44, -22), (38, -66, -22),
   (0, -76, -22), (-38, -66, -22), (-66, -38, -22), (-76, -11, -22), (-77, 2, -22), (-73, 2, -22),
   (-73, -2, -20), (-78, -2, -20), (-78, -11, -20), (-68, -39, -20), (-39, -68, -20), (0, -78, -20),
   (39, -68, -20), (64, -45, -20), (72, -40, -20), (72, -40, 64), (58, -51, 64), (50, -47, 64),
   (42, -41, 64), (33, -34, 64), (7, -31, 64), (7, -37, -16), (30, -78, -16), (92, -56, 64),
   (107, 16, 32), (15, 47, 64), (-17, 36, -16), (-36, 72, -16), (-36, 72, 64), (88, 76, 64),
   (96, 3, 64), (81, -2, 64), (81, -2, -16), (41, -3, -16)]


noncomputable def frame10BlueVerts : List R3 :=
  frame10BlueQ64.map q64ToR3


noncomputable def frame10GreenVerts : List R3 :=
  frame10GreenQ64.map q64ToR3


def IsFrame10Checkpoint (B₁₀ G₁₀ : Knot) : Prop :=
  B₁₀.curve = smoothCornerRound frame10BlueVerts (1 / 1024 : ℝ) ∧
  G₁₀.curve = smoothCornerRound frame10GreenVerts (1 / 1024 : ℝ)


def g12CleanQ1024 : List (ℤ × ℤ × ℤ) :=
  [(592, -64, 1024), (1440, -96, 1024), (1568, -48, 1024), (1584, 1232, 1024), (1456, 1280, 1024), (-608, 1312, 1024),
   (-736, 1040, 1024), (-736, 1040, -256), (-320, 544, -256), (-198, 563, -160), (-198, 563, -128), (-611, -218, -128),
   (-611, -218, -160), (-656, -184, -256), (-1198, -184, -256), (-1192, -64, 1024), (-1192, -16, 1024), (-1192, 16, -416),
   (-1192, 64, -416), (-1197, 152, 1024), (-796, 201, 256), (-650, 507, 256), (-396, 713, 256), (-95, 824, 256),
   (238, 792, 256), (523, 634, 256), (729, 380, 256), (824, 79, 256), (776, -253, 256), (618, -539, 256),
   (364, -745, 256), (48, -824, 256), (-269, -776, 256), (-555, -618, 256), (-744, -352, 256), (-571, -262, 256),
   (-611, -218, 160), (-611, -218, 128), (-198, 563, 128), (-198, 563, 160), (288, 640, 1024), (1600, -96, 512),
   (1376, -800, 1024), (624, -1184, 1024), (624, -1184, -256), (192, -560, -256), (253, -566, -160), (253, -566, -142),
   (-614, -222, -142), (-614, -222, -160), (-656, -189, -256), (-1199, -189, -256), (-1197, -64, 1024), (-1197, -16, 1024),
   (-1197, 16, -416), (-1197, 64, -416), (-1199, 157, 1024), (-798, 205, 256), (-653, 510, 256), (-398, 717, 256),
   (-96, 829, 256), (239, 797, 256), (526, 638, 256), (733, 382, 256), (829, 80, 256), (781, -255, 256),
   (622, -542, 256), (367, -749, 256), (48, -829, 256), (-271, -781, 256), (-558, -622, 256), (-749, -352, 256),
   (-574, -258, 256), (-614, -222, 160), (-614, -222, 142), (253, -566, 142), (253, -566, 160), (496, -592, 1024),
   (640, -704, 1024), (768, -816, 1024), (880, -880, 1024), (1168, -832, 1024), (1184, -560, 1024), (1184, -560, -352),
   (1008, -704, -352), (608, -1056, -352), (0, -1216, -352), (-608, -1056, -352), (-1056, -608, -352), (-1216, -176, -352),
   (-1232, 32, -352), (-1168, 32, -352), (-1168, -32, -320), (-1248, -32, -320), (-1248, -176, -320), (-1088, -624, -320),
   (-624, -1088, -320), (0, -1248, -320), (624, -1088, -320), (1024, -720, -320), (1152, -640, -320), (1152, -640, 1024),
   (928, -816, 1024), (800, -752, 1024), (672, -656, 1024), (528, -544, 1024), (112, -496, 1024), (112, -573, 160),
   (112, -573, 147), (-615, -223, 147), (-615, -223, 160), (-575, -257, 256), (-750, -352, 256), (-559, -623, 256),
   (-271, -782, 256), (48, -830, 256), (367, -751, 256), (623, -543, 256), (782, -255, 256), (830, 80, 256),
   (735, 383, 256), (527, 639, 256), (240, 798, 256), (-96, 830, 256), (-399, 719, 256), (-655, 511, 256),
   (-799, 207, 256), (-1199, 158, 1024), (-1198, 64, -416), (-1198, 16, -416), (-1198, -16, 1024), (-1198, -64, 1024),
   (-1200, -190, -256), (-656, -190, -256), (-615, -223, -160), (-615, -223, -147), (112, -573, -147), (112, -573, -160),
   (112, -592, -256), (480, -1248, -256), (1472, -896, 1024), (1712, 256, 512), (240, 752, 1024), (-170, 611, 160),
   (-170, 611, 133), (-612, -219, 133), (-612, -219, 160), (-572, -261, 256), (-746, -352, 256), (-556, -619, 256),
   (-270, -778, 256), (48, -826, 256), (365, -746, 256), (619, -540, 256), (778, -254, 256), (826, 80, 256),
   (730, 381, 256), (524, 635, 256), (238, 794, 256), (-95, 826, 256), (-397, 714, 256), (-651, 508, 256),
   (-797, 203, 256), (-1198, 154, 1024), (-1194, 64, -416), (-1194, 16, -416), (-1194, -16, 1024), (-1194, -64, 1024),
   (-1199, -186, -256), (-656, -186, -256), (-612, -219, -160), (-612, -219, -133), (-170, 611, -133), (-170, 611, -160),
   (-272, 576, -256), (-576, 1152, -256), (-576, 1152, 1024), (1408, 1216, 1024), (1536, 48, 1024), (1296, -32, 1024),
   (1296, -32, -256), (656, -48, -256), (643, -51, -160), (643, -51, -138), (-613, -220, -138), (-613, -220, -160),
   (-656, -187, -256), (-1199, -187, -256), (-1195, -64, 1024), (-1195, -16, 1024), (-1195, 16, -416), (-1195, 64, -416),
   (-1198, 155, 1024), (-797, 204, 256), (-652, 509, 256), (-398, 716, 256), (-95, 827, 256), (239, 795, 256),
   (525, 636, 256), (732, 382, 256), (827, 80, 256), (779, -254, 256), (620, -541, 256), (366, -748, 256),
   (48, -827, 256), (-270, -779, 256), (-557, -620, 256), (-747, -352, 256), (-573, -259, 256), (-613, -220, 160),
   (-613, -220, 138), (643, -51, 138), (643, -51, 160)]


noncomputable def g12CleanVerts : List R3 :=
  g12CleanQ1024.map q1024ToR3


def piccirilloOrthoZ3 : List (ℤ × ℤ × ℤ) :=
  [(16, 15, 0), (16, 12, 0), (19, 12, 1), (21, 12, 1), (23, 12, 1), (25, 12, 1),
   (55, 12, 0), (57, 12, 0), (59, 12, 0), (61, 12, 0), (64, 12, 0), (64, 15, 1),
   (64, 17, 1), (64, 19, 1), (64, 21, 1), (64, 24, 0), (67, 24, 0), (69, 24, 0),
   (72, 24, 0), (72, 31, 0), (72, 33, 0), (72, 40, 0), (53, 40, 1), (51, 40, 1),
   (49, 40, 1), (47, 40, 1), (45, 40, 1), (43, 40, 1), (41, 40, 1), (39, 40, 1),
   (32, 40, 0), (32, 43, 0), (32, 45, 0), (32, 47, 0), (32, 49, 0), (32, 56, 0),
   (24, 56, 0), (24, 53, 1), (24, 51, 1), (24, 49, 1), (24, 47, 1), (24, 29, 1),
   (24, 27, 1), (24, 25, 0), (24, 23, 0), (24, 21, 0), (24, 19, 0), (24, 17, 0),
   (24, 15, 0), (24, 13, 0), (24, 11, 0), (24, 8, 0), (55, 8, 0), (57, 8, 0),
   (60, 8, 0), (60, 11, 1), (60, 13, 1), (60, 15, 1), (60, 17, 1), (60, 20, 0),
   (63, 20, 0), (65, 20, 0), (67, 20, 0), (69, 20, 0), (76, 20, 0), (76, 32, 0),
   (73, 32, 1), (71, 32, 1), (69, 32, 1), (67, 32, 1), (53, 32, 1), (51, 32, 1),
   (49, 32, 1), (47, 32, 1), (45, 32, 0), (43, 32, 0), (41, 32, 0), (39, 32, 0),
   (36, 32, 0), (36, 36, 0), (39, 36, 1), (41, 36, 1), (43, 36, 1), (45, 36, 1),
   (47, 36, 1), (49, 36, 1), (51, 36, 1), (53, 36, 1), (68, 36, 0), (68, 33, 0),
   (68, 31, 0), (68, 25, 1), (68, 23, 1), (68, 21, 1), (68, 19, 1), (68, 16, 0),
   (65, 16, 0), (63, 16, 0), (61, 16, 0), (59, 16, 0), (56, 16, 0), (56, 13, 1),
   (56, 11, 1), (56, 9, 1), (56, 7, 1), (56, 4, 0), (20, 4, 0), (20, 11, 0),
   (20, 13, 0), (20, 15, 0), (20, 17, 0), (20, 19, 0), (20, 21, 0), (20, 23, 0),
   (20, 25, 0), (20, 27, 1), (20, 29, 1), (20, 47, 1), (20, 49, 1), (20, 51, 1),
   (20, 53, 1), (20, 60, 0), (40, 60, 0), (40, 49, 0), (40, 47, 0), (40, 45, 0),
   (40, 43, 0), (40, 41, 0), (40, 39, 0), (40, 37, 0), (40, 35, 0), (40, 33, 1),
   (40, 31, 1), (40, 29, 0), (40, 27, 0), (40, 24, 0), (25, 24, 1), (23, 24, 1),
   (21, 24, 1), (19, 24, 1), (17, 24, 1), (15, 24, 1), (12, 24, 0), (12, 27, 1),
   (12, 29, 1), (12, 47, 1), (12, 49, 1), (12, 52, 0), (15, 52, 0), (17, 52, 0),
   (19, 52, 0), (21, 52, 0), (23, 52, 0), (25, 52, 0), (28, 52, 0), (28, 49, 0),
   (28, 47, 0), (28, 44, 0), (31, 44, 1), (33, 44, 1), (39, 44, 1), (41, 44, 1),
   (43, 44, 1), (45, 44, 1), (47, 44, 1), (49, 44, 1), (52, 44, 0), (52, 41, 0),
   (52, 39, 0), (52, 37, 0), (52, 35, 0), (52, 33, 0), (52, 31, 0), (52, 16, 0),
   (25, 16, 1), (23, 16, 1), (21, 16, 1), (19, 16, 1), (17, 16, 1), (15, 16, 1),
   (4, 16, 0), (4, 28, 0), (7, 28, 0), (9, 28, 0), (11, 28, 0), (13, 28, 0),
   (15, 28, 0), (17, 28, 0), (19, 28, 0), (21, 28, 0), (23, 28, 0), (25, 28, 0),
   (39, 28, 1), (41, 28, 1), (43, 28, 1), (45, 28, 1), (48, 28, 0), (48, 31, 0),
   (48, 33, 0), (48, 35, 0), (48, 37, 0), (48, 39, 0), (48, 41, 0), (48, 43, 0),
   (48, 45, 0), (48, 48, 0), (45, 48, 1), (43, 48, 1), (41, 48, 1), (39, 48, 1),
   (33, 48, 1), (31, 48, 1), (29, 48, 1), (27, 48, 1), (25, 48, 0), (23, 48, 0),
   (21, 48, 0), (19, 48, 0), (17, 48, 0), (15, 48, 0), (13, 48, 0), (11, 48, 0),
   (8, 48, 0), (8, 29, 1), (8, 27, 1), (8, 20, 0), (15, 20, 1), (17, 20, 1),
   (19, 20, 1), (21, 20, 1), (23, 20, 1), (25, 20, 1), (44, 20, 0), (44, 27, 0),
   (44, 29, 0), (44, 31, 1), (44, 33, 1), (44, 35, 0), (44, 37, 0), (44, 39, 0),
   (44, 41, 0), (44, 43, 0), (44, 45, 0), (44, 47, 0), (44, 49, 0), (44, 64, 0),
   (16, 64, 0), (16, 53, 1), (16, 51, 1), (16, 49, 1), (16, 47, 1), (16, 29, 1),
   (16, 27, 1), (16, 25, 0), (16, 23, 0), (16, 21, 0), (16, 19, 0), (16, 17, 0)]


noncomputable def piccirilloOrthoVerts : List R3 :=
  piccirilloOrthoZ3.map z3ToR3


def piccirilloTauFloor : List ℕ :=
  [2, 4, 6, 8, 11, 13, 16, 19, 22, 24, 26, 28, 31, 33, 37, 39, 41, 43, 45, 47, 49, 52, 55, 57, 60, 62, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 89, 91, 93, 96, 98, 101, 103, 107, 109, 111, 113, 115, 117, 119, 123, 125, 127, 129, 131, 133, 136, 138, 140, 143, 145, 148, 150, 152, 155, 158, 160, 162, 164, 167, 169, 171, 174, 176, 178, 182, 184, 186, 188, 190, 192, 194, 197, 199, 201, 203, 206, 208, 210, 212, 214, 216, 218, 220, 223, 226, 228, 230, 233, 235, 237, 239, 241, 243, 247, 249, 251, 253, 255, 257]


def GeneralBandSumStepProp : Prop :=
  (∀ (K₁ K₂ : Knot) (m₁ m₂ lk : ℤ) (ε : ℝ) (avoid : Set R3)
     (τ₁ τ₂ : ℝ × (ℝ × ℝ) → R3) (β_box : ℝ × (ℝ × ℝ) → R3) (δ₁ δ₂ : ℝ),
    (ε = 1 ∨ ε = -1) →
    IsClosed avoid →
    IsFramedTube K₁ m₁ τ₁ →
    IsFramedTube K₂ m₂ τ₂ →
    gaussLinking K₁.curve K₂.curve = (lk : ℝ) →
    ContDiff ℝ (⊤ : ℕ∞) β_box →
    Set.InjOn β_box openBandBox3 →
    (∀ p ∈ openBandBox3,
      let L := fderiv ℝ β_box p
      0 < det3Vec (L (1, (0, 0))) (L (0, (1, 0))) (L (0, (0, 1)))) →
    0 < δ₁ → δ₁ < Real.pi / 2 →
    0 < δ₂ → δ₂ < Real.pi / 2 →
    Disjoint (τ₁ '' Set.prod Set.univ (openDisk2 1))
      (τ₂ '' Set.prod Set.univ (openDisk2 1)) →
    Disjoint (τ₁ '' Set.prod Set.univ (openDisk2 1)) avoid →
    Disjoint (τ₂ '' Set.prod Set.univ (openDisk2 1)) avoid →
    Disjoint (β_box '' openBandBox3) avoid →
    Disjoint (β_box '' openBandBox3)
      (τ₂ '' Set.prod Set.univ (openDisk2 (1 / 16))) →
    (∀ θ ∈ Set.Icc (-(3 / 2) * δ₁) ((3 / 2) * δ₁), ∀ w ∈ openDisk2 1,
      τ₁ (θ, w) = β_box (θ / δ₁, (-3 / 4 + (1 / 8) * w.1, (1 / 8) * w.2))) →
    (∀ θ ∈ Set.Icc ((3 / 2) * δ₁) (2 * Real.pi - (3 / 2) * δ₁), ∀ w ∈ openDisk2 1,
      τ₁ (θ, ((1 / 2) * w.1, (1 / 2) * w.2)) ∉
        β_box '' Set.prod (Set.Icc (-5 / 4 : ℝ) (5 / 4))
          (Set.prod (Set.Icc (-7 / 8 : ℝ) (7 / 8)) (Set.Icc (-1 / 2 : ℝ) (1 / 2)))) →
    (∀ θ ∈ Set.Icc (-(3 / 2) * δ₂) ((3 / 2) * δ₂), ∀ w ∈ openDisk2 1,
      τ₂ (ε * θ, (1 / 4 + (1 / 8) * w.1, (1 / 8) * ε * w.2)) =
        β_box (-θ / δ₂, (3 / 4 - (1 / 8) * w.1, (1 / 8) * w.2))) →
    (∀ θ ∈ Set.Icc ((3 / 2) * δ₂) (2 * Real.pi - (3 / 2) * δ₂), ∀ w ∈ openDisk2 1,
      τ₂ (ε * θ, (1 / 4 + (1 / 16) * w.1, (1 / 16) * ε * w.2)) ∉
        β_box '' Set.prod (Set.Icc (-5 / 4 : ℝ) (5 / 4))
          (Set.prod (Set.Icc (-7 / 8 : ℝ) (7 / 8)) (Set.Icc (-1 / 2 : ℝ) (1 / 2)))) →
    ∃ K_sum : Knot,
      IsFramedBandSum K₁ m₁ K₂ m₂ K_sum
        (m₁ + m₂ + 2 * (if ε = 1 then lk else -lk)) avoid ∧
      (∃ (τ_sum : ℝ × (ℝ × ℝ) → R3) (σ₁ σ₂ : ℝ → ℝ) (γ₁ γ₂ : ℝ → ℝ × ℝ),
        IsRBGBandSumWitness K₁ m₁ K₂ m₂ K_sum
          (m₁ + m₂ + 2 * (if ε = 1 then lk else -lk)) avoid
          τ₁ τ₂ τ_sum ε β_box δ₁ δ₂ (Real.pi / 2) Real.pi (3 * Real.pi / 2) σ₁ σ₂ γ₁ γ₂) ∧
      gaussLinking K_sum.curve K₂.curve =
        (lk : ℝ) + (if ε = 1 then (m₂ : ℝ) else -(m₂ : ℝ)) ∧
      (∀ K_ext : Knot,
        Disjoint (Set.range K_ext.curve) (τ₁ '' Set.prod Set.univ (openDisk2 1)) →
        Disjoint (Set.range K_ext.curve) (τ₂ '' Set.prod Set.univ (openDisk2 1)) →
        Disjoint (Set.range K_ext.curve) (β_box '' openBandBox3) →
        gaussLinking K_ext.curve K_sum.curve =
          gaussLinking K_ext.curve K₁.curve +
            (if ε = 1 then gaussLinking K_ext.curve K₂.curve
             else -gaussLinking K_ext.curve K₂.curve)) ∧
      (∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
        ∃ s₁ ∈ Set.Icc δ₁ (2 * Real.pi - δ₁), K_sum.curve θ = K₁.curve s₁) ∧
      (∀ θ ∈ Set.Icc (Real.pi / 2) Real.pi,
        ∃ u ∈ Set.Icc (-1 : ℝ) (-1 / 4), ∃ v ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4),
          K_sum.curve θ = β_box (u, (v, 0))) ∧
      (∀ θ ∈ Set.Icc Real.pi (3 * Real.pi / 2),
        ∃ s₂ ∈ Set.Icc δ₂ (2 * Real.pi - δ₂), K_sum.curve θ = τ₂ (ε * s₂, (1 / 4, 0))) ∧
      (∀ θ ∈ Set.Icc (3 * Real.pi / 2) (2 * Real.pi),
        ∃ u ∈ Set.Icc (1 / 4 : ℝ) 1, ∃ v ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4),
          K_sum.curve θ = β_box (u, (v, 0)))) ∧
  (∀ (K : Knot) (V : List R3) (ε_r : ℝ) (m : ℤ) (avoid : Set R3)
     (θ₀ δ r_max : ℝ) (p₀ u_tan n₁ n₂ : R3),
    IsSimplePoly V →
    ValidRoundingRadius V ε_r →
    K.curve = smoothCornerRound V ε_r →
    IsClosed avoid →
    Disjoint (Set.range K.curve) avoid →
    0 < δ → δ < Real.pi / 4 →
    0 < r_max →
    (∀ φ ∈ Set.Icc (-2 * δ) (2 * δ), K.curve (θ₀ + φ) = p₀ + φ • u_tan) →
    inner ℝ u_tan n₁ = 0 → inner ℝ u_tan n₂ = 0 → inner ℝ n₁ n₂ = 0 →
    ‖n₁‖ = 1 → ‖n₂‖ = 1 → 0 < det3Vec u_tan n₁ n₂ →
    ∃ (r_tube : ℝ) (τ : ℝ × (ℝ × ℝ) → R3),
      0 < r_tube ∧
      r_tube ≤ r_max ∧
      (∀ θ : ℝ, ∀ w ∈ openDisk2 1, ‖τ (θ, w) - K.curve θ‖ < r_max) ∧
      IsFramedTube K m τ ∧
      Disjoint (τ '' Set.prod Set.univ (openDisk2 1)) avoid ∧
      (∀ φ ∈ Set.Icc (-(3 / 2) * δ) ((3 / 2) * δ), ∀ w ∈ openDisk2 1,
        τ (θ₀ + φ, w) = p₀ + φ • u_tan + (r_tube * w.1) • n₁ + (r_tube * w.2) • n₂))

noncomputable def q256ToR3 (q : ℤ × ℤ × ℤ) : R3 :=
  BraidClosure.mkR3 ((q.1 : ℝ) / 256) ((q.2.1 : ℝ) / 256) ((q.2.2 : ℝ) / 256)


def frame6GreenQ64 : List (ℤ × ℤ × ℤ) :=
  [(37, -4, 32), (81, -2, 32), (81, -2, -16), (41, -3, -16)]


noncomputable def frame6GreenVerts : List R3 :=
  frame6GreenQ64.map q64ToR3


def frame6BlueQ256 : List (ℤ × ℤ × ℤ) :=
  [(192, 16, 84), (192, 20, 84), (177, 73, 84), (136, 136, 84), (73, 177, 84),
   (0, 192, 84), (-73, 177, 84), (-136, 136, 84), (-177, 73, 84), (-192, 0, 84),
   (-177, -73, 84), (-136, -136, 84), (-73, -177, 84), (0, -192, 84), (73, -177, 84),
   (136, -136, 84), (192, -32, 84), (344, -32, 120), (342, -16, 120), (372, -6, 120),
   (388, 0, 120), (390, 160, 120), (374, 306, 120), (358, 312, 120), (100, 316, 120),
   (-147, 308, 120), (-166, 277, 120), (-165, 277, -72), (-126, 202, -72), (-72, 137, -72),
   (-71, 137, 120), (2, 155, 120), (65, 174, 120), (414, 20, 56), (373, -166, 101),
   (356, -212, 120), (264, -255, 120), (169, -297, 120), (169, -296, -72), (139, -306, -72),
   (81, -227, -72), (37, -141, -72), (45, -131, -72), (46, -131, 120), (40, -129, 120),
   (90, -142, 120), (128, -142, 120), (146, -156, 120), (164, -170, 120), (180, -182, 120),
   (196, -196, 120), (210, -204, 120), (226, -212, 120), (262, -206, 120), (287, -184, 120),
   (296, -151, 120), (295, -151, -72), (215, -115, -72), (136, -77, -72), (60, -68, 64),
   (-332, -32, 128), (-308, 4, -64), (-164, 0, -64), (68, -36, 128), (76, -40, 128),
   (80, -44, 128), (88, -48, 128), (84, -64, 128), (140, -79, -56), (217, -109, -56),
   (289, -149, -56), (288, -149, 136), (293, -184, 136), (262, -206, 136), (226, -212, 136),
   (210, -204, 136), (196, -196, 136), (180, -182, 136), (164, -170, 136), (146, -156, 136),
   (128, -142, 136), (90, -134, 136), (36, -135, 136), (47, -141, 136), (48, -141, -56),
   (39, -147, -56), (87, -225, -56), (137, -302, -56), (167, -304, -56), (167, -303, 136),
   (260, -249, 136), (356, -212, 136), (373, -166, 117), (414, 20, 72), (67, 174, 136),
   (2, 149, 136), (-76, 143, 136), (-75, 143, -56), (-126, 202, -56), (-162, 271, -56),
   (-161, 271, 136), (-149, 308, 136), (100, 316, 136), (358, 312, 136), (374, 306, 136),
   (390, 160, 136), (388, 0, 136), (372, -6, 136), (342, -16, 136), (344, 12, 136),
   (193, 12, 136), (192, 12, 84)]


noncomputable def frame6BlueVerts : List R3 :=
  frame6BlueQ256.map q256ToR3


def frame7BlueQ256 : List (ℤ × ℤ × ℤ) :=
  [(-308, 4, -64), (-164, 0, -64), (68, -36, 128), (76, -40, 128), (80, -44, 128),
   (88, -48, 128), (84, -64, 128), (140, -79, -56), (217, -109, -56), (289, -149, -56),
   (288, -149, 136), (293, -184, 136), (262, -206, 136), (226, -212, 136), (210, -204, 136),
   (196, -196, 136), (180, -182, 136), (164, -170, 136), (146, -156, 136), (128, -142, 136),
   (90, -134, 136), (36, -135, 136), (47, -141, 136), (48, -141, -56), (39, -147, -56),
   (87, -225, -56), (137, -302, -56), (167, -304, -56), (167, -303, 136), (260, -249, 136),
   (356, -212, 136), (373, -166, 117), (414, 20, 72), (67, 174, 136), (2, 149, 136),
   (-76, 143, 136), (-75, 143, -56), (-126, 202, -56), (-162, 271, -56), (-161, 271, 136),
   (-149, 308, 136), (100, 316, 136), (358, 312, 136), (374, 306, 136), (390, 160, 136),
   (388, 0, 136), (372, -6, 136), (342, -16, 136), (240, 8, 136), (241, 8, 120),
   (342, -16, 120), (372, -6, 120), (388, 0, 120), (390, 160, 120), (374, 306, 120),
   (358, 312, 120), (100, 316, 120), (-147, 308, 120), (-166, 277, 120), (-165, 277, -72),
   (-126, 202, -72), (-72, 137, -72), (-71, 137, 120), (2, 155, 120), (65, 174, 120),
   (414, 20, 56), (373, -166, 101), (356, -212, 120), (264, -255, 120), (169, -297, 120),
   (169, -296, -72), (139, -306, -72), (81, -227, -72), (37, -141, -72), (45, -131, -72),
   (46, -131, 120), (40, -129, 120), (90, -142, 120), (128, -142, 120), (146, -156, 120),
   (164, -170, 120), (180, -182, 120), (196, -196, 120), (210, -204, 120), (226, -212, 120),
   (262, -206, 120), (287, -184, 120), (296, -151, 120), (295, -151, -72), (215, -115, -72),
   (136, -77, -72), (60, -68, 64), (-332, -32, 128)]


noncomputable def frame7BlueVerts : List R3 :=
  frame7BlueQ256.map q256ToR3


def meridianCorridor3 : Set R3 :=
  {x | (x 0 - 1) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 ≤ (3 / 8 : ℝ) ^ 2} ∪
  {x | 36 / 64 ≤ x 0 ∧ x 0 ≤ 82 / 64 ∧
       -5 / 64 ≤ x 1 ∧ x 1 ≤ 1 / 64 ∧
       -17 / 64 ≤ x 2 ∧ x 2 ≤ 33 / 64}

def RBGCoreTrapSpec (τ : ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) τ ∧
  Monotone τ ∧
  (∀ x : ℝ, 0 ≤ τ x ∧ τ x ≤ 1) ∧
  (∀ x : ℝ, 0 ≤ deriv τ x ∧ deriv τ x ≤ 8 / 7) ∧
  (∀ x : ℝ, x ≤ 0 → τ x = 0) ∧
  (∀ x : ℝ, 1 ≤ x → τ x = 1) ∧
  (∀ x ∈ Set.Icc (1 / 8 : ℝ) (7 / 8), τ x = (8 * x - 1 / 2) / 7 ∧ deriv τ x = 8 / 7)


noncomputable def rbgCoreTrap (x : ℝ) : ℝ :=
  (8 / 7 : ℝ) * intervalIntegral
    (fun t => symmStep (8 * t) * symmStep (8 * (1 - t))) 0 x MeasureTheory.volume


noncomputable def rbgCoreGammaR (τ : ℝ → ℝ) (r : ℝ) : ℝ :=
  let s_up := τ ((r - 12 / 100) / (8 / 100))
  let s_dn := τ ((r - 38 / 100) / (32 / 100))
  (1 - s_up) * (4 * r) + (4 / 5) * s_up - (1 / 20) * s_dn


noncomputable def rbgCoreGammaS (τ : ℝ → ℝ) (r : ℝ) : ℝ :=
  let s_up := τ ((r - 12 / 100) / (8 / 100))
  let r₀ := (1 - s_up) * (4 * r) + (4 / 5) * s_up
  let s_rise := τ ((r - 8 / 100) / (44 / 100))
  let s_mid := -45 + 60 * r₀ ^ 2 + (26 / 5) * s_rise
  let s_col := τ ((r - 58 / 100) / (24 / 100))
  (1 - s_col) * s_mid + s_col * (-1 - r)


noncomputable def rbgCoreNormalR (τ : ℝ → ℝ) (r : ℝ) : ℝ :=
  -τ ((r - 14 / 100) / (4 / 100)) +
    τ ((r - 425 / 1000) / (35 / 1000)) +
    τ ((r - 615 / 1000) / (4 / 100))


noncomputable def rbgCoreNormalS (τ : ℝ → ℝ) (r : ℝ) : ℝ :=
  1 - τ ((r - 14 / 100) / (4 / 100)) -
    τ ((r - 425 / 1000) / (35 / 1000)) +
    τ ((r - 615 / 1000) / (4 / 100))


noncomputable def rbgCoreAxisymLift (γ_R γ_S N_R N_S : ℝ → ℝ)
    (p : (ℝ × ℝ) × (ℝ × ℝ)) : R3 × ℝ :=
  if p.1.1 ^ 2 + p.1.2 ^ 2 < (3 / 50 : ℝ) ^ 2 then
    (BraidClosure.mkR3 (4 * p.1.1) (4 * p.1.2) (-(1 / 1024 : ℝ) * p.2.2),
     -45 + 960 * (p.1.1 ^ 2 + p.1.2 ^ 2) + (1 / 1024 : ℝ) * p.2.1)
  else
    let r := Real.sqrt (p.1.1 ^ 2 + p.1.2 ^ 2)
    let R_val := γ_R r + (1 / 1024 : ℝ) * p.2.1 * N_R r
    let S_val := γ_S r + (1 / 1024 : ℝ) * p.2.1 * N_S r
    (BraidClosure.mkR3 ((R_val / r) * p.1.1) ((R_val / r) * p.1.2) (-(1 / 1024 : ℝ) * p.2.2),
     S_val)

noncomputable def b6Z3ToR3 (q : ℤ × ℤ × ℤ) : R3 :=
  BraidClosure.mkR3 (q.1 : ℝ) (q.2.1 : ℝ) (q.2.2 : ℝ)


def b6MirrorModelZ3 : List (ℤ × ℤ × ℤ) :=
  [(-694, -18, 1466), (246, -109, 1423), (2276, 671, 2100),
   (5535, 2627, 3987), (6775, 1413, 4729), (814, 1971, 1997),
   (-2743, -2160, 1479), (112, -1917, 5856), (6291, 1367, -1615),
   (5651, 1685, 8443), (989, -122, 1496), (-903, 5182, 3768),
   (-1565, 4744, 1754), (1172, -851, 1582), (1077, 500, 1761)]


noncomputable def b6MirrorModelVerts : List R3 :=
  b6MirrorModelZ3.map b6Z3ToR3

noncomputable def q4096ToR3 (q : ℤ × ℤ × ℤ) : R3 :=
  BraidClosure.mkR3 ((q.1 : ℝ) / 4096) ((q.2.1 : ℝ) / 4096) ((q.2.2 : ℝ) / 4096)


def frame10BlueVtQ4096 : List (ℤ × ℤ × ℤ) :=
  [(-2470, -896, 0), (-2467, -900, 320), (-2464, -904, 640),
   (-2304, -1024, 1024), (-3008, -1408, 1024), (-2240, -2496, 1024), (-1088, -3136, 1024),
   (192, -3328, 1024), (1472, -3008, 1024), (2496, -2176, 1024), (3136, -1024, 1024),
   (3328, 320, 1024), (2944, 1536, 1024), (2112, 2560, 1024), (960, 3200, 1024),
   (-384, 3328, 1024), (-1600, 2880, 1024), (-2624, 2048, 1024), (-3200, 832, 1024),
   (-4800, 640, 4096), (-4800, 256, -1664), (-4800, 64, -1664), (-4800, -64, 4096),
   (-4800, -256, 4096), (-4800, -768, -1024), (-2624, -768, -1024),
   (-2476, -888, -640), (-2473, -892, -320)]


noncomputable def frame10BlueVtVerts : List R3 :=
  frame10BlueVtQ4096.map q4096ToR3


def blueMiterInt5 : List (ℤ × ℤ × ℤ) :=
  [(4, 3, 0), (4, 3, 0), (4, 3, 0), (9, -1, 0), (7, -2, 0), (3, 4, 0), (2, 5, 0),
   (0, 5, 0), (-2, 5, 0), (-4, 3, 0), (-5, 2, 0), (-5, 0, 0), (-4, -2, 0), (-3, -4, 0),
   (-2, -5, 0), (1, -5, 0), (3, -4, 0), (4, -3, 0), (3, -5, 0), (5, -4, 0), (5, 0, 0),
   (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 5, 0), (2, 5, 0), (4, 3, 0), (4, 3, 0)]


noncomputable def blueMiterVecs : List R3 :=
  blueMiterInt5.map (fun q => (1 / 5 : ℝ) • z3ToR3 q)


noncomputable def miterOffsetVerts (u : ℝ) : List R3 :=
  List.zipWith (fun v m => v + u • m) frame10BlueVtVerts blueMiterVecs


def frame10GreenQ1024 : List (ℤ × ℤ × ℤ) :=
  frame10GreenQ64.map (fun q => (16 * q.1, 16 * q.2.1, 16 * q.2.2))


def frame10GreenWkQ1024 (k : ℕ) : List (ℤ × ℤ × ℤ) :=
  (List.range 58).flatMap (fun i =>
    let v := frame10GreenQ1024.getD i (0, 0, 0)
    match i with
    | 8  => v :: (if 1 ≤ k then (g12CleanQ1024.drop 9).take 31
                  else [(-198, 563, -160), (-198, 563, 160)])
    | 49 => v :: (if 2 ≤ k then (g12CleanQ1024.drop 143).take 31
                  else [(-170, 611, 160), (-170, 611, -160)])
    | 57 => v :: (if 3 ≤ k then (g12CleanQ1024.drop 182).take 31
                  else [(643, -51, -160), (643, -51, 160)])
    | 14 => v :: (if 4 ≤ k then (g12CleanQ1024.drop 46).take 31
                  else [(253, -566, -160), (253, -566, 160)])
    | 44 => v :: (if 5 ≤ k then (g12CleanQ1024.drop 107).take 31
                  else [(112, -573, 160), (112, -573, -160)])
    | _  => [v])


noncomputable def frame10GreenW0Verts : List R3 :=
  (frame10GreenWkQ1024 0).map q1024ToR3


noncomputable def riserEntryPt (gx gy ε_s : ℝ) : R3 :=
  BraidClosure.mkR3 gx gy (ε_s * (160 / 1024 : ℝ))


noncomputable def riserExitPt (gx gy ε_s : ℝ) : R3 :=
  BraidClosure.mkR3 gx gy (-ε_s * (160 / 1024 : ℝ))


noncomputable def splicedMiterBlockAt (u gx gy ε_s : ℝ) : List R3 :=
  let B_u := miterOffsetVerts u
  let B_pos25 := (B_u.drop 2).take 25
  let M_B_u := B_u.headD 0
  let d_riser := q1024ToR3 (3, -4, 320)
  let neckTop := M_B_u + (1 / 40 : ℝ) • d_riser
  let neckBot := M_B_u - (1 / 40 : ℝ) • d_riser
  let posBlk :=
    [BraidClosure.mkR3 gx gy (160 / 1024 : ℝ),
     BraidClosure.mkR3 gx gy (8 / 1024 : ℝ),
     neckTop] ++ B_pos25 ++
    [neckBot,
     BraidClosure.mkR3 gx gy (-8 / 1024 : ℝ),
     BraidClosure.mkR3 gx gy (-160 / 1024 : ℝ)]
  if 0 ≤ ε_s then posBlk else posBlk.reverse


noncomputable def splicedMiterBlock (gx gy ε_s : ℝ) : List R3 :=
  splicedMiterBlockAt (5 / 16384 : ℝ) gx gy ε_s


def BlueMiterTubeSpec (B_vt : Knot) : Prop :=
  IsSimplePoly frame10BlueVtVerts ∧
  ValidRoundingRadius frame10BlueVtVerts (1 / 65536 : ℝ) ∧
  Disjoint (Set.range B_vt.curve) rbgTorus3 ∧
  (∀ u ∈ Set.Ioc (0 : ℝ) (5 / 16384),
    IsSimplePoly (miterOffsetVerts u) ∧
    ValidRoundingRadius (miterOffsetVerts u) (1 / 65536 : ℝ) ∧
    Disjoint (Set.range (smoothCornerRound (miterOffsetVerts u) (1 / 65536 : ℝ)))
      (rbgTorus3 ∪ Set.range B_vt.curve)) ∧
  (∀ (avoid : Set R3) (r_max : ℝ),
    IsClosed avoid →
    Disjoint (Set.range B_vt.curve) avoid →
    0 < r_max →
    ∃ (r_B : ℝ) (τ_B : ℝ × (ℝ × ℝ) → R3),
      0 < r_B ∧
      r_B ≤ r_max ∧
      r_B ≤ 5 / 4096 ∧
      IsFramedTube B_vt 0 τ_B ∧
      Disjoint (τ_B '' Set.prod Set.univ (openDisk2 1)) avoid ∧
      (∀ θ : ℝ, ∀ w ∈ openDisk2 1, ‖τ_B (θ, w) - B_vt.curve θ‖ < r_max) ∧
      (∀ θ : ℝ,
        τ_B (θ, (1 / 4, 0)) =
          smoothCornerRound (miterOffsetVerts (r_B / 4)) (1 / 65536 : ℝ) θ) ∧
      (∀ φ ∈ Set.Icc (-(Real.pi / 28)) (Real.pi / 28), ∀ w ∈ openDisk2 1,
        let M_B0 := q4096ToR3 (-2470, -896, 0)
        let u_B := (7 / Real.pi : ℝ) • q4096ToR3 (6, -8, 640)
        let n_B0 := BraidClosure.mkR3 (4 / 5) (3 / 5) 0
        τ_B (φ, w) =
          M_B0 + φ • u_B + (r_B * w.1) • n_B0 + (r_B * w.2) • crossR3 u_B n_B0))


def eqRibbonThickBox (gx gy : ℝ) : Set R3 :=
  let M_G0 := BraidClosure.mkR3 gx gy 0
  let M_B0 := q4096ToR3 (-2470, -896, 0)
  {x : R3 | |x 2| ≤ 16 / 1024 ∧
    ∃ p ∈ segment ℝ M_G0 M_B0, (x 0 - p 0) ^ 2 + (x 1 - p 1) ^ 2 ≤ (8 / 1024 : ℝ) ^ 2}


def ValidEquatorialSlideSlot (L₁ L₂ : List R3) (gx gy ε_s : ℝ) : Prop :=
  let p_ent := riserEntryPt gx gy ε_s
  let p_ext := riserExitPt gx gy ε_s
  let V := L₁ ++ [p_ent, p_ext] ++ L₂
  let V_after := L₁ ++ splicedMiterBlock gx gy ε_s ++ L₂
  let B_set := Set.range (smoothCornerRound frame10BlueVtVerts (1 / 65536 : ℝ))
  let M_G0 := BraidClosure.mkR3 gx gy 0
  let M_B0 := q4096ToR3 (-2470, -896, 0)
  let n_B0 := BraidClosure.mkR3 (4 / 5) (3 / 5) 0
  IsSimplePoly V ∧
  ValidRoundingRadius V (1 / 65536 : ℝ) ∧
  Disjoint (plPolyImage V) (rbgTorus3 ∪ B_set) ∧
  (∀ k : Fin V.length, Disjoint (cornerTri V (1 / 65536 : ℝ) k) (rbgTorus3 ∪ B_set)) ∧
  (1 / 4 : ℝ) ≤ inner ℝ (M_B0 - M_G0) (-n_B0) ∧
  Disjoint (eqRibbonThickBox gx gy) rbgTorus3 ∧
  (∀ k : Fin V.length, Disjoint (cornerTri V (1 / 65536 : ℝ) k) (eqRibbonThickBox gx gy)) ∧
  (∀ i : Fin V.length,
    i.val ≠ L₁.length →
    Disjoint
      (segment ℝ (V[i.val]'i.isLt)
        (V[(i.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))))
      (eqRibbonThickBox gx gy)) ∧
  (∀ u ∈ Set.Ioc (0 : ℝ) (5 / 16384),
    let V_u := L₁ ++ splicedMiterBlockAt u gx gy ε_s ++ L₂
    IsSimplePoly V_u ∧
    ValidRoundingRadius V_u (1 / 65536 : ℝ) ∧
    Disjoint (Set.range (smoothCornerRound V_u (1 / 65536 : ℝ))) (rbgTorus3 ∪ B_set)) ∧
  IsSimplePoly V_after ∧
  ValidRoundingRadius V_after (1 / 65536 : ℝ) ∧
  Disjoint (plPolyImage V_after) (rbgTorus3 ∪ B_set) ∧
  (∀ k : Fin V_after.length,
    Disjoint (cornerTri V_after (1 / 65536 : ℝ) k) (rbgTorus3 ∪ B_set))


def SingleMiterSlideProp : Prop :=
  ∀ (B_vt G_cur : Knot) (L₁ L₂ : List R3) (gx gy ε_s : ℝ),
    B_vt.curve = smoothCornerRound frame10BlueVtVerts (1 / 65536 : ℝ) →
    BlueMiterTubeSpec B_vt →
    (ε_s = 1 ∨ ε_s = -1) →
    ValidEquatorialSlideSlot L₁ L₂ gx gy ε_s →
    G_cur.curve =
      smoothCornerRound (L₁ ++ [riserEntryPt gx gy ε_s, riserExitPt gx gy ε_s] ++ L₂)
        (1 / 65536 : ℝ) →
    gaussLinking G_cur.curve B_vt.curve = 0 →
    ∃ G_raw : Knot,
      G_raw.curve =
        smoothCornerRound (L₁ ++ splicedMiterBlock gx gy ε_s ++ L₂) (1 / 65536 : ℝ) ∧
      RBGAnnulusChain B_vt 0 G_cur 0 B_vt 0 G_raw 0 ∧
      gaussLinking G_raw.curve B_vt.curve = 0


def g12Ext5OutQ1024 : List (ℤ × ℤ × ℤ) :=
  (List.range 213).flatMap (fun i =>
    let v := g12CleanQ1024.getD i (0, 0, 0)
    match i with
    | 6   => [v, (-736, 1220, 200), (-736, 1220, -200)]
    | 82  => [v, (1300, -1300, 200), (1300, -1300, -200)]
    | 100 => [v, (1250, -1350, -200), (1250, -1350, 200)]
    | 175 => [v, (-576, 1200, -200), (-576, 1200, 200)]
    | 179 => [v, (1600, -1400, 200), (1600, -1400, -200)]
    | _   => [v])

def b8PrepQ64 : List (ℤ × ℤ × ℤ) :=
  [(-77, 1, -16), (-41, 0, -16), (17, -9, 32), (19, -10, 32), (20, -11, 32),
   (22, -12, 32), (21, -16, 32), (15, -17, 16), (-36, -16, 16), (-48, 12, 8),
   (-39, 30, 8), (-24, 43, 8), (-6, 50, 8), (14, 48, 8), (31, 38, 8),
   (44, 22, 8), (44, 2, 8), (44, -2, 8), (46, -2, 12), (52, 5, 16),
   (46, 24, 16), (33, 40, 16), (15, 50, 16), (-6, 52, 16), (-25, 45, 16),
   (-41, 32, 16), (-50, 13, 16), (-83, -8, 32)]


noncomputable def b8PrepVerts : List R3 :=
  b8PrepQ64.map q64ToR3


def b8AfterSlideQ64 : List (ℤ × ℤ × ℤ) :=
  [(-77, 1, -16), (-41, 0, -16), (17, -9, 32), (19, -10, 32), (20, -11, 32),
   (22, -12, 32), (21, -16, 32), (15, -17, 16), (-36, -16, 16), (-48, 12, 8),
   (-39, 30, 8), (-24, 43, 8), (-6, 50, 8), (14, 48, 8), (31, 38, 8),
   (44, 22, 8), (44, 2, 8), (44, 1, 8), (48, 1, 0), (44, 19, 0),
   (34, 34, 0), (18, 44, 0), (0, 48, 0), (-18, 44, 0), (-34, 34, 0),
   (-44, 19, 0), (-48, 0, 0), (-44, -19, 0), (-34, -34, 0), (-18, -44, 0),
   (0, -48, 0), (18, -44, 0), (34, -34, 0), (44, -19, 0), (48, -1, 0),
   (44, -1, 8), (44, -2, 8), (46, -2, 12), (52, 5, 16), (46, 24, 16),
   (33, 40, 16), (15, 50, 16), (-6, 52, 16), (-25, 45, 16), (-41, 32, 16),
   (-50, 13, 16), (-83, -8, 32)]


noncomputable def b8AfterSlideVerts : List R3 :=
  b8AfterSlideQ64.map q64ToR3

inductive Z3DeltaMove where
  | expand (edgeIdx : ℕ) (pt : ℤ × ℤ × ℤ)
  | contract (vertIdx : ℕ)


def z3Sub (a b : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (a.1 - b.1, a.2.1 - b.2.1, a.2.2 - b.2.2)


def z3Dot (a b : ℤ × ℤ × ℤ) : ℤ :=
  a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2


def z3Cross (a b : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (a.2.1 * b.2.2 - a.2.2 * b.2.1,
   a.2.2 * b.1 - a.1 * b.2.2,
   a.1 * b.2.1 - a.2.1 * b.1)


def z3IsCollinear (A B C : ℤ × ℤ × ℤ) : Bool :=
  z3Cross (z3Sub B A) (z3Sub C A) == (0, 0, 0)


def z3Det2 (u v w : ℤ × ℤ) : ℤ :=
  (v.1 - u.1) * (w.2 - u.2) - (v.2 - u.2) * (w.1 - u.1)


def z3ProjDrop (ax : ℕ) (p : ℤ × ℤ × ℤ) : ℤ × ℤ :=
  if ax == 0 then (p.2.1, p.2.2)
  else if ax == 1 then (p.1, p.2.2)
  else (p.1, p.2.1)


def z3DomAxis (N : ℤ × ℤ × ℤ) : ℕ :=
  let a0 := N.1.natAbs
  let a1 := N.2.1.natAbs
  let a2 := N.2.2.natAbs
  if a0 ≥ a1 ∧ a0 ≥ a2 then 0
  else if a1 ≥ a2 then 1
  else 2


def z3BboxDisjointSegTri (P Q A B C : ℤ × ℤ × ℤ) : Bool :=
  decide
    (max P.1 Q.1 < min A.1 (min B.1 C.1) ∨ min P.1 Q.1 > max A.1 (max B.1 C.1) ∨
     max P.2.1 Q.2.1 < min A.2.1 (min B.2.1 C.2.1) ∨ min P.2.1 Q.2.1 > max A.2.1 (max B.2.1 C.2.1) ∨
     max P.2.2 Q.2.2 < min A.2.2 (min B.2.2 C.2.2) ∨ min P.2.2 Q.2.2 > max A.2.2 (max B.2.2 C.2.2))


def z3SegIntersectsTri (P Q A B C : ℤ × ℤ × ℤ) : Bool :=
  if z3BboxDisjointSegTri P Q A B C then false
  else
    let N := z3Cross (z3Sub B A) (z3Sub C A)
    let dP := z3Dot N (z3Sub P A)
    let dQ := z3Dot N (z3Sub Q A)
    if (dP > 0 ∧ dQ > 0) ∨ (dP < 0 ∧ dQ < 0) then false
    else if dP == 0 && dQ == 0 then
      let ax := z3DomAxis N
      let p := z3ProjDrop ax P
      let q := z3ProjDrop ax Q
      let a := z3ProjDrop ax A
      let b0 := z3ProjDrop ax B
      let c0 := z3ProjDrop ax C
      let (b, c) := if z3Det2 a b0 c0 < 0 then (c0, b0) else (b0, c0)
      if p == q then
        decide (0 ≤ z3Det2 a b p ∧ 0 ≤ z3Det2 b c p ∧ 0 ≤ z3Det2 c a p)
      else if (z3Det2 a b p < 0 ∧ z3Det2 a b q < 0) ∨
              (z3Det2 b c p < 0 ∧ z3Det2 b c q < 0) ∨
              (z3Det2 c a p < 0 ∧ z3Det2 c a q < 0) then false
      else
        let s1 := z3Det2 p q a
        let s2 := z3Det2 p q b
        let s3 := z3Det2 p q c
        if (s1 > 0 ∧ s2 > 0 ∧ s3 > 0) ∨ (s1 < 0 ∧ s2 < 0 ∧ s3 < 0) then false
        else
          let dx := q.1 - p.1
          let dy := q.2 - p.2
          let v1 := (a.1 - p.1) * dx + (a.2 - p.2) * dy
          let v2 := (b.1 - p.1) * dx + (b.2 - p.2) * dy
          let v3 := (c.1 - p.1) * dx + (c.2 - p.2) * dy
          let len2 := dx * dx + dy * dy
          if max v1 (max v2 v3) < 0 ∨ min v1 (min v2 v3) > len2 then false
          else true
    else
      let denom := dP - dQ
      let (W, D) :=
        if denom < 0 then
          ((dQ * (P.1 - A.1) - dP * (Q.1 - A.1),
            dQ * (P.2.1 - A.2.1) - dP * (Q.2.1 - A.2.1),
            dQ * (P.2.2 - A.2.2) - dP * (Q.2.2 - A.2.2)), -denom)
        else
          ((-dQ * (P.1 - A.1) + dP * (Q.1 - A.1),
            -dQ * (P.2.1 - A.2.1) + dP * (Q.2.1 - A.2.1),
            -dQ * (P.2.2 - A.2.2) + dP * (Q.2.2 - A.2.2)), denom)
      let N2 := z3Dot N N
      let numU := z3Dot N (z3Cross W (z3Sub C A))
      let numV := z3Dot N (z3Cross (z3Sub B A) W)
      decide (0 ≤ numU ∧ 0 ≤ numV ∧ numU + numV ≤ D * N2)


def z3SegMeetsTriOnlyAtP (P Q A B C : ℤ × ℤ × ℤ) : Bool :=
  if P == Q then false
  else
    let N := z3Cross (z3Sub B A) (z3Sub C A)
    let dQ := z3Dot N (z3Sub Q A)
    if dQ != 0 then true
    else
      let ax := z3DomAxis N
      let p := z3ProjDrop ax P
      let q := z3ProjDrop ax Q
      let a := z3ProjDrop ax A
      let b0 := z3ProjDrop ax B
      let c0 := z3ProjDrop ax C
      let (b, c) := if z3Det2 a b0 c0 < 0 then (c0, b0) else (b0, c0)
      (((a == p || b == p) && decide (z3Det2 a b q < 0)) ||
       ((b == p || c == p) && decide (z3Det2 b c q < 0)) ||
       ((c == p || a == p) && decide (z3Det2 c a q < 0)))


def z3SegsDisjoint (P1 P2 Q1 Q2 : ℤ × ℤ × ℤ) : Bool :=
  if max P1.1 P2.1 < min Q1.1 Q2.1 ∨ min P1.1 P2.1 > max Q1.1 Q2.1 ∨
     max P1.2.1 P2.2.1 < min Q1.2.1 Q2.2.1 ∨ min P1.2.1 P2.2.1 > max Q1.2.1 Q2.2.1 ∨
     max P1.2.2 P2.2.2 < min Q1.2.2 Q2.2.2 ∨ min P1.2.2 P2.2.2 > max Q1.2.2 Q2.2.2 then
    true
  else
    let u := z3Sub P2 P1
    let v := z3Sub Q2 Q1
    let w := z3Sub P1 Q1
    let uxv := z3Cross u v
    if uxv == (0, 0, 0) then
      if z3Cross w u != (0, 0, 0) then true
      else
        let uu := z3Dot u u
        let d0 := z3Dot (z3Sub Q1 P1) u
        let d1 := z3Dot (z3Sub Q2 P1) u
        decide (0 < uu ∧ (max d0 d1 < 0 ∨ min d0 d1 > uu))
    else
      if z3Dot w uxv != 0 then true
      else
        let denom := z3Dot uxv uxv
        let ns := z3Dot (z3Cross v w) uxv
        let nt := z3Dot (z3Cross u w) uxv
        decide ¬(0 ≤ ns ∧ ns ≤ denom ∧ 0 ≤ nt ∧ nt ≤ denom)


def z3CycleEdgesAux (v₀ : ℤ × ℤ × ℤ) :
    List (ℤ × ℤ × ℤ) → List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))
  | [] => []
  | [x] => [(x, v₀)]
  | x :: y :: rest => (x, y) :: z3CycleEdgesAux v₀ (y :: rest)


def z3CycleEdges : List (ℤ × ℤ × ℤ) → List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))
  | [] => []
  | v₀ :: rest => z3CycleEdgesAux v₀ (v₀ :: rest)


def z3AdjSimpleEdges : List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) → Bool
  | [] => true
  | (A, B) :: rest =>
      (A != B) &&
      (match rest with
       | [] => true
       | (_, C) :: _ => !z3IsCollinear A B C || decide (0 < z3Dot (z3Sub B A) (z3Sub C B))) &&
      z3AdjSimpleEdges rest


def z3DisjointFromList (P1 P2 : ℤ × ℤ × ℤ) :
    List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) → Bool
  | [] => true
  | (Q1, Q2) :: rest => z3SegsDisjoint P1 P2 Q1 Q2 && z3DisjointFromList P1 P2 rest


def z3NonAdjEdgesAux (isFirst : Bool) :
    List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) → Bool
  | [] => true
  | [_] => true
  | (P1, P2) :: eNext :: rest =>
      let targets := if isFirst then rest.dropLast else rest
      z3DisjointFromList P1 P2 targets && z3NonAdjEdgesAux false (eNext :: rest)


def checkSimpleZ3 (V : List (ℤ × ℤ × ℤ)) : Bool :=
  match V with
  | v₀ :: v₁ :: v₂ :: rest =>
      let eds := z3CycleEdges (v₀ :: v₁ :: v₂ :: rest)
      let wrapOk :=
        match eds.getLast? with
        | some (A, B) => !z3IsCollinear A B v₁ || decide (0 < z3Dot (z3Sub B A) (z3Sub v₁ B))
        | none => false
      z3AdjSimpleEdges eds && wrapOk && z3NonAdjEdgesAux true eds
  | _ => false


def z3EdgeClearOfTri (A B C : ℤ × ℤ × ℤ) (e : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) : Bool :=
  let P := e.1
  let Q := e.2
  if (P == A && Q == C) || (P == C && Q == A) then true
  else if P == A then z3SegMeetsTriOnlyAtP A Q A B C
  else if Q == A then z3SegMeetsTriOnlyAtP A P A B C
  else if P == C then z3SegMeetsTriOnlyAtP C Q A B C
  else if Q == C then z3SegMeetsTriOnlyAtP C P A B C
  else !z3SegIntersectsTri P Q A B C


def z3AllEdgesClearOfTri (A B C : ℤ × ℤ × ℤ) :
    List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) → Bool
  | [] => true
  | e :: rest => z3EdgeClearOfTri A B C e && z3AllEdgesClearOfTri A B C rest


def z3CanExpand (V : List (ℤ × ℤ × ℤ)) (idx : ℕ) (B : ℤ × ℤ × ℤ) : Bool :=
  match V with
  | v₀ :: v₁ :: v₂ :: rest =>
      let full := v₀ :: v₁ :: v₂ :: rest
      let eds := z3CycleEdges full
      match eds[idx]? with
      | none => false
      | some (A, C) =>
          !z3IsCollinear A B C && z3AllEdgesClearOfTri A B C eds
  | _ => false


def z3CanContract (V : List (ℤ × ℤ × ℤ)) (idx : ℕ) : Bool :=
  match V with
  | _ :: _ :: _ :: _ :: _ =>
      match V[idx]? with
      | none => false
      | some B =>
          let V_red := V.take idx ++ V.drop (idx + 1)
          let eds_red := z3CycleEdges V_red
          let n_red := V_red.length
          let iPrev := if idx == 0 then n_red - 1 else idx - 1
          match eds_red[iPrev]? with
          | none => false
          | some (A, C) =>
              !z3IsCollinear A B C && z3AllEdgesClearOfTri A B C eds_red
  | _ => false


def stepZ3DeltaMove (V : List (ℤ × ℤ × ℤ)) (m : Z3DeltaMove) : Option (List (ℤ × ℤ × ℤ)) :=
  match m with
  | Z3DeltaMove.expand idx pt =>
      if z3CanExpand V idx pt then
        some (V.take (idx + 1) ++ [pt] ++ V.drop (idx + 1))
      else none
  | Z3DeltaMove.contract idx =>
      if z3CanContract V idx then
        some (V.take idx ++ V.drop (idx + 1))
      else none


def runZ3DeltaSteps : List (ℤ × ℤ × ℤ) → List Z3DeltaMove → Option (List (ℤ × ℤ × ℤ))
  | V, [] => some V
  | V, m :: ms =>
      match stepZ3DeltaMove V m with
      | some V' => runZ3DeltaSteps V' ms
      | none => none


def IsRawEastAlignedPiccirillo (P : PLKnot) : Prop :=
  P.IsSimple ∧
  ∃ (τ : ℤ → ℝ) (k₀ : ℕ) (y_mid η₀ : ℝ),
    ProjectsPolygonalWith P.vertices piccirilloDiagram τ ∧
    0 < τ 1 ∧ τ 110 < (P.vertices.length : ℝ) ∧
    τ 72 < (k₀ : ℝ) ∧ (k₀ : ℝ) + 1 < τ 73 ∧
    0 < η₀ ∧
    let p_bot := projXY (plCurve P.vertices (k₀ : ℝ))
    let p_top := projXY (plCurve P.vertices ((k₀ : ℝ) + 1))
    p_bot.2 < y_mid - η₀ ∧ y_mid + η₀ < p_top.2 ∧
    (∀ α ∈ Set.Icc (0 : ℝ) 1,
      let q := (1 - α) • p_bot + α • p_top
      q.2 ∈ Set.Icc (y_mid - η₀) (y_mid + η₀) →
      ∀ x : ℝ, q.1 < x → (x, q.2) ∉ projXY '' P.image)


def IsNormalizedPiccirilloPolygon (P : PLKnot) : Prop :=
  let N := P.vertices.length
  P.IsSimple ∧
  880 ≤ N ∧
  ∃ (τ : ℤ → ℝ) (k_ray : ℕ) (η_ray : ℝ),
    ProjectsPolygonalWith P.vertices piccirilloDiagram τ ∧
    0 < τ 1 ∧ τ 110 < (N : ℝ) ∧
    (∀ k : ℤ, Int.floor (τ k) + 8 ≤ Int.floor (τ (k + 1))) ∧
    (∀ i : Fin N,
      projZ (P.vertices[i.val]'i.isLt) =
        if ∃ r : Fin 55,
          let c := piccirilloDiagram[r.val]'r.isLt
          let m_r := ((Int.floor (τ (crossingOverIn c : ℤ))) % (N : ℤ)).toNat
          i.val = m_r ∨ i.val = (m_r + 1) % N
        then 1 else 0) ∧
    τ 72 + 3 < (k_ray : ℝ) ∧ (k_ray : ℝ) + 3 < τ 73 ∧
    0 < η_ray ∧
    let p_bot := projXY (plCurve P.vertices (k_ray : ℝ))
    let p_top := projXY (plCurve P.vertices ((k_ray : ℝ) + 1))
    p_bot.2 < -η_ray ∧ η_ray < p_top.2 ∧
    (∀ α ∈ Set.Icc (0 : ℝ) 1,
      let q := (1 - α) • p_bot + α • p_top
      q.2 ∈ Set.Icc (-η_ray) η_ray →
      ∀ x : ℝ, q.1 < x → (x, q.2) ∉ projXY '' P.image)


def Z3DeltaAndCurtainEngineSpec : Prop :=
  (∀ (V₁ V₂ : List (ℤ × ℤ × ℤ)) (moves : List Z3DeltaMove),
    checkSimpleZ3 V₁ = true →
    runZ3DeltaSteps V₁ moves = some V₂ →
    IsSimplePoly (V₂.map z3ToR3) ∧
      Relation.EqvGen PLDeltaStep (V₁.map z3ToR3) (V₂.map z3ToR3)) ∧
  (∀ (n : ℕ) (γ : ℝ → List R3),
    4 ≤ n →
    (∀ t ∈ Set.Icc (0 : ℝ) 1, (γ t).length = n) →
    (∀ i : Fin n,
      ContinuousOn (fun t : ℝ => (γ t).getD i.val 0) (Set.Icc (0 : ℝ) 1)) →
    (∀ t ∈ Set.Icc (0 : ℝ) 1, IsSimplePoly (γ t)) →
    Relation.EqvGen PLDeltaStep (γ 0) (γ 1)) ∧
  (∀ (A_col A_col2 C_col2 C_col : R3) (u_mid V_rest : List R3)
     (m_xy : List (ℝ × ℝ)) (z_hi : ℝ),
    let overOld : List R3 := [A_col2] ++ u_mid ++ [C_col2]
    let bgChain : List R3 := [C_col] ++ V_rest ++ [A_col]
    let V_src : List R3 := [A_col] ++ overOld ++ [C_col] ++ V_rest
    let overNew2D : List (ℝ × ℝ) := [projXY A_col2] ++ m_xy ++ [projXY C_col2]
    let V_tgt : List R3 := [A_col] ++ overNew2D.map (liftPt2D z_hi) ++ [C_col] ++ V_rest
    1 ≤ V_rest.length →
    IsSimplePoly V_src →
    (∀ v ∈ V_src, projZ v < z_hi) →
    projXY A_col ≠ projXY A_col2 →
    projXY C_col2 ≠ projXY C_col →
    IsOpenSimpleChain2D (overOld.map projXY) →
    IsOpenSimpleChain2D overNew2D →
    Disjoint (segment ℝ (projXY A_col) (projXY A_col2))
             (segment ℝ (projXY C_col2) (projXY C_col)) →
    segment ℝ (projXY A_col) (projXY A_col2) ∩
      openChainSet2D (overOld.map projXY) ⊆ {projXY A_col2} →
    segment ℝ (projXY C_col2) (projXY C_col) ∩
      openChainSet2D (overOld.map projXY) ⊆ {projXY C_col2} →
    (∀ (j : ℕ) (hj : j + 1 < bgChain.length),
      let s_bg := segment ℝ (projXY (bgChain[j]'(Nat.lt_of_succ_lt hj)))
                            (projXY (bgChain[j + 1]'hj))
      (j + 2 < bgChain.length →
        Disjoint (segment ℝ (projXY A_col) (projXY A_col2)) s_bg) ∧
      (j + 2 = bgChain.length →
        projXY (bgChain[j]'(Nat.lt_of_succ_lt hj)) ≠ projXY A_col ∧
        segment ℝ (projXY A_col) (projXY A_col2) ∩ s_bg ⊆ {projXY A_col}) ∧
      (j = 0 →
        projXY C_col ≠ projXY (bgChain[j + 1]'hj) ∧
        segment ℝ (projXY C_col2) (projXY C_col) ∩ s_bg ⊆ {projXY C_col}) ∧
      (1 ≤ j →
        Disjoint (segment ℝ (projXY C_col2) (projXY C_col)) s_bg)) →
    (∀ (i : ℕ) (hi : i + 1 < overOld.length)
       (j : ℕ) (hj : j + 1 < bgChain.length)
       (α : ℝ) (_ : α ∈ Set.Icc (0 : ℝ) 1)
       (β : ℝ) (_ : β ∈ Set.Icc (0 : ℝ) 1),
      let p := (1 - α) • (overOld[i]'(Nat.lt_of_succ_lt hi)) + α • (overOld[i + 1]'hi)
      let q := (1 - β) • (bgChain[j]'(Nat.lt_of_succ_lt hj)) + β • (bgChain[j + 1]'hj)
      projXY p = projXY q → projZ q < projZ p) →
    IsSimplePoly V_tgt ∧ Relation.EqvGen PLDeltaStep V_src V_tgt)

noncomputable def innerRLongitudeCurve (θ : ℝ) : R3 :=
  BraidClosure.mkR3 ((3 / 4) * Real.cos θ) ((3 / 4) * Real.sin θ) 0


noncomputable def frame6Tau2 (p : ℝ × (ℝ × ℝ)) : R3 :=
  BraidClosure.mkR3
    ((3 / 4 + (1 / 16) * p.2.2) * Real.cos p.1)
    ((3 / 4 + (1 / 16) * p.2.2) * Real.sin p.1)
    ((3 / 16) * p.2.1)


noncomputable def frame6Delta2 : ℝ := 1 / 4096


noncomputable def frame6Delta1 : ℝ := (6 * Real.pi / 7) * frame6Delta2


noncomputable def frame6BetaBox (p : ℝ × (ℝ × ℝ)) : R3 :=
  let u := p.1
  let v := p.2.1
  let zb := p.2.2
  let chi := symmStep (v + 1 / 2)
  let rfac := 3 / 4 - (1 / 16) * zb
  BraidClosure.mkR3
    (rfac * ((1 - chi) + chi * Real.cos (frame6Delta2 * u)))
    ((1 - chi) * (1 / 16 + (3 / 4) * frame6Delta2 * u) +
      chi * rfac * Real.sin (frame6Delta2 * u))
    ((3 / 16) * (1 - v))


noncomputable def frame6SigmaBump (s : ℝ) : ℝ :=
  symmStep ((s - Real.pi / 512) / (Real.pi / 512)) *
    symmStep ((Real.pi / 2 - s - Real.pi / 512) / (Real.pi / 512))


noncomputable def frame6SigmaAux (δ s : ℝ) : ℝ :=
  let I_tot := intervalIntegral frame6SigmaBump 0 (Real.pi / 2) MeasureTheory.volume
  let C := (2 * Real.pi - 2 * δ - (1 / 2) * δ * (Real.pi / 2)) / I_tot
  δ + (1 / 2) * δ * s + C * intervalIntegral frame6SigmaBump 0 s MeasureTheory.volume


noncomputable def frame6Sigma1 (θ : ℝ) : ℝ :=
  frame6SigmaAux frame6Delta1 θ


noncomputable def frame6Sigma2 (θ : ℝ) : ℝ :=
  frame6SigmaAux frame6Delta2 (θ - Real.pi)


noncomputable def frame6UTurnG (s : ℝ) : ℝ :=
  intervalIntegral
    (fun u =>
      (1 / 2 : ℝ) *
        ((1 - symmStep ((u - Real.pi / 16) / (Real.pi / 8))) -
         (1 - symmStep ((Real.pi / 2 - u - Real.pi / 16) / (Real.pi / 8)))))
    0 s MeasureTheory.volume


noncomputable def frame6UTurnY (s : ℝ) : ℝ :=
  -(3 / 4 : ℝ) + (3 / 2 : ℝ) * symmStep ((s - Real.pi / 8) / (Real.pi / 4))


noncomputable def frame6Gamma1 (θ : ℝ) : ℝ × ℝ :=
  let s := θ - Real.pi / 2
  (-1 + frame6UTurnG s, frame6UTurnY s)


noncomputable def frame6Gamma2 (θ : ℝ) : ℝ × ℝ :=
  let s := θ - 3 * Real.pi / 2
  (1 - frame6UTurnG s, -frame6UTurnY s)


noncomputable def frame6BSumCurve (B_init : Knot) (θ : ℝ) : R3 :=
  let u := θ - 2 * Real.pi * (Int.floor (θ / (2 * Real.pi)) : ℝ)
  if u ≤ Real.pi / 2 then
    B_init.curve (frame6Sigma1 u)
  else if u ≤ Real.pi then
    frame6BetaBox ((frame6Gamma1 u).1, ((frame6Gamma1 u).2, 0))
  else if u ≤ 3 * Real.pi / 2 then
    frame6Tau2 (-frame6Sigma2 u, (1 / 4, 0))
  else
    frame6BetaBox ((frame6Gamma2 u).1, ((frame6Gamma2 u).2, 0))


def frame6BandSumQ256 : List (ℤ × ℤ × ℤ) :=
  [(342, -16, 120), (372, -6, 120), (388, 0, 120), (390, 160, 120), (374, 306, 120),
   (358, 312, 120), (100, 316, 120), (-147, 308, 120), (-166, 277, 120), (-165, 277, -72),
   (-126, 202, -72), (-72, 137, -72), (-71, 137, 120), (2, 155, 120), (65, 174, 120),
   (414, 20, 56), (373, -166, 101), (356, -212, 120), (264, -255, 120), (169, -297, 120),
   (169, -296, -72), (139, -306, -72), (81, -227, -72), (37, -141, -72), (45, -131, -72),
   (46, -131, 120), (40, -129, 120), (90, -142, 120), (128, -142, 120), (146, -156, 120),
   (164, -170, 120), (180, -182, 120), (196, -196, 120), (210, -204, 120), (226, -212, 120),
   (262, -206, 120), (287, -184, 120), (296, -151, 120), (295, -151, -72), (215, -115, -72),
   (136, -77, -72), (60, -68, 64), (-332, -32, 128), (-308, 4, -64), (-164, 0, -64),
   (68, -36, 128), (76, -40, 128), (80, -44, 128), (88, -48, 128), (84, -64, 128),
   (140, -79, -56), (217, -109, -56), (289, -149, -56), (288, -149, 136), (293, -184, 136),
   (262, -206, 136), (226, -212, 136), (210, -204, 136), (196, -196, 136), (180, -182, 136),
   (164, -170, 136), (146, -156, 136), (128, -142, 136), (90, -134, 136), (36, -135, 136),
   (47, -141, 136), (48, -141, -56), (39, -147, -56), (87, -225, -56), (137, -302, -56),
   (167, -304, -56), (167, -303, 136), (260, -249, 136), (356, -212, 136), (373, -166, 117),
   (414, 20, 72), (67, 174, 136), (2, 149, 136), (-76, 143, 136), (-75, 143, -56),
   (-126, 202, -56), (-162, 271, -56), (-161, 271, 136), (-149, 308, 136), (100, 316, 136),
   (358, 312, 136), (374, 306, 136), (390, 160, 136), (388, 0, 136), (372, -6, 136),
   (342, -16, 136), (344, 12, 136), (193, 12, 136), (192, 12, 84), (192, 15, 84),
   (192, -1, 12), (192, -32, 12), (136, -136, 12), (73, -177, 12), (0, -192, 12),
   (-73, -177, 12), (-136, -136, 12), (-177, -73, 12), (-192, 0, 12), (-177, 73, 12),
   (-136, 136, 12), (-73, 177, 12), (0, 192, 12), (73, 177, 12), (136, 136, 12),
   (177, 73, 12), (192, 20, 12), (192, 1, 12), (192, 17, 84), (192, 20, 84),
   (177, 73, 84), (136, 136, 84), (73, 177, 84), (0, 192, 84), (-73, 177, 84),
   (-136, 136, 84), (-177, 73, 84), (-192, 0, 84), (-177, -73, 84), (-136, -136, 84),
   (-73, -177, 84), (0, -192, 84), (73, -177, 84), (136, -136, 84), (192, -32, 84),
   (344, -32, 120)]


noncomputable def frame6BandSumVerts : List R3 :=
  frame6BandSumQ256.map q256ToR3

def rbgDBFrontierDomain (R_R R_L R_bulb : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | |p.2| ≤ 3 / 4 ∧ |p.1| ≤ 1 ∧
    R_R (polarAngle (p.1 - 1, p.2)) ^ 2 ≤ (p.1 - 1) ^ 2 + p.2 ^ 2 ∧
    R_L (polarAngle (p.1 + 1, p.2)) ^ 2 ≤ (p.1 + 1) ^ 2 + p.2 ^ 2} ∪
  {p : ℝ × ℝ | p.2 ≤ -3 / 4 ∧ p.1 ^ 2 + (p.2 + 1) ^ 2 ≤ R_bulb (polarAngle (p.2 + 1, -p.1)) ^ 2} ∪
  {p : ℝ × ℝ | 3 / 4 ≤ p.2 ∧ p.1 ^ 2 + (p.2 - 1) ^ 2 ≤ R_bulb (polarAngle (1 - p.2, p.1)) ^ 2}


open Classical in
noncomputable def rbgDBFrontierLoop0 (θ_b θ_c θ_d : ℝ) (σ₁ σ₂ : ℝ → ℝ)
    (γ₁ γ₂ : ℝ → ℝ × ℝ) (G₁ G₂ : ℝ × ℝ → ℝ × ℝ) (θ : ℝ) : ℝ × ℝ :=
  let θ₀ := θ - (Int.floor (θ / (2 * Real.pi)) : ℝ) * (2 * Real.pi)
  if θ₀ < θ_b then
    G₁ (2 * Real.cos (σ₁ θ₀), 2 * Real.sin (σ₁ θ₀))
  else if θ₀ < θ_c then
    (-(γ₁ θ₀).1, (γ₁ θ₀).2)
  else if θ₀ < θ_d then
    G₂ (2 * Real.cos (σ₂ θ₀), 2 * Real.sin (σ₂ θ₀))
  else
    (-(γ₂ θ₀).1, (γ₂ θ₀).2)

noncomputable def f6bVel (K : Knot) (θ : ℝ) : R3 :=
  deriv K.curve θ


noncomputable def f6bHorNorm (K : Knot) (θ : ℝ) : ℝ :=
  Real.sqrt ((f6bVel K θ 0) ^ 2 + (f6bVel K θ 1) ^ 2)


noncomputable def f6bSpdNorm (K : Knot) (θ : ℝ) : ℝ :=
  Real.sqrt ((f6bVel K θ 0) ^ 2 + (f6bVel K θ 1) ^ 2 + (f6bVel K θ 2) ^ 2)


noncomputable def f6bF1 (K : Knot) (θ : ℝ) : R3 :=
  let v := f6bVel K θ
  let H := f6bHorNorm K θ
  let L := f6bSpdNorm K θ
  BraidClosure.mkR3 (v 0 * v 2 / (L * H)) (v 1 * v 2 / (L * H)) (-H / L)


noncomputable def f6bBhor (K : Knot) (θ : ℝ) : R3 :=
  let v := f6bVel K θ
  let H := f6bHorNorm K θ
  BraidClosure.mkR3 (-v 1 / H) (v 0 / H) 0


noncomputable def f6bChiCol (θ : ℝ) : ℝ :=
  symmStep
    ((Real.cos θ - Real.cos ((7 / 4) * frame6Delta1)) /
      (Real.cos ((3 / 2) * frame6Delta1) - Real.cos ((7 / 4) * frame6Delta1)))


noncomputable def f6bR1 (ρ₀ θ : ℝ) : ℝ :=
  ρ₀ + (3 / 128 - ρ₀) * f6bChiCol θ


noncomputable def f6bR2 (ρ₀ θ : ℝ) : ℝ :=
  ρ₀ + (1 / 128 - ρ₀) * f6bChiCol θ


noncomputable def f6bTau1 (K : Knot) (ρ₀ : ℝ) (p : ℝ × (ℝ × ℝ)) : R3 :=
  K.curve p.1 + (f6bR1 ρ₀ p.1 * p.2.1) • f6bF1 K p.1 +
    (f6bR2 ρ₀ p.1 * p.2.2) • f6bBhor K p.1


def f6bRin16Q256 : List (ℤ × ℤ × ℤ) :=
  [(216, 0, 0), (200, 83, 0), (153, 153, 0), (83, 200, 0),
   (0, 216, 0), (-83, 200, 0), (-153, 153, 0), (-200, 83, 0),
   (-216, 0, 0), (-200, -83, 0), (-153, -153, 0), (-83, -200, 0),
   (0, -216, 0), (83, -200, 0), (153, -153, 0), (200, -83, 0)]


noncomputable def f6bRin16Verts : List R3 :=
  f6bRin16Q256.map q256ToR3


def f6bMiterQ64 : List (ℤ × ℤ × ℤ) :=
  [(-64, 0, 0), (-63, -9, 0), (-58, -26, 0), (-45, -45, 0), (-24, -59, 0), (0, -64, 0),
   (24, -59, 0), (45, -45, 0), (59, -24, 0), (64, 0, 0), (59, 24, 0), (45, 45, 0),
   (24, 59, 0), (0, 64, 0), (-24, 59, 0), (-47, 43, 0), (-33, 55, 0), (-48, 42, 0),
   (-54, 34, 0), (-21, 60, 0), (-52, 37, 0), (-64, -3, 0), (-51, -39, 0), (-12, -63, 0),
   (1, -64, 0), (32, -55, 0), (56, 31, 0), (33, 55, 0), (53, 35, 0), (27, 58, 0),
   (-8, 64, 0), (-17, 62, 0), (4, 64, 0), (228, 116, 0), (61, -18, 0), (47, -43, 0),
   (26, -58, 0), (-35, -54, 0), (-37, -52, 0), (-19, -61, 0), (-54, -34, 0), (-64, 6, 0),
   (-28, 58, 0), (-63, 10, 0), (-61, 18, 0), (8, 63, 0), (21, 61, 0), (39, 51, 0),
   (39, 51, 0), (40, 50, 0), (37, 52, 0), (30, 56, 0), (10, 63, 0), (-27, 58, 0),
   (-54, 34, 0), (-51, -39, 0), (-13, -63, 0), (-27, -58, 0), (-18, -61, 0), (-7, -64, 0),
   (-58, -28, 0), (-29, 57, 0), (6, 64, 0), (19, 61, 0), (37, 52, 0), (37, 52, 0),
   (58, 27, 0), (55, 32, 0), (20, 61, 0), (27, 58, 0), (62, -16, 0), (48, -42, 0),
   (59, -25, 0), (24, -59, 0), (-10, -63, 0), (-30, -56, 0), (-37, -52, 0), (-40, -50, 0),
   (-39, -51, 0), (-39, -51, 0), (-27, -58, 0), (-6, -64, 0), (62, -15, 0), (16, 62, 0),
   (61, 19, 0), (63, -14, 0), (54, 34, 0), (32, 55, 0), (-44, 47, 0), (-55, 32, 0),
   (-28, 58, 0), (-46, 45, 0), (-61, 18, 0), (-228, -116, 0), (-2, -64, 0), (14, -62, 0),
   (64, 2, 0), (-58, 27, 0), (-53, -36, 0), (-55, 33, 0), (-38, 52, 0), (-38, 51, 0),
   (-1, 64, 0), (12, 63, 0), (51, 39, 0), (64, 3, 0), (52, -37, 0), (21, -60, 0),
   (-39, -51, 0), (-47, -44, 0), (0, -64, 0), (-45, -45, 0)]


noncomputable def f6bMiterVerts : List R3 :=
  f6bMiterQ64.map q64ToR3


noncomputable def f6bPushVerts : List R3 :=
  List.zipWith (fun v m => v + (1 / 8192 : ℝ) • m) frame6BlueVerts f6bMiterVerts


def f6bPolygonalCrossSpec (V₁ V₂ : List R3) (ε : ℝ) (crs : List (ℕ × ℕ × ℤ)) : Prop :=
  3 ≤ V₁.length ∧
  3 ≤ V₂.length ∧
  0 < ε ∧
  ε ≤ 1 / 16 ∧
  (crs.map (fun c => (c.1, c.2.1))).Nodup ∧
  (∀ c ∈ crs, c.1 < V₁.length ∧ c.2.1 < V₂.length ∧ (c.2.2 = 1 ∨ c.2.2 = -1)) ∧
  (∀ i : Fin V₁.length, ∀ j : Fin V₂.length,
    Disjoint (projXY '' cornerTri V₁ ε i) (projXY '' cornerTri V₂ ε j)) ∧
  (∀ i : Fin V₁.length, ∀ j : Fin V₂.length,
    Disjoint (projXY '' cornerTri V₁ ε i) (projXY '' truncSeg V₂ ε j)) ∧
  (∀ i : Fin V₁.length, ∀ j : Fin V₂.length,
    Disjoint (projXY '' truncSeg V₁ ε i) (projXY '' cornerTri V₂ ε j)) ∧
  (∀ i : Fin V₁.length, ∀ j : Fin V₂.length,
    (i.val, j.val) ∉ crs.map (fun c => (c.1, c.2.1)) →
      Disjoint (projXY '' truncSeg V₁ ε i) (projXY '' truncSeg V₂ ε j)) ∧
  (∀ c ∈ crs, ∀ hi : c.1 < V₁.length, ∀ hj : c.2.1 < V₂.length,
    let p₁ := V₁[c.1]'hi
    let p₂ := V₁[(c.1 + 1) % V₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi))
    let q₁ := V₂[c.2.1]'hj
    let q₂ := V₂[(c.2.1 + 1) % V₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hj))
    let d₁ := p₂ - p₁
    let d₂ := q₂ - q₁
    let det := d₁ 0 * d₂ 1 - d₁ 1 * d₂ 0
    ∃ α₀ β₀ : ℝ,
      2 * ε < α₀ ∧ α₀ < 1 - 2 * ε ∧
      2 * ε < β₀ ∧ β₀ < 1 - 2 * ε ∧
      projXY (p₁ + α₀ • d₁) = projXY (q₁ + β₀ • d₂) ∧
      det ≠ 0 ∧
      0 < (c.2.2 : ℝ) * det * ((p₁ 2 + α₀ * d₁ 2) - (q₁ 2 + β₀ * d₂ 2)))

noncomputable def f6IsoEps : ℝ := 1 / 4096


noncomputable def f6IsoM1 : ℝ :=
  (1 / 2) * frame6Delta1 +
    (2 * Real.pi - 2 * frame6Delta1 - (1 / 2) * frame6Delta1 * (Real.pi / 2)) /
      (253 * Real.pi / 512)


noncomputable def f6IsoM2 : ℝ :=
  (1 / 2) * frame6Delta2 +
    (2 * Real.pi - 2 * frame6Delta2 - (1 / 2) * frame6Delta2 * (Real.pi / 2)) /
      (253 * Real.pi / 512)


noncomputable def f6IsoM0 : ℝ :=
  (2 * Real.pi / 112) / f6IsoM1


noncomputable def f6IsoAlpha0 : ℝ :=
  Real.pi / 4 - 55 * f6IsoM0


noncomputable def f6IsoMBr : ℝ :=
  (Real.pi / 4) / (1 + 2 * f6IsoEps)


noncomputable def f6IsoCCol : ℝ :=
  (94 - f6IsoEps) -
    (5 * Real.pi / 8 - (f6IsoAlpha0 + f6IsoM0 * (111 - f6IsoEps))) /
      (f6IsoMBr - f6IsoM0)


noncomputable def f6IsoMBot : ℝ :=
  (3 * Real.pi / 4 - f6IsoMBr * (9 / 8 - 2 * f6IsoEps)) / (127 / 8)


noncomputable def f6IsoSlopeFund (u : ℝ) : ℝ :=
  let r1 := symmStep ((u - (f6IsoCCol - 1 / 4)) / (1 / 2))
  let r2 := symmStep ((u - 191 / 2) / (1 / 8))
  let r3 := symmStep ((u - 891 / 8) / (1 / 8))
  let r4 := symmStep ((u - ((207 - f6IsoCCol) - 1 / 4)) / (1 / 2))
  f6IsoM0 +
    (f6IsoMBr - f6IsoM0) * r1 +
    (f6IsoMBot - f6IsoMBr) * r2 +
    (f6IsoMBr - f6IsoMBot) * r3 +
    (f6IsoM0 - f6IsoMBr) * r4


noncomputable def f6IsoSlopePer (s : ℝ) : ℝ :=
  f6IsoSlopeFund (s - 131 * (Int.floor ((s + 17) / 131) : ℝ))


noncomputable def f6IsoAlphaSp (s : ℝ) : ℝ :=
  f6IsoAlpha0 + intervalIntegral f6IsoSlopePer (-17) s MeasureTheory.volume


noncomputable def f6IsoAlpha (θ : ℝ) : ℝ :=
  f6IsoAlphaSp (131 * θ / (2 * Real.pi))


def f6IsoActiveEnv : Set R3 :=
  {p : R3 |
    (12 / 256 ≤ p 2 ∧ p 2 < 84 / 256 ∧ 1 / 2 < (p 0) ^ 2 + (p 1) ^ 2 ∧ (p 0) ^ 2 + (p 1) ^ 2 < 5 / 8) ∨
    (p 2 = 84 / 256 ∧ (192 - 15 * f6IsoEps) / 256 < p 0 ∧ p 0 ≤ 192 / 256 ∧
      12 / 256 ≤ p 1 ∧ p 1 ≤ (20 + 53 * f6IsoEps) / 256) ∨
    (84 / 256 < p 2 ∧ p 2 < (84 + 52 * f6IsoEps) / 256 ∧
      191 / 256 ≤ p 0 ∧ p 0 ≤ 193 / 256 ∧
      11 / 256 ≤ p 1 ∧ p 1 ≤ 13 / 256)}


noncomputable def f6IsoFamily (B_sum K_poly : Knot) (t θ : ℝ) : R3 :=
  (1 - symmStep t) • B_sum.curve (f6IsoAlpha θ) + (symmStep t) • K_poly.curve θ

noncomputable def frame6Bump16 (x : ℝ) : ℝ :=
  symmStep (16 * x) * symmStep (16 * (1 - x))


noncomputable def frame6Step16 (x : ℝ) : ℝ :=
  (16 / 15 : ℝ) * intervalIntegral frame6Bump16 0 x MeasureTheory.volume


noncomputable def frame6ShearSgn (ut : ℝ) : ℝ :=
  frame6Step16 ((ut + 5 / 4) / (13 / 32)) -
    2 * frame6Step16 ((ut + 1 / 4) / (1 / 2)) +
    frame6Step16 ((ut - 27 / 32) / (13 / 32))


noncomputable def frame6ShearPhi (v : ℝ) : ℝ :=
  (3 / 64 : ℝ) *
    Real.log (1 + 2048 * ((9 / 16 - v ^ 2) * (1 - symmStep ((v ^ 2 - 9 / 16) * 4096))))


noncomputable def frame6BoxShear1 (ut v : ℝ) : ℝ :=
  ut - frame6ShearSgn ut * frame6ShearPhi v


noncomputable def frame6BetaBoxSheared (p : ℝ × (ℝ × ℝ)) : R3 :=
  frame6BetaBox (frame6BoxShear1 p.1 p.2.1, p.2)


noncomputable def frame6Tau1Sheared (τ₁ : ℝ × (ℝ × ℝ) → R3) (p : ℝ × (ℝ × ℝ)) : R3 :=
  let θ_sym := p.1 - 2 * Real.pi * (Int.floor (p.1 / (2 * Real.pi) + 1 / 2) : ℝ)
  let chi_col := 1 - symmStep ((|θ_sym| - (11 / 8) * frame6Delta1) / ((1 / 16) * frame6Delta1))
  let F_sh := frame6BetaBoxSheared
    (θ_sym / frame6Delta1, (-3 / 4 + (1 / 8) * p.2.1, (1 / 8) * p.2.2))
  (1 - chi_col) • τ₁ p + chi_col • F_sh


noncomputable def frame6Tau2Sheared (p : ℝ × (ℝ × ℝ)) : R3 :=
  let φ_sym := p.1 - 2 * Real.pi * (Int.floor (p.1 / (2 * Real.pi) + 1 / 2) : ℝ)
  if |φ_sym| ≤ (3 / 2) * frame6Delta2 then
    frame6Tau2 (frame6Delta2 * frame6BoxShear1 (φ_sym / frame6Delta2) (1 - p.2.1), p.2)
  else
    frame6Tau2 p


noncomputable def frame6Gamma1Sheared (θ : ℝ) : ℝ × ℝ :=
  let g := frame6Gamma1 θ
  (g.1 + frame6ShearPhi g.2, g.2)


noncomputable def frame6Gamma2Sheared (θ : ℝ) : ℝ × ℝ :=
  let g := frame6Gamma2 θ
  (g.1 - frame6ShearPhi g.2, g.2)


noncomputable def frame6StripMap (γ : ℝ → ℝ × ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  let d := deriv γ q.1
  let spd := Real.sqrt (d.1 ^ 2 + d.2 ^ 2)
  ((γ q.1).1 - (1 / 16) * q.2 * (d.2 / spd),
   (γ q.1).2 + (1 / 16) * q.2 * (d.1 / spd))


noncomputable def frame6ClampDisk (w : ℝ × ℝ) : ℝ × ℝ :=
  let s := 1 - Real.smoothTransition (2 * (w.1 ^ 2 + w.2 ^ 2 - 1))
  (s * w.1, s * w.2)


noncomputable def frame6TauSum (τ₁ : ℝ × (ℝ × ℝ) → R3) (p : ℝ × (ℝ × ℝ)) : R3 :=
  let u := p.1 - 2 * Real.pi * (Int.floor (p.1 / (2 * Real.pi)) : ℝ)
  let wc := frame6ClampDisk p.2
  if u ≤ Real.pi / 2 then
    frame6Tau1Sheared τ₁ (frame6Sigma1 u, ((1 / 2) * wc.1, (1 / 2) * wc.2))
  else if u ≤ Real.pi then
    let d := deriv frame6Gamma1Sheared u
    let spd := Real.sqrt (d.1 ^ 2 + d.2 ^ 2)
    frame6BetaBoxSheared
      ((frame6Gamma1Sheared u).1 - (1 / 16) * wc.1 * (d.2 / spd),
       ((frame6Gamma1Sheared u).2 + (1 / 16) * wc.1 * (d.1 / spd), (1 / 16) * wc.2))
  else if u ≤ 3 * Real.pi / 2 then
    frame6Tau2Sheared (-frame6Sigma2 u, (1 / 4 + (1 / 16) * wc.1, -(1 / 16) * wc.2))
  else
    let d := deriv frame6Gamma2Sheared u
    let spd := Real.sqrt (d.1 ^ 2 + d.2 ^ 2)
    frame6BetaBoxSheared
      ((frame6Gamma2Sheared u).1 - (1 / 16) * wc.1 * (d.2 / spd),
       ((frame6Gamma2Sheared u).2 + (1 / 16) * wc.1 * (d.1 / spd), (1 / 16) * wc.2))

abbrev ZipperZPt3 : Type := ℤ × ℤ × ℤ


noncomputable def zipperQScaleToR3 (scale : ℝ) (q : ZipperZPt3) : R3 :=
  BraidClosure.mkR3 ((q.1 : ℝ) / scale) ((q.2.1 : ℝ) / scale) ((q.2.2 : ℝ) / scale)


def zipperScaleList (c : ℤ) (L : List ZipperZPt3) : List ZipperZPt3 :=
  L.map (fun q => (c * q.1, c * q.2.1, c * q.2.2))


def zipperFrame6GreenQ256 : List ZipperZPt3 := zipperScaleList 4 frame6GreenQ64

def zipperFrame8BlueQ256  : List ZipperZPt3 := zipperScaleList 4 frame8BlueQ64

def zipperFrame8GreenQ256 : List ZipperZPt3 := zipperScaleList 4 frame8GreenQ64


def zipperSubZ (a b : ZipperZPt3) : ZipperZPt3 := (a.1 - b.1, a.2.1 - b.2.1, a.2.2 - b.2.2)

def zipperNegZ (a : ZipperZPt3) : ZipperZPt3 := (-a.1, -a.2.1, -a.2.2)

def zipperDotZ (a b : ZipperZPt3) : ℤ := a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2


def zipperCrossZ (a b : ZipperZPt3) : ZipperZPt3 :=
  (a.2.1 * b.2.2 - a.2.2 * b.2.1,
   a.2.2 * b.1 - a.1 * b.2.2,
   a.1 * b.2.1 - a.2.1 * b.1)


def zipperMaxDotZ (n : ZipperZPt3) : List ZipperZPt3 → Option ℤ
  | [] => none
  | [p] => some (zipperDotZ n p)
  | p :: ps => (zipperMaxDotZ n ps).map (max (zipperDotZ n p))


def zipperMinDotZ (n : ZipperZPt3) : List ZipperZPt3 → Option ℤ
  | [] => none
  | [q] => some (zipperDotZ n q)
  | q :: qs => (zipperMinDotZ n qs).map (min (zipperDotZ n q))


def zipperStrictSepDirZ (S T : List ZipperZPt3) (n : ZipperZPt3) : Bool :=
  match zipperMaxDotZ n S, zipperMinDotZ n T with
  | some mS, some mT => decide (mS < mT)
  | _, _ => false


def zipperStrictSepSymZ (S T : List ZipperZPt3) (n : ZipperZPt3) : Bool :=
  zipperStrictSepDirZ S T n || zipperStrictSepDirZ T S n


def zipperEdgesOfHullZ : List ZipperZPt3 → List ZipperZPt3
  | [p0, p1] => [zipperSubZ p1 p0]
  | [p0, p1, p2] => [zipperSubZ p1 p0, zipperSubZ p2 p1, zipperSubZ p0 p2]
  | _ => []


def zipperClosestDiffEdgeZ (p0 p1 : ZipperZPt3) (B_pts : List ZipperZPt3) : List ZipperZPt3 :=
  let e := zipperSubZ p1 p0
  let ee := zipperDotZ e e
  if decide (ee ≤ 0) then []
  else B_pts.map (fun q =>
    let t_num := max 0 (min ee (zipperDotZ (zipperSubZ q p0) e))
    (ee * q.1 - (ee * p0.1 + t_num * e.1),
     ee * q.2.1 - (ee * p0.2.1 + t_num * e.2.1),
     ee * q.2.2 - (ee * p0.2.2 + t_num * e.2.2)))


def zipperClosestDiffCandsZ (A_pts B_pts : List ZipperZPt3) : List ZipperZPt3 :=
  match A_pts with
  | [p0, p1] => zipperClosestDiffEdgeZ p0 p1 B_pts
  | [p0, p1, p2] =>
      zipperClosestDiffEdgeZ p0 p1 B_pts ++
      zipperClosestDiffEdgeZ p1 p2 B_pts ++
      zipperClosestDiffEdgeZ p2 p0 B_pts
  | _ => []


def zipperPolySepZ (S T : List ZipperZPt3) : Bool :=
  if zipperStrictSepSymZ S T (1, 0, 0) ||
     zipperStrictSepSymZ S T (0, 1, 0) ||
     zipperStrictSepSymZ S T (0, 0, 1) then true
  else
    let eS := zipperEdgesOfHullZ S
    let eT := zipperEdgesOfHullZ T
    let faceS := match S with
      | [s0, s1, s2] =>
          let ns := zipperCrossZ (zipperSubZ s1 s0) (zipperSubZ s2 s0)
          ns :: eS.map (zipperCrossZ ns)
      | _ => []
    let faceT := match T with
      | [t0, t1, t2] =>
          let nt := zipperCrossZ (zipperSubZ t1 t0) (zipperSubZ t2 t0)
          nt :: eT.map (zipperCrossZ nt)
      | _ => []
    let edgeCross := eS.flatMap (fun es => eT.map (zipperCrossZ es))
    let ptDiffs := S.flatMap (fun p => T.map (fun q => zipperSubZ q p))
    let cands := faceS ++ faceT ++ edgeCross ++
      zipperClosestDiffCandsZ S T ++ zipperClosestDiffCandsZ T S ++ ptDiffs
    cands.any (fun n => !(n == (0, 0, 0)) && zipperStrictSepSymZ S T n)


def zipperAdjTriSepZ (p_other v_sh v_b v_c : ZipperZPt3) : Bool :=
  let e1 := zipperSubZ v_b v_sh
  let e2 := zipperSubZ v_c v_sh
  let nt := zipperCrossZ e1 e2
  let cands : List ZipperZPt3 :=
    [nt, zipperNegZ nt,
     zipperCrossZ nt e1, zipperCrossZ e1 nt,
     zipperCrossZ nt e2, zipperCrossZ e2 nt,
     zipperSubZ v_sh p_other]
  cands.any (fun n =>
    let ds := zipperDotZ n v_sh
    decide (zipperDotZ n p_other < ds) &&
    decide (ds ≤ zipperDotZ n v_b) &&
    decide (ds ≤ zipperDotZ n v_c))


def zipperAdjSegSepZ (p0 p1 p2 : ZipperZPt3) : Bool :=
  let u := zipperSubZ p0 p1
  let v := zipperSubZ p2 p1
  let cands : List ZipperZPt3 :=
    [zipperSubZ p1 p0, zipperSubZ p2 p0, zipperCrossZ (zipperCrossZ u v) v]
  cands.any (fun n =>
    decide (zipperDotZ n p0 < zipperDotZ n p1) &&
    decide (zipperDotZ n p1 ≤ zipperDotZ n p2))


def zipperAvoidsTorusZ (scale : ℤ) (pts : List ZipperZPt3) : Bool :=
  let z_lim : ℤ := scale / 16
  let r_in  : ℤ := (7 * scale) / 8
  let r_out : ℤ := (9 * scale) / 8
  if pts.all (fun p => decide (z_lim < p.2.2)) then true
  else if pts.all (fun p => decide (p.2.2 < -z_lim)) then true
  else if pts.all (fun p => decide (p.1 * p.1 + p.2.1 * p.2.1 < r_in * r_in)) then true
  else
    let cx := (pts.map (fun p => p.1)).sum
    let cy := (pts.map (fun p => p.2.1)).sum
    let cands2 : List (ℤ × ℤ) :=
      [(1, 0), (-1, 0), (0, 1), (0, -1), (cx, cy)] ++ pts.map (fun p => (p.1, p.2.1))
    cands2.any (fun (nx, ny) =>
      !(nx == 0 && ny == 0) &&
      let rhs2 := (r_out * r_out) * (nx * nx + ny * ny)
      pts.all (fun p =>
        let d := nx * p.1 + ny * p.2.1
        decide (0 < d) && decide (rhs2 < d * d)))


def zipperCheckSegmentSimpleZ (V : List ZipperZPt3) : Bool :=
  let n := V.length
  decide (3 ≤ n) &&
  (List.range n).all (fun i =>
    let p0 := V.getD i (0, 0, 0)
    let p1 := V.getD ((i + 1) % n) (0, 0, 0)
    let p2 := V.getD ((i + 2) % n) (0, 0, 0)
    !(p0 == p1) &&
    zipperAdjSegSepZ p0 p1 p2 &&
    (List.range n).all (fun j =>
      if decide (j < i + 2) || (decide (i = 0) && decide (j = n - 1)) then true
      else
        let q0 := V.getD j (0, 0, 0)
        let q1 := V.getD ((j + 1) % n) (0, 0, 0)
        zipperPolySepZ [p0, p1] [q0, q1]))


def zipperCheckPolyAvoidsTorusQ256 (V : List ZipperZPt3) : Bool :=
  let n := V.length
  decide (3 ≤ n) &&
  (List.range n).all (fun i =>
    zipperAvoidsTorusZ 256 [V.getD i (0, 0, 0), V.getD ((i + 1) % n) (0, 0, 0)])


def zipperCheckPolysDisjointZ (V W : List ZipperZPt3) : Bool :=
  let n := V.length
  let m := W.length
  (List.range n).all (fun i =>
    let eV := [V.getD i (0, 0, 0), V.getD ((i + 1) % n) (0, 0, 0)]
    (List.range m).all (fun j =>
      let eW := [W.getD j (0, 0, 0), W.getD ((j + 1) % m) (0, 0, 0)]
      zipperPolySepZ eV eW))


def zipperCornerTriFromQ256 (V : List ZipperZPt3) (m_step : ℤ) (k : ℕ) : List ZipperZPt3 :=
  let n := V.length
  let vp := V.getD ((k + n - 1) % n) (0, 0, 0)
  let vc := V.getD k (0, 0, 0)
  let vn := V.getD ((k + 1) % n) (0, 0, 0)
  let vc20 : ZipperZPt3 := (4096 * vc.1, 4096 * vc.2.1, 4096 * vc.2.2)
  let ak20 : ZipperZPt3 :=
    (vc20.1 - m_step * (vc.1 - vp.1),
     vc20.2.1 - m_step * (vc.2.1 - vp.2.1),
     vc20.2.2 - m_step * (vc.2.2 - vp.2.2))
  let ck20 : ZipperZPt3 :=
    (vc20.1 + m_step * (vn.1 - vc.1),
     vc20.2.1 + m_step * (vn.2.1 - vc.2.1),
     vc20.2.2 + m_step * (vn.2.2 - vc.2.2))
  [ak20, vc20, ck20]


def zipperTruncSegFromQ256 (V : List ZipperZPt3) (m_step : ℤ) (j : ℕ) : List ZipperZPt3 :=
  let n := V.length
  let vj := V.getD j (0, 0, 0)
  let vn := V.getD ((j + 1) % n) (0, 0, 0)
  [(4096 * vj.1 + m_step * (vn.1 - vj.1),
    4096 * vj.2.1 + m_step * (vn.2.1 - vj.2.1),
    4096 * vj.2.2 + m_step * (vn.2.2 - vj.2.2)),
   (4096 * vn.1 - m_step * (vn.1 - vj.1),
    4096 * vn.2.1 - m_step * (vn.2.1 - vj.2.1),
    4096 * vn.2.2 - m_step * (vn.2.2 - vj.2.2))]


def zipperCheckValidRoundingFromQ256 (V : List ZipperZPt3) (m_step : ℤ) : Bool :=
  let n := V.length
  decide (3 ≤ n) && decide (0 < m_step) && decide (m_step ≤ 1024) &&
  let tris := (List.range n).map (zipperCornerTriFromQ256 V m_step)
  let segs := (List.range n).map (zipperTruncSegFromQ256 V m_step)
  (List.range n).all (fun i =>
    let ti := tris.getD i []
    (List.range n).all (fun j =>
      if decide (j ≤ i) then true else zipperPolySepZ ti (tris.getD j [])) &&
    (List.range n).all (fun j =>
      if decide (j = i) || decide ((j + 1) % n = i) then true
      else zipperPolySepZ ti (segs.getD j [])))


def zipperCheckEndpointLinkPairQ256 (B G : List ZipperZPt3) (mB mG : ℤ) : Bool :=
  zipperCheckSegmentSimpleZ B &&
  zipperCheckSegmentSimpleZ G &&
  zipperCheckPolyAvoidsTorusQ256 B &&
  zipperCheckPolyAvoidsTorusQ256 G &&
  zipperCheckPolysDisjointZ B G &&
  zipperCheckValidRoundingFromQ256 B mB &&
  zipperCheckValidRoundingFromQ256 G mG &&
  let nB := B.length
  let nG := G.length
  let trisB := (List.range nB).map (zipperCornerTriFromQ256 B mB)
  let trisG := (List.range nG).map (zipperCornerTriFromQ256 G mG)
  let B20 := zipperScaleList 4096 B
  let G20 := zipperScaleList 4096 G
  let edgesB20 := (List.range nB).map (fun k => [B20.getD k (0, 0, 0), B20.getD ((k + 1) % nB) (0, 0, 0)])
  let edgesG20 := (List.range nG).map (fun j => [G20.getD j (0, 0, 0), G20.getD ((j + 1) % nG) (0, 0, 0)])
  trisB.all (zipperAvoidsTorusZ 1048576) &&
  trisG.all (zipperAvoidsTorusZ 1048576) &&
  trisB.all (fun tb => edgesG20.all (zipperPolySepZ tb)) &&
  trisG.all (fun tg => edgesB20.all (zipperPolySepZ tg)) &&
  trisB.all (fun tb => trisG.all (zipperPolySepZ tb))


def zipperCheckTriStepQ256 (V_short : List ZipperZPt3) (ia : ℕ) (b_pt : ZipperZPt3) (W_other : List ZipperZPt3) : Bool :=
  let n := V_short.length
  let m := W_other.length
  decide (3 ≤ n) && decide (3 ≤ m) && decide (ia + 2 ≤ n) &&
  let a_pt := V_short.getD ia (0, 0, 0)
  let c_pt := V_short.getD (ia + 1) (0, 0, 0)
  !(zipperCrossZ (zipperSubZ b_pt a_pt) (zipperSubZ c_pt a_pt) == (0, 0, 0)) &&
  let p_prev := V_short.getD ((ia + n - 1) % n) (0, 0, 0)
  let p_next := V_short.getD ((ia + 2) % n) (0, 0, 0)
  zipperAdjTriSepZ p_prev a_pt b_pt c_pt &&
  zipperAdjTriSepZ p_next c_pt a_pt b_pt &&
  let tri := [a_pt, b_pt, c_pt]
  (List.range n).all (fun j =>
    if decide (j = ia) || decide (j = (ia + n - 1) % n) || decide (j = (ia + 1) % n) then true
    else zipperPolySepZ [V_short.getD j (0, 0, 0), V_short.getD ((j + 1) % n) (0, 0, 0)] tri) &&
  (List.range m).all (fun j =>
    zipperPolySepZ [W_other.getD j (0, 0, 0), W_other.getD ((j + 1) % m) (0, 0, 0)] tri) &&
  zipperAvoidsTorusZ 256 tri


def zipperInsertAfter {α : Type*} : ℕ → α → List α → List α
  | 0, b, a :: rest => a :: b :: rest
  | k + 1, b, v :: rest => v :: zipperInsertAfter k b rest
  | _, _, L => L


def zipperEraseAfter {α : Type*} : ℕ → List α → List α
  | 0, a :: _ :: rest => a :: rest
  | k + 1, v :: rest => v :: zipperEraseAfter k rest
  | _, L => L


def zipperCloneSpine : List ZipperZPt3 → Option (List ZipperZPt3)
  | [] => some []
  | (x, y, z) :: rest =>
      match zipperCloneSpine rest with
      | some rest' => some ((x, y, z) :: rest')
      | none => none


def zipperApplyOneMoveQ256 (V : List ZipperZPt3) (isExp : Bool) (ia : ℕ) (b_pt : ZipperZPt3) (W : List ZipperZPt3) :
    Option (List ZipperZPt3) :=
  if isExp then
    if decide (ia + 2 ≤ V.length) && zipperCheckTriStepQ256 V ia b_pt W then
      zipperCloneSpine (zipperInsertAfter ia b_pt V)
    else none
  else
    if decide (4 ≤ V.length) && decide (ia + 3 ≤ V.length) &&
       (V.getD (ia + 1) (0, 0, 0) == b_pt) then
      match zipperCloneSpine (zipperEraseAfter ia V) with
      | some V_short =>
          if zipperCheckTriStepQ256 V_short ia b_pt W then some V_short else none
      | none => none
    else none


def zipperReplayStepsQ256 (B G : List ZipperZPt3) :
    List (Bool × Bool × ℕ × ZipperZPt3) → Option (List ZipperZPt3 × List ZipperZPt3)
  | [] => some (B, G)
  | (isB, isExp, ia, b_pt) :: rest =>
      if isB then
        match zipperApplyOneMoveQ256 B isExp ia b_pt G with
        | some B' => zipperReplayStepsQ256 B' G rest
        | none => none
      else
        match zipperApplyOneMoveQ256 G isExp ia b_pt B with
        | some G' => zipperReplayStepsQ256 B G' rest
        | none => none


def zipperReplayTree : ℕ → List ZipperZPt3 → List ZipperZPt3 → List (Bool × Bool × ℕ × ZipperZPt3) →
    Option (List ZipperZPt3 × List ZipperZPt3)
  | _, B, G, [] => some (B, G)
  | 0, B, G, moves => zipperReplayStepsQ256 B G moves
  | k + 1, B, G, moves =>
      if decide (moves.length ≤ 1) then
        zipperReplayStepsQ256 B G moves
      else
        let half := moves.length / 2
        match zipperReplayTree k B G (moves.take half) with
        | some (B_mid, G_mid) => zipperReplayTree k B_mid G_mid (moves.drop half)
        | none => none


def zipperReplayTwoPartsQ256 (B_start G_start B_end G_end : List ZipperZPt3)
    (moves1 moves2 : List (Bool × Bool × ℕ × ZipperZPt3)) : Bool :=
  zipperCheckSegmentSimpleZ B_start &&
  zipperCheckSegmentSimpleZ G_start &&
  zipperCheckPolyAvoidsTorusQ256 B_start &&
  zipperCheckPolyAvoidsTorusQ256 G_start &&
  zipperCheckPolysDisjointZ B_start G_start &&
  match zipperReplayTree 7 B_start G_start moves1 with
  | some (B_mid, G_mid) =>
      zipperReplayTree 7 B_mid G_mid moves2 == some (B_end, G_end)
  | none => false


def zipperMovesPart1 : List (Bool × Bool × ℕ × ZipperZPt3) :=
  [(true, true, 75, (45, -131, 120)), (true, false, 74, (46, -131, 120)), (true, true, 62, (-72, 137, 120)),
   (true, false, 61, (-71, 137, 120)), (true, true, 59, (-166, 277, -72)), (true, false, 58, (-165, 277, -72)),
   (true, true, 49, (240, 8, 120)), (true, false, 48, (241, 8, 120)), (true, true, 39, (-162, 271, 136)),
   (true, false, 38, (-161, 271, 136)), (true, true, 36, (-76, 143, -56)), (true, false, 35, (-75, 143, -56)),
   (true, true, 23, (47, -141, -56)), (true, false, 22, (48, -141, -56)), (false, true, 0, (360, -24, 128)),
   (false, true, 1, (384, 12, 128)), (true, false, 48, (240, 8, 120)), (true, false, 47, (240, 8, 136)),
   (false, true, 1, (392, -12, 128)), (true, false, 47, (342, -16, 120)), (true, false, 46, (342, -16, 136)),
   (false, true, 2, (396, 308, 128)), (true, false, 46, (372, -6, 120)), (true, false, 45, (372, -6, 136)),
   (false, true, 3, (352, 304, 128)), (true, false, 45, (388, 0, 120)), (true, false, 44, (388, 0, 136)),
   (false, true, 3, (364, 320, 128)), (true, false, 44, (390, 160, 120)), (true, false, 43, (390, 160, 136)),
   (false, true, 4, (-152, 328, 128)), (true, false, 43, (374, 306, 120)), (true, false, 42, (374, 306, 136)),
   (false, true, 5, (-144, 288, 128)), (true, false, 42, (358, 312, 120)), (true, false, 41, (358, 312, 136)),
   (false, true, 5, (-184, 260, 128)), (true, false, 41, (100, 316, 120)), (true, false, 40, (100, 316, 136)),
   (false, true, 6, (-144, 288, -64)), (true, false, 40, (-147, 308, 120)), (true, false, 39, (-149, 308, 136)),
   (false, true, 6, (-184, 260, -64)), (false, true, 7, (-68, 144, -64)), (true, false, 39, (-166, 277, 120)),
   (true, false, 38, (-162, 271, 136)), (false, true, 7, (-80, 136, -64)), (true, false, 38, (-166, 277, -72)),
   (true, false, 37, (-162, 271, -56)), (false, true, 8, (-68, 144, 128)), (true, false, 37, (-126, 202, -72)),
   (true, false, 36, (-126, 202, -56)), (false, true, 8, (-80, 136, 128)), (false, true, 9, (72, 160, 128)),
   (true, false, 36, (-72, 137, -72)), (true, false, 35, (-76, 143, -56)), (false, true, 10, (60, 188, 128)),
   (true, false, 35, (-72, 137, 120)), (true, false, 34, (-76, 143, 136)), (false, true, 10, (428, 64, 64)),
   (true, false, 34, (2, 155, 120)), (true, false, 33, (2, 149, 136)), (false, true, 10, (400, -24, 64)),
   (false, true, 11, (368, -224, 128)), (true, false, 33, (65, 174, 120)), (true, false, 32, (67, 174, 136)),
   (false, true, 11, (344, -200, 128)), (true, false, 32, (414, 20, 56)), (true, false, 31, (414, 20, 72)),
   (false, true, 12, (180, -304, 128)), (true, false, 31, (373, -166, 101)), (true, false, 30, (373, -166, 117)),
   (false, true, 12, (156, -296, 128)), (true, false, 30, (356, -212, 120)), (true, false, 29, (356, -212, 136)),
   (false, true, 13, (180, -304, -64)), (true, false, 29, (264, -255, 120))]


def zipperMovesPart2 : List (Bool × Bool × ℕ × ZipperZPt3) :=
  [(true, false, 28, (260, -249, 136)),
   (false, true, 13, (156, -296, -64)), (false, true, 14, (120, -312, -64)), (true, false, 28, (169, -297, 120)),
   (true, false, 27, (167, -303, 136)), (false, true, 14, (48, -140, -64)), (true, false, 27, (169, -296, -72)),
   (true, false, 26, (167, -304, -56)), (false, true, 15, (28, -148, -64)), (true, false, 26, (139, -306, -72)),
   (true, false, 25, (137, -302, -56)), (false, true, 15, (48, -140, 128)), (true, false, 25, (81, -227, -72)),
   (true, false, 24, (87, -225, -56)), (true, false, 24, (37, -141, -72)), (true, false, 23, (39, -147, -56)),
   (false, true, 16, (28, -124, 128)), (false, true, 16, (132, -136, 128)), (true, false, 23, (45, -131, -72)),
   (true, false, 22, (47, -141, -56)), (true, false, 22, (45, -131, 120)), (true, false, 21, (47, -141, 136)),
   (false, true, 16, (124, -148, 128)), (true, false, 21, (40, -129, 120)), (true, false, 20, (36, -135, 136)),
   (false, true, 17, (168, -164, 128)), (true, false, 20, (90, -142, 120)), (true, false, 19, (90, -134, 136)),
   (false, true, 17, (160, -176, 128)), (true, false, 19, (128, -142, 120)), (true, false, 18, (128, -142, 136)),
   (false, true, 18, (200, -188, 128)), (true, false, 18, (146, -156, 120)), (true, false, 17, (146, -156, 136)),
   (false, true, 18, (192, -204, 128)), (true, false, 17, (164, -170, 120)), (true, false, 16, (164, -170, 136)),
   (false, true, 19, (220, -220, 128)), (true, false, 16, (180, -182, 120)), (true, false, 15, (180, -182, 136)),
   (false, true, 20, (232, -204, 128)), (true, false, 15, (196, -196, 120)), (true, false, 14, (196, -196, 136)),
   (false, true, 20, (292, -208, 128)), (true, false, 14, (210, -204, 120)), (true, false, 13, (210, -204, 136)),
   (false, true, 21, (288, -160, 128)), (true, false, 13, (226, -212, 120)), (true, false, 12, (226, -212, 136)),
   (false, true, 21, (296, -140, 128)), (true, false, 12, (262, -206, 120)), (true, false, 11, (262, -206, 136)),
   (false, true, 22, (288, -160, -64)), (true, false, 10, (293, -184, 136)), (true, false, 10, (287, -184, 120)),
   (false, true, 22, (296, -140, -64)), (false, true, 23, (136, -84, -64)), (true, false, 10, (296, -151, 120)),
   (true, false, 9, (288, -149, 136)), (false, true, 23, (140, -72, -64)), (true, false, 9, (295, -151, -72)),
   (true, false, 8, (289, -149, -56)), (false, true, 24, (80, -48, 64)), (true, false, 8, (215, -115, -72)),
   (true, false, 7, (217, -109, -56)), (false, true, 25, (80, -72, 128)), (false, true, 25, (80, -48, 128)),
   (false, true, 26, (60, -60, 128)), (false, true, 26, (68, -52, 128)), (false, true, 26, (76, -48, 128)),
   (true, false, 7, (136, -77, -72)), (true, false, 6, (140, -79, -56)), (false, false, 8, (-80, 136, 128)),
   (false, false, 14, (48, -140, 128)), (false, false, 39, (180, -304, 128)), (false, false, 38, (180, -304, -64)),
   (false, false, 41, (-68, 144, 128))]


def ZipperTwoPolyAvoidStep (p₁ p₂ : List R3 × List R3) : Prop :=
  (p₁.2 = p₂.2 ∧ IsSimplePoly p₁.2 ∧ Disjoint (plPolyImage p₁.2) rbgTorus3 ∧
    AvoidPLStep (rbgTorus3 ∪ plPolyImage p₁.2) p₁.1 p₂.1) ∨
  (p₁.1 = p₂.1 ∧ IsSimplePoly p₁.1 ∧ Disjoint (plPolyImage p₁.1) rbgTorus3 ∧
    AvoidPLStep (rbgTorus3 ∪ plPolyImage p₁.1) p₁.2 p₂.2)


def ZipperValidRoundedLinkPair (B G : List R3) (εB εG : ℝ) (KB KG : Knot) : Prop :=
  IsSimplePoly B ∧
  IsSimplePoly G ∧
  Disjoint (plPolyImage B) rbgTorus3 ∧
  Disjoint (plPolyImage G) rbgTorus3 ∧
  Disjoint (plPolyImage B) (plPolyImage G) ∧
  ValidRoundingRadius B εB ∧
  ValidRoundingRadius G εG ∧
  KB.curve = smoothCornerRound B εB ∧
  KG.curve = smoothCornerRound G εG ∧
  (∀ k : Fin B.length, Disjoint (cornerTri B εB k) (rbgTorus3 ∪ plPolyImage G)) ∧
  (∀ j : Fin G.length, Disjoint (cornerTri G εG j) (rbgTorus3 ∪ plPolyImage B)) ∧
  (∀ k : Fin B.length, ∀ j : Fin G.length, Disjoint (cornerTri B εB k) (cornerTri G εG j))

noncomputable def riserRotVerts (L₁ L₂ : List R3) (gx gy ε_s : ℝ) : List R3 :=
  [BraidClosure.mkR3 gx gy 0,
   BraidClosure.mkR3 gx gy (-ε_s * (80 / 1024 : ℝ)),
   riserExitPt gx gy ε_s] ++ L₂ ++ L₁ ++
  [riserEntryPt gx gy ε_s,
   BraidClosure.mkR3 gx gy (ε_s * (80 / 1024 : ℝ))]


noncomputable def splicedMiterBlockBufferedAt (u gx gy ε_s : ℝ) : List R3 :=
  let B_u := miterOffsetVerts u
  let B_pos27 := (B_u.drop 1).take 27
  let M_B_u := B_u.headD 0
  let d_riser := q1024ToR3 (3, -4, 320)
  let neckTop := M_B_u + (1 / 40 : ℝ) • d_riser
  let neckBot := M_B_u - (1 / 40 : ℝ) • d_riser
  let posBlk :=
    [BraidClosure.mkR3 gx gy (160 / 1024 : ℝ),
     BraidClosure.mkR3 gx gy (80 / 1024 : ℝ),
     BraidClosure.mkR3 gx gy (8 / 1024 : ℝ),
     neckTop] ++ B_pos27 ++
    [neckBot,
     BraidClosure.mkR3 gx gy (-8 / 1024 : ℝ),
     BraidClosure.mkR3 gx gy (-80 / 1024 : ℝ),
     BraidClosure.mkR3 gx gy (-160 / 1024 : ℝ)]
  if 0 ≤ ε_s then posBlk else posBlk.reverse


noncomputable def bandPhiU (u : ℝ) : ℝ :=
  u + symmStep (8 * u - 12) * (15 / 16 : ℝ) * (13 / 8 - u) -
    symmStep (-8 * u - 12) * (15 / 16 : ℝ) * (13 / 8 + u)


noncomputable def eqRibbonBetaBox (gx gy ε_s r_G r_B : ℝ) (p : ℝ × (ℝ × ℝ)) : R3 :=
  let u := p.1
  let v := p.2.1
  let s := p.2.2
  let M_G0 := BraidClosure.mkR3 gx gy 0
  let M_B0 := q4096ToR3 (-2470, -896, 0)
  let n_B0 := BraidClosure.mkR3 (4 / 5) (3 / 5) 0
  let f₁ := -n_B0
  let f₂ := BraidClosure.mkR3 (-(3 / 5) * ε_s) ((4 / 5) * ε_s) 0
  let f₃ := BraidClosure.mkR3 0 0 (-ε_s)
  let L₁_coord := inner ℝ (M_B0 - M_G0) f₁
  let L₂_coord := inner ℝ (M_B0 - M_G0) f₂
  let u_B := (7 / Real.pi : ℝ) • q4096ToR3 (6, -8, 640)
  let δ₂ := (2 * Real.pi / 245 : ℝ)
  let E₁_L := ((64 / (7 * 1024) : ℝ)) • f₃
  let E₁_R := (-ε_s * δ₂) • u_B
  let E₃_L := (8 * r_G) • f₂
  let E₃_R := (ε_s * r_B) • crossR3 u_B n_B0
  let τ := symmStep ((v + 9 / 16) / (9 / 8))
  let x₁ := (1 - τ) * (8 * r_G * (v + 3 / 4)) + τ * (L₁_coord - r_B / 4 + r_B * (v - 3 / 4))
  let x₂ := τ * L₂_coord
  let spine := M_G0 + x₁ • f₁ + x₂ • f₂
  let E₁_v := (1 - τ) • E₁_L + τ • E₁_R
  let E₃_v := (1 - τ) • E₃_L + τ • E₃_R
  spine + (bandPhiU u) • E₁_v + s • E₃_v

def NormalizedPiccirilloData (P : PLKnot) (τ : ℤ → ℝ) (k_ray : ℕ) (η_ray : ℝ) : Prop :=
  let N := P.vertices.length
  P.IsSimple ∧
  880 ≤ N ∧
  ProjectsPolygonalWith P.vertices piccirilloDiagram τ ∧
  0 < τ 1 ∧ τ 110 < (N : ℝ) ∧
  (∀ k : ℤ, Int.floor (τ k) + 8 ≤ Int.floor (τ (k + 1))) ∧
  (∀ i : Fin N,
    projZ (P.vertices[i.val]'i.isLt) =
      if ∃ r : Fin 55,
        let c := piccirilloDiagram[r.val]'r.isLt
        let m_r := ((Int.floor (τ (crossingOverIn c : ℤ))) % (N : ℤ)).toNat
        i.val = m_r ∨ i.val = (m_r + 1) % N
      then 1 else 0) ∧
  τ 72 + 3 < (k_ray : ℝ) ∧ (k_ray : ℝ) + 3 < τ 73 ∧
  0 < η_ray ∧
  let p_bot := projXY (plCurve P.vertices (k_ray : ℝ))
  let p_top := projXY (plCurve P.vertices ((k_ray : ℝ) + 1))
  p_bot.2 < -η_ray ∧ η_ray < p_top.2 ∧
  (∀ α ∈ Set.Icc (0 : ℝ) 1,
    let q := (1 - α) • p_bot + α • p_top
    q.2 ∈ Set.Icc (-η_ray) η_ray →
    ∀ x : ℝ, q.1 < x → (x, q.2) ∉ projXY '' P.image)


abbrev PicTargetCounts : Type := (ℕ × ℕ) × (Fin 110 → ℕ)


def PicValidPosTarget (tc : PicTargetCounts) : Prop :=
  2 ≤ tc.1.1 ∧ 2 ≤ tc.1.2 ∧ ∀ a : Fin 110, 2 ≤ tc.2 a


def picOverInList : List ℕ :=
  [1, 2, 5, 6, 9, 10, 11, 12, 15, 16, 17, 23, 24, 27, 28,
   29, 30, 33, 34, 35, 36, 38, 39, 42, 43, 48, 49, 50, 55, 57,
   58, 59, 60, 61, 66, 67, 68, 69, 73, 74, 75, 81, 82, 87, 88,
   89, 90, 95, 96, 97, 98, 100, 105, 106, 107]


def picArcStartIsOver (a : ℕ) : Bool :=
  picOverInList.contains (if a == 1 then 110 else a - 1)


def picArcEndIsOver (a : ℕ) : Bool :=
  picOverInList.contains a


def picArcEndCrossing (a : ℕ) : Fin 55 :=
  ((List.finRange 55).find? (fun r =>
    let c := piccirilloDiagram[r.val]'r.isLt
    (c.1 == a) || (crossingOverIn c == a))).getD ⟨0, by decide⟩


def picArcStartCrossing (a : ℕ) : Fin 55 :=
  picArcEndCrossing (if a == 1 then 110 else a - 1)


def picArcTotalSegs (tc : PicTargetCounts) (a : ℕ) : ℕ :=
  (if picArcStartIsOver a then 2 else 0) +
  (if a == 73 then tc.1.1 + 1 + tc.1.2
   else if h : a - 1 < 110 then tc.2 ⟨a - 1, h⟩ else 2) +
  (if picArcEndIsOver a then 2 else 0)


def picArc73QbIdx (tc : PicTargetCounts) : ℕ :=
  tc.1.1


def picArc73QaIdx (tc : PicTargetCounts) : ℕ :=
  tc.1.1 + 1


def picF21QaIdx (tc : PicTargetCounts) : ℕ :=
  tc.1.2 + 2


def picF21QbIdx (tc : PicTargetCounts) : ℕ :=
  tc.1.2 + 3


def PicValidSkelVert (tc : PicTargetCounts) : PicSkelVert → Prop
  | PicSkelVert.crossing _ => True
  | PicSkelVert.arcInt a k => 1 ≤ a ∧ a ≤ 110 ∧ 1 ≤ k ∧ k < picArcTotalSegs tc a
  | PicSkelVert.box _ => True


def picArcVertIDs (tc : PicTargetCounts) (a : ℕ) : List PicSkelVert :=
  [PicSkelVert.crossing (picArcStartCrossing a)] ++
  ((List.range (picArcTotalSegs tc a - 1)).map (fun j => PicSkelVert.arcInt a (j + 1))) ++
  [PicSkelVert.crossing (picArcEndCrossing a)]


def picSkelKnotEdgeIDs (tc : PicTargetCounts) : List (PicSkelVert × PicSkelVert) :=
  ((List.range 110).map (· + 1)).flatMap (fun a => chainAdjPairs (picArcVertIDs tc a))


def picSkelCollarEdgeIDs (tc : PicTargetCounts) : List (PicSkelVert × PicSkelVert) :=
  [(PicSkelVert.arcInt 73 (picArc73QaIdx tc), PicSkelVert.box ⟨0, by decide⟩),
   (PicSkelVert.arcInt 73 (picArc73QbIdx tc), PicSkelVert.box ⟨5, by decide⟩),
   (PicSkelVert.box ⟨5, by decide⟩, PicSkelVert.box ⟨0, by decide⟩),
   (PicSkelVert.box ⟨0, by decide⟩, PicSkelVert.box ⟨1, by decide⟩),
   (PicSkelVert.box ⟨1, by decide⟩, PicSkelVert.box ⟨2, by decide⟩),
   (PicSkelVert.box ⟨2, by decide⟩, PicSkelVert.box ⟨3, by decide⟩),
   (PicSkelVert.box ⟨3, by decide⟩, PicSkelVert.box ⟨4, by decide⟩),
   (PicSkelVert.box ⟨4, by decide⟩, PicSkelVert.box ⟨5, by decide⟩)]


def picSkelEdgeIDs (tc : PicTargetCounts) : List (PicSkelVert × PicSkelVert) :=
  picSkelKnotEdgeIDs tc ++ picSkelCollarEdgeIDs tc


def picFacePorts (h : Fin 57) : List ℕ :=
  match h.val with
  |  0 => [90, 142, 19, 119, 113, 67, 191, 145]
  |  1 => [143, 89, 204, 208, 22]
  |  2 => [206, 75, 0, 192]
  |  3 => [74, 59, 128, 1]
  |  4 => [2, 131, 106, 79]
  |  5 => [193, 3, 78, 96]
  |  6 => [4, 137, 148]
  |  7 => [175, 5, 151, 213, 83, 93, 217, 179, 165, 185, 155, 53, 37]
  |  8 => [135, 6, 174]
  |  9 => [134, 127, 138, 7]
  | 10 => [8, 120, 85, 33]
  | 11 => [20, 9, 32, 125]
  | 12 => [23, 211, 170, 10]
  | 13 => [11, 169, 121]
  | 14 => [181, 12, 29, 196]
  | 15 => [180, 160, 13]
  | 16 => [163, 70, 14]
  | 17 => [15, 69, 48, 30]
  | 18 => [141, 132, 173, 16]
  | 19 => [17, 172, 36]
  | 20 => [18, 39, 116]
  | 21 => [140, 21, 124, 133]
  | 22 => [200, 24, 45]
  | 23 => [34, 84, 25, 203]
  | 24 => [87, 198, 111, 26]
  | 25 => [46, 27, 110, 215]
  | 26 => [197, 28, 81, 108]
  | 27 => [94, 82, 31, 51]
  | 28 => [126, 35, 202, 139]
  | 29 => [38, 52, 117]
  | 30 => [157, 40, 104]
  | 31 => [49, 68, 41, 156]
  | 32 => [162, 42, 71]
  | 33 => [122, 168, 98, 76, 105, 43, 161, 183]
  | 34 => [136, 201, 44, 149]
  | 35 => [150, 47, 214]
  | 36 => [95, 50, 159, 62]
  | 37 => [54, 154, 115]
  | 38 => [118, 55, 114]
  | 39 => [100, 177, 56, 73]
  | 40 => [176, 216, 57]
  | 41 => [219, 60, 129, 58]
  | 42 => [218, 92, 61]
  | 43 => [63, 158, 107, 130]
  | 44 => [112, 153, 64]
  | 45 => [65, 152, 184]
  | 46 => [188, 66, 187]
  | 47 => [88, 101, 72, 205]
  | 48 => [97, 77]
  | 49 => [212, 109, 80]
  | 50 => [123, 182, 199, 86]
  | 51 => [91, 144, 102]
  | 52 => [210, 194, 99, 171]
  | 53 => [103, 147, 166, 178]
  | 54 => [146, 190, 167]
  | 55 => [189, 186, 164]
  | _  => [207, 195, 209]


def picRawFaceVertIDs (tc : PicTargetCounts) (h : Fin 57) : List PicSkelVert :=
  (picFacePorts h).flatMap (fun p =>
    let a := (diagramAllArcsFlat piccirilloDiagram).getD p 0
    let ch := picArcVertIDs tc a
    let dirCh := if refPortIn piccirilloDiagram p then ch.reverse else ch
    dirCh.dropLast)


def picPolyVertIDs (tc : PicTargetCounts) (f : Fin 58) : List PicSkelVert :=
  if f.val = 0 then
    picRawFaceVertIDs tc ⟨0, by decide⟩
  else if h : f.val ≤ 55 then
    picRawFaceVertIDs tc ⟨f.val + 1, by omega⟩
  else if f.val = 56 then
    [PicSkelVert.arcInt 73 (picArc73QaIdx tc),
     PicSkelVert.arcInt 73 (picArc73QbIdx tc),
     PicSkelVert.box ⟨5, by decide⟩,
     PicSkelVert.box ⟨0, by decide⟩]
  else
    let f21 := picRawFaceVertIDs tc ⟨1, by decide⟩
    f21.drop (picF21QbIdx tc) ++ f21.take (picF21QaIdx tc + 1) ++
      [PicSkelVert.box ⟨0, by decide⟩, PicSkelVert.box ⟨1, by decide⟩,
       PicSkelVert.box ⟨2, by decide⟩, PicSkelVert.box ⟨3, by decide⟩,
       PicSkelVert.box ⟨4, by decide⟩, PicSkelVert.box ⟨5, by decide⟩]


def PicCombinatorialCellSpec (tc : PicTargetCounts) : Prop :=
  (∀ e ∈ picSkelEdgeIDs tc, PicValidSkelVert tc e.1 ∧ PicValidSkelVert tc e.2 ∧ e.1 ≠ e.2) ∧
  (∀ i₁ i₂ : Fin (picSkelEdgeIDs tc).length,
    let e₁ := (picSkelEdgeIDs tc)[i₁.val]'i₁.isLt
    let e₂ := (picSkelEdgeIDs tc)[i₂.val]'i₂.isLt
    (e₁ = e₂ ∨ e₁ = (e₂.2, e₂.1)) → i₁ = i₂) ∧
  (∀ f : Fin 58,
    3 ≤ (picPolyVertIDs tc f).length ∧
    (picPolyVertIDs tc f).Nodup ∧
    (∀ v ∈ picPolyVertIDs tc f, PicValidSkelVert tc v) ∧
    ∀ i : Fin (picPolyVertIDs tc f).length,
      let u := (picPolyVertIDs tc f)[i.val]'i.isLt
      let v := (picPolyVertIDs tc f)[(i.val + 1) % (picPolyVertIDs tc f).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
      (u, v) ∈ picSkelEdgeIDs tc ∨ (v, u) ∈ picSkelEdgeIDs tc) ∧
  (∀ e ∈ picSkelEdgeIDs tc,
    ∃ f : Fin 58, ∃ i : Fin (picPolyVertIDs tc f).length,
      let u := (picPolyVertIDs tc f)[i.val]'i.isLt
      let v := (picPolyVertIDs tc f)[(i.val + 1) % (picPolyVertIDs tc f).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
      e = (u, v) ∨ e = (v, u))


def picAllKnotSegZPairs (tc : PicTargetCounts) : List (ℝ × ℝ) :=
  ((List.range 110).map (· + 1)).flatMap (fun a =>
    (if picArcStartIsOver a then [(1, 1), (1, 0)] else []) ++
    List.replicate
      (if a == 73 then tc.1.1 + 1 + tc.1.2
       else if h : a - 1 < 110 then tc.2 ⟨a - 1, h⟩ else 2)
      ((0 : ℝ), (0 : ℝ)) ++
    (if picArcEndIsOver a then [(0, 1), (1, 1)] else []))


noncomputable def picBaseZ0CountStd (τ : ℤ → ℝ) (a : ℕ) : ℕ :=
  let m₀ : ℤ := Int.floor (τ ((a : ℤ) - 1))
  let m₁ : ℤ := Int.floor (τ (a : ℤ))
  let firstInt : ℤ := if picArcStartIsOver a then m₀ + 3 else m₀ + 1
  let lastInt : ℤ := if picArcEndIsOver a then m₁ - 2 else m₁
  (lastInt + 1 - firstInt).toNat + 1


noncomputable def picBaseZ0CountsArc73 (τ : ℤ → ℝ) (k_ray : ℕ) : ℕ × ℕ :=
  let m₀ : ℤ := Int.floor (τ 72)
  let m₁ : ℤ := Int.floor (τ 73)
  (((k_ray : ℤ) - m₀).toNat + 1,
   (m₁ - 2 - (k_ray : ℤ)).toNat + 1)


def PicValidTargetFor (τ : ℤ → ℝ) (k_ray : ℕ) (tc : PicTargetCounts) : Prop :=
  PicValidPosTarget tc ∧
  (picBaseZ0CountsArc73 τ k_ray).1 ≤ tc.1.1 ∧
  (picBaseZ0CountsArc73 τ k_ray).2 ≤ tc.1.2 ∧
  ∀ idx : Fin 110, picBaseZ0CountStd τ (idx.val + 1) ≤ tc.2 idx


noncomputable def picArc73ParamQbQa (P : PLKnot) (k_ray : ℕ) (η_ray : ℝ) : ℝ × ℝ :=
  let p_bot := projXY (plCurve P.vertices (k_ray : ℝ))
  let p_top := projXY (plCurve P.vertices ((k_ray : ℝ) + 1))
  let α_b := (-(η_ray / 2) - p_bot.2) / (p_top.2 - p_bot.2)
  let α_a := (η_ray / 2 - p_bot.2) / (p_top.2 - p_bot.2)
  ((k_ray : ℝ) + α_b, (k_ray : ℝ) + α_a)


noncomputable def picArcParamList (P : PLKnot) (τ : ℤ → ℝ) (k_ray : ℕ) (η_ray : ℝ)
    (tc : PicTargetCounts) (a : ℕ) : List ℝ :=
  let t₀ := τ ((a : ℤ) - 1)
  let t₁ := τ (a : ℤ)
  let m₀ : ℤ := Int.floor t₀
  let m₁ : ℤ := Int.floor t₁
  let pre : List ℝ := if picArcStartIsOver a then [t₀, ((m₀ + 1 : ℤ) : ℝ)] else []
  let suf : List ℝ := if picArcEndIsOver a then [(m₁ : ℝ), t₁] else []
  if a == 73 then
    let qba := picArc73ParamQbQa P k_ray η_ray
    let intsA := List.ofFn (fun j : Fin (((k_ray : ℤ) - m₀).toNat) =>
      ((m₀ + 1 + (j.val : ℤ) : ℤ) : ℝ))
    let intsB := List.ofFn (fun j : Fin ((m₁ - 2 - (k_ray : ℤ)).toNat) =>
      (((k_ray : ℤ) + 1 + (j.val : ℤ) : ℤ) : ℝ))
    let baseA := [t₀] ++ intsA ++ [qba.1]
    let baseB := [qba.2] ++ intsB ++ [((m₁ - 1 : ℤ) : ℝ)]
    subdivHeadParams baseA tc.1.1 ++ subdivHeadParams baseB tc.1.2 ++ suf
  else
    let s_lo : ℝ := if picArcStartIsOver a then ((m₀ + 2 : ℤ) : ℝ) else t₀
    let s_hi : ℝ := if picArcEndIsOver a then ((m₁ - 1 : ℤ) : ℝ) else t₁
    let firstInt : ℤ := if picArcStartIsOver a then m₀ + 3 else m₀ + 1
    let lastInt : ℤ := if picArcEndIsOver a then m₁ - 2 else m₁
    let intsM := List.ofFn (fun j : Fin ((lastInt + 1 - firstInt).toNat) =>
      ((firstInt + (j.val : ℤ) : ℤ) : ℝ))
    let baseM := [s_lo] ++ intsM ++ [s_hi]
    let targ := if h : a - 1 < 110 then tc.2 ⟨a - 1, h⟩ else 2
    pre ++ subdivHeadParams baseM targ ++ suf


noncomputable def picEvalSkelVert (P : PLKnot) (τ : ℤ → ℝ) (k_ray : ℕ) (η_ray R : ℝ)
    (tc : PicTargetCounts) : PicSkelVert → ℝ × ℝ
  | PicSkelVert.crossing r =>
      let c := piccirilloDiagram[r.val]'r.isLt
      projXY (plCurve P.vertices (τ (c.1 : ℤ)))
  | PicSkelVert.arcInt a k =>
      projXY (plCurve P.vertices ((picArcParamList P τ k_ray η_ray tc a).getD k 0))
  | PicSkelVert.box b =>
      evalBoxVert R η_ray b


noncomputable def picSingleKnotEdges3D (P : PLKnot) (τ : ℤ → ℝ) (k_ray : ℕ) (η_ray : ℝ)
    (tc : PicTargetCounts) : List (R3 × R3) :=
  ((List.range 110).map (· + 1)).flatMap (fun a =>
    chainAdjPairs ((picArcParamList P τ k_ray η_ray tc a).map (plCurve P.vertices)))


noncomputable def picSingleFacePoly2D (P : PLKnot) (τ : ℤ → ℝ) (k_ray : ℕ) (η_ray R : ℝ)
    (tc : PicTargetCounts) (f : Fin 58) : List (ℝ × ℝ) :=
  (picPolyVertIDs tc f).map (picEvalSkelVert P τ k_ray η_ray R tc)


def PicArcParamSpec (P : PLKnot) (τ : ℤ → ℝ) (k_ray : ℕ) (η_ray R : ℝ)
    (tc : PicTargetCounts) : Prop :=
  (let qba := picArc73ParamQbQa P k_ray η_ray
   (k_ray : ℝ) < qba.1 ∧ qba.1 < qba.2 ∧ qba.2 < (k_ray : ℝ) + 1 ∧
   (picArcParamList P τ k_ray η_ray tc 73).getD (picArc73QbIdx tc) 0 = qba.1 ∧
   (picArcParamList P τ k_ray η_ray tc 73).getD (picArc73QaIdx tc) 0 = qba.2) ∧
  ∀ a : ℕ, 1 ≤ a → a ≤ 110 →
    let pts := picArcParamList P τ k_ray η_ray tc a
    pts.length = picArcTotalSegs tc a + 1 ∧
    (picArcVertIDs tc a).map (picEvalSkelVert P τ k_ray η_ray R tc) =
      pts.map (projXY ∘ plCurve P.vertices) ∧
    (∀ h0 : 0 < pts.length, pts[0]'h0 = τ ((a : ℤ) - 1)) ∧
    (∀ hL : picArcTotalSegs tc a < pts.length, pts[picArcTotalSegs tc a]'hL = τ (a : ℤ)) ∧
    (∀ i : ℕ, ∀ hi1 : i + 1 < pts.length,
      let s₀ := pts[i]'(Nat.lt_of_succ_lt hi1)
      let s₁ := pts[i + 1]'hi1
      s₀ < s₁ ∧ ∃ m : ℤ, (m : ℝ) ≤ s₀ ∧ s₁ ≤ (m : ℝ) + 1) ∧
    (⋃ uv ∈ chainAdjPairs (picArcVertIDs tc a),
      segment ℝ (picEvalSkelVert P τ k_ray η_ray R tc uv.1)
        (picEvalSkelVert P τ k_ray η_ray R tc uv.2)) =
      (projXY ∘ plCurve P.vertices) '' Set.Icc (τ ((a : ℤ) - 1)) (τ (a : ℤ))

def slide2SubdivQ64 : List (ℤ × ℤ × ℤ) :=
  [(44, 0, 8), (44, -1, 8)] ++ b8PrepQ64.drop 17 ++ b8PrepQ64.take 17 ++ [(44, 1, 8)]


noncomputable def slide2SubdivVerts : List R3 :=
  slide2SubdivQ64.map q64ToR3


noncomputable def slide2AfterRotVerts : List R3 :=
  b8AfterSlideVerts.drop 35 ++ b8AfterSlideVerts.take 35


def slide2SafeShell : Set R3 :=
  {x : R3 | (87 / 128 : ℝ) ^ 2 ≤ (x 0) ^ 2 + (x 1) ^ 2 ∧
            (x 0) ^ 2 + (x 1) ^ 2 ≤ (55 / 64 : ℝ) ^ 2 ∧
            -(1 / 64 : ℝ) ≤ x 2 ∧ x 2 ≤ 11 / 64}


noncomputable def slide2InnerRCurve (θ : ℝ) : R3 :=
  BraidClosure.mkR3 ((3 / 4) * Real.cos θ) ((3 / 4) * Real.sin θ) 0


noncomputable def slide2TrigLoop (H θ : ℝ) : R3 :=
  let ψ := θ - (27 * Real.pi / 31 : ℝ)
  BraidClosure.mkR3
    (-H * Real.smoothTransition (1 / 2 - 16 * Real.sin ψ))
    0
    (H * (80 * (1 - Real.cos ψ) - 1))


noncomputable def slide2SpdSub : ℝ :=
  31 / (128 * Real.pi)


noncomputable def slide2Delta1 (r_tube : ℝ) : ℝ :=
  (3 / 4) * r_tube / slide2SpdSub


noncomputable def slide2Tau2 (r_tube : ℝ) (p : ℝ × (ℝ × ℝ)) : R3 :=
  let ρ₂ := 8 * r_tube
  BraidClosure.mkR3
    ((3 / 4 - ρ₂ * p.2.1) * Real.cos p.1)
    ((3 / 4 - ρ₂ * p.2.1) * Real.sin p.1)
    (ρ₂ * p.2.2)


noncomputable def slide2Psi0 (u : ℝ) : ℝ :=
  symmStep (4 * u) * symmStep (4 * (1 - u))


noncomputable def slide2ChiInt (x : ℝ) : ℝ :=
  (4 / 3 : ℝ) * intervalIntegral slide2Psi0 0 x MeasureTheory.volume


noncomputable def slide2BetaBox (r_tube : ℝ) (p : ℝ × (ℝ × ℝ)) : R3 :=
  let u := p.1
  let v := p.2.1
  let zn := p.2.2
  let ρ₂ := 8 * r_tube
  let δ₂ := r_tube
  let c₁ := slide2ChiInt (16 * v + 10)
  let c₂ := slide2ChiInt (v + 1 / 2)
  let R₁ := (11 / 16 : ℝ) + ρ₂ * (v + 3 / 4)
  let R₂ := (3 / 4 : ℝ) - ρ₂ * (1 - v)
  let Rv := (1 - c₂) * R₁ + c₂ * R₂
  BraidClosure.mkR3
    (Rv * (1 - c₁ * (1 - Real.cos (δ₂ * u))))
    (-(1 - c₁) * (3 / 4) * δ₂ * u - c₁ * Rv * Real.sin (δ₂ * u))
    ((1 / 8 : ℝ) * (1 - c₂) + ρ₂ * zn)


noncomputable def slide2UVel (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((1 - slide2ChiInt (2 * t + 1)) - slide2ChiInt (2 * t))


noncomputable def slide2UStd (s : ℝ) : ℝ :=
  -1 + intervalIntegral slide2UVel (-1) s MeasureTheory.volume


noncomputable def slide2VStd (s : ℝ) : ℝ :=
  -(3 / 4 : ℝ) + (3 / 2 : ℝ) * slide2ChiInt (s + 1 / 2)


noncomputable def slide2SigmaBump (θ : ℝ) : ℝ :=
  slide2Psi0 ((θ - Real.pi / 16) / (3 * Real.pi / 8))


noncomputable def slide2SigmaAux (δ θ : ℝ) : ℝ :=
  let C := (2 * Real.pi - 3 * δ) / (9 * Real.pi / 32 : ℝ)
  δ + (2 / Real.pi) * δ * θ + C * intervalIntegral slide2SigmaBump 0 θ MeasureTheory.volume


noncomputable def slide2StdCurve (r_tube : ℝ) (θ : ℝ) : R3 :=
  let δ₁ := slide2Delta1 r_tube
  let δ₂ := r_tube
  let u := θ - 2 * Real.pi * (Int.floor (θ / (2 * Real.pi)) : ℝ)
  if u ≤ Real.pi / 2 then
    smoothCornerRound slide2SubdivVerts (1 / 1024 : ℝ) (slide2SigmaAux δ₁ u)
  else if u ≤ Real.pi then
    let s := -1 + (4 / Real.pi) * (u - Real.pi / 2)
    slide2BetaBox r_tube (slide2UStd s, (slide2VStd s, 0))
  else if u ≤ 3 * Real.pi / 2 then
    slide2Tau2 r_tube (slide2SigmaAux δ₂ (u - Real.pi), (1 / 4, 0))
  else
    let s := -1 + (4 / Real.pi) * (u - 3 * Real.pi / 2)
    slide2BetaBox r_tube (-slide2UStd s, (-slide2VStd s, 0))

noncomputable def g12Ext5OutVerts : List R3 :=
  g12Ext5OutQ1024.map q1024ToR3


noncomputable def q599040ToR3 (q : ℤ × ℤ × ℤ) : R3 :=
  BraidClosure.mkR3 ((q.1 : ℝ) / 599040) ((q.2.1 : ℝ) / 599040) ((q.2.2 : ℝ) / 599040)


def b25Q1024 : List (ℤ × ℤ × ℤ) :=
  [(-1200, -192, -256), (-656, -192, -256), (-619, -222, -160), (-616, -226, 160),
   (-576, -256, 256), (-752, -352, 256), (-560, -624, 256), (-272, -784, 256),
   (48, -832, 256), (368, -752, 256), (624, -544, 256), (784, -256, 256),
   (832, 80, 256), (736, 384, 256), (528, 640, 256), (240, 800, 256),
   (-96, 832, 256), (-400, 720, 256), (-656, 512, 256), (-800, 208, 256),
   (-1200, 160, 1024), (-1200, 64, -416), (-1200, 16, -416), (-1200, -16, 1024),
   (-1200, -64, 1024)]


def bDetQ1024 : List (ℤ × ℤ × ℤ) :=
  [(-1200, -192, -256), (-656, -192, -256), (-619, -222, -160),
   (-618, -223, -108), (300, 300, -108), (300, 300, 108), (-617, -225, 108),
   (-616, -226, 160), (-576, -256, 256), (-752, -352, 256), (-560, -624, 256),
   (-272, -784, 256), (48, -832, 256), (368, -752, 256), (624, -544, 256),
   (784, -256, 256), (832, 80, 256), (736, 384, 256), (528, 640, 256),
   (240, 800, 256), (-96, 832, 256), (-400, 720, 256), (-656, 512, 256),
   (-800, 208, 256), (-1200, 160, 1024), (-1200, 64, -416), (-1200, 16, -416),
   (-1200, -16, 1024), (-1200, -64, 1024)]


noncomputable def bDetVerts : List R3 :=
  bDetQ1024.map q1024ToR3


def bSubQ599040 : List (ℤ × ℤ × ℤ) :=
  [(-702000, -112320, -149760), (-383760, -112320, -149760), (-362115, -129870, -93600),
   (-361530, -130455, -63180), (175500, 175500, -63180), (175500, 175500, -44460),
   (175500, 175500, 63180), (-360945, -131625, 63180), (-360630, -131940, 79560),
   (-360360, -132210, 93600), (-336960, -149760, 149760), (-439920, -205920, 149760),
   (-327600, -365040, 149760), (-159120, -458640, 149760), (28080, -486720, 149760),
   (215280, -439920, 149760), (365040, -318240, 149760), (458640, -149760, 149760),
   (486720, 46800, 149760), (430560, 224640, 149760), (308880, 374400, 149760),
   (140400, 468000, 149760), (-56160, 486720, 149760), (-234000, 421200, 149760),
   (-383760, 299520, 149760), (-468000, 121680, 149760), (-702000, 93600, 599040),
   (-702000, 58968, 79560), (-702000, 50700, -44460), (-702000, 49452, -63180),
   (-702000, 37440, -243360), (-702000, 9360, -243360), (-702000, 5356, -63180),
   (-702000, 4940, -44460), (-702000, 2184, 79560), (-702000, -9360, 599040),
   (-702000, -37440, 599040), (-702000, -89388, 79560), (-702000, -101790, -44460),
   (-702000, -103662, -63180)]


noncomputable def bSubVerts : List R3 :=
  bSubQ599040.map q599040ToR3


noncomputable def westLiftPlanes : List (R3 × ℝ) :=
  [(BraidClosure.mkR3 0 0 1, (-108 / 1024 : ℝ)),
   (BraidClosure.mkR3 0 0 1, (-76 / 1024 : ℝ)),
   (BraidClosure.mkR3 0 0 1, (136 / 1024 : ℝ))]


noncomputable def westRampScalar (z : ℝ) : ℝ :=
  max (0 : ℝ) (min (1 : ℝ) ((-1024 * z - 76) / 32))


noncomputable def westShearMap (s : ℝ) (x : R3) : R3 :=
  BraidClosure.mkR3 (x 0 - (3600 / 1024 : ℝ) * s * westRampScalar (x 2)) (x 1) (x 2)


noncomputable def zLiftTargetScalar (z : ℝ) : ℝ :=
  if z ≤ (136 / 1024 : ℝ) then
    (780 + (1 / 8 : ℝ) * (1024 * z + 480)) / 1024
  else
    (857 + (1024 * z - 136)) / 1024


noncomputable def zLiftMap (lam : ℝ) (x : R3) : R3 :=
  BraidClosure.mkR3 (x 0) (x 1) ((1 - lam) * x 2 + lam * zLiftTargetScalar (x 2))


noncomputable def lerpVerts (U₀ U₁ : List R3) (s : ℝ) : List R3 :=
  List.zipWith (fun a b => (1 - s) • a + s • b) U₀ U₁


noncomputable def bWestVerts : List R3 :=
  bSubVerts.map (westShearMap 1)


noncomputable def bStapleCornerPt : R3 :=
  q1024ToR3 (-1300, 300, -76)


noncomputable def bWestStapleVerts : List R3 :=
  bWestVerts.take 5 ++ [bStapleCornerPt] ++ bWestVerts.drop 5


noncomputable def bHighVerts : List R3 :=
  (List.range bWestStapleVerts.length).map (fun i =>
    let v := bWestStapleVerts.getD i 0
    if i = 5 ∨ i = 6 then v else zLiftMap 1 v)


def OpenSegSubdivStep (V₁ V₂ : List R3) : Prop :=
  CyclicShiftStep V₁ V₂ ∨
  ∃ (L₁ : List R3) (A P C : R3) (L₂ : List R3),
    V₁ = L₁ ++ [A, C] ++ L₂ ∧
    V₂ = L₁ ++ [A, P, C] ++ L₂ ∧
    P ∈ openSegment ℝ A C


noncomputable def polyRoundEnv (V : List R3) (ε : ℝ) : Set R3 :=
  plPolyImage V ∪ ⋃ k : Fin V.length, cornerTri V ε k


def G5OutLiftInvariants (S_G : Set R3) : Prop :=
  (∀ p ∈ S_G, (-416 / 1024 : ℝ) ≤ p 2 ∧ ∀ i : Fin 3, |p i| ≤ 2) ∧
  (∀ p ∈ S_G, p 2 ≤ (64 / 1024 : ℝ) →
    (1160 / 1024 : ℝ) ≤ max (|(westShearMap 1 p) 0|) (|(westShearMap 1 p) 1|)) ∧
  (∀ p ∈ S_G, p 1 = (300 / 1024 : ℝ) →
    (westShearMap 1 p) 0 < (-3300 / 1024 : ℝ) ∨
    (300 / 1024 : ℝ) < (westShearMap 1 p) 0 ∨
    ((-1299 / 1024 : ℝ) ≤ (westShearMap 1 p) 0 ∧
     (westShearMap 1 p) 0 ≤ (299 / 1024 : ℝ) ∧
     (128 / 1024 : ℝ) ≤ p 2))

def f6bpgHasCellTrichotomy (V : List R3) (ε : ℝ) (γ : ℝ → R3) : Prop :=
  ∀ i : Fin V.length,
    let N : ℝ := (V.length : ℝ)
    let p₁ : R3 := V[i.val]'i.isLt
    let p₂ : R3 := V[(i.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
    let d : R3 := p₂ - p₁
    (∀ θ : ℝ,
      ((i.val : ℝ) + ε) * (2 * Real.pi) / N < θ →
      θ < ((i.val : ℝ) + 1 - ε) * (2 * Real.pi) / N →
      γ θ = p₁ + (N * θ / (2 * Real.pi) - (i.val : ℝ)) • d ∧
      deriv γ θ = (N / (2 * Real.pi)) • d ∧
      γ θ ∈ truncSeg V ε i) ∧
    (∀ θ : ℝ,
      2 * Real.pi * (i.val : ℝ) / N ≤ θ →
      θ ≤ ((i.val : ℝ) + ε) * (2 * Real.pi) / N →
      γ θ ∈ cornerTri V ε i) ∧
    (∀ θ : ℝ,
      ((i.val : ℝ) + 1 - ε) * (2 * Real.pi) / N ≤ θ →
      θ ≤ 2 * Real.pi * ((i.val : ℝ) + 1) / N →
      γ θ ∈ cornerTri V ε ⟨(i.val + 1) % V.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)


noncomputable def f6bpgCompressedKernel (γ₁ γ₂ : ℝ → R3) (η s t : ℝ) : ℝ :=
  let d := γ₁ s - γ₂ t
  (η * det3Vec (deriv γ₁ s) (deriv γ₂ t) d) /
    (Real.sqrt ((d 0) ^ 2 + (d 1) ^ 2 + η ^ 2 * (d 2) ^ 2)) ^ 3


noncomputable def f6bpgAffineBoxKernel
    (w₁x w₁y w₁z w₂x w₂y w₂z H₀ η u v : ℝ) : ℝ :=
  (η * H₀ * (w₁x * w₂y - w₁y * w₂x)) /
    (Real.sqrt ((u * w₁x - v * w₂x) ^ 2 + (u * w₁y - v * w₂y) ^ 2 +
      η ^ 2 * (H₀ + u * w₁z - v * w₂z) ^ 2)) ^ 3

noncomputable def f6sBoxShear3 (p : ℝ × (ℝ × ℝ)) : ℝ × (ℝ × ℝ) :=
  (frame6BoxShear1 p.1 p.2.1, p.2)


noncomputable def f6sAngleShear (δ θ v : ℝ) : ℝ :=
  let k := Int.floor (θ / (2 * Real.pi) + 1 / 2)
  let θ_sym := θ - 2 * Real.pi * (k : ℝ)
  2 * Real.pi * (k : ℝ) +
    if |θ_sym| ≤ (3 / 2) * δ then
      δ * frame6BoxShear1 (θ_sym / δ) v
    else
      θ_sym

noncomputable def rbgClampWaist (R : ℝ → ℝ) (φ : ℝ) : ℝ :=
  if (Real.sin φ) ^ 2 ≤ 1 / 4 then R φ
  else min (R φ) ((3 / 4 : ℝ) / |Real.sin φ|)

def w0PicZ3 : List (ℤ × ℤ × ℤ) :=
  [(-472305500000000000000000000000000000000, -175081000000000000000000000000000000000, 8300000000000000000000000000000000),
   (-486311100000000000000000000000000000000, -175074000000000000000000000000000000000, 9700000000000000000000000000000000),
   (-490312400000000000000000000000000000000, -178073600000000000000000000000000000000, 10200000000000000000000000000000000),
   (-711463800000000000000000000000000000000, -169061800000000000000000000000000000000, 11300000000000000000000000000000000),
   (-767491600000000000000000000000000000000, -212072900000000000000000000000000000000, 15100000000000000000000000000000000),
   (-624361500000000000000000000000000000000, -346116700000000000000000000000000000000, 25100000000000000000000000000000000),
   (-579291300000000000000000000000000000000, -336045200000000000000000000000000000000, 38000000000000000000000000000000000),
   (-591319500000000000000000000000000000000, -370102000000000000000000000000000000000, 31400000000000000000000000000000000),
   (-504231300000000000000000000000000000000, -363051600000000000000000000000000000000, 40500000000000000000000000000000000),
   (-473217400000000000000000000000000000000, -369068800000000000000000000000000000000, 37900000000000000000000000000000000),
   (-418188800000000000000000000000000000000, -327055900000000000000000000000000000000, 34600000000000000000000000000000000),
   (-436244900000000000000000000000000000000, -258080100000000000000000000000000000000, 20100000000000000000000000000000000),
   (-421274900000000000000000000000000000000, -233130100000000000000000000000000000000, 6600000000000000000000000000000000),
   (-489318000000000000000000000000000000000, -127048400000000000000000000000000000000, 8100000000000000000000000000000000),
   (-532359200000000000000000000000000000000, -196115200000000000000000000000000000000, 4400000000000000000000000000000000),
   (-513345300000000000000000000000000000000, -238143600000000000000000000000000000000, 4600000000000000000000000000000000),
   (-469313600000000000000000000000000000000, -204118300000000000000000000000000000000, 4900000000000000000000000000000000),
   (-463308200000000000000000000000000000000, -192107900000000000000000000000000000000, 5300000000000000000000000000000000),
   (-447294600000000000000000000000000000000, -176092700000000000000000000000000000000, 6100000000000000000000000000000000),
   (-473306200000000000000000000000000000000, -131050200000000000000000000000000000000, 8300000000000000000000000000000000),
   (-491319700000000000000000000000000000000, -144060800000000000000000000000000000000, 8000000000000000000000000000000000),
   (-491346700000000000000000000000000000000, 142094400000000000000000000000000000000, -1000000000000000000000000000000000),
   (-338226100000000000000000000000000000000, 154125300000000000000000000000000000000, 3500000000000000000000000000000000),
   (-224137300000000000000000000000000000000, 109108800000000000000000000000000000000, 6500000000000000000000000000000000),
   (-314197900000000000000000000000000000000, 15047000000000000000000000000000000000, 7300000000000000000000000000000000),
   (-401272000000000000000000000000000000000, -65031000000000000000000000000000000000, 2900000000000000000000000000000000),
   (-435285300000000000000000000000000000000, -174089800000000000000000000000000000000, 6400000000000000000000000000000000),
   (-469303400000000000000000000000000000000, -195095000000000000000000000000000000000, 8300000000000000000000000000000000),
   (-452297500000000000000000000000000000000, -159079800000000000000000000000000000000, 6300000000000000000000000000000000),
   (-456292200000000000000000000000000000000, -160067000000000000000000000000000000000, 9000000000000000000000000000000000),
   (-475302500000000000000000000000000000000, -174071800000000000000000000000000000000, 10000000000000000000000000000000000),
   (-494317900000000000000000000000000000000, -175076000000000000000000000000000000000, 9300000000000000000000000000000000),
   (-469311200000000000000000000000000000000, -161084200000000000000000000000000000000, 5700000000000000000000000000000000),
   (-457305800000000000000000000000000000000, -150081500000000000000000000000000000000, 4700000000000000000000000000000000),
   (-452292700000000000000000000000000000000, -154068300000000000000000000000000000000, 7900000000000000000000000000000000),
   (-400251500000000000000000000000000000000, -190085500000000000000000000000000000000, 9500000000000000000000000000000000),
   (-439283900000000000000000000000000000000, -219114300000000000000000000000000000000, 7800000000000000000000000000000000),
   (-448295900000000000000000000000000000000, -235135000000000000000000000000000000000, 5900000000000000000000000000000000),
   (-479329000000000000000000000000000000000, -218142100000000000000000000000000000000, 2100000000000000000000000000000000),
   (-494326300000000000000000000000000000000, -193102600000000000000000000000000000000, 6500000000000000000000000000000000),
   (-460301300000000000000000000000000000000, -222120900000000000000000000000000000000, 6900000000000000000000000000000000),
   (-431272900000000000000000000000000000000, -192086400000000000000000000000000000000, 9600000000000000000000000000000000),
   (-417268200000000000000000000000000000000, -156069700000000000000000000000000000000, 7900000000000000000000000000000000),
   (-473318800000000000000000000000000000000, -134073300000000000000000000000000000000, 4100000000000000000000000000000000),
   (-504330000000000000000000000000000000000, -176085200000000000000000000000000000000, 7600000000000000000000000000000000),
   (-461293300000000000000000000000000000000, -156060200000000000000000000000000000000, 9800000000000000000000000000000000),
   (-447299100000000000000000000000000000000, -172097400000000000000000000000000000000, 4600000000000000000000000000000000),
   (-446306200000000000000000000000000000000, -201130700000000000000000000000000000000, 2000000000000000000000000000000000),
   (-472326800000000000000000000000000000000, -215144500000000000000000000000000000000, 1200000000000000000000000000000000),
   (-516337200000000000000000000000000000000, -220114000000000000000000000000000000000, 8000000000000000000000000000000000),
   (-510339900000000000000000000000000000000, -190104500000000000000000000000000000000, 5700000000000000000000000000000000),
   (-519338400000000000000000000000000000000, -193093600000000000000000000000000000000, 8300000000000000000000000000000000),
   (-476305300000000000000000000000000000000, -118036100000000000000000000000000000000, 9300000000000000000000000000000000),
   (-477311100000000000000000000000000000000, -126050200000000000000000000000000000000, 7600000000000000000000000000000000),
   (-487319900000000000000000000000000000000, -144065800000000000000000000000000000000, 7000000000000000000000000000000000),
   (-455294500000000000000000000000000000000, -177083900000000000000000000000000000000, 8000000000000000000000000000000000),
   (-411278100000000000000000000000000000000, -177107900000000000000000000000000000000, 3200000000000000000000000000000000),
   (-396265200000000000000000000000000000000, -102051400000000000000000000000000000000, 4000000000000000000000000000000000),
   (-404261500000000000000000000000000000000, -98033100000000000000000000000000000000, 7100000000000000000000000000000000),
   (-421267100000000000000000000000000000000, -99023300000000000000000000000000000000, 9200000000000000000000000000000000),
   (-434268700000000000000000000000000000000, -90004500000000000000000000000000000000, 11700000000000000000000000000000000),
   (-442276400000000000000000000000000000000, -102016400000000000000000000000000000000, 11000000000000000000000000000000000),
   (-459293400000000000000000000000000000000, -124040300000000000000000000000000000000, 9300000000000000000000000000000000),
   (-457301900000000000000000000000000000000, -161082700000000000000000000000000000000, 6000000000000000000000000000000000)]


def raw1PicZ3 : List (ℤ × ℤ × ℤ) :=
  [(-470289867557537789825582273433066546645, -161632167078422683114345365895377617894, 40500000070000000000000000000000523),
   (-470289867557538131330509889368241176580, -161632167078422329380823977629339782542, 40500000085000000000000000000000658),
   (-470285868513197869537953449773585161859, -161636290082223412191256243788454169912, 40500000085000000000000000000000660),
   (-470280618380045494981759125562058200593, -161633352516969244535578985325356336984, 40500000085000000000000000000000662),
   (-464395420946301570442341103303169421849, -167700926909313903322666904979421030121, 40500000085000000000000000000000663),
   (-465131070476872549289214792329379577243, -166942480263532976960819686593405292298, 40500000085000000000000000000000664),
   (-470280618380046601896347204532440941265, -161633352516976810810143018823063527256, 40500000085000000000000000000000666),
   (-470285868513198976469215559086966849603, -161636290082230978475149764895534063928, 40500000085000000000000000000000668),
   (-470289866876726048288534770801192806165, -161632167783241298679801361440930836844, 40500000034000000000000000000000177),
   (-470290167985636137206874996267271586934, -161632336260315370113758167943578272857, 40500000034000000000000000000000176),
   (-470295165442390726745559991204739317839, -161634750394903717067404889640054774182, 40500000053000000000000000000000328),
   (-483701545689968796055428473349783631417, -148139149500909070271559009951549876643, 40500000053000000000000000000000333),
   (-338226100000000000000000000000000000000, 154125300000000000000000000000000000000, 3500000000000000000000000000000000),
   (-430741092485773695611999905913017935954, -159519446095718331211907557896077136696, 5932396847709805712530088838647317),
   (-435285300000000000000000000000000000000, -174089800000000000000000000000000000000, 6400000000000000000000000000000000),
   (-446129391224583891166114181219786585700, -180785714968520568483320984986165047135, 40500000004000000000000000000000008),
   (-446249613572534590865437868947406848000, -201163196563732013907290070868666875904, 40500000005000000000000000000000011),
   (-472309938554727520614986890788659527680, -215198391072523328440017649064902393856, 40500000005000000000000000000000012),
   (-479986005627099193213581472845765158801, -216065145642264821981898847866567244465, 40500000005000000000000000000000013),
   (-481189563775627893067845612018817643642, -213225330843147837955237267393888602825, 40500000005000000000000000000000014),
   (-459356065223683830580974473167084456909, -174028473004311321079149697811182009329, 7130131333676410020166468480596083),
   (-457301899999994471732493093946930495488, -161082700000002228395369482275134636032, 40500000048000000000000000000000279),
   (-464395394519822116215409465673189051019, -167700902587174861347808113430137157926, 40500000048000000000000000000000280),
   (-464395420776414679579011030362991563799, -167700927084465435654801293807616840806, 40500000074000000000000000000000554),
   (-464395420861358124855482626444797284829, -167700926996889669648736844477942272466, 40500000074000000000000000000000555),
   (-464395420946301570179491338265268111024, -167700926909313903593662147082833139695, 40500000074000000000000000000000556),
   (-464395420946301570355717871999618487169, -167700926909313903411974512066996177273, 40500000074000000000000000000000556),
   (-464395420946301570485653074252603171352, -167700926909313903278012735129159259194, 40500000074000000000000000000000556),
   (-464395420946301570572276354881933097555, -167700926909313903188705077188269033742, 40500000074000000000000000000000556),
   (-470280618380045494982213460704669671569, -161633352516969244538684576732416602968, 40500000074000000000000000000000555),
   (-470285868513197869538407791760083266435, -161636290082223412194361839024819902264, 40500000074000000000000000000000557),
   (-470289867557538109842808967985382862526, -161632167078422351624848928872348887091, 40500000047000000000000000000000277),
   (-470289866877017741826890567392079240124, -161632167780493144259508912267566971984, 40500000038000000000000000000000199),
   (-470289866879025296294821025973142667416, -161632167781616415247059824208497779727, 40500000037000000000000000000000197),
   (-470285868513661769189033741723725230979, -161636290085394337594058939382975698744, 40500000037000000000000000000000198),
   (-466582612072869210337531458039752082984, -167647898933636960854645143083229616144, 40500000026000000000000000000000119),
   (-494317900000000000000000000000000000000, -175076000000000000000000000000000000000, 9300000000000000000000000000000000),
   (-470295165450681553322779815855729820963, -161634750364216236359922365905545334209, 5841653061877560492268365561254678),
   (-457305800000000000000000000000000000000, -150081500000000000000000000000000000000, 4700000000000000000000000000000000),
   (-428625351572128538812133905804947687361, -170448237853015149379637877063596499597, 8627649583110964733722238355612164),
   (-421545376631593949671094683685938497208, -175348218511190256871598820910102302761, 8845322501968626406121467339386841),
   (-400251500000000000000000000000000000000, -190085500000000000000000000000000000000, 9500000000000000000000000000000000),
   (-448295900000000000000000000000000000000, -235135000000000000000000000000000000000, 5900000000000000000000000000000000),
   (-479329000000000000000000000000000000000, -218142100000000000000000000000000000000, 2100000000000000000000000000000000),
   (-480401399787167232426898748483975214798, -216351620749016561890918284446900616051, 2414627237138406425046807980735929),
   (-494326300000000000000000000000000000000, -193102600000000000000000000000000000000, 6500000000000000000000000000000000),
   (-481724160711392061669123509773525398650, -213085395508417298456268244882232920777, 40500000002000000000000000000000004),
   (-480261468434435717250386277255005480849, -216536641449240817299400602675290553009, 40500000002000000000000000000000005),
   (-472176850708885663979016899148363333632, -215623754772747965905026455156595621888, 40500000002000000000000000000000006),
   (-460301300000000000000000000000000000000, -222120900000000000000000000000000000000, 6900000000000000000000000000000000),
   (-431272900000000000000000000000000000000, -192086400000000000000000000000000000000, 9600000000000000000000000000000000),
   (-424763758792629064885127314713303223075, -175346463684083432079813559436091326093, 8809869540045085600171116483224595),
   (-417268200000000000000000000000000000000, -156069700000000000000000000000000000000, 7900000000000000000000000000000000),
   (-473318800000000000000000000000000000000, -134073300000000000000000000000000000000, 4100000000000000000000000000000000),
   (-470295165425656486890553436542662738163, -161634750367877350423315325805838843170, 40500000015000000000000000000000051),
   (-470286891269640932745999307311454385027, -161643281000148521690556799833773184824, 40500000015000000000000000000000051),
   (-470281226456755385211576853111272662009, -161633692751016975584159013538216263257, 40500000061000000000000000000000436),
   (-470285868513472193738562808778052629379, -161636290084098519392328924552819382072, 40500000061000000000000000000000437),
   (-470289866875987276148262575899566776565, -161632167781108108573534419025177794806, 40500000073000000000000000000000547),
   (-470285868513198976468761217100468745091, -161636290082230978472044169659168331576, 40500000073000000000000000000000548),
   (-470280618380046601895892869389829470353, -161633352516976810807037427416003261272, 40500000073000000000000000000000550),
   (-464395420946301570572278287234260868901, -167700926909313903188703084953573423538, 40500000078000000000000000000000578),
   (-464395420946301570485654683439444000482, -167700926909313903278011076073532141554, 40500000078000000000000000000000579),
   (-464395420946301570355720373287219454250, -167700926909313903411971933263673293663, 40500000078000000000000000000000579),
   (-464395420946301570179487533612288761186, -167700926909313903593666069633413701504, 40500000078000000000000000000000579),
   (-464395420776414679621026545911790615721, -167700927084465435609472896401611234099, 40500000078000000000000000000000578),
   (-464395420776414679555113325740452818852, -167700927084465435624847214218943174788, 40500000077000000000000000000000572),
   (-464395420776414679566810381678690068821, -167700927084465435612787677070752486554, 40500000077000000000000000000000572),
   (-464395394519822356837982924611561932292, -167700902587171071806743265205609389343, 40500000050000000000000000000000300),
   (-457301899999997476058163803460512776192, -161082700000001017378463252165209096192, 40500000050000000000000000000000301),
   (-452297499999994709362536899125664808960, -159079799999995669264394858175339167744, 40500000050000000000000000000000311),
   (-446306200000000000000000000000000000000, -201130700000000000000000000000000000000, 2000000000000000000000000000000000),
   (-479951229503308587070816093778917092431, -216005423836563449172205219176247625353, 2378042476834984278296707998487545),
   (-479979919041545855538964004924047259564, -216008663358591653997711486886509844410, 2382475266812203880559032262454361),
   (-480235364246754387297433376678986436282, -216037507335180910141116535305432877119, 2421943833228733063606487589685798),
   (-480514628518278603117103947350064851320, -216069040877192334497992476013763730362, 2465092658196574018784351925464006),
   (-519338400000000000000000000000000000000, -193093600000000000000000000000000000000, 8300000000000000000000000000000000),
   (-495935266141485268192223285226656727986, -152274306953822302305383512479923299989, 8843840296388471474464463744730064),
   (-504330000194300176240929090527507251200, -176085200158805309023582065185500692480, 40500000051000000000000000000000314),
   (-475302499999739381824282000362997547008, -174071800000727840817672923312956637184, 40500000057000000000000000000000380),
   (-464395420946301569564178365081395245593, -167700926909313904228043114138381379305, 40500000079000000000000000000000588),
   (-470280618380045494979456187033682278033, -161633352516969244519837332448575972184, 40500000079000000000000000000000589),
   (-470280681044121445858752729013757534466, -161633387578901362262433497316782438274, 40500000076000000000000000000000567),
   (-470280618380045494974618941189621807761, -161633352516969244486772513731704619864, 40500000076000000000000000000000568),
   (-464395420776414679577557376044686623383, -167700927084465435596558065738259989606, 40500000076000000000000000000000569),
   (-464395394519821498298767234648503613855, -167700902587167741449645393020922231337, 7715822612057257729840463049688573),
   (-464395394519820210633470034088865019413, -167700902587169069029052660308706398754, 7715822612057297937466197640345945),
   (-464395394519819188533379563380224218537, -167700902587170122811456538820917731865, 7715822612057329852761259394723433),
   (-464395366080628104160840466132214775084, -167700931907898517864162614836970633777, 7715823500077185478999779358502479),
   (-461417233161947228520053100635816058062, -170771378819484228581127315127884798108, 40500000003000000000000000000000007),
   (-481122021478405011594567970144497775738, -213243010618952843603870147161210440393, 40500000008000000000000000000000025),
   (-479951202975676626135564274039849625489, -216005575697501495675329176066799418033, 40500000008000000000000000000000026),
   (-472326753201874262080043463977157525504, -215144649572064988663976137886531584000, 40500000008000000000000000000000027),
   (-446306042947107748343780324601510232064, -201130790192640725956806271466133782528, 40500000008000000000000000000000028),
   (-446255819798713452182480769965974515962, -177088828352269401340128235419544002046, 40500000007000000000000000000000019),
   (-445383223495046337553197058837002940090, -177089304136551805415679684630908296214, 6919172689638916864063073818340759),
   (-432796657990272499211666600218207519374, -177096166977949888223910178969537786361, 5546604410022355217964206092442730),
   (-422227288146466233431805777345876828027, -177101929940760371370617239513992488167, 4394011847925725876552097201502368),
   (-224137299998096365676337186513660936192, 109108800000417008777386582407366311936, 40500000055000000000000000000000346),
   (-224137299998303891994603611159319965726, 109108800000498893313872552152523677978, 40500000055000000000000000000000347),
   (-224137299998511418312870035804978995259, 109108800000580777850358521897681044021, 40500000055000000000000000000000349),
   (-338226099999834767974438973633023967232, 154125300001102937519318297899201200128, 40500000055000000000000000000000347),
   (-483701545691389894329770833718201497145, -148139149501004613292815989017428748707, 40500000055000000000000000000000367),
   (-494317900000019260094095375482518241280, -175076000000005568418087498709444067328, 40500000059000000000000000000000409),
   (-466582612072866514706628217904081323560, -167647898933640620124906582581818660880, 40500000059000000000000000000000412),
   (-465131070476872549291000932535665406875, -166942480263532976962552139642792386314, 40500000084000000000000000000000647),
   (-464395420946301570269095798364460003865, -167700926909313903501280925608003954409, 40500000084000000000000000000000648),
   (-470280618380045494981304798282798452113, -161633352516969244532473447667951886168, 40500000084000000000000000000000649),
   (-470285868513197869537499115650557229571, -161636290082223412188150702301810529080, 40500000084000000000000000000000651),
   (-470289867557538152927287261899084948299, -161632167078422307103942474585302261993, 40500000084000000000000000000000652),
   (-470295165424606830236576537480421170651, -161634750368858607556710672357366711125, 40500000056000000000000000000000377),
   (-457724797717358972648818568015950441599, -153216696281447146147829814775775727905, 6700759461353055355812841803985166),
   (-464395420776414679583778356109244119773, -167700927084465435576635245029461726641, 7087412206787288586918487499750825),
   (-464395420776414679596580828251230751005, -167700927084465435588579901364286132782, 7087412206787288588881062210258254),
   (-464395420776414679610960639320826901475, -167700927084465435601996208736885228541, 7087412206787288591085437524187655),
   (-464395420776414679620245921947604912899, -167700927084465435610659341038094714085, 7087412206787288592508839243880891),
   (-472305500000000000000000000000000000000, -175081000000000000000000000000000000000, 8300000000000000000000000000000000),
   (-515306990380863697992819285933175384719, -177055083953552781155481318042876554560, 10324322294224454684854363185249983),
   (-591319500000000000000000000000000000000, -370102000000000000000000000000000000000, 31400000000000000000000000000000000),
   (-421274900000000000000000000000000000000, -233130100000000000000000000000000000000, 6600000000000000000000000000000000),
   (-437132700033941908900513344178914272634, -208407205454327986270296526419514540121, 6949582838684787485443344237231570),
   (-443545921863577041855201390799023284939, -198408756321869216996713592144908912062, 7090961358247427921167643540616682),
   (-446281368717461107080540004147826811836, -194144093887034924584774641984146526174, 7151263876516379480370676912453140),
   (-446306114052522174504811832765025615872, -201130749358084895346955446394153861120, 40500000009000000000000000000000031),
   (-479951159121620626939559428802181474193, -216005500634723611287576231025495227057, 40500000009000000000000000000000033),
   (-453731099068526566961926961363896587355, -182529723074543196115420425801195753361, 40500000009000000000000000000000038),
   (-463125310791105263390672644146138007250, -167883767566310305976207459176354865615, 40500000027000000000000000000000126),
   (-464395395774672734725907570417415113354, -167700952860988805676064681363835992358, 40500000027000000000000000000000127),
   (-464395420776414679542633558117620445132, -167700927084465435605546025103421931944, 40500000027000000000000000000000127),
   (-464395420776414679551475114384738828908, -167700927084465435596430476984806986385, 40500000027000000000000000000000127),
   (-464395420776414679558159613647419998930, -167700927084465435589538831121009819295, 40500000027000000000000000000000127),
   (-464395420776414679570350279494806117907, -167700927084465435576970387537941220126, 40500000027000000000000000000000127),
   (-470280618380045494971184341552192747665, -161633352516969244463295432343321850712, 40500000027000000000000000000000126),
   (-470289867557538152996579910803810288459, -161632167078422307032490553925316231401, 40500000080000000000000000000000599),
   (-470285868513197869536590440822950992003, -161636290082223412181939574341196312376, 40500000080000000000000000000000600),
   (-470280618380045494980396137142827721873, -161633352516969244526262327365871520600, 40500000080000000000000000000000602),
   (-464395420946301569922602678830285173273, -167700926909313903858511554293924423401, 40500000080000000000000000000000603),
   (-465131070476872549294573238822524609947, -166942480263532976966017070838134133514, 40500000080000000000000000000000604),
   (-475302499999869690912141000181498773504, -174071800000363920408836461656478318592, 40500000058000000000000000000000405),
   (-504330000193186583114335258479542927360, -176085200157895147725653114820155670528, 40500000052000000000000000000000325),
   (-483701554773710212171501038422719453391, -148139161755043940793536357391598007943, 40500000052000000000000000000000326),
   (-498579034353490798345826640384571614626, -141909277658747392526034111644497151405, 7303883090900905321423227757987348),
   (-532359200000000000000000000000000000000, -196115200000000000000000000000000000000, 4400000000000000000000000000000000),
   (-513345300000000000000000000000000000000, -238143600000000000000000000000000000000, 4600000000000000000000000000000000),
   (-479993058542989245712379558363209395489, -216553605548369155357626159860474912968, 40500000001000000000000000000000001),
   (-479750418528914947806596281634674113823, -216478935486434629104760057344034772028, 40500000001000000000000000000000001),
   (-479939791373607569521520639396505942201, -216032107215140543437886394937796049839, 40500000001000000000000000000000002),
   (-479951057659105554852635332662496412644, -216005524233398142916262604774267022007, 40500000001000000000000000000000002),
   (-479951097544733683916629275762661953070, -216005430122617395465215955282980447805, 40500000001000000000000000000000001),
   (-446306194396829814383212150575098494976, -201130703217799482915273231159126917120, 40500000044000000000000000000000260),
   (-452297499999994708367972635549823401984, -159079799999995668450278431201532313600, 40500000049000000000000000000000286),
   (-457301899999997476622934111209861939200, -161082700000001017150809373796011606016, 40500000049000000000000000000000296),
   (-464395394519825044756268579232524776197, -167700902587171067967394994299292928420, 40500000075000000000000000000000558),
   (-464395420776414679578123577643672308503, -167700927084465435619243932967967978598, 40500000075000000000000000000000560),
   (-470280618380045494977577023478375427217, -161633352516969244506992378047123444568, 40500000075000000000000000000000561),
   (-470285868513197869533771284692722850691, -161636290082223412162669601261910357816, 40500000075000000000000000000000563),
   (-470289867557538552226763953282033460263, -161632167078421895390810652363357225255, 40500000075000000000000000000000564)]


def raw1PassPairs : List (ℕ × ℕ) :=
  [(3, 61), (4, 27), (7, 57), (8, 33), (9, 54), (10, 36), (12, 52), (13, 38), (14, 95), (15, 121),
   (17, 145), (18, 73), (19, 89), (20, 125), (21, 87), (22, 127), (23, 115), (24, 79), (25, 136), (26, 105),
   (27, 4), (28, 60), (33, 8), (34, 55), (36, 10), (37, 53), (38, 13), (39, 51), (40, 97), (41, 119),
   (43, 143), (44, 75), (46, 74), (47, 144), (49, 120), (50, 96), (51, 39), (52, 12), (53, 37), (54, 9),
   (55, 34), (57, 7), (60, 28), (61, 3), (62, 106), (63, 135), (64, 80), (65, 114), (67, 128), (68, 86),
   (71, 124), (72, 90), (73, 18), (74, 46), (75, 44), (76, 116), (79, 24), (80, 64), (81, 154), (83, 112),
   (84, 130), (85, 151), (86, 68), (87, 21), (88, 126), (89, 19), (90, 72), (91, 146), (93, 122), (95, 14),
   (96, 50), (97, 40), (105, 26), (106, 62), (109, 156), (111, 131), (112, 83), (113, 153), (114, 65), (115, 23),
   (116, 76), (117, 142), (119, 41), (120, 49), (121, 15), (122, 93), (123, 147), (124, 71), (125, 20), (126, 88),
   (127, 22), (128, 67), (129, 152), (130, 84), (131, 111), (132, 155), (135, 63), (136, 25), (142, 117), (143, 43),
   (144, 47), (145, 17), (146, 91), (147, 123), (151, 85), (152, 129), (153, 113), (154, 81), (155, 132), (156, 109)]


def z2SubInt (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 - b.1, a.2 - b.2)


def z2DotInt (a b : ℤ × ℤ) : ℤ := a.1 * b.1 + a.2 * b.2


def z2CrossInt (a b : ℤ × ℤ) : ℤ := a.1 * b.2 - a.2 * b.1


def z2SegsDisjointInt (P₁ P₂ Q₁ Q₂ : ℤ × ℤ) : Bool :=
  if max P₁.1 P₂.1 < min Q₁.1 Q₂.1 ∨ min P₁.1 P₂.1 > max Q₁.1 Q₂.1 ∨
     max P₁.2 P₂.2 < min Q₁.2 Q₂.2 ∨ min P₁.2 P₂.2 > max Q₁.2 Q₂.2 then
    true
  else
    let u := z2SubInt P₂ P₁
    let v := z2SubInt Q₂ Q₁
    let det := z2CrossInt u v
    let r := z2SubInt Q₁ P₁
    if det == 0 then
      if z2CrossInt r u != 0 then true
      else
        let uu := z2DotInt u u
        let d0 := z2DotInt r u
        let d1 := z2DotInt (z2SubInt Q₂ P₁) u
        decide (0 < uu ∧ (max d0 d1 < 0 ∨ min d0 d1 > uu))
    else
      let ns := z2CrossInt r v
      let nt := z2CrossInt r u
      if 0 < det then
        decide ¬(0 ≤ ns ∧ ns ≤ det ∧ 0 ≤ nt ∧ nt ≤ det)
      else
        decide ¬(det ≤ ns ∧ ns ≤ 0 ∧ det ≤ nt ∧ nt ≤ 0)


def z2ForceEdgeSpine :
    List (ℕ × (ℤ × ℤ) × (ℤ × ℤ) × Option ℕ) →
    Option (List (ℕ × (ℤ × ℤ) × (ℤ × ℤ) × Option ℕ))
  | [] => some []
  | (i, (x1, y1), (x2, y2), pOpt) :: rest =>
      match pOpt, z2ForceEdgeSpine rest with
      | none, some rest' => some ((i, (x1, y1), (x2, y2), none) :: rest')
      | some j, some rest' => some ((i, (x1, y1), (x2, y2), some j) :: rest')
      | _, none => none


def checkZ3RawEastPic (V_z3 : List (ℤ × ℤ × ℤ)) (passPairs : List (ℕ × ℕ)) (k₀ : ℕ) : Bool :=
  let N := V_z3.length
  let rawEds := (List.range N).map (fun i =>
    let p := V_z3.getD i (0, 0, 0)
    let q := V_z3.getD ((i + 1) % N) (0, 0, 0)
    let partner := (passPairs.find? (fun pr => pr.1 == i)).map Prod.snd
    (i, (p.1, p.2.1), (q.1, q.2.1), partner))
  match z2ForceEdgeSpine rawEds with
  | none => false
  | some eds =>
    decide (3 ≤ N) &&
    (passPairs.length == 110) &&
    isSingleKnotDiagramBool piccirilloDiagram &&
    decide (0 < (passPairs.getD 0 (0, 0)).1) &&
    decide ((passPairs.getD 109 (0, 0)).1 < N) &&
    ((List.range 109).all (fun m =>
      decide ((passPairs.getD m (0, 0)).1 < (passPairs.getD (m + 1) (0, 0)).1))) &&
    (passPairs.all (fun pr => decide (pr.1 < N ∧ pr.2 < N))) &&
    ((List.range N).all (fun i =>
      let a := V_z3.getD i (0, 0, 0)
      let b := V_z3.getD ((i + 1) % N) (0, 0, 0)
      let c := V_z3.getD ((i + 2) % N) (0, 0, 0)
      let u := z2SubInt (b.1, b.2.1) (a.1, a.2.1)
      let v := z2SubInt (c.1, c.2.1) (b.1, b.2.1)
      !(u == (0, 0)) && (decide (z2CrossInt u v ≠ 0) || decide (0 < z2DotInt u v)))) &&
    (passPairs.all (fun pr =>
      let i := pr.1
      let j := pr.2
      !(i == j) && !((i + 1) % N == j) && !((j + 1) % N == i) &&
      let p₁ := V_z3.getD i (0, 0, 0)
      let p₂ := V_z3.getD ((i + 1) % N) (0, 0, 0)
      let q₁ := V_z3.getD j (0, 0, 0)
      let q₂ := V_z3.getD ((j + 1) % N) (0, 0, 0)
      let u := z2SubInt (p₂.1, p₂.2.1) (p₁.1, p₁.2.1)
      let v := z2SubInt (q₂.1, q₂.2.1) (q₁.1, q₁.2.1)
      let det := z2CrossInt u v
      let r := z2SubInt (q₁.1, q₁.2.1) (p₁.1, p₁.2.1)
      let ns := z2CrossInt r v
      let nt := z2CrossInt r u
      decide ((0 < det ∧ 0 < ns ∧ ns < det ∧ 0 < nt ∧ nt < det) ∨
              (det < 0 ∧ det < ns ∧ ns < 0 ∧ det < nt ∧ nt < 0)))) &&
    (eds.all (fun e₁ =>
      eds.all (fun e₂ =>
        let i := e₁.1
        let j := e₂.1
        if (i == j) || ((i + 1) % N == j) || ((j + 1) % N == i) ||
           (e₁.2.2.2 == some j) then true
        else z2SegsDisjointInt e₁.2.1 e₁.2.2.1 e₂.2.1 e₂.2.2.1))) &&
    ((List.range piccirilloDiagram.length).all (fun r =>
      let c := piccirilloDiagram.getD r (0, 0, 0, 0, false)
      let u_in := c.1
      let o_in := crossingOverIn c
      decide (1 ≤ u_in ∧ u_in ≤ 110 ∧ 1 ≤ o_in ∧ o_in ≤ 110 ∧ u_in ≠ o_in) &&
      ((List.range piccirilloDiagram.length).all (fun r' =>
        if r' == r then true
        else
          let c' := piccirilloDiagram.getD r' (0, 0, 0, 0, false)
          decide (u_in ≠ c'.1 ∧ u_in ≠ crossingOverIn c'))) &&
      let pr_u := passPairs.getD (u_in - 1) (0, 0)
      let pr_o := passPairs.getD (o_in - 1) (0, 0)
      let i_u := pr_u.1
      let i_o := pr_o.1
      decide (pr_u.2 = i_o ∧ pr_o.2 = i_u) &&
      let p₁ := V_z3.getD i_u (0, 0, 0)
      let p₂ := V_z3.getD ((i_u + 1) % N) (0, 0, 0)
      let q₁ := V_z3.getD i_o (0, 0, 0)
      let q₂ := V_z3.getD ((i_o + 1) % N) (0, 0, 0)
      let u := z2SubInt (p₂.1, p₂.2.1) (p₁.1, p₁.2.1)
      let v := z2SubInt (q₂.1, q₂.2.1) (q₁.1, q₁.2.1)
      let det_u := z2CrossInt u v
      let r_vec := z2SubInt (q₁.1, q₁.2.1) (p₁.1, p₁.2.1)
      let ns_u := z2CrossInt r_vec v
      let nt_u := z2CrossInt r_vec u
      let sgn : ℤ := if 0 < det_u then 1 else -1
      decide (sgn * (p₁.2.2 * det_u + ns_u * (p₂.2.2 - p₁.2.2)) <
              sgn * (q₁.2.2 * det_u + nt_u * (q₂.2.2 - q₁.2.2))) &&
      (if crossingIsPos c then decide (0 < -det_u) else decide (-det_u < 0)))) &&
    decide (k₀ + 1 < N) &&
    decide ((passPairs.getD 71 (0, 0)).1 < k₀) &&
    decide (k₀ + 1 ≤ (passPairs.getD 72 (0, 0)).1) &&
    (let v_bot := V_z3.getD k₀ (0, 0, 0)
     let v_top := V_z3.getD (k₀ + 1) (0, 0, 0)
     decide (v_bot.2.1 < v_top.2.1) &&
     let xmin_k0 := min v_bot.1 v_top.1
     eds.all (fun e =>
       if e.1 == k₀ then true
       else
         let a := e.2.1
         let b := e.2.2.1
         decide (4 * max a.2 b.2 < 3 * v_bot.2.1 + v_top.2.1 ∨
                 4 * min a.2 b.2 > v_bot.2.1 + 3 * v_top.2.1 ∨
                 max a.1 b.1 < xmin_k0)))

open Classical in
noncomputable def rbgDBCollarRaw (θ_b θ_c θ_d : ℝ) (σ₁ σ₂ : ℝ → ℝ)
    (γ₁ γ₂ : ℝ → ℝ × ℝ) (G₁ G₂ : ℝ × ℝ → ℝ × ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  let θ₀ := q.1 - (Int.floor (q.1 / (2 * Real.pi)) : ℝ) * (2 * Real.pi)
  let t := q.2
  if θ₀ < θ_b then
    G₁ ((2 - (1 / 2) * t) * Real.cos (σ₁ θ₀), (2 - (1 / 2) * t) * Real.sin (σ₁ θ₀))
  else if θ₀ < θ_c then
    let d₁ := deriv γ₁ θ₀
    let spd₁ := Real.sqrt (d₁.1 ^ 2 + d₁.2 ^ 2)
    (-(γ₁ θ₀).1 - (1 / 16) * t * (d₁.2 / spd₁),
     (γ₁ θ₀).2 - (1 / 16) * t * (d₁.1 / spd₁))
  else if θ₀ < θ_d then
    G₂ ((2 - (1 / 2) * t) * Real.cos (σ₂ θ₀), (2 - (1 / 2) * t) * Real.sin (σ₂ θ₀))
  else
    let d₂ := deriv γ₂ θ₀
    let spd₂ := Real.sqrt (d₂.1 ^ 2 + d₂.2 ^ 2)
    (-(γ₂ θ₀).1 - (1 / 16) * t * (d₂.2 / spd₂),
     (γ₂ θ₀).2 - (1 / 16) * t * (d₂.1 / spd₂))


noncomputable def rbgDBTimeClamp (t : ℝ) : ℝ :=
  t * (Real.smoothTransition ((t + 3 / 128) / (1 / 256)) *
       (1 - Real.smoothTransition ((t - 17 / 128) / (1 / 128))))

inductive B6Z3Move where
  | expand (ia : ℕ) (pt : ℤ × ℤ × ℤ)
  | contract (idx : ℕ)


def b6LtZ (a b : ℤ) : Bool :=
  match b - a with
  | .ofNat (_ + 1) => true
  | _ => false


def b6LeZ (a b : ℤ) : Bool :=
  match b - a with
  | .ofNat _ => true
  | _ => false


def b6MaxZ (a b : ℤ) : ℤ := if b6LtZ a b then b else a


def b6MinZ (a b : ℤ) : ℤ := if b6LtZ a b then a else b


def b6NonZero3 (v : ℤ × ℤ × ℤ) : Bool :=
  match v.1, v.2.1, v.2.2 with
  | .ofNat 0, .ofNat 0, .ofNat 0 => false
  | _, _, _ => true


def b6SubZ3 (a b : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (a.1 - b.1, a.2.1 - b.2.1, a.2.2 - b.2.2)


def b6NegZ3 (a : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (-a.1, -a.2.1, -a.2.2)


def b6DotZ3 (a b : ℤ × ℤ × ℤ) : ℤ :=
  a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2


def b6CrossZ3 (a b : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (a.2.1 * b.2.2 - a.2.2 * b.2.1,
   a.2.2 * b.1 - a.1 * b.2.2,
   a.1 * b.2.1 - a.2.1 * b.1)


def b6Sep1D (p0 p1 a0 a1 a2 : ℤ) : Bool :=
  b6LtZ (b6MaxZ p0 p1) (b6MinZ a0 (b6MinZ a1 a2)) ||
  b6LtZ (b6MaxZ a0 (b6MaxZ a1 a2)) (b6MinZ p0 p1)


def b6SepByCovecBidir (n P Q A B C : ℤ × ℤ × ℤ) : Bool :=
  b6Sep1D (b6DotZ3 n P) (b6DotZ3 n Q) (b6DotZ3 n A) (b6DotZ3 n B) (b6DotZ3 n C)


def b6HasSepCovec11 (P Q A B C : ℤ × ℤ × ℤ) : Bool :=
  b6Sep1D P.1 Q.1 A.1 B.1 C.1 ||
  b6Sep1D P.2.1 Q.2.1 A.2.1 B.2.1 C.2.1 ||
  b6Sep1D P.2.2 Q.2.2 A.2.2 B.2.2 C.2.2 ||
  (let f1 := b6SubZ3 B A
   let f2 := b6SubZ3 C B
   let f3 := b6SubZ3 A C
   let N := b6CrossZ3 f1 (b6SubZ3 C A)
   let e := b6SubZ3 Q P
   [N, b6CrossZ3 e f1, b6CrossZ3 e f2, b6CrossZ3 e f3,
    b6CrossZ3 N f1, b6CrossZ3 N f2, b6CrossZ3 N f3, b6CrossZ3 N e].any
     (fun n => b6SepByCovecBidir n P Q A B C))


def b6ConeByCovec (n Q Vtx X1 X2 : ℤ × ℤ × ℤ) : Bool :=
  let v := b6DotZ3 n Vtx
  b6LtZ (b6DotZ3 n Q) v && b6LeZ v (b6DotZ3 n X1) && b6LeZ v (b6DotZ3 n X2)


def b6HasConeCovec6 (Q Vtx X1 X2 : ℤ × ℤ × ℤ) : Bool :=
  let u1 := b6SubZ3 X1 Vtx
  let u2 := b6SubZ3 X2 Vtx
  let N := b6CrossZ3 u1 u2
  let e1 := b6CrossZ3 N u1
  let e2 := b6CrossZ3 u2 N
  [N, b6NegZ3 N, e1, b6NegZ3 e1, e2, b6NegZ3 e2].any
    (fun n => b6ConeByCovec n Q Vtx X1 X2)


def b6AllChainSep (A B C : ℤ × ℤ × ℤ) : List (ℤ × ℤ × ℤ) → Bool
  | P :: Q :: rest => b6HasSepCovec11 P Q A B C && b6AllChainSep A B C (Q :: rest)
  | _ => true


def b6LastD : List (ℤ × ℤ × ℤ) → ℤ × ℤ × ℤ
  | [] => (0, 0, 0)
  | [x] => x
  | _ :: rest => b6LastD rest


def b6ValidTri11Z3 : List (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → Bool
  | A :: C :: D :: rest, B =>
      b6NonZero3 (b6CrossZ3 (b6SubZ3 B A) (b6SubZ3 C A)) &&
      b6HasConeCovec6 (b6LastD (D :: rest)) A B C &&
      b6HasConeCovec6 D C A B &&
      b6AllChainSep A B C (D :: rest)
  | _, _ => false


def b6StepZ3 (V : List (ℤ × ℤ × ℤ)) (mv : B6Z3Move) : Option (List (ℤ × ℤ × ℤ)) :=
  match mv with
  | .expand ia B =>
      let n := V.length
      if decide (3 ≤ n ∧ ia < n) then
        if b6ValidTri11Z3 (V.drop ia ++ V.take ia) B then
          some (V.take (ia + 1) ++ [B] ++ V.drop (ia + 1))
        else none
      else none
  | .contract idx =>
      let n := V.length
      if decide (4 ≤ n ∧ idx < n) then
        let B := V.getD idx (0, 0, 0)
        let V_small := V.take idx ++ V.drop (idx + 1)
        let m := n - 1
        let rot := if idx = 0 then m - 1 else idx - 1
        if b6ValidTri11Z3 (V_small.drop rot ++ V_small.take rot) B then
          some V_small
        else none
      else none


def b6RunZ3Moves : List (ℤ × ℤ × ℤ) → List B6Z3Move → Option (List (ℤ × ℤ × ℤ))
  | V, [] => some V
  | V, mv :: rest =>
      match b6StepZ3 V mv with
      | some V' => b6RunZ3Moves V' rest
      | none => none


def b6InitAffZ3 (q : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (72 * q.1 + 20 * q.2.1 - 16 * q.2.2 - 4000,
   80 * q.1 - 16 * q.2.1 + 40 * q.2.2 - 12400,
   -68 * q.1 - 48 * q.2.1 - 96 * q.2.2 + 13000)


def b6StartZ3 : List (ℤ × ℤ × ℤ) :=
  frame6BlueQ256.map b6InitAffZ3


def b6Waypoint19Z3 : List (ℤ × ℤ × ℤ) :=
  [(4256, -3746, -7268), (3276, 498, -527), (-1014, 602, 4256), (-1487, 946, 4817),
   (-286, 1470, 2241), (-818, 965, 4611), (-3811, 1180, 1668), (7156, 9219, -1246),
   (7374, 4988, -7327), (2346, 3365, 2694), (-894, 1129, 4617), (-1452, 530, 3526),
   (307, 651, 5753), (-820, 1032, 3874), (1551, 5609, -4011), (2789, 195, 574),
   (608, -524, 587), (6266, 4287, -1179), (7281, 6032, -13754)]


def b6PreRevEndZ3 : List (ℤ × ℤ × ℤ) :=
  [(246, 687, 780), (1077, 500, 1761), (1665, -4726, 3322), (-183, -1147, 1621),
   (-1184, -113, 372), (-1221, 1919, 2083), (1004, -92, 1523), (253, -432, 2030),
   (-489, -1632, 1684), (-2441, -2334, 428), (-5050, -4173, -420), (-2440, 822, 6224),
   (-8825, 15228, 7968), (1747, 1684, -6471), (3197, 321, 19124), (9223, -6781, 46154),
   (12463, -11615, 62655), (12622, -16309, 71673), (12965, -21048, 80779), (5858, -24957, 99021),
   (-14271, -24515, 76486), (-9774, -12050, 49054), (-12869, -4276, 31788), (-1088, 1609, 2144),
   (-117, 3492, 374), (7626, 7509, 425), (14146, 10367, 478), (10422, 7320, 1391),
   (6476, 2886, 2761), (1390, 275, 1921), (284, -344, 1168), (-573, -816, 460),
   (-737, -588, 563), (-913, -435, 648), (-1008, -240, 768)]

def f10glz_natToQ64 (p : ℕ × ℕ × ℕ) : ℤ × ℤ × ℤ :=
  ((p.1 : ℤ) - 256, (p.2.1 : ℤ) - 256, (p.2.2 : ℤ) - 256)


def f10glz_patchList {α : Type} (L : List α) (ps : List (ℕ × α)) : List α :=
  ps.foldl (fun acc kv => acc.set kv.1 kv.2) L


def f10glz_patchRangeZ (L : List (ℕ × ℕ × ℕ)) (lo hi : ℕ) (z : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (hi - lo)).foldl (fun acc d =>
    let idx := lo + d
    match acc[idx]? with
    | some (x, y, _) => acc.set idx (x, y, z)
    | none => acc) L


def f10glz_patchRangeConst {α : Type} (L : List α) (lo hi : ℕ) (v : α) : List α :=
  (List.range (hi - lo)).foldl (fun acc d => acc.set (lo + d) v) L


def f10glz_B_nat0 : List (ℕ × ℕ × ℕ) :=
  [(181, 244, 240), (215, 244, 240), (220, 240, 272), (209, 234, 272), (221, 217, 272), (239, 207, 272),
   (259, 204, 272), (279, 209, 272), (295, 222, 272), (305, 240, 272), (308, 261, 272), (302, 280, 272),
   (289, 296, 272), (271, 306, 272), (250, 308, 272), (231, 301, 272), (215, 288, 272), (206, 269, 272),
   (181, 266, 320), (181, 260, 230), (181, 257, 230), (181, 255, 320), (181, 252, 320)]


def f10glz_G_nat0 : List (ℕ × ℕ × ℕ) :=
  [(293, 252, 320), (346, 250, 320), (354, 253, 320), (355, 333, 320), (347, 336, 320), (218, 338, 320),
   (210, 321, 320), (210, 321, 240), (236, 290, 240), (274, 296, 320), (356, 250, 288), (342, 206, 320),
   (295, 182, 320), (295, 182, 240), (268, 221, 240), (287, 219, 320), (296, 212, 320), (304, 205, 320),
   (311, 201, 320), (329, 204, 320), (330, 221, 320), (330, 221, 234), (319, 212, 234), (294, 190, 234),
   (256, 180, 234), (218, 190, 234), (190, 218, 234), (180, 245, 234), (179, 258, 234), (183, 258, 234),
   (183, 254, 236), (178, 254, 236), (178, 245, 236), (188, 217, 236), (217, 188, 236), (256, 178, 236),
   (295, 188, 236), (320, 211, 236), (328, 216, 236), (328, 216, 320), (314, 205, 320), (306, 209, 320),
   (298, 215, 320), (289, 222, 320), (263, 225, 320), (263, 219, 240), (286, 178, 240), (348, 200, 320),
   (363, 272, 288), (271, 303, 320), (239, 292, 240), (220, 328, 240), (220, 328, 320), (344, 332, 320),
   (352, 259, 320), (337, 254, 320), (337, 254, 240), (297, 253, 240)]


def f10glz_B_nat1 : List (ℕ × ℕ × ℕ) :=
  f10glz_patchList f10glz_B_nat0 [(0, (181, 244, 272)), (1, (215, 244, 272)),
    (18, (181, 266, 272)), (21, (181, 255, 272)), (22, (181, 252, 272))]

def f10glz_B_nat2 : List (ℕ × ℕ × ℕ) :=
  f10glz_patchList f10glz_B_nat1 [(19, (181, 260, 272)), (20, (181, 257, 272))]

def f10glz_B_nat3 : List (ℕ × ℕ × ℕ) := List.replicate 23 (256, 256, 272)


def f10glz_G_nat1 : List (ℕ × ℕ × ℕ) :=
  f10glz_patchList f10glz_G_nat0 [(26, (171, 206, 234)), (27, (171, 245, 234)),
    (28, (171, 258, 234)), (29, (196, 258, 234)), (30, (196, 254, 236)),
    (31, (171, 254, 236)), (32, (171, 245, 236)), (33, (171, 206, 236))]

def f10glz_G_nat2 : List (ℕ × ℕ × ℕ) := f10glz_patchRangeZ f10glz_G_nat1 21 30 320

def f10glz_G_nat3 : List (ℕ × ℕ × ℕ) := f10glz_patchRangeConst f10glz_G_nat2 15 30 (256, 256, 320)

def f10glz_G_nat6 : List (ℕ × ℕ × ℕ) :=
  f10glz_patchList (f10glz_patchRangeConst f10glz_G_nat3 14 31 (256, 236, 236))
    [(52, (220, 341, 240)), (53, (344, 341, 240)), (54, (352, 259, 240)), (55, (341, 254, 240))]

def f10glz_G_nat7 : List (ℕ × ℕ × ℕ) := f10glz_patchRangeConst f10glz_G_nat6 50 58 (256, 276, 240)

def f10glz_G_nat9 : List (ℕ × ℕ × ℕ) :=
  f10glz_patchRangeConst (f10glz_patchRangeConst
    (f10glz_patchRangeConst f10glz_G_nat7 50 58 (256, 276, 320))
    14 31 (256, 166, 236)) 31 34 (171, 166, 236)

def f10glz_G_nat10 : List (ℕ × ℕ × ℕ) := f10glz_patchRangeZ f10glz_G_nat9 13 39 320

def f10glz_G_nat11 : List (ℕ × ℕ × ℕ) := f10glz_patchRangeConst f10glz_G_nat10 9 45 (256, 256, 320)

def f10glz_G_nat12 : List (ℕ × ℕ × ℕ) := f10glz_patchRangeConst f10glz_G_nat11 9 45 (256, 256, 240)


def f10glz_B_natSeq : ℕ → List (ℕ × ℕ × ℕ)
  | 0 => f10glz_B_nat0 | 1 => f10glz_B_nat1 | 2 => f10glz_B_nat1 | 3 => f10glz_B_nat2 | 4 => f10glz_B_nat2
  | 5 => f10glz_B_nat2 | 6 => f10glz_B_nat2 | 7 => f10glz_B_nat2 | 8 => f10glz_B_nat2 | 9 => f10glz_B_nat2
  | _ => f10glz_B_nat3


def f10glz_G_natSeq : ℕ → List (ℕ × ℕ × ℕ)
  | 0 => f10glz_G_nat0 | 1 => f10glz_G_nat1 | 2 => f10glz_G_nat2 | 3 => f10glz_G_nat3 | 4 => f10glz_G_nat6
  | 5 => f10glz_G_nat7 | 6 => f10glz_G_nat9 | 7 => f10glz_G_nat10 | 8 => f10glz_G_nat11 | 9 => f10glz_G_nat12
  | _ => f10glz_G_nat12


def f10glz_inBoxNat (p : ℕ × ℕ × ℕ) : Bool :=
  Nat.ble 128 p.1 && Nat.ble p.1 384 &&
  Nat.ble 128 p.2.1 && Nat.ble p.2.1 384 &&
  Nat.ble 128 p.2.2 && Nat.ble p.2.2 384


def f10glz_polyEdgePairs {α : Type} : List α → List (α × α)
  | [] => []
  | h :: t => List.zip (h :: t) (t ++ [h])


def f10glz_natSep4 (a0 a1 a2 a3 b0 b1 b2 b3 gap : ℕ) : Bool :=
  let maxA := max (max a0 a1) (max a2 a3)
  let minA := min (min a0 a1) (min a2 a3)
  let maxB := max (max b0 b1) (max b2 b3)
  let minB := min (min b0 b1) (min b2 b3)
  Nat.ble (maxA + gap) minB || Nat.ble (maxB + gap) minA


def f10glz_sepQuadQuad6Nat (p0 p1 p2 p3 q0 q1 q2 q3 : ℕ × ℕ × ℕ) : Bool :=
  f10glz_natSep4 p0.1 p1.1 p2.1 p3.1 q0.1 q1.1 q2.1 q3.1 1 ||
  f10glz_natSep4 p0.2.1 p1.2.1 p2.2.1 p3.2.1 q0.2.1 q1.2.1 q2.2.1 q3.2.1 1 ||
  f10glz_natSep4 p0.2.2 p1.2.2 p2.2.2 p3.2.2 q0.2.2 q1.2.2 q2.2.2 q3.2.2 1 ||
  f10glz_natSep4 (p0.1 + p0.2.1) (p1.1 + p1.2.1) (p2.1 + p2.2.1) (p3.1 + p3.2.1)
                 (q0.1 + q0.2.1) (q1.1 + q1.2.1) (q2.1 + q2.2.1) (q3.1 + q3.2.1) 2 ||
  f10glz_natSep4 (p0.1 + 512 - p0.2.1) (p1.1 + 512 - p1.2.1) (p2.1 + 512 - p2.2.1) (p3.1 + 512 - p3.2.1)
                 (q0.1 + 512 - q0.2.1) (q1.1 + 512 - q1.2.1) (q2.1 + 512 - q2.2.1) (q3.1 + 512 - q3.2.1) 2 ||
  f10glz_natSep4 (p0.1 + p0.2.1 + 512 - p0.2.2) (p1.1 + p1.2.1 + 512 - p1.2.2)
                 (p2.1 + p2.2.1 + 512 - p2.2.2) (p3.1 + p3.2.1 + 512 - p3.2.2)
                 (q0.1 + q0.2.1 + 512 - q0.2.2) (q1.1 + q1.2.1 + 512 - q1.2.2)
                 (q2.1 + q2.2.1 + 512 - q2.2.2) (q3.1 + q3.2.1 + 512 - q3.2.2) 2


def f10glz_sepStep6NatBool (Ba Bb Ga Gb : List (ℕ × ℕ × ℕ)) : Bool :=
  let eB := List.zip (f10glz_polyEdgePairs Ba) (f10glz_polyEdgePairs Bb)
  let eG := List.zip (f10glz_polyEdgePairs Ga) (f10glz_polyEdgePairs Gb)
  eB.all (fun eb => eG.all (fun eg =>
    f10glz_sepQuadQuad6Nat eb.1.1 eb.1.2 eb.2.1 eb.2.2 eg.1.1 eg.1.2 eg.2.1 eg.2.2))

abbrev BsPt3 : Type := ℤ × ℤ × ℤ


noncomputable def bsScaleToR3 (scale : ℝ) (q : BsPt3) : R3 :=
  BraidClosure.mkR3 ((q.1 : ℝ) / scale) ((q.2.1 : ℝ) / scale) ((q.2.2 : ℝ) / scale)


def bsScaleList (c : ℤ) (L : List BsPt3) : List BsPt3 :=
  L.map (fun q => (c * q.1, c * q.2.1, c * q.2.2))


def bsGreenQ256 : List BsPt3 := bsScaleList 4 frame6GreenQ64


def bsSubZ (a b : BsPt3) : BsPt3 := (a.1 - b.1, a.2.1 - b.2.1, a.2.2 - b.2.2)

def bsNegZ (a : BsPt3) : BsPt3 := (-a.1, -a.2.1, -a.2.2)

def bsDotZ (a b : BsPt3) : ℤ := a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2


def bsCrossZ (a b : BsPt3) : BsPt3 :=
  (a.2.1 * b.2.2 - a.2.2 * b.2.1,
   a.2.2 * b.1 - a.1 * b.2.2,
   a.1 * b.2.1 - a.2.1 * b.1)


def bsMaxDotZ (n : BsPt3) : List BsPt3 → Option ℤ
  | [] => none
  | [p] => some (bsDotZ n p)
  | p :: q :: ps => (bsMaxDotZ n (q :: ps)).map (max (bsDotZ n p))


def bsMinDotZ (n : BsPt3) : List BsPt3 → Option ℤ
  | [] => none
  | [q] => some (bsDotZ n q)
  | q :: r :: qs => (bsMinDotZ n (r :: qs)).map (min (bsDotZ n q))


def bsStrictSepDirZ (S T : List BsPt3) (n : BsPt3) : Bool :=
  match bsMaxDotZ n S, bsMinDotZ n T with
  | some mS, some mT => decide (mS < mT)
  | _, _ => false


def bsStrictSepSymZ (S T : List BsPt3) (n : BsPt3) : Bool :=
  bsStrictSepDirZ S T n || bsStrictSepDirZ T S n


def bsCovectorBank9 : List BsPt3 :=
  [(1, 0, 0), (0, 1, 0), (0, 0, 1),
   (2560, -32, 13957), (139, -58, -6), (2496, 9600, -13),
   (425, -1944, 432), (1, 0, 1), (0, 1, -1)]


def bsPolySepZ (S T : List BsPt3) : Bool :=
  bsCovectorBank9.any (bsStrictSepSymZ S T)


def bsTorus2DBank : List (ℤ × ℤ) :=
  [(-3, 2), (-1, 0), (-1, 2), (0, -1), (1, 0), (4, -1)]


def bsAvoidsTorusZ (scale : ℤ) (pts : List BsPt3) : Bool :=
  let z_lim : ℤ := scale / 16
  let r_in  : ℤ := (7 * scale) / 8
  let r_out : ℤ := (9 * scale) / 8
  if pts.all (fun p => decide (z_lim < p.2.2)) then true
  else if pts.all (fun p => decide (p.2.2 < -z_lim)) then true
  else if pts.all (fun p => decide (p.1 * p.1 + p.2.1 * p.2.1 < r_in * r_in)) then true
  else
    bsTorus2DBank.any (fun (nx, ny) =>
      let rhs2 := (r_out * r_out) * (nx * nx + ny * ny)
      pts.all (fun p =>
        let d := nx * p.1 + ny * p.2.1
        decide (0 < d) && decide (rhs2 < d * d)))


def bsAdjSegSepZ (p0 p1 p2 : BsPt3) : Bool :=
  let u := bsSubZ p0 p1
  let v := bsSubZ p2 p1
  let cands : List BsPt3 :=
    [bsSubZ p1 p0, bsSubZ p2 p0, bsCrossZ (bsCrossZ u v) v]
  cands.any (fun n =>
    decide (bsDotZ n p0 < bsDotZ n p1) &&
    decide (bsDotZ n p1 ≤ bsDotZ n p2))


def bsAdjTriSepZ (p_other v_sh v_b v_c : BsPt3) : Bool :=
  let e1 := bsSubZ v_b v_sh
  let e2 := bsSubZ v_c v_sh
  let nt := bsCrossZ e1 e2
  let cands : List BsPt3 :=
    [nt, bsNegZ nt,
     bsCrossZ nt e1, bsCrossZ e1 nt,
     bsCrossZ nt e2, bsCrossZ e2 nt,
     bsSubZ v_sh p_other]
  cands.any (fun n =>
    let ds := bsDotZ n v_sh
    decide (bsDotZ n p_other < ds) &&
    decide (ds ≤ bsDotZ n v_b) &&
    decide (ds ≤ bsDotZ n v_c))


def bsEdgesZ (V : List BsPt3) : List (List BsPt3) :=
  let n := V.length
  (List.range n).map (fun i => [V.getD i (0, 0, 0), V.getD ((i + 1) % n) (0, 0, 0)])


def bsEdgesIdxZ (V : List BsPt3) : List (ℕ × List BsPt3) :=
  let n := V.length
  (List.range n).map (fun i => (i, [V.getD i (0, 0, 0), V.getD ((i + 1) % n) (0, 0, 0)]))


def bsCornerTri20FromQ256 (V : List BsPt3) (m_step : ℤ) (k : ℕ) : List BsPt3 :=
  let n := V.length
  let vp := V.getD ((k + n - 1) % n) (0, 0, 0)
  let vc := V.getD k (0, 0, 0)
  let vn := V.getD ((k + 1) % n) (0, 0, 0)
  let vc20 : BsPt3 := (4096 * vc.1, 4096 * vc.2.1, 4096 * vc.2.2)
  let ak20 : BsPt3 :=
    (vc20.1 - m_step * (vc.1 - vp.1),
     vc20.2.1 - m_step * (vc.2.1 - vp.2.1),
     vc20.2.2 - m_step * (vc.2.2 - vp.2.2))
  let ck20 : BsPt3 :=
    (vc20.1 + m_step * (vn.1 - vc.1),
     vc20.2.1 + m_step * (vn.2.1 - vc.2.1),
     vc20.2.2 + m_step * (vn.2.2 - vc.2.2))
  [ak20, vc20, ck20]


def bsTruncSeg20FromQ256 (V : List BsPt3) (m_step : ℤ) (j : ℕ) : List BsPt3 :=
  let n := V.length
  let vj := V.getD j (0, 0, 0)
  let vn := V.getD ((j + 1) % n) (0, 0, 0)
  [(4096 * vj.1 + m_step * (vn.1 - vj.1),
    4096 * vj.2.1 + m_step * (vn.2.1 - vj.2.1),
    4096 * vj.2.2 + m_step * (vn.2.2 - vj.2.2)),
   (4096 * vn.1 - m_step * (vn.1 - vj.1),
    4096 * vn.2.1 - m_step * (vn.2.1 - vj.2.1),
    4096 * vn.2.2 - m_step * (vn.2.2 - vj.2.2))]


def bsG6Env20 : List (List BsPt3) :=
  bsEdgesZ (bsScaleList 4096 bsGreenQ256) ++
    (List.range 4).map (bsCornerTri20FromQ256 bsGreenQ256 12)


def bsCheckSimpleZ (V : List BsPt3) : Bool :=
  let n := V.length
  let eds := bsEdgesIdxZ V
  decide (3 ≤ n) &&
  (List.range n).all (fun i =>
    let p0 := V.getD i (0, 0, 0)
    let p1 := V.getD ((i + 1) % n) (0, 0, 0)
    let p2 := V.getD ((i + 2) % n) (0, 0, 0)
    !(p0 == p1) && bsAdjSegSepZ p0 p1 p2) &&
  eds.all (fun e1 => eds.all (fun e2 =>
    decide (e2.1 ≤ e1.1 + 1) || (decide (e1.1 = 0) && decide (e2.1 = n - 1)) ||
      bsPolySepZ e1.2 e2.2))


def bsCheckValidRoundingQ256 (V : List BsPt3) (m_step : ℤ) : Bool :=
  let n := V.length
  decide (3 ≤ n) && decide (0 < m_step) && decide (m_step ≤ 1024) &&
  let tris := (List.range n).map (fun k => (k, bsCornerTri20FromQ256 V m_step k))
  let segs := (List.range n).map (fun j => (j, bsTruncSeg20FromQ256 V m_step j))
  tris.all (fun t1 => tris.all (fun t2 =>
    decide (t2.1 ≤ t1.1) || bsPolySepZ t1.2 t2.2)) &&
  tris.all (fun tk => segs.all (fun sj =>
    decide (sj.1 = tk.1) || decide ((sj.1 + 1) % n = tk.1) || bsPolySepZ tk.2 sj.2))


def bsCheckAvoidEnvQ256 (V : List BsPt3) (m_step : ℤ) : Bool :=
  let n := V.length
  decide (3 ≤ n) && decide (0 < m_step) && decide (m_step ≤ 1024) &&
  let edges20 := bsEdgesZ (bsScaleList 4096 V)
  let tris20  := (List.range n).map (bsCornerTri20FromQ256 V m_step)
  edges20.all (fun e => bsAvoidsTorusZ 1048576 e && bsG6Env20.all (bsPolySepZ e)) &&
  tris20.all  (fun t => bsAvoidsTorusZ 1048576 t && bsG6Env20.all (bsPolySepZ t))


def bsCheckInteriorTriStepQ256 (V_short : List BsPt3) (ia : ℕ) (b_pt : BsPt3) : Bool :=
  let n := V_short.length
  let eds := bsEdgesIdxZ V_short
  decide (1 ≤ ia) && decide (ia + 3 ≤ n) &&
  let p_prev := V_short.getD (ia - 1) (0, 0, 0)
  let a_pt   := V_short.getD ia (0, 0, 0)
  let c_pt   := V_short.getD (ia + 1) (0, 0, 0)
  let p_next := V_short.getD (ia + 2) (0, 0, 0)
  let tri    := [a_pt, b_pt, c_pt]
  let tri20  := bsScaleList 4096 tri
  !(bsCrossZ (bsSubZ b_pt a_pt) (bsSubZ c_pt a_pt) == (0, 0, 0)) &&
  bsAdjTriSepZ p_prev a_pt b_pt c_pt &&
  bsAdjTriSepZ p_next c_pt a_pt b_pt &&
  eds.all (fun ej =>
    decide (ej.1 = ia - 1) || decide (ej.1 = ia) || decide (ej.1 = ia + 1) ||
      bsPolySepZ ej.2 tri) &&
  bsG6Env20.all (bsPolySepZ tri20) &&
  bsAvoidsTorusZ 256 tri


def bsMoves42 : List (Bool × ℕ × BsPt3) :=
  [(false, 69, (192, 17, 84)),   (false, 68, (192, 1, 12)),
   (false, 67, (192, 20, 12)),   (false, 67, (192, 20, 84)),
   (false, 66, (177, 73, 12)),   (false, 66, (177, 73, 84)),
   (false, 65, (136, 136, 12)),  (false, 65, (136, 136, 84)),
   (false, 64, (73, 177, 12)),   (false, 64, (73, 177, 84)),
   (false, 63, (0, 192, 12)),    (false, 63, (0, 192, 84)),
   (false, 62, (-73, 177, 12)),  (false, 62, (-73, 177, 84)),
   (false, 61, (-136, 136, 12)), (false, 61, (-136, 136, 84)),
   (false, 60, (-177, 73, 12)),  (false, 60, (-177, 73, 84)),
   (false, 59, (-192, 0, 12)),   (false, 59, (-192, 0, 84)),
   (false, 58, (-177, -73, 12)), (false, 58, (-177, -73, 84)),
   (false, 57, (-136, -136, 12)),(false, 57, (-136, -136, 84)),
   (false, 56, (-73, -177, 12)), (false, 56, (-73, -177, 84)),
   (false, 55, (0, -192, 12)),   (false, 55, (0, -192, 84)),
   (false, 54, (73, -177, 12)),  (false, 54, (73, -177, 84)),
   (false, 53, (136, -136, 12)), (false, 53, (136, -136, 84)),
   (false, 50, (192, 15, 84)),   (false, 50, (192, -1, 12)),
   (false, 50, (192, -32, 12)),  (false, 49, (192, 12, 84)),
   (true,  48, (240, 8, 136)),   (false, 47, (344, 12, 136)),
   (true,  48, (241, 8, 120)),   (false, 49, (193, 12, 136)),
   (false, 49, (192, -32, 84)),  (false, 49, (344, -32, 120))]


def bsApplyOneMoveQ256 (V : List BsPt3) (isExp : Bool) (ia : ℕ) (b_pt : BsPt3) :
    Option (List BsPt3) :=
  if isExp then
    if bsCheckInteriorTriStepQ256 V ia b_pt then
      some (V.take (ia + 1) ++ [b_pt] ++ V.drop (ia + 1))
    else none
  else
    if decide (1 ≤ ia) && decide (ia + 4 ≤ V.length) &&
       (V.getD (ia + 1) (0, 0, 0) == b_pt) then
      let V_short := V.take (ia + 1) ++ V.drop (ia + 2)
      if bsCheckInteriorTriStepQ256 V_short ia b_pt then some V_short else none
    else none


def bsReplayStepsQ256 (V : List BsPt3) : List (Bool × ℕ × BsPt3) → Option (List BsPt3)
  | [] => some V
  | (isExp, ia, b_pt) :: rest =>
      match bsApplyOneMoveQ256 V isExp ia b_pt with
      | some V' => bsReplayStepsQ256 V' rest
      | none => none


def bsReplayPeelFullQ256 (V_start V_end : List BsPt3) (moves : List (Bool × ℕ × BsPt3)) : Bool :=
  let edges20 := bsEdgesZ (bsScaleList 4096 V_start)
  bsCheckSimpleZ V_start &&
  edges20.all (fun e => bsAvoidsTorusZ 1048576 e && bsG6Env20.all (bsPolySepZ e)) &&
  (bsReplayStepsQ256 V_start moves == some V_end)


noncomputable def bsAvoidEnvG6 : Set R3 :=
  (rbgTorus3 ∪ plEdgeUnion frame6GreenVerts) ∪
    ⋃ k : Fin frame6GreenVerts.length, cornerTri frame6GreenVerts (3 / 1024 : ℝ) k

noncomputable def s2RndEps : ℝ := 1 / 1024


noncomputable def s2RndQ : ℝ := Real.pi / 512


noncomputable def s2RndReflectY (p : R3) : R3 :=
  BraidClosure.mkR3 (p 0) (-p 1) (p 2)


noncomputable def s2RndMN2 : ℝ :=
  (1 + 2 * s2RndEps) / (Real.pi / 8)


noncomputable def s2RndMNeck : ℝ := 1 / 32


noncomputable def s2RndGSh (r_tube u : ℝ) : ℝ :=
  let δ₁ := slide2Delta1 r_tube
  let C₁ := (2 * Real.pi - 3 * δ₁) / (9 * Real.pi / 32 : ℝ)
  (31 / (2 * Real.pi)) *
    ((2 / Real.pi) * δ₁ + C₁ * (slide2SigmaBump u + slide2SigmaBump (u - 2 * Real.pi)))


noncomputable def s2RndS47At (r_tube θ : ℝ) : ℝ :=
  (31 / (2 * Real.pi)) * slide2SigmaAux (slide2Delta1 r_tube) θ - 1


noncomputable def s2RndJr1 (r_tube : ℝ) : ℝ :=
  intervalIntegral
    (fun u => (1 - symmStep ((u - 194 * s2RndQ) / s2RndQ)) * s2RndGSh r_tube u)
    (194 * s2RndQ) (195 * s2RndQ) MeasureTheory.volume


noncomputable def s2RndMN1 (r_tube : ℝ) : ℝ :=
  ((29 - s2RndEps) - s2RndS47At r_tube (194 * s2RndQ) -
    s2RndJr1 r_tube - (1 / 2) * s2RndQ * s2RndMN2) / (157 * s2RndQ)


noncomputable def s2RndCLoop (r_tube : ℝ) : ℝ :=
  let nc := (1 / 2) * s2RndQ * s2RndMN2 + 127 * s2RndQ * s2RndMNeck
  ((8 - s2RndEps) - nc) / (Real.pi - (575 / 512 : ℝ) * r_tube)


noncomputable def s2RndGLoop (r_tube u : ℝ) : ℝ :=
  let C₂ := (2 * Real.pi - 3 * r_tube) / (9 * Real.pi / 32 : ℝ)
  s2RndCLoop r_tube * ((2 / Real.pi) * r_tube + C₂ * slide2SigmaBump (u - Real.pi))


noncomputable def s2RndSlopeFund (r_tube u : ℝ) : ℝ :=
  let r₁ := symmStep ((u - 194 * s2RndQ) / s2RndQ)
  let tr₁ := symmStep ((u - 1085 * s2RndQ) / s2RndQ)
  let r₂ := symmStep ((u - 351 * s2RndQ) / s2RndQ)
  let tr₂ := symmStep ((u - 928 * s2RndQ) / s2RndQ)
  let r₃ := symmStep ((u - 416 * s2RndQ) / s2RndQ)
  let tr₃ := symmStep ((u - 863 * s2RndQ) / s2RndQ)
  let r₄ := symmStep ((u - 543 * s2RndQ) / s2RndQ)
  let tr₄ := symmStep ((u - 736 * s2RndQ) / s2RndQ)
  ((1 - r₁) + tr₁) * s2RndGSh r_tube u +
    ((r₁ - r₂) + (tr₂ - tr₁)) * s2RndMN1 r_tube +
    ((r₂ - r₃) + (tr₃ - tr₂)) * s2RndMN2 +
    ((r₃ - r₄) + (tr₄ - tr₃)) * s2RndMNeck +
    (r₄ - tr₄) * s2RndGLoop r_tube u


noncomputable def s2RndSlopePer (r_tube θ : ℝ) : ℝ :=
  s2RndSlopeFund r_tube
    (θ - 2 * Real.pi * (Int.floor ((θ - Real.pi / 4) / (2 * Real.pi)) : ℝ))


noncomputable def s2RndS47 (r_tube θ : ℝ) : ℝ :=
  29 / 2 + intervalIntegral (s2RndSlopePer r_tube) (Real.pi / 4) θ MeasureTheory.volume


noncomputable def s2RndAlpha (r_tube θ : ℝ) : ℝ :=
  (2 * Real.pi / 47) * s2RndS47 r_tube θ


noncomputable def s2RndFamily (r_tube : ℝ) (K_std B_rot : Knot) (t θ : ℝ) : R3 :=
  (1 - symmStep t) • K_std.curve θ + (symmStep t) • B_rot.curve (s2RndAlpha r_tube θ)


def s2RndReparamSpec (r_tube : ℝ) : Prop :=
  ((∀ u : ℝ, smoothAbs s2RndEps (-u) = smoothAbs s2RndEps u) ∧
   (∀ u : ℝ, s2RndEps ≤ u → smoothAbs s2RndEps u = u) ∧
   (∀ u : ℝ, |u| ≤ smoothAbs s2RndEps u) ∧
   (∀ u : ℝ, |u| ≤ s2RndEps → smoothAbs s2RndEps u ≤ s2RndEps) ∧
   (∀ u : ℝ, HasDerivAt (smoothAbs s2RndEps)
     (2 * symmStep ((u + s2RndEps) / (2 * s2RndEps)) - 1) u)) ∧
  (ContDiff ℝ (⊤ : ℕ∞) slide2ChiInt ∧
   ContDiff ℝ (⊤ : ℕ∞) slide2UStd ∧
   (∀ x : ℝ, slide2ChiInt (1 - x) = 1 - slide2ChiInt x) ∧
   (∀ x : ℝ, x ≤ 0 → slide2ChiInt x = 0) ∧
   (∀ x : ℝ, 1 ≤ x → slide2ChiInt x = 1) ∧
   (∀ x : ℝ, 0 ≤ slide2ChiInt x ∧ slide2ChiInt x ≤ 1) ∧
   (∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < deriv slide2ChiInt x) ∧
   (∀ x : ℝ, 0 ≤ deriv slide2ChiInt x ∧ deriv slide2ChiInt x ≤ 4 / 3) ∧
   deriv slide2ChiInt 1 = 0 ∧
   (∀ s : ℝ, slide2UStd (-s) = slide2UStd s ∧ slide2VStd (-s) = -slide2VStd s) ∧
   slide2VStd (-1 / 4) = -1 / 2 ∧
   slide2VStd (1 / 4) = 1 / 2 ∧
   (∀ s ∈ Set.Icc (-1 : ℝ) (-1 / 2),
     slide2VStd s = -3 / 4 ∧ slide2UStd s = -1 / 2 + (1 / 2) * s) ∧
   (∀ s ∈ Set.Icc (1 / 2 : ℝ) 1,
     slide2VStd s = 3 / 4 ∧ slide2UStd s = -1 / 2 - (1 / 2) * s) ∧
   (∀ s ∈ Set.Icc (-1 : ℝ) 1, -1 ≤ slide2UStd s ∧ slide2UStd s ≤ -5 / 8) ∧
   (∀ s ∈ Set.Icc (-1 : ℝ) (-1 / 4),
     -3 / 4 ≤ slide2VStd s ∧ slide2VStd s ≤ -1 / 2 ∧
     1 / 4 ≤ deriv slide2UStd s ∧ 0 ≤ deriv slide2VStd s ∧ deriv slide2VStd s ≤ 2) ∧
   (∀ s ∈ Set.Ioo (-1 / 4 : ℝ) (1 / 4),
     -1 / 2 < slide2VStd s ∧ slide2VStd s < 1 / 2 ∧ 0 < deriv slide2VStd s) ∧
   (∀ s ∈ Set.Icc (1 / 4 : ℝ) 1,
     1 / 2 ≤ slide2VStd s ∧ slide2VStd s ≤ 3 / 4 ∧
     deriv slide2UStd s ≤ -1 / 4 ∧ 0 ≤ deriv slide2VStd s ∧ deriv slide2VStd s ≤ 2)) ∧
  (ContDiff ℝ (⊤ : ℕ∞) (slide2SigmaAux (slide2Delta1 r_tube)) ∧
   ContDiff ℝ (⊤ : ℕ∞) (slide2SigmaAux r_tube) ∧
   (∀ δ : ℝ, 0 < δ → δ ≤ 1 / 256 →
     slide2SigmaAux δ 0 = δ ∧
     slide2SigmaAux δ (Real.pi / 4) = Real.pi ∧
     (∀ u : ℝ, slide2SigmaAux δ (Real.pi / 2 - u) = 2 * Real.pi - slide2SigmaAux δ u) ∧
     (∀ u ∈ Set.Icc (0 : ℝ) (Real.pi / 16),
       slide2SigmaAux δ u = δ + (2 / Real.pi) * δ * u) ∧
     (∀ u ∈ Set.Icc (7 * Real.pi / 16) (Real.pi / 2),
       slide2SigmaAux δ u = 2 * Real.pi - δ + (2 / Real.pi) * δ * (u - Real.pi / 2)) ∧
     (∀ u ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
       δ ≤ slide2SigmaAux δ u ∧ slide2SigmaAux δ u ≤ 2 * Real.pi - δ ∧
       (2 / Real.pi) * δ ≤ deriv (slide2SigmaAux δ) u))) ∧
  (ContDiff ℝ (⊤ : ℕ∞) (s2RndS47 r_tube) ∧
   (∀ θ : ℝ, s2RndSlopePer r_tube θ = deriv (s2RndS47 r_tube) θ ∧
     0 < deriv (s2RndS47 r_tube) θ) ∧
   (∀ θ : ℝ, s2RndS47 r_tube (θ + 2 * Real.pi) = s2RndS47 r_tube θ + 47) ∧
   (∀ θ : ℝ, s2RndS47 r_tube (5 * Real.pi / 2 - θ) = 76 - s2RndS47 r_tube θ) ∧
   (∀ θ ∈ Set.Icc (62 * s2RndQ) (194 * s2RndQ),
     s2RndS47 r_tube θ = s2RndS47At r_tube θ) ∧
   28 + 2 * s2RndEps < s2RndS47At r_tube (193 * s2RndQ) ∧
   s2RndS47At r_tube (194 * s2RndQ) < 29 - s2RndEps ∧
   s2RndS47 r_tube (11 * Real.pi / 16) = 29 - s2RndEps ∧
   s2RndS47 r_tube (13 * Real.pi / 16) = 30 + s2RndEps ∧
   s2RndS47 r_tube (5 * Real.pi / 4) = 38 ∧
   (∀ θ ∈ Set.Icc (13 * Real.pi / 16) (7 * Real.pi / 8),
     s2RndMNeck ≤ deriv (s2RndS47 r_tube) θ) ∧
   s2RndS47 r_tube (17 * Real.pi / 16) ∈ Set.Ioo (30033 / 1000 : ℝ) (30034 / 1000 : ℝ) ∧
   s2RndCLoop r_tube ∈ Set.Ioo (25358 / 10000 : ℝ) (25363 / 10000 : ℝ) ∧
   (∀ θ ∈ Set.Icc (17 * Real.pi / 16) (5 * Real.pi / 4),
     s2RndS47 r_tube θ =
       38 + s2RndCLoop r_tube * (slide2SigmaAux r_tube (θ - Real.pi) - Real.pi)))

def b6StepZ3Fast (V : List (ℤ × ℤ × ℤ)) (mv : B6Z3Move) : Option (List (ℤ × ℤ × ℤ)) :=
  match mv with
  | .expand ia B =>
      let n := V.length
      if Nat.ble 3 n && Nat.blt ia n then
        if b6ValidTri11Z3 (V.drop ia ++ V.take ia) B then
          some (V.take (ia + 1) ++ [B] ++ V.drop (ia + 1))
        else none
      else none
  | .contract idx =>
      let n := V.length
      if Nat.ble 4 n && Nat.blt idx n then
        let B := V.getD idx (0, 0, 0)
        let V_small := V.take idx ++ V.drop (idx + 1)
        let m := n - 1
        let rot := if Nat.beq idx 0 then m - 1 else idx - 1
        if b6ValidTri11Z3 (V_small.drop rot ++ V_small.take rot) B then
          some V_small
        else none
      else none

