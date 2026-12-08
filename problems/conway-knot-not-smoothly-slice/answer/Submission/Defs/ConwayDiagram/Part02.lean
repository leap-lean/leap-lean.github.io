import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part01

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

def ValidWallFanFamily (K₁ : CombMan3)
    (DVerts : Finset (Fin K₁.n))
    (qPos : Fin K₁.n → ℝ × ℝ)
    (dTris : List (Fin K₁.n × Fin K₁.n × Fin K₁.n))
    (g₁ : ℝ × ℝ → (Fin K₁.n → ℝ))
    (sideOfTet : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Bool)
    (dStarVerts : Fin K₁.n → List (Fin K₁.n))
    (wallTris : Fin K₁.n → Bool → List (R3 × R3 × R3))
    (Ψ_wall : Fin K₁.n → Bool → R3 → (Fin K₁.n → ℝ))
    (rimSegs : Fin K₁.n → Bool →
      List ((ℝ × ℝ) × (ℝ × ℝ) × Finset (Fin K₁.n) × Finset (Fin K₁.n))) : Prop :=
  ∀ u ∈ DVerts, ∀ b : Bool,
    let O_u : R3 := BraidClosure.mkR3 (qPos u).1 (qPos u).2 0
    let z_b : ℝ := if b then 1 else -1
    dualWall3D qPos dTris u b = (⋃ F ∈ wallTris u b, surfTriHull F) ∧
    (∀ F ∈ wallTris u b, 0 < tetDet (O_u, F.1, F.2.1, F.2.2) ∧
      ∀ x ∈ interior (polyCellSet (tetCell (O_u, F.1, F.2.1, F.2.2))),
        ∃ τ ∈ dTris, u ∈ dTriFinset τ ∧ ∃ v ∈ dTriFinset τ \ {u},
          ∃ μ₀ μ₁ μ₂ : ℝ, 0 ≤ μ₀ ∧ 0 ≤ μ₁ ∧ 0 ≤ μ₂ ∧ μ₀ + μ₁ + μ₂ = 1 ∧
            (x 0, x 1) = μ₀ • qPos u + μ₁ • ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v) +
              μ₂ • dTriCentroid2D qPos τ ∧
            |x 2| < μ₁ + μ₂) ∧
    (∀ i j : Fin (wallTris u b).length, i ≠ j →
      let F₁ := (wallTris u b)[i.val]'i.isLt
      let F₂ := (wallTris u b)[j.val]'j.isLt
      Disjoint (interior (polyCellSet (tetCell (O_u, F₁.1, F₁.2.1, F₁.2.2))))
               (interior (polyCellSet (tetCell (O_u, F₂.1, F₂.2.1, F₂.2.2))))) ∧
    ContinuousOn (Ψ_wall u b) (dualWall3D qPos dTris u b) ∧
    Set.InjOn (Ψ_wall u b) (dualWall3D qPos dTris u b) ∧
    (∀ F ∈ wallTris u b,
      (∃ A : R3 →ᵃ[ℝ] (Fin K₁.n → ℝ), Set.EqOn (Ψ_wall u b) A (surfTriHull F)) ∧
      (∃ (v : Fin K₁.n) (s₂ : Finset (Fin K₁.n))
          (t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
        v ∈ DVerts ∧ v ≠ u ∧ t₁ ∈ K₁.tets ∧ sideOfTet t₁ = b ∧
        ({u, v} : Finset (Fin K₁.n)) ⊂ s₂ ∧ s₂ ⊂ tetFinset t₁ ∧
        Ψ_wall u b '' (surfTriHull F) ⊆
          convexHull ℝ ({simpBarycenter K₁.n {u, v}, simpBarycenter K₁.n s₂,
            simpBarycenter K₁.n (tetFinset t₁)} : Set (Fin K₁.n → ℝ)))) ∧
    (∀ p ∈ dualGammaInt2D qPos dTris u, Ψ_wall u b (BraidClosure.mkR3 p.1 p.2 0) = g₁ p) ∧
    (∀ y ∈ dualWall3D qPos dTris u b, y 2 ≠ 0 → ∃ w ∉ DVerts, 0 < Ψ_wall u b y w) ∧
    (∀ v ∈ DVerts, v ≠ u →
      (∀ y ∈ dualWall3D qPos dTris u b,
        Ψ_wall u b y ∈ dualStarCarrier3D K₁ v →
          (y 0, y 1) ∈ dualGammaInt2D qPos dTris u ∩ dualGammaInt2D qPos dTris v) ∧
      (∀ y ∈ dualWall3D qPos dTris u b ∩ dualWall3D qPos dTris v b,
        Ψ_wall u b y = Ψ_wall v b y)) ∧
    (∀ y ∈ dualWall3D qPos dTris u b,
      Ψ_wall u b y ∈ K₁.bdryCarrier ↔ max (|y 0|) (|y 1|) = 1) ∧
    (rimSegs u b ≠ [] ∧
     dualGammaInt2D qPos dTris u = (⋃ seg ∈ rimSegs u b, segment ℝ seg.1 seg.2.1) ∧
     dualStar2D qPos dTris u = (⋃ seg ∈ rimSegs u b, triHull2D (qPos u, seg.1, seg.2.1)) ∧
     (∀ seg ∈ rimSegs u b, 0 < det2D (seg.1 - qPos u) (seg.2.1 - qPos u)) ∧
     (∀ k : ℕ, ∀ hk : k + 1 < (rimSegs u b).length,
       ((rimSegs u b)[k]'(by omega)).2.1 = ((rimSegs u b)[k + 1]'hk).1 ∧
       ((rimSegs u b)[k]'(by omega)).2.2.2 = ((rimSegs u b)[k + 1]'hk).2.2.1) ∧
     (max (|(qPos u).1|) (|(qPos u).2|) < 1 →
       3 ≤ (rimSegs u b).length ∧
       ((rimSegs u b).map (fun s => s.2.2.1)).Nodup ∧
       IsPosOrientedSimplePoly2D ((rimSegs u b).map (fun s => s.1)) ∧
       ∀ hne : 0 < (rimSegs u b).length,
         ((rimSegs u b)[(rimSegs u b).length - 1]'(by omega)).2.1 = ((rimSegs u b)[0]'hne).1 ∧
         ((rimSegs u b)[(rimSegs u b).length - 1]'(by omega)).2.2.2 = ((rimSegs u b)[0]'hne).2.2.1) ∧
     (max (|(qPos u).1|) (|(qPos u).2|) = 1 →
       ∀ hne : 0 < (rimSegs u b).length,
         let p_first := ((rimSegs u b)[0]'hne).1
         let p_last := ((rimSegs u b)[(rimSegs u b).length - 1]'(by omega)).2.1
         let s_first := ((rimSegs u b)[0]'hne).2.2.1
         let s_last := ((rimSegs u b)[(rimSegs u b).length - 1]'(by omega)).2.2.2
         let zs := dStarVerts u
         (((rimSegs u b).map (fun s => s.2.2.1)) ++ [s_last]).Nodup ∧
         IsPosOrientedSimplePoly2D ([qPos u] ++ (rimSegs u b).map (fun s => s.1) ++ [p_last]) ∧
         ∀ hzs : 2 ≤ zs.length,
           p_first = (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos (zs[0]'(by omega)) ∧
           p_last = (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos (zs[zs.length - 1]'(by omega)) ∧
           K₁.isBdryFace s_first ∧ ({u, zs[0]'(by omega)} : Finset (Fin K₁.n)) ⊆ s_first ∧
           K₁.isBdryFace s_last ∧ ({u, zs[zs.length - 1]'(by omega)} : Finset (Fin K₁.n)) ⊆ s_last) ∧
     (∀ t₁ ∈ K₁.tets, sideOfTet t₁ = b → u ∈ tetFinset t₁ →
       ∀ v ∈ tetFinset t₁, v ∈ DVerts → v ≠ u →
       ∀ w ∈ tetFinset t₁, w ∉ DVerts →
         ∃! k : Fin (rimSegs u b).length,
           let seg := (rimSegs u b)[k.val]'k.isLt
           (seg.2.2.1 = {u, v, w} ∧ seg.2.2.2 = tetFinset t₁) ∨
           (seg.2.2.1 = tetFinset t₁ ∧ seg.2.2.2 = {u, v, w})) ∧
     (∀ seg ∈ rimSegs u b,
       let p_a := seg.1
       let p_b := seg.2.1
       let s_a := seg.2.2.1
       let s_b := seg.2.2.2
       p_a ≠ p_b ∧
       ((s_a.card = 3 ∧ s_b.card = 4 ∧ s_a ⊂ s_b) ∨ (s_a.card = 4 ∧ s_b.card = 3 ∧ s_b ⊂ s_a)) ∧
       (∃ t₁ ∈ K₁.tets, sideOfTet t₁ = b ∧ u ∈ tetFinset t₁ ∧
         (s_a = tetFinset t₁ ∨ s_b = tetFinset t₁) ∧
         (∃ w ∈ s_a ∩ s_b, w ∉ DVerts) ∧ (∃ v ∈ s_a ∩ s_b, v ∈ DVerts ∧ v ≠ u)) ∧
       ∀ α ∈ Set.Icc (0 : ℝ) 1,
         let p := (1 - α) • p_a + α • p_b
         Ψ_wall u b (BraidClosure.mkR3 p.1 p.2 z_b) =
           (1 - α) • simpBarycenter K₁.n s_a + α • simpBarycenter K₁.n s_b))


def ValidLidCapFamily (K₁ : CombMan3)
    (DVerts : Finset (Fin K₁.n))
    (qPos : Fin K₁.n → ℝ × ℝ)
    (dTris : List (Fin K₁.n × Fin K₁.n × Fin K₁.n))
    (sideOfTet : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Bool)
    (Ψ_wall : Fin K₁.n → Bool → R3 → (Fin K₁.n → ℝ))
    (lidTris : Fin K₁.n → Bool → List (R3 × R3 × R3))
    (Ψ_lid : Fin K₁.n → Bool → R3 → (Fin K₁.n → ℝ)) : Prop :=
  ∀ u ∈ DVerts, ∀ b : Bool,
    let O_u : R3 := BraidClosure.mkR3 (qPos u).1 (qPos u).2 0
    let z_b : ℝ := if b then 1 else -1
    dualLid3D qPos dTris u b = (⋃ F ∈ lidTris u b, surfTriHull F) ∧
    (∀ F ∈ lidTris u b, 0 < tetDet (O_u, F.1, F.2.1, F.2.2) ∧
      ∀ x ∈ interior (polyCellSet (tetCell (O_u, F.1, F.2.1, F.2.2))),
        ∀ τ ∈ dTris, u ∈ dTriFinset τ → ∀ v ∈ dTriFinset τ \ {u},
          ∀ μ₀ μ₁ μ₂ : ℝ, 0 ≤ μ₀ → 0 ≤ μ₁ → 0 ≤ μ₂ → μ₀ + μ₁ + μ₂ = 1 →
            (x 0, x 1) = μ₀ • qPos u + μ₁ • ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v) +
              μ₂ • dTriCentroid2D qPos τ →
            μ₁ + μ₂ < |x 2|) ∧
    (∀ i j : Fin (lidTris u b).length, i ≠ j →
      let F₁ := (lidTris u b)[i.val]'i.isLt
      let F₂ := (lidTris u b)[j.val]'j.isLt
      Disjoint (interior (polyCellSet (tetCell (O_u, F₁.1, F₁.2.1, F₁.2.2))))
               (interior (polyCellSet (tetCell (O_u, F₂.1, F₂.2.1, F₂.2.2))))) ∧
    ContinuousOn (Ψ_lid u b) (dualLid3D qPos dTris u b) ∧
    Set.InjOn (Ψ_lid u b) (dualLid3D qPos dTris u b) ∧
    (∀ F ∈ lidTris u b,
      (∃ A : R3 →ᵃ[ℝ] (Fin K₁.n → ℝ), Set.EqOn (Ψ_lid u b) A (surfTriHull F)) ∧
      (∃ (w : Fin K₁.n) (s₂ : Finset (Fin K₁.n))
          (t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
        w ∉ DVerts ∧ w ≠ u ∧ t₁ ∈ K₁.tets ∧ sideOfTet t₁ = b ∧
        ({u, w} : Finset (Fin K₁.n)) ⊂ s₂ ∧ s₂ ⊂ tetFinset t₁ ∧
        Ψ_lid u b '' (surfTriHull F) ⊆
          convexHull ℝ ({simpBarycenter K₁.n {u, w}, simpBarycenter K₁.n s₂,
            simpBarycenter K₁.n (tetFinset t₁)} : Set (Fin K₁.n → ℝ)))) ∧
    (∀ p ∈ dualGammaInt2D qPos dTris u,
      Ψ_lid u b (BraidClosure.mkR3 p.1 p.2 z_b) = Ψ_wall u b (BraidClosure.mkR3 p.1 p.2 z_b)) ∧
    (∀ y ∈ dualLid3D qPos dTris u b, ∀ y_w ∈ dualWall3D qPos dTris u b,
      Ψ_lid u b y = Ψ_wall u b y_w → (y 0, y 1) ∈ dualGammaInt2D qPos dTris u ∧ y_w = y) ∧
    (∀ v ∈ DVerts, v ≠ u → ∀ y ∈ dualLid3D qPos dTris u b,
      Ψ_lid u b y ∈ dualStarCarrier3D K₁ v →
        (y 0, y 1) ∈ dualGammaInt2D qPos dTris u ∩ dualGammaInt2D qPos dTris v) ∧
    (∀ y ∈ dualLid3D qPos dTris u b,
      Ψ_lid u b y ∈ K₁.bdryCarrier ↔ max (|y 0|) (|y 1|) = 1)

def cycleDirEdges (C : List R3) : List (R3 × R3) :=
  (List.finRange C.length).map fun i =>
    (C[i.val]'i.isLt,
     C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))


def IsBdryCycleDecomposition (K : List AnnTri3) (C₀ C₁ : List R3) : Prop :=
  3 ≤ C₀.length ∧
  3 ≤ C₁.length ∧
  C₀.Nodup ∧
  C₁.Nodup ∧
  (∀ x ∈ C₀, x ∉ C₁) ∧
  (annBdryEdges K).Perm (cycleDirEdges C₀ ++ cycleDirEdges C₁)


abbrev CombTri (nV : ℕ) : Type := Fin nV × Fin nV × Fin nV


def combDirEdges {nV : ℕ} (tris : List (CombTri nV)) : List (Fin nV × Fin nV) :=
  tris.flatMap fun t => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]


def combLinkArrows {nV : ℕ} (tris : List (CombTri nV)) (v : Fin nV) : List (Fin nV × Fin nV) :=
  tris.filterMap fun t =>
    if v = t.1 then some (t.2.1, t.2.2)
    else if v = t.2.1 then some (t.2.2, t.1)
    else if v = t.2.2 then some (t.1, t.2.1)
    else none


def IsClosedOriSurf2 (nV : ℕ) (tris : List (CombTri nV)) : Prop :=
  0 < nV ∧
  tris ≠ [] ∧
  tris.Nodup ∧
  (∀ t ∈ tris, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1) ∧
  (combDirEdges tris).Nodup ∧
  (∀ e ∈ combDirEdges tris, (e.2, e.1) ∈ combDirEdges tris) ∧
  (∀ v : Fin nV, ∃ us : List (Fin nV), us.Nodup ∧ v ∉ us ∧ 3 ≤ us.length ∧
    (combLinkArrows tris v).Perm ((List.finRange us.length).map fun i =>
      (us[i.val]'i.isLt,
       us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))))) ∧
  (∀ u w : Fin nV,
    Relation.ReflTransGen
      (fun x y => (x, y) ∈ combDirEdges tris ∨ (y, x) ∈ combDirEdges tris) u w)


def combUndirEdges (nV : ℕ) (tris : List (CombTri nV)) : Finset (Fin nV × Fin nV) :=
  ((combDirEdges tris).toFinset).filter fun e => e.1 < e.2


def combEvalSkew {nV : ℕ} {tris : List (CombTri nV)}
    (α : ↥(combUndirEdges nV tris) → ℚ) (x y : Fin nV) : ℚ :=
  if hxy : (x, y) ∈ combUndirEdges nV tris then α ⟨(x, y), hxy⟩
  else if hyx : (y, x) ∈ combUndirEdges nV tris then -α ⟨(y, x), hyx⟩
  else 0


def combD0 (nV : ℕ) (tris : List (CombTri nV)) :
    (Fin nV → ℚ) →ₗ[ℚ] (↥(combUndirEdges nV tris) → ℚ) where
  toFun f e := f e.val.2 - f e.val.1
  map_add' f g := by ext e; simp; ring
  map_smul' c f := by ext e; simp; ring


def combD1 (nV : ℕ) (tris : List (CombTri nV)) :
    (↥(combUndirEdges nV tris) → ℚ) →ₗ[ℚ] (Fin tris.length → ℚ) where
  toFun α i :=
    let t := tris[i.val]'i.isLt
    combEvalSkew α t.1 t.2.1 + combEvalSkew α t.2.1 t.2.2 + combEvalSkew α t.2.2 t.1
  map_add' α β := by
    ext i
    simp only [Pi.add_apply]
    have hskew : ∀ x y : Fin nV,
        combEvalSkew (α + β) x y = combEvalSkew α x y + combEvalSkew β x y := by
      intro x y
      unfold combEvalSkew
      split_ifs <;> simp [Pi.add_apply]
      ring
    rw [hskew, hskew, hskew]; ring
  map_smul' c α := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have hskew : ∀ x y : Fin nV,
        combEvalSkew (c • α) x y = c * combEvalSkew α x y := by
      intro x y
      unfold combEvalSkew
      split_ifs <;> simp [Pi.smul_apply, smul_eq_mul]
    rw [hskew, hskew, hskew]; ring


def combPartial1 (nV : ℕ) (tris : List (CombTri nV)) :
    (↥(combUndirEdges nV tris) → ℚ) →ₗ[ℚ] (Fin nV → ℚ) where
  toFun z v :=
    (∑ e : ↥(combUndirEdges nV tris), if e.val.2 = v then z e else 0) -
    (∑ e : ↥(combUndirEdges nV tris), if e.val.1 = v then z e else 0)
  map_add' z₁ z₂ := by
    ext v; simp only [Pi.add_apply, ite_add_zero, Finset.sum_add_distrib]; ring
  map_smul' c z := by
    ext v
    dsimp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
    simp only [mul_ite, mul_zero]

noncomputable def gradCoord1 (L : R3 →ₗ[ℝ] R3) : R3 :=
  BraidClosure.mkR3
    ((L (BraidClosure.mkR3 1 0 0)) 1)
    ((L (BraidClosure.mkR3 0 1 0)) 1)
    ((L (BraidClosure.mkR3 0 0 1)) 1)


def starsTriList (stars : List (List Bool × R3 × List R3)) : List AnnTri3 :=
  stars.flatMap fun s => pullbackStarTris s.2.1 s.2.2


def IsActiveArrangementStarBundle
    (V_out O_sub : Set R3) (σ_ori : ℝ) (Φ_col : R3 → R3)
    (R_box : ℝ) (planes : List (R3 × ℝ)) (sigs_mid : List (List Bool)) (c : ℝ)
    (stars : List (List Bool × R3 × List R3)) : Prop :=
  let ch := pullbackSignChamber R_box planes
  let K_all := starsTriList stars
  let W_mid := annSubShell V_out O_sub Φ_col
  (stars.map Prod.fst).Nodup ∧
  (∀ σ : List Bool, σ ∈ stars.map Prod.fst ↔
    σ ∈ sigs_mid ∧
    {y : R3 | y ∈ polyCellSet (ch σ) ∧ 0 ≤ (Φ_col y) 0 ∧ (Φ_col y) 1 = c}.Nonempty) ∧
  (∀ s ∈ stars,
    (∀ y ∈ polyCellSet (ch s.1), 0 ≤ (Φ_col y) 0) ∧
    ∃ A : R3 →ᵃ[ℝ] R3,
      Set.EqOn Φ_col A (polyCellSet (ch s.1)) ∧
      ((∃ y ∈ interior (polyCellSet (ch s.1)),
          7 / 16 < plTorusDist (Φ_col y) ∨ plTorusDist (Φ_col y) < 5 / 16) →
        0 < σ_ori * LinearMap.det A.linear) ∧
      IsSlicePolygonStar (ch s.1) (gradCoord1 A.linear) (c - (A 0) 1) σ_ori s.2.1 s.2.2) ∧
  annSurfCarrier K_all =
    {y : R3 | y ∈ W_mid ∧ 0 ≤ (Φ_col y) 0 ∧ (Φ_col y) 1 = c} ∧
  K_all.Nodup ∧
  (annDirEdges K_all).Nodup ∧
  (∀ t ∈ K_all, ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3)) ∧
  (∀ t₁ ∈ K_all, ∀ t₂ ∈ K_all,
    annTriSet t₁ ∩ annTriSet t₂ =
      convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3))) ∧
  (∀ s₁ ∈ stars, ∀ s₂ ∈ stars, s₁.2.1 = s₂.2.1 → s₁ = s₂) ∧
  (∀ s₁ ∈ stars, ∀ s₂ ∈ stars, ∀ q ∈ s₂.2.2, s₁.2.1 ≠ q) ∧
  (∀ s ∈ stars, ∀ q : R3,
    (∃ s₀ ∈ stars, q ∈ s₀.2.2) → q ∈ polyCellSet (ch s.1) → q ∈ s.2.2) ∧
  (∀ s ∈ stars, ∀ j : Fin s.2.2.length,
    let q_a := s.2.2[j.val]'j.isLt
    let q_b := s.2.2[(j.val + 1) % s.2.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))
    let m := (1 / 2 : ℝ) • (q_a + q_b)
    ((19 / 64 < plTorusDist (Φ_col m) ∧ plTorusDist (Φ_col m) < 29 / 64) →
      (q_b, q_a) ∈ annDirEdges K_all) ∧
    ((q_b, q_a) ∈ annDirEdges K_all →
      ∃ ρ₀ > 0, Metric.ball m ρ₀ ⊆ W_mid))

def sdVertFinset (K₀ : CombMan3) : Finset (Finset (Fin K₀.n)) :=
  (Finset.univ : Finset (Finset (Fin K₀.n))).filter
    (fun s => s.Nonempty ∧ ∃ t ∈ K₀.tets, s ⊆ tetFinset t)


def sdVertCard (K₀ : CombMan3) : ℕ :=
  Fintype.card ↥(sdVertFinset K₀)


noncomputable def sdVertEquiv (K₀ : CombMan3) :
    ↥(sdVertFinset K₀) ≃ Fin (sdVertCard K₀) :=
  Fintype.equivFin ↥(sdVertFinset K₀)


noncomputable def sdSimplexDef (K₀ : CombMan3) (u : Fin (sdVertCard K₀)) : Finset (Fin K₀.n) :=
  ((sdVertEquiv K₀).symm u).1


noncomputable def sdMkInTet (K₀ : CombMan3)
    (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) (ht : t ∈ K₀.tets)
    (s : Finset (Fin K₀.n)) : Fin (sdVertCard K₀) :=
  if hs : s ∈ sdVertFinset K₀ then
    sdVertEquiv K₀ ⟨s, hs⟩
  else
    sdVertEquiv K₀ ⟨{t.1}, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Finset.singleton_nonempty t.1, t, ht,
        Finset.singleton_subset_iff.mpr (by simp [tetFinset])⟩⟩


noncomputable def sdPos (K₀ : CombMan3) (u : Fin (sdVertCard K₀)) : R3 :=
  K₀.geomMap (simpBarycenter K₀.n (sdSimplexDef K₀ u))


noncomputable def sdTetEmit (K₀ : CombMan3)
    (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) (ht : t ∈ K₀.tets) :
    List (Fin (sdVertCard K₀) × Fin (sdVertCard K₀) ×
      Fin (sdVertCard K₀) × Fin (sdVertCard K₀)) :=
  let a := t.1; let b := t.2.1; let c := t.2.2.1; let d := t.2.2.2
  let mk := sdMkInTet K₀ t ht
  let ev := fun x₀ x₁ x₂ x₃ => (mk {x₀}, mk {x₀, x₁}, mk {x₀, x₁, x₂}, mk {x₀, x₁, x₂, x₃})
  let od := fun x₀ x₁ x₂ x₃ => (mk {x₀}, mk {x₀, x₁}, mk {x₀, x₁, x₂, x₃}, mk {x₀, x₁, x₂})
  [ev a b c d, ev a c d b, ev a d b c,
   ev b a d c, ev b c a d, ev b d c a,
   ev c a b d, ev c b d a, ev c d a b,
   ev d a c b, ev d b a c, ev d c b a,
   od a b d c, od a d c b, od a c b d,
   od b a c d, od b d a c, od b c d a,
   od c a d b, od c d b a, od c b a d,
   od d a b c, od d c a b, od d b c a]


noncomputable def sdTets (K₀ : CombMan3) :
    List (Fin (sdVertCard K₀) × Fin (sdVertCard K₀) ×
      Fin (sdVertCard K₀) × Fin (sdVertCard K₀)) :=
  K₀.tets.attach.flatMap (fun ⟨t, ht⟩ => sdTetEmit K₀ t ht)


noncomputable def sdCombMan (K₀ : CombMan3) : CombMan3 where
  n := sdVertCard K₀
  pos := sdPos K₀
  tets := sdTets K₀
  oldBdry := []


noncomputable def sdInclusion (K₀ : CombMan3) :
    (Fin (sdCombMan K₀).n → ℝ) →ₗ[ℝ] (Fin K₀.n → ℝ) where
  toFun := fun w i =>
    ∑ u : Fin (sdCombMan K₀).n, w u * simpBarycenter K₀.n (sdSimplexDef K₀ u) i
  map_add' := fun w₁ w₂ => by
    funext i
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' := fun r w => by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum]


noncomputable def sdOutMax (n : ℕ) (s : Finset (Fin n)) (z : Fin n → ℝ) : ℝ :=
  if h : (Finset.univ \ s).Nonempty then max (0 : ℝ) ((Finset.univ \ s).sup' h z) else (0 : ℝ)


noncomputable def sdPsi (K₀ : CombMan3) (z : Fin K₀.n → ℝ) (u : Fin (sdCombMan K₀).n) : ℝ :=
  let s := sdSimplexDef K₀ u
  let hs : s.Nonempty := (Finset.mem_filter.mp ((sdVertEquiv K₀).symm u).2).2.1
  (s.card : ℝ) * max (0 : ℝ) (s.inf' hs z - sdOutMax K₀.n s z)

def ArrPosetBasicAndMeshSpec (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ) : Prop :=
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
  (∀ τ ∈ arrRealizable planes R_box, arrRank planes τ = 3 →
    (∀ i : Fin planes.length, τ i ≠ 1) ∧
    IsOpen (arrRelInt planes R_box τ) ∧
    arrRelInt planes R_box τ = interior (arrClosedFace planes R_box τ) ∧
    arrRelInt planes R_box τ ⊆ openCube3 R_box) ∧
  (∀ σ ∈ arrRealizable planes R_box, ∀ τ ∈ arrRealizable planes R_box,
    arrSignLe σ τ →
    ∀ x ∈ arrRelInt planes R_box σ, ∀ y ∈ arrRelInt planes R_box τ,
      x ∈ openCube3 R_box → y ∈ openCube3 R_box) ∧
  (∀ τ ∈ arrRealizable planes R_box,
    ∀ x ∈ arrClosedFace planes R_box τ, ∀ y ∈ arrClosedFace planes R_box τ,
      ‖x - y‖ < 2 * (R_box / (N_grid : ℝ)))


def ArrPosetBarycenterSpec (planes : List (R3 × ℝ)) (R_box : ℝ) : Prop :=
  (∀ τ ∈ arrRealizable planes R_box,
    (arrVerts0 planes R_box τ).Nonempty ∧
    arrClosedFace planes R_box τ =
      convexHull ℝ ((arrRepPt planes R_box) '' (arrVerts0 planes R_box τ : Set (ArrSign planes.length))) ∧
    arrBary planes R_box τ ∈ arrRelInt planes R_box τ ∧
    arrClosedFace planes R_box τ = closure (arrRelInt planes R_box τ)) ∧
  (∀ τ ∈ arrRealizable planes R_box, arrRank planes τ = 0 →
    arrRelInt planes R_box τ = {arrBary planes R_box τ} ∧
    arrClosedFace planes R_box τ = {arrBary planes R_box τ}) ∧
  (∀ σ ∈ arrRealizable planes R_box, ∀ τ ∈ arrRealizable planes R_box,
    arrSignLe σ τ → arrBary planes R_box σ ∈ openCube3 R_box →
    arrBary planes R_box τ ∈ openCube3 R_box)


def ArrPosetDiamondSpec (planes : List (R3 × ℝ)) (R_box : ℝ) : Prop :=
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
      (Classical.decPred _) (arrRealizable planes R_box)).card = 2)


def ArrPosetCombManSpec (planes : List (R3 × ℝ)) (R_box : ℝ) : Prop :=
  ∀ chambers : Finset (ArrSign planes.length),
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
          x ∈ K.geomMap '' (simplexCarrier K.n f)})

def FullLinkCycle (K : List (R3 × R3 × R3)) (v : R3) (lk : List R3) : Prop :=
  3 ≤ lk.length ∧
  lk.Nodup ∧
  (∀ u ∈ lk, u ∈ surfVertFinset K ∧ u ≠ v) ∧
  (∀ t ∈ K,
    v ∈ surfTriVerts t ↔
      ∃ i : Fin lk.length,
        surfTriVerts t =
          {v, lk[i.val]'i.isLt,
           lk[(i.val + 1) % lk.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))}) ∧
  (∀ i : Fin lk.length,
    ∃ t ∈ K,
      surfTriVerts t =
        {v, lk[i.val]'i.isLt,
         lk[(i.val + 1) % lk.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))})


def VertexLinkArcSplit (K : List (R3 × R3 × R3)) (v : R3)
    (down_u up_w : List R3) : Prop :=
  1 ≤ down_u.length ∧
  1 ≤ up_w.length ∧
  (∀ u ∈ down_u, u ∈ surfVertFinset K ∧ u 2 < v 2) ∧
  (∀ w ∈ up_w, w ∈ surfVertFinset K ∧ v 2 < w 2) ∧
  FullLinkCycle K v (down_u ++ up_w.reverse)


def IsTubeSlabTri (K : List (R3 × R3 × R3)) (C : List (R3 × R3))
    (t : R3 × R3 × R3) : Prop :=
  t ∈ K ∧
  ∃ i : Fin C.length,
    let e₀ := C[i.val]'i.isLt
    let e₁ := C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
    surfTriVerts t = ({e₀.1, e₀.2} : Set R3) ∪ {e₁.1, e₁.2}


def InTubeVisited (K : List (R3 × R3 × R3)) (T : List (R3 × R3 × R3))
    (C : List (R3 × R3)) (t : R3 × R3 × R3) : Prop :=
  t ∈ T ∨ IsTubeSlabTri K C t


def PartialReebTubeAt (K : List (R3 × R3 × R3)) (z_lo z_hi : ℝ)
    (T : List (R3 × R3 × R3)) (C : List (R3 × R3)) : Prop :=
  z_lo < z_hi ∧
  3 ≤ C.length ∧
  C.Nodup ∧
  (∀ e ∈ C,
    e.1 ∈ surfVertFinset K ∧ e.2 ∈ surfVertFinset K ∧
    e.1 2 ≤ z_lo ∧ z_hi ≤ e.2 2) ∧
  (∀ i : Fin C.length,
    let e₀ := C[i.val]'i.isLt
    let e₁ := C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
    (e₀.1 = e₁.1 ∨ e₀.2 = e₁.2) ∧
    ∃ t ∈ K, surfTriVerts t = ({e₀.1, e₀.2} : Set R3) ∪ {e₁.1, e₁.2}) ∧
  (∀ t ∈ T, t ∈ K ∧ ∀ w ∈ surfTriVerts t, w 2 ≤ z_lo) ∧
  (∀ t₀ : R3 × R3 × R3, InTubeVisited K T C t₀ →
    ∀ w ∈ surfTriVerts t₀, w 2 ≤ z_lo →
      ∀ t ∈ K, w ∈ surfTriVerts t → InTubeVisited K T C t)

def PlanarTriHullToolkitProp : Prop :=
  (∀ (A B C p : ℝ × ℝ),
    p ∈ triHull2D (A, B, C) ↔
      ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
        p = α • A + β • B + γ • C) ∧
  (∀ (q₀ q₁ q₂ : ℝ × ℝ),
    det2D (q₁ - q₀) (q₂ - q₀) = 0 →
    ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
      (α ≠ 1 / 3 ∨ β ≠ 1 / 3 ∨ γ ≠ 1 / 3) ∧
      α • q₀ + β • q₁ + γ • q₂ =
        (1 / 3 : ℝ) • q₀ + (1 / 3 : ℝ) • q₁ + (1 / 3 : ℝ) • q₂) ∧
  (∀ (q₀ q₁ q₂ q₃ : ℝ × ℝ),
    det2D (q₁ - q₀) (q₂ - q₀) ≠ 0 →
    ∃ w₀ w₁ w₂ w₃ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ 0 ≤ w₃ ∧
      w₀ + w₁ + w₂ + w₃ = 1 ∧ w₃ ≠ 1 / 4 ∧
      w₀ • q₀ + w₁ • q₁ + w₂ • q₂ + w₃ • q₃ =
        (1 / 4 : ℝ) • q₀ + (1 / 4 : ℝ) • q₁ + (1 / 4 : ℝ) • q₂ + (1 / 4 : ℝ) • q₃) ∧
  (∀ (A B C : ℝ × ℝ),
    0 < det2D (B - A) (C - A) →
    (∀ α β γ : ℝ, α + β + γ = 1 →
      α • A + β • B + γ • C ∈ interior (triHull2D (A, B, C)) →
      0 < α ∧ 0 < β ∧ 0 < γ) ∧
    (A ∈ closedSquare2 1 → B ∈ closedSquare2 1 → C ∈ closedSquare2 1 →
      triHull2D (A, B, C) ⊆ closedSquare2 1 ∧
      let q_hat := (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
      q_hat ∈ triHull2D (A, B, C) ∧ max (|q_hat.1|) (|q_hat.2|) < 1)) ∧
  (∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
    0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
    (∀ p₀ ∈ triHull2D T, ∀ δ : ℝ, 0 < δ →
      ∃ p₁ ∈ triHull2D T, dist p₁ p₀ < δ ∧ p₁ ≠ p₀) ∧
    (∀ q₀ ∈ triHull2D T, ∀ q₁ ∈ triHull2D T, q₀ ≠ q₁ → ∀ δ : ℝ, 0 < δ →
      let p_mid := (1 / 2 : ℝ) • q₀ + (1 / 2 : ℝ) • q₁
      ∃ p₂ ∈ triHull2D T, dist p₂ p_mid < δ ∧
        ∀ θ : ℝ, p₂ ≠ (1 - θ) • q₀ + θ • q₁))

noncomputable def bdryParamList (u₀ u₁ : ℝ) : List ℝ :=
  let evens := ([2, 4, 6, 8, 10, 12, 14] : List ℝ).filter (fun e =>
    @decide (u₀ < e ∧ e < u₁) (Classical.propDecidable _))
  match evens with
  | [] => [u₀, u₀ + (u₁ - u₀) / 3, u₀ + 2 * (u₁ - u₀) / 3, u₁]
  | [e₁] => [u₀, (u₀ + e₁) / 2, e₁, u₁]
  | _ => [u₀] ++ evens ++ [u₁]


noncomputable def bdryChain2D (u₀ u₁ : ℝ) : List (ℝ × ℝ) :=
  (bdryParamList u₀ u₁).map (sqPerimParam 1)


noncomputable def slabTargetPolyFar (u_c2 u_d2 : ℝ) (A₂_dir : List (ℝ × ℝ)) : List (ℝ × ℝ) :=
  (bdryChain2D u_c2 u_d2).dropLast ++ A₂_dir.dropLast


noncomputable def slabTargetPolyMid (u_a1 u_b1 u_c2 u_d2 : ℝ)
    (A₁_dir A₂_dir : List (ℝ × ℝ)) : List (ℝ × ℝ) :=
  (bdryChain2D u_d2 (u_a1 + 8)).dropLast ++ A₁_dir.dropLast ++
    (bdryChain2D u_b1 u_c2).dropLast ++ A₂_dir.reverse.dropLast


noncomputable def slabTargetPolyClean (u_a1 u_b1 : ℝ) (A₁_dir : List (ℝ × ℝ)) : List (ℝ × ℝ) :=
  (bdryChain2D u_a1 u_b1).dropLast ++ A₁_dir.reverse.dropLast

noncomputable def psr_phi1d (c r t R : ℝ) : ℝ :=
  let a_neg : ℝ := 2 * (1 + c - r)
  let a_mid : ℝ := 2 * r
  let a_pos : ℝ := 2 * (1 - c - r)
  a_neg * t + (a_neg - 1) * R +
    (a_mid - a_neg) * max 0 (t + R / 2) +
    (a_pos - a_mid) * max 0 (t - R / 2)


noncomputable def psr_psi1d (c r s R : ℝ) : ℝ :=
  let b_neg : ℝ := (2 * (1 + c - r))⁻¹
  let b_mid : ℝ := (2 * r)⁻¹
  let b_pos : ℝ := (2 * (1 - c - r))⁻¹
  b_neg * s + (b_neg - 1) * R +
    (b_mid - b_neg) * max 0 (s - (c - r) * R) +
    (b_pos - b_mid) * max 0 (s - (c + r) * R)


noncomputable def psr_bot (c₀' c₁ r_p : ℝ) (x : R3) : R3 :=
  let R : ℝ := bdryCubeNorm x
  BraidClosure.mkR3 (psr_phi1d c₀' r_p (x 0) R) (psr_phi1d c₁ r_p (x 1) R) (x 2)


noncomputable def psr_bot_inv (c₀' c₁ r_p : ℝ) (y : R3) : R3 :=
  let R : ℝ := bdryCubeNorm y
  BraidClosure.mkR3 (psr_psi1d c₀' r_p (y 0) R) (psr_psi1d c₁ r_p (y 1) R) (y 2)


noncomputable def psr_bot_normals (c₀' c₁ r_p : ℝ) : List R3 :=
  [ BraidClosure.mkR3 1 0 0,
    BraidClosure.mkR3 0 1 0,
    BraidClosure.mkR3 0 0 1,
    BraidClosure.mkR3 1 (-1) 0,
    BraidClosure.mkR3 1 1 0,
    BraidClosure.mkR3 1 0 (-1),
    BraidClosure.mkR3 1 0 1,
    BraidClosure.mkR3 0 1 (-1),
    BraidClosure.mkR3 0 1 1,
    BraidClosure.mkR3 (-(c₁ - r_p)) 1 0,
    BraidClosure.mkR3 (-(c₁ + r_p)) 1 0,
    BraidClosure.mkR3 (c₁ - r_p) 1 0,
    BraidClosure.mkR3 (c₁ + r_p) 1 0,
    BraidClosure.mkR3 1 (-(c₀' - r_p)) 0,
    BraidClosure.mkR3 1 (-(c₀' + r_p)) 0,
    BraidClosure.mkR3 1 (c₀' - r_p) 0,
    BraidClosure.mkR3 1 (c₀' + r_p) 0,
    BraidClosure.mkR3 1 0 (-(c₀' - r_p)),
    BraidClosure.mkR3 1 0 (-(c₀' + r_p)),
    BraidClosure.mkR3 1 0 (c₀' - r_p),
    BraidClosure.mkR3 1 0 (c₀' + r_p),
    BraidClosure.mkR3 0 1 (-(c₁ - r_p)),
    BraidClosure.mkR3 0 1 (-(c₁ + r_p)),
    BraidClosure.mkR3 0 1 (c₁ - r_p),
    BraidClosure.mkR3 0 1 (c₁ + r_p) ]

def oneHandleSlab (c : ℝ) : Set R3 :=
  {x : R3 | |x 0| ≤ c}


def oneHandleCoreDom (c R : ℝ) : Set R3 :=
  {x : R3 | |x 0| ≤ c ∧ max (|x 1|) (|x 2|) ≤ R}


def oneHandleShellDom (c R₁ R₂ : ℝ) : Set R3 :=
  {x : R3 | |x 0| ≤ c ∧ R₁ ≤ max (|x 1|) (|x 2|) ∧ max (|x 1|) (|x 2|) ≤ R₂}


def oneHandleAnnCollarDom (c δ_x R δ_r : ℝ) : Set R3 :=
  {x : R3 | |x 0| ≤ c + δ_x ∧ R - δ_r ≤ max (|x 1|) (|x 2|) ∧ max (|x 1|) (|x 2|) ≤ R + δ_r}


def Surf2DiskF2BoundingAndLinkConst (N : ℕ) (tris : List (Finset (Fin N))) : Prop :=
  (∀ z : Finset (Fin N) → ZMod 2,
    (∀ v ∈ surf2Verts N tris,
      (∑ e ∈ surf2Edges N tris, if v ∈ e then z e else 0) = 0) →
    ∃ c : Finset (Fin N) → ZMod 2,
      ∀ e ∈ surf2Edges N tris,
        z e = ∑ f ∈ tris.toFinset, if e ⊆ f then c f else 0) ∧
  (∀ (c : Finset (Fin N) → ZMod 2) (v : Fin N),
    v ∈ surf2Verts N tris →
    (∀ e ∈ surf2Edges N tris, e ∉ surf2BdryEdges N tris → v ∈ e →
      (∑ f ∈ tris.toFinset, if e ⊆ f then c f else 0) = 0) →
    ∀ f₁ ∈ tris, ∀ f₂ ∈ tris, v ∈ f₁ → v ∈ f₂ → c f₁ = c f₂)


def Surf2BdryCycleSpec (N : ℕ) (tris : List (Finset (Fin N))) (cyc : List (Fin N)) : Prop :=
  let M : ℕ := cyc.length
  (∀ k₁ k₂ : Fin M,
    ({cyc[k₁.val]'k₁.isLt,
      cyc[(k₁.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₁.isLt))} : Finset (Fin N)) =
    ({cyc[k₂.val]'k₂.isLt,
      cyc[(k₂.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₂.isLt))} : Finset (Fin N)) →
    k₁ = k₂) ∧
  (∀ e : Finset (Fin N),
    e ∈ surf2BdryEdges N tris ↔
      ∃ k : Fin M,
        e = ({cyc[k.val]'k.isLt,
              cyc[(k.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} : Finset (Fin N))) ∧
  (∀ k : Fin M,
    let v : Fin N := cyc[k.val]'k.isLt
    let u_prev : Fin N := cyc[(k.val + M - 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
    let u_next : Fin N := cyc[(k.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
    let lkEdges := (tris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
    let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
    u_prev ≠ u_next ∧
    lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1) =
      ({u_prev, u_next} : Finset (Fin N)))

abbrev Torus3 : Type := AddCircle (1 : ℝ) × AddCircle (1 : ℝ) × AddCircle (1 : ℝ)


noncomputable def torus3Proj (x : R3) : Torus3 :=
  (QuotientAddGroup.mk (x 0), QuotientAddGroup.mk (x 1), QuotientAddGroup.mk (x 2))


def punctureBox3 (r : ℝ) : Set Torus3 :=
  torus3Proj '' {x : R3 | ∀ i : Fin 3, |x i - (1 / 2 : ℝ)| ≤ r}


def stdTetSet3 : Set R3 :=
  {u : R3 | 0 ≤ u 0 ∧ 0 ≤ u 1 ∧ 0 ≤ u 2 ∧ u 0 + u 1 + u 2 ≤ 1}


def BrownSchoenflies3DProp : Prop :=
  ∀ (e : R3 → R3) (U_in U_out : Set R3),
    ContinuousOn e (closedCube3 (5 / 4) \ openCube3 (3 / 4)) →
    Set.InjOn e (closedCube3 (5 / 4) \ openCube3 (3 / 4)) →
    IsOpen U_in →
    IsOpen U_out →
    U_in.Nonempty →
    U_out.Nonempty →
    Bornology.IsBounded U_in →
    Disjoint U_in U_out →
    (e '' (closedCube3 (5 / 4) \ openCube3 (3 / 4)))ᶜ = U_in ∪ U_out →
    closure U_in \ U_in ⊆ e '' (closedCube3 (3 / 4) \ openCube3 (3 / 4)) →
    closure U_out \ U_out ⊆ e '' (closedCube3 (5 / 4) \ openCube3 (5 / 4)) →
    ∃ (B_homeo B_homeo_inv : R3 → R3),
      let E_in := U_in ∪ e '' (closedCube3 1 \ openCube3 (3 / 4))
      ContinuousOn B_homeo (closedCube3 1) ∧
      ContinuousOn B_homeo_inv E_in ∧
      Set.MapsTo B_homeo (closedCube3 1) E_in ∧
      Set.MapsTo B_homeo_inv E_in (closedCube3 1) ∧
      (∀ x ∈ closedCube3 1, B_homeo_inv (B_homeo x) = x) ∧
      (∀ y ∈ E_in, B_homeo (B_homeo_inv y) = y) ∧
      (∀ x ∈ closedCube3 1 \ openCube3 1, B_homeo x = e x)


def zhTetFinset {n : ℕ} (t : Fin n × Fin n × Fin n × Fin n) : Finset (Fin n) :=
  {t.1, t.2.1, t.2.2.1, t.2.2.2}


def zhSimplexCarrier (n : ℕ) (s : Finset (Fin n)) : Set (Fin n → ℝ) :=
  {w : Fin n → ℝ | (∀ i : Fin n, 0 ≤ w i) ∧ (∑ i : Fin n, w i = 1) ∧
    (∀ i : Fin n, i ∉ s → w i = 0)}


noncomputable def zhTetBaryComb (n : ℕ) (t : Fin n × Fin n × Fin n × Fin n)
    (lam : Fin 4 → ℝ) : Fin n → ℝ :=
  lam 0 • Pi.single t.1 (1 : ℝ) +
  lam 1 • Pi.single t.2.1 (1 : ℝ) +
  lam 2 • Pi.single t.2.2.1 (1 : ℝ) +
  lam 3 • Pi.single t.2.2.2 (1 : ℝ)


noncomputable def zhStdTetEmbed (n : ℕ) (t : Fin n × Fin n × Fin n × Fin n)
    (u : R3) : Fin n → ℝ :=
  zhTetBaryComb n t ![1 - u 0 - u 1 - u 2, u 0, u 1, u 2]


def zhEvenCycle3 {α : Type} [DecidableEq α] (x y z a b c : α) : Bool :=
  decide ((a = x ∧ b = y ∧ c = z) ∨ (a = y ∧ b = z ∧ c = x) ∨ (a = z ∧ b = x ∧ c = y))


def zhTetHasOrientedFace {n : ℕ} (t : Fin n × Fin n × Fin n × Fin n)
    (a b c : Fin n) : Bool :=
  zhEvenCycle3 t.2.1 t.2.2.1 t.2.2.2 a b c ||
  zhEvenCycle3 t.1 t.2.2.2 t.2.2.1 a b c ||
  zhEvenCycle3 t.1 t.2.1 t.2.2.2 a b c ||
  zhEvenCycle3 t.1 t.2.2.1 t.2.1 a b c


def ZHCombMan3.carrier (K : ZHCombMan3) : Set (Fin K.n → ℝ) :=
  {w : Fin K.n → ℝ | ∃ t ∈ K.tets, w ∈ zhSimplexCarrier K.n (zhTetFinset t)}


def ZHCombMan3.closedStar (K : ZHCombMan3) (v : Fin K.n) : Set (Fin K.n → ℝ) :=
  {w : Fin K.n → ℝ | ∃ t ∈ K.tets, v ∈ zhTetFinset t ∧ w ∈ zhSimplexCarrier K.n (zhTetFinset t)}


def ZHCombMan3.isBdryFace (K : ZHCombMan3) (f : Finset (Fin K.n)) : Prop :=
  f.card = 3 ∧ (K.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 1


def ZHCombMan3.bdryCarrier (K : ZHCombMan3) : Set (Fin K.n → ℝ) :=
  {w : Fin K.n → ℝ | ∃ f : Finset (Fin K.n), K.isBdryFace f ∧ w ∈ zhSimplexCarrier K.n f}


def IsZHChartPAOn {n : ℕ} (X : Set R3) (ψ : R3 → (Fin n → ℝ)) : Prop :=
  ContinuousOn ψ X ∧
  ∃ cells : List PolyCell3,
    IsPolyCellPartition X cells ∧
    ∀ H ∈ cells, ∃ A : R3 →ᵃ[ℝ] (Fin n → ℝ), Set.EqOn ψ A (polyCellSet H)


def IsZHOrientablePLMan3 (K : ZHCombMan3) : Prop :=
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
    ((∀ f : Finset (Fin K.n), K.isBdryFace f → v ∉ f) →
      ∃ (φ_v : (Fin K.n → ℝ) → R3) (ψ_v : R3 → (Fin K.n → ℝ)),
        ContinuousOn φ_v (K.closedStar v) ∧
        IsZHChartPAOn (closedCube3 1) ψ_v ∧
        (∀ t ∈ K.tets, v ∈ zhTetFinset t →
          IsPiecewiseAffineMapOn stdTetSet3 (φ_v ∘ zhStdTetEmbed K.n t)) ∧
        Set.MapsTo φ_v (K.closedStar v) (closedCube3 1) ∧
        Set.MapsTo ψ_v (closedCube3 1) (K.closedStar v) ∧
        (∀ w ∈ K.closedStar v, ψ_v (φ_v w) = w) ∧
        (∀ x ∈ closedCube3 1, φ_v (ψ_v x) = x) ∧
        φ_v (Pi.single v 1) = 0 ∧
        φ_v '' {w ∈ K.closedStar v | w v = 0} = closedCube3 1 \ openCube3 1) ∧
    ((∃ f : Finset (Fin K.n), K.isBdryFace f ∧ v ∈ f) →
      ∃ (φ_v : (Fin K.n → ℝ) → R3) (ψ_v : R3 → (Fin K.n → ℝ)),
        let H_plus := {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2}
        ContinuousOn φ_v (K.closedStar v) ∧
        IsZHChartPAOn H_plus ψ_v ∧
        (∀ t ∈ K.tets, v ∈ zhTetFinset t →
          IsPiecewiseAffineMapOn stdTetSet3 (φ_v ∘ zhStdTetEmbed K.n t)) ∧
        Set.MapsTo φ_v (K.closedStar v) H_plus ∧
        Set.MapsTo ψ_v H_plus (K.closedStar v) ∧
        (∀ w ∈ K.closedStar v, ψ_v (φ_v w) = w) ∧
        (∀ x ∈ H_plus, φ_v (ψ_v x) = x) ∧
        φ_v (Pi.single v 1) = 0 ∧
        φ_v '' (K.closedStar v ∩ K.bdryCarrier) = {x : R3 | x ∈ closedCube3 1 ∧ x 2 = 0} ∧
        φ_v '' {w ∈ K.closedStar v | w v = 0} =
          {x : R3 | x ∈ closedCube3 1 \ openCube3 1 ∧ 0 ≤ x 2}))


def IsZHNullhomotopicLoopIn {α : Type} [TopologicalSpace α] (S : Set α) (γ : ℝ → α) : Prop :=
  ∃ (H : ℝ × ℝ → α) (p₀ : α),
    p₀ ∈ S ∧
    ContinuousOn H (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, H (s, t) ∈ S) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, H (s, 0) = H (s, 1)) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, H (0, t) = γ t ∧ H (1, t) = p₀)


noncomputable def zhSqRim (t : ℝ) : R3 :=
  if t ≤ 1 / 4 then BraidClosure.mkR3 1 (-1 + 8 * t) 0
  else if t ≤ 1 / 2 then BraidClosure.mkR3 (3 - 8 * t) 1 0
  else if t ≤ 3 / 4 then BraidClosure.mkR3 (-1) (5 - 8 * t) 0
  else BraidClosure.mkR3 (-7 + 8 * t) (-1) 0


def ZHCombLoopDiskProp : Prop :=
  ∀ (M : ZHCombMan3) (O_B : Set (Fin M.n → ℝ)) (γ₀ : ℝ → (Fin M.n → ℝ)),
    IsZHOrientablePLMan3 M →
    IsOpen O_B →
    ContinuousOn γ₀ (Set.Icc (0 : ℝ) 1) →
    γ₀ 0 = γ₀ 1 →
    Set.MapsTo γ₀ (Set.Icc (0 : ℝ) 1) (O_B ∩ M.bdryCarrier) →
    IsZHNullhomotopicLoopIn M.carrier γ₀ →
    ¬ IsZHNullhomotopicLoopIn (O_B ∩ M.bdryCarrier) γ₀ →
    ∃ E_Δ : R3 → (Fin M.n → ℝ),
      IsZHChartPAOn (closedCube3 1) E_Δ ∧
      Set.InjOn E_Δ (closedCube3 1) ∧
      E_Δ '' closedCube3 1 ⊆ M.carrier ∧
      (∀ x ∈ closedCube3 1, E_Δ x ∈ M.bdryCarrier ↔ max (|x 0|) (|x 1|) = 1) ∧
      (∀ x ∈ closedCube3 1, max (|x 0|) (|x 1|) = 1 → E_Δ x ∈ O_B ∩ M.bdryCarrier) ∧
      ¬ IsZHNullhomotopicLoopIn (O_B ∩ M.bdryCarrier) (fun t => E_Δ (zhSqRim t))


noncomputable def zhGeomLin (w_t0 : Fin 4 → R3) : (Fin 4 → ℝ) →ₗ[ℝ] R3 where
  toFun u := ∑ j : Fin 4, u j • w_t0 j
  map_add' u v := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r u := by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]

def chordBisectSubst {n : ℕ} (oldV : Fin n) (u : Fin n) : Fin (n + 1) :=
  if u = oldV then Fin.last n else Fin.castSucc u


def chordBisectMapTet {n₁ n₂ : ℕ} (φ : Fin n₁ → Fin n₂)
    (t : Fin n₁ × Fin n₁ × Fin n₁ × Fin n₁) :
    Fin n₂ × Fin n₂ × Fin n₂ × Fin n₂ :=
  (φ t.1, φ t.2.1, φ t.2.2.1, φ t.2.2.2)


def chordBisectTet {n : ℕ} (a₀ b₀ : Fin n)
    (t : Fin n × Fin n × Fin n × Fin n) :
    List (Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1)) :=
  if ({a₀, b₀} : Finset (Fin n)) ⊆ tetFinset t then
    [chordBisectMapTet (chordBisectSubst a₀) t, chordBisectMapTet (chordBisectSubst b₀) t]
  else
    [chordBisectMapTet Fin.castSucc t]


def chordBisectFace {n : ℕ} (a₀ b₀ : Fin n)
    (f_b : Finset (Fin n)) : List (Finset (Fin (n + 1))) :=
  if ({a₀, b₀} : Finset (Fin n)) ⊆ f_b then
    [f_b.image (chordBisectSubst a₀), f_b.image (chordBisectSubst b₀)]
  else
    [f_b.image Fin.castSucc]


noncomputable abbrev chordBisectMan (K : CombMan3) (a₀ b₀ : Fin K.n) : CombMan3 where
  n := K.n + 1
  pos := Fin.snoc K.pos ((1 / 2 : ℝ) • (K.pos a₀ + K.pos b₀))
  tets := K.tets.flatMap (chordBisectTet a₀ b₀)
  oldBdry := K.oldBdry.flatMap (chordBisectFace a₀ b₀)


noncomputable def chordBisectIncl (n : ℕ) (a₀ b₀ : Fin n) :
    (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun w i := w (Fin.castSucc i) +
    (if i = a₀ ∨ i = b₀ then (1 / 2 : ℝ) * w (Fin.last n) else 0)
  map_add' x y := by
    ext i
    by_cases h : i = a₀ ∨ i = b₀
    · simp [h]; ring
    · simp [h]
  map_smul' r x := by
    ext i
    by_cases h : i = a₀ ∨ i = b₀
    · simp [h]; ring
    · simp [h]


noncomputable def badChordEdges {m : ℕ} (K : CombMan3) (f : GridVert m → Fin K.n) :
    Finset (Finset (Fin K.n)) :=
  letI := Classical.propDecidable
  (Finset.univ : Finset (Finset (Fin K.n))).filter (fun e =>
    e.card = 2 ∧
    (∃ t ∈ K.tets, e ⊆ tetFinset t) ∧
    (∀ x ∈ e, ∃ u : GridVert m, f u = x) ∧
    (∀ x ∈ e, ∀ y ∈ e, x ≠ y → ¬ IsGridEdge f x y))

noncomputable def iapPertVert (m_i q_w v : ℝ × ℝ) : ℝ × ℝ :=
  letI := Classical.decEq (ℝ × ℝ)
  if v = m_i then q_w else v


noncomputable def iapPertTri (m_i q_w : ℝ × ℝ)
    (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) :=
  (iapPertVert m_i q_w T.1, iapPertVert m_i q_w T.2.1, iapPertVert m_i q_w T.2.2)


def IsConformingPolyTri2D (Q : List (ℝ × ℝ))
    (pTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) : Prop :=
  let C : Set (ℝ × ℝ) := convexHull ℝ {q : ℝ × ℝ | q ∈ Q}
  (∀ T ∈ pTris, 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1)) ∧
  (∀ r s : Fin pTris.length, r ≠ s →
    tri2Verts (pTris[r.val]'r.isLt) ≠ tri2Verts (pTris[s.val]'s.isLt)) ∧
  (∀ T₁ ∈ pTris, ∀ T₂ ∈ pTris,
    triHull2D T₁ ∩ triHull2D T₂ = convexHull ℝ (tri2Verts T₁ ∩ tri2Verts T₂)) ∧
  (∀ r s : Fin pTris.length, r ≠ s →
    Disjoint (interior (triHull2D (pTris[r.val]'r.isLt)))
             (interior (triHull2D (pTris[s.val]'s.isLt)))) ∧
  C = {p : ℝ × ℝ | ∃ T ∈ pTris, p ∈ triHull2D T} ∧
  (∀ r : Fin Q.length,
    ∃ T ∈ pTris,
      Q[r.val]'r.isLt ∈ tri2Verts T ∧
      Q[(r.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)) ∈ tri2Verts T) ∧
  (∃ intEdges : List ((ℝ × ℝ) × (ℝ × ℝ)),
    (triDirEdges pTris).Perm
      (polyDirEdges Q ++ intEdges ++ intEdges.map Prod.swap))


def IsApexStarPerturbMap (Q : List (ℝ × ℝ)) (i : Fin Q.length)
    (pTris' : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
    (q_w : ℝ × ℝ) (F_pert : ℝ × ℝ → ℝ × ℝ) : Prop :=
  let C : Set (ℝ × ℝ) := convexHull ℝ {q : ℝ × ℝ | q ∈ Q}
  let q_i : ℝ × ℝ := Q[i.val]'i.isLt
  let q_next : ℝ × ℝ :=
    Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
  let m_i : ℝ × ℝ := (1 / 2 : ℝ) • q_i + (1 / 2 : ℝ) • q_next
  let T_new : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := (q_i, q_next, q_w)
  let pTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
    pTris'.map (iapPertTri m_i q_w) ++ [T_new]
  IsConformingPolyTri2D Q pTris ∧
  0 < det2D (q_next - q_i) (q_w - q_i) ∧
  q_w ∉ polyEdgeSet2D Q ∧
  ContinuousOn F_pert C ∧
  Set.InjOn F_pert C ∧
  F_pert '' C = {y : ℝ × ℝ | ∃ T ∈ pTris', y ∈ triHull2D (iapPertTri m_i q_w T)} ∧
  (∀ T ∈ pTris',
    ∃ B_inv : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ),
      B_inv '' (triHull2D (iapPertTri m_i q_w T)) ⊆ triHull2D T ∧
      ∀ y ∈ triHull2D (iapPertTri m_i q_w T), F_pert (B_inv y) = y) ∧
  (∀ α ∈ Set.Icc (0 : ℝ) 1,
    F_pert ((1 - α) • q_i + α • m_i) = (1 - α) • q_i + α • q_w ∧
    F_pert ((1 - α) • m_i + α • q_next) = (1 - α) • q_w + α • q_next) ∧
  (∀ r : Fin Q.length, r.val ≠ i.val → ∀ α ∈ Set.Icc (0 : ℝ) 1,
    let qr := Q[r.val]'r.isLt
    let qr1 := Q[(r.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))
    F_pert ((1 - α) • qr + α • qr1) = (1 - α) • qr + α • qr1) ∧
  (F_pert '' C) ∩ triHull2D T_new = segment ℝ q_i q_w ∪ segment ℝ q_w q_next

noncomputable def freudenthalTriDisp2D (V_src V_dst : List (ℝ × ℝ))
    (i j k : ℕ) (lam _β_i β_j β_k : ℝ) : ℝ × ℝ :=
  let w_k := min lam β_k
  let w_j := min lam (β_j + β_k) - w_k
  let w_i := lam - min lam (β_j + β_k)
  w_i • (V_dst.getD i (0, 0) - V_src.getD i (0, 0)) +
    w_j • (V_dst.getD j (0, 0) - V_src.getD j (0, 0)) +
    w_k • (V_dst.getD k (0, 0) - V_src.getD k (0, 0))


noncomputable def subslabLevelInvMap (t₁ t₂ z_hi : ℝ) (v_top : R3)
    (G : ℝ → ℝ × ℝ → ℝ × ℝ) (y : R3) : R3 :=
  if @decide (y 2 ≤ t₁ ∨ v_top 2 ≤ y 2) (Classical.propDecidable _) then y
  else if @decide (y 2 ≤ t₂) (Classical.propDecidable _) then
    let g := G ((y 2 - t₁) / (t₂ - t₁)) (y 0, y 1)
    BraidClosure.mkR3 (y 0 + g.1) (y 1 + g.2) (y 2)
  else if @decide (y 2 ≤ z_hi) (Classical.propDecidable _) then
    let g := G 1 (y 0, y 1)
    BraidClosure.mkR3 (y 0 + g.1) (y 1 + g.2) (y 2)
  else
    let s := (v_top 2 - y 2) / (v_top 2 - z_hi)
    let q := (v_top 0 + (y 0 - v_top 0) / s, v_top 1 + (y 1 - v_top 1) / s)
    let g := G 1 q
    BraidClosure.mkR3 (y 0 + s * g.1) (y 1 + s * g.2) (y 2)

def rimSubst (n : ℕ) (c : Fin n) (u : Fin n) : Fin (n + 1) :=
  if u = c then Fin.last n else Fin.castSucc u


def rimMapTet {n₁ n₂ : ℕ} (φ : Fin n₁ → Fin n₂)
    (t : Fin n₁ × Fin n₁ × Fin n₁ × Fin n₁) :
    Fin n₂ × Fin n₂ × Fin n₂ × Fin n₂ :=
  (φ t.1, φ t.2.1, φ t.2.2.1, φ t.2.2.2)


def rimSubdivTets (n : ℕ) (tets : List (Fin n × Fin n × Fin n × Fin n))
    (σ : Finset (Fin n)) :
    List (Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1)) :=
  tets.flatMap (fun t =>
    if σ ⊆ tetFinset t then
      (σ.sort (· ≤ ·)).map (fun c => rimMapTet (rimSubst n c) t)
    else
      [rimMapTet Fin.castSucc t])


def rimSubdivTris (n : ℕ) (tris : List (Finset (Fin n)))
    (σ : Finset (Fin n)) : List (Finset (Fin (n + 1))) :=
  tris.flatMap (fun f =>
    if σ ⊆ f then
      (σ.sort (· ≤ ·)).map (fun c => f.image (rimSubst n c))
    else
      [f.image Fin.castSucc])


noncomputable abbrev rimSubdivMan (W : CombMan3) (σ : Finset (Fin W.n)) : CombMan3 where
  n := W.n + 1
  pos := Fin.lastCases (W.geomMap (simpBarycenter W.n σ)) W.pos
  tets := rimSubdivTets W.n W.tets σ
  oldBdry := rimSubdivTris W.n W.oldBdry σ


noncomputable def rimSubdivIncl (n : ℕ) (σ : Finset (Fin n)) :
    (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun w i := w (Fin.castSucc i) + w (Fin.last n) * simpBarycenter n σ i
  map_add' x y := by ext i; simp only [Pi.add_apply]; ring
  map_smul' r x := by ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring


def rimCyclicPairEdges {N : ℕ} (C : List (Fin N)) : List (Finset (Fin N)) :=
  (List.finRange C.length).map (fun i =>
    ({C[i.val]'i.isLt,
      C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))} :
        Finset (Fin N)))


def HasRimMidArcDecomp (N : ℕ) (tris : List (Finset (Fin N)))
    (Z M_mid : Finset (Fin N)) : Prop :=
  ∀ m ∈ M_mid,
    ∃ (A_Z B_nonZ : List (Fin N)),
      A_Z ≠ [] ∧
      B_nonZ ≠ [] ∧
      4 ≤ (A_Z ++ B_nonZ).length ∧
      (A_Z ++ B_nonZ).Nodup ∧
      (∀ a ∈ A_Z, a ∈ Z) ∧
      (∀ b ∈ B_nonZ, b ∉ Z) ∧
      (∃ b₀ ∈ B_nonZ, b₀ ∉ Z ∧ b₀ ∉ M_mid) ∧
      List.Perm
        ((tris.filter (fun f => decide (m ∈ f))).map (fun f => f \ {m}))
        (rimCyclicPairEdges (A_Z ++ B_nonZ))

noncomputable def vBoxTauR (c_k d_k Δ_R : ℝ × ℝ) (ρ_d : ℝ) (e_R : R3 × R3) (z : ℝ) : ℝ :=
  (dot2D (sliceEdgePt2D z e_R - c_k) d_k - ρ_d) / dot2D Δ_R d_k


noncomputable def vBoxTauL (c_k d_k Δ_L : ℝ × ℝ) (ρ_d : ℝ) (e_L : R3 × R3) (z : ℝ) : ℝ :=
  (dot2D (sliceEdgePt2D z e_L - c_k) d_k + ρ_d) / dot2D Δ_L d_k


noncomputable def vBoxPtR3D (v_k : R3) (d_k : ℝ × ℝ) (ρ_d : ℝ) (e_R : R3 × R3) (z : ℝ) : R3 :=
  let c_k : ℝ × ℝ := (v_k 0, v_k 1)
  let P_star : R3 := sliceEdgePt3D (v_k 2) e_R
  let Δ_R : ℝ × ℝ := sliceEdgePt2D (v_k 2) e_R - c_k
  sliceEdgePt3D z e_R - (vBoxTauR c_k d_k Δ_R ρ_d e_R z) • (P_star - v_k)


noncomputable def vBoxPtL3D (v_k : R3) (d_k : ℝ × ℝ) (ρ_d : ℝ) (e_L : R3 × R3) (z : ℝ) : R3 :=
  let c_k : ℝ × ℝ := (v_k 0, v_k 1)
  let P_star : R3 := sliceEdgePt3D (v_k 2) e_L
  let Δ_L : ℝ × ℝ := sliceEdgePt2D (v_k 2) e_L - c_k
  sliceEdgePt3D z e_L - (vBoxTauL c_k d_k Δ_L ρ_d e_L z) • (P_star - v_k)


noncomputable def vBoxPtR2D (v_k : R3) (d_k : ℝ × ℝ) (ρ_d : ℝ) (e_R : R3 × R3) (z : ℝ) :
    ℝ × ℝ :=
  let p := vBoxPtR3D v_k d_k ρ_d e_R z
  (p 0, p 1)


noncomputable def vBoxPtL2D (v_k : R3) (d_k : ℝ × ℝ) (ρ_d : ℝ) (e_L : R3 × R3) (z : ℝ) :
    ℝ × ℝ :=
  let p := vBoxPtL3D v_k d_k ρ_d e_L z
  (p 0, p 1)


noncomputable def vBoxBeta (v_k : R3) (d_k : ℝ × ℝ) (ρ_d : ℝ)
    (e_L e_R : R3 × R3) (ext_rest : List (R3 × R3)) (z : ℝ) : List (ℝ × ℝ) :=
  [vBoxPtR2D v_k d_k ρ_d e_R z] ++
    (([e_R] ++ ext_rest ++ [e_L]).map (sliceEdgePt2D z)) ++
    [vBoxPtL2D v_k d_k ρ_d e_L z]


noncomputable def vBoxGammaLo (v_k : R3) (d_k : ℝ × ℝ) (ρ_d : ℝ)
    (e_L e_R : R3 × R3) (down_u : List R3) (z : ℝ) : List (ℝ × ℝ) :=
  [vBoxPtL2D v_k d_k ρ_d e_L z] ++
    (down_u.map (fun u => sliceEdgePt2D z (u, v_k))) ++
    [vBoxPtR2D v_k d_k ρ_d e_R z]


noncomputable def vBoxGammaHi (v_k : R3) (d_k : ℝ × ℝ) (ρ_d : ℝ)
    (e_L e_R : R3 × R3) (up_w : List R3) (z : ℝ) : List (ℝ × ℝ) :=
  [vBoxPtL2D v_k d_k ρ_d e_L z] ++
    (up_w.map (fun w => sliceEdgePt2D z (v_k, w))) ++
    [vBoxPtR2D v_k d_k ρ_d e_R z]


noncomputable def vBoxQlo (v_k : R3) (d_k : ℝ × ℝ) (ρ_d : ℝ)
    (e_L e_R : R3 × R3) (down_u : List R3) (ext_rest : List (R3 × R3)) (z : ℝ) :
    List (ℝ × ℝ) :=
  (vBoxGammaLo v_k d_k ρ_d e_L e_R down_u z).dropLast ++
    (vBoxBeta v_k d_k ρ_d e_L e_R ext_rest z).dropLast


noncomputable def vBoxQhi (v_k : R3) (d_k : ℝ × ℝ) (ρ_d : ℝ)
    (e_L e_R : R3 × R3) (up_w : List R3) (ext_rest : List (R3 × R3)) (z : ℝ) :
    List (ℝ × ℝ) :=
  (vBoxGammaHi v_k d_k ρ_d e_L e_R up_w z).dropLast ++
    (vBoxBeta v_k d_k ρ_d e_L e_R ext_rest z).dropLast


def LocalVertexBoxSpec (K : List (R3 × R3 × R3))
    (R₀ z_prev z_next : ℝ) (v_k : R3)
    (C_lo C_hi : List (R3 × R3)) (u_lo u_hi : ℕ)
    (e_L e_R : R3 × R3) (down_u up_w : List R3) (ext_rest : List (R3 × R3))
    (d_k : ℝ × ℝ) (ρ_d ρ_n ε_k : ℝ) : Prop :=
  let c_k : ℝ × ℝ := (v_k 0, v_k 1)
  let n_k : ℝ × ℝ := (-d_k.2, d_k.1)
  let B_k : Set (ℝ × ℝ) := rotRect2D c_k d_k n_k ρ_d ρ_n
  let B_k_open : Set (ℝ × ℝ) := openRotRect2D c_k d_k n_k ρ_d ρ_n
  let C_lo' : List (R3 × R3) := rotEdgeList C_lo u_lo
  let C_hi' : List (R3 × R3) := rotEdgeList C_hi u_hi
  2 < R₀ ∧ 0 < ε_k ∧
  u_lo < C_lo.length ∧ u_hi < C_hi.length ∧
  z_prev < v_k 2 - 2 * ε_k ∧ v_k 2 + 2 * ε_k < z_next ∧
  d_k.1 ^ 2 + d_k.2 ^ 2 = 1 ∧
  0 < ρ_d ∧ 0 < ρ_n ∧
  (∀ p ∈ B_k, |p.1| < R₀ / 2 ∧ |p.2| < R₀ / 2) ∧
  1 ≤ down_u.length ∧ 1 ≤ up_w.length ∧ e_L ≠ e_R ∧
  C_lo' = [e_L] ++ down_u.map (fun u => (u, v_k)) ++ [e_R] ++ ext_rest ∧
  C_hi' = [e_L] ++ up_w.map (fun w => (v_k, w)) ++ [e_R] ++ ext_rest ∧
  StradEdgeCycleAt K z_prev (v_k 2) C_lo' ∧
  StradEdgeCycleAt K (v_k 2) z_next C_hi' ∧
  (∀ t ∈ K, ∀ v ∈ surfTriVerts t, v 2 ≤ z_prev ∨ v = v_k ∨ z_next ≤ v 2) ∧
  (∀ h0 : 0 < down_u.length, down_u[0]'h0 = e_L.1) ∧
  (∀ hL : down_u.length - 1 < down_u.length, down_u[down_u.length - 1]'hL = e_R.1) ∧
  (∀ h0 : 0 < up_w.length, up_w[0]'h0 = e_L.2) ∧
  (∀ hL : up_w.length - 1 < up_w.length, up_w[up_w.length - 1]'hL = e_R.2) ∧
  (∀ u ∈ down_u, u 2 ≤ z_prev) ∧
  (∀ w ∈ up_w, z_next ≤ w 2) ∧
  (∀ e ∈ ([e_R] ++ ext_rest ++ [e_L]), e.1 2 ≤ z_prev ∧ z_next ≤ e.2 2) ∧
  (∃ t_L ∈ K, surfTriVerts t_L = {v_k, e_L.1, e_L.2}) ∧
  (∃ t_R ∈ K, surfTriVerts t_R = {v_k, e_R.1, e_R.2}) ∧
  (∀ s : ℕ, ∀ hs : s + 1 < down_u.length,
    ∃ t ∈ K, surfTriVerts t =
      {v_k, down_u[s]'(Nat.lt_of_succ_lt hs), down_u[s + 1]'hs}) ∧
  (∀ s : ℕ, ∀ hs : s + 1 < up_w.length,
    ∃ t ∈ K, surfTriVerts t =
      {v_k, up_w[s]'(Nat.lt_of_succ_lt hs), up_w[s + 1]'hs}) ∧
  (∀ t ∈ K, v_k ∈ surfTriVerts t →
    surfTriVerts t = {v_k, e_L.1, e_L.2} ∨
    surfTriVerts t = {v_k, e_R.1, e_R.2} ∨
    (∃ s : ℕ, ∃ hs : s + 1 < down_u.length,
      surfTriVerts t = {v_k, down_u[s]'(Nat.lt_of_succ_lt hs), down_u[s + 1]'hs}) ∨
    (∃ s : ℕ, ∃ hs : s + 1 < up_w.length,
      surfTriVerts t = {v_k, up_w[s]'(Nat.lt_of_succ_lt hs), up_w[s + 1]'hs})) ∧
  (∀ t ∈ K, v_k ∉ surfTriVerts t →
    ∀ y ∈ surfTriHull t, |y 2 - v_k 2| ≤ ε_k → (y 0, y 1) ∉ B_k) ∧
  0 < dot2D (sliceEdgePt2D (v_k 2) e_R - c_k) d_k ∧
  dot2D (sliceEdgePt2D (v_k 2) e_L - c_k) d_k < 0 ∧
  (∀ z ∈ Set.Icc (v_k 2 - ε_k) (v_k 2 + ε_k),
    let aL := vBoxPtL2D v_k d_k ρ_d e_L z
    let aR := vBoxPtR2D v_k d_k ρ_d e_R z
    let AL := vBoxPtL3D v_k d_k ρ_d e_L z
    let AR := vBoxPtR3D v_k d_k ρ_d e_R z
    0 < vBoxTauL c_k d_k (sliceEdgePt2D (v_k 2) e_L - c_k) ρ_d e_L z ∧
    0 < vBoxTauR c_k d_k (sliceEdgePt2D (v_k 2) e_R - c_k) ρ_d e_R z ∧
    AL ∈ convexHull ℝ ({v_k, e_L.1, e_L.2} : Set R3) ∧
    AR ∈ convexHull ℝ ({v_k, e_R.1, e_R.2} : Set R3) ∧
    AL 2 = z ∧ AR 2 = z ∧
    liftPt2D z aL = AL ∧ liftPt2D z aR = AR ∧
    dot2D (aL - c_k) d_k = -ρ_d ∧ |dot2D (aL - c_k) n_k| < ρ_n ∧
    dot2D (aR - c_k) d_k = ρ_d ∧ |dot2D (aR - c_k) n_k| < ρ_n ∧
    dot2D (sliceEdgePt2D z e_L - c_k) d_k < -ρ_d ∧
    ρ_d < dot2D (sliceEdgePt2D z e_R - c_k) d_k ∧
    (z < v_k 2 → ∀ u ∈ down_u, sliceEdgePt2D z (u, v_k) ∈ B_k_open) ∧
    (v_k 2 < z → ∀ w ∈ up_w, sliceEdgePt2D z (v_k, w) ∈ B_k_open))

def TetBarySpec : Prop :=
  ∀ (T S : Tet3), 0 < tetDet T →
    (∀ x : R3, x ∈ polyCellSet (tetCell T) ↔
      0 ≤ tetBary0 T x ∧ 0 ≤ tetBary1 T x ∧ 0 ≤ tetBary2 T x ∧ 0 ≤ tetBary3 T x) ∧
    (∀ x : R3, x ∈ interior (polyCellSet (tetCell T)) ↔
      0 < tetBary0 T x ∧ 0 < tetBary1 T x ∧ 0 < tetBary2 T x ∧ 0 < tetBary3 T x) ∧
    (interior (polyCellSet (tetCell T))).Nonempty ∧
    (∀ (b₀ b₁ b₂ b₃ : ℝ), b₀ + b₁ + b₂ + b₃ = 1 →
      let x := b₀ • T.1 + b₁ • T.2.1 + b₂ • T.2.2.1 + b₃ • T.2.2.2
      tetBary0 T x = b₀ ∧ tetBary1 T x = b₁ ∧ tetBary2 T x = b₂ ∧ tetBary3 T x = b₃ ∧
      tetAffineMap T S x = b₀ • S.1 + b₁ • S.2.1 + b₂ • S.2.2.1 + b₃ • S.2.2.2) ∧
    (∀ x : R3,
      x = tetBary0 T x • T.1 + tetBary1 T x • T.2.1 +
          tetBary2 T x • T.2.2.1 + tetBary3 T x • T.2.2.2)

noncomputable def stdUnfold_scale12 (M Mp t : ℝ) : ℝ :=
  min (12 * max 0 t) (max 0 t + Mp - M) - min (12 * max 0 (-t)) (max 0 (-t) + Mp - M)


noncomputable def stdUnfold_unscale12 (M Mp s : ℝ) : ℝ :=
  max ((1 / 12 : ℝ) * max 0 s) (max 0 s - (Mp - M)) -
    max ((1 / 12 : ℝ) * max 0 (-s)) (max 0 (-s) - (Mp - M))


noncomputable def stdUnfold_contourU (M z R : ℝ) : ℝ :=
  2 * R - z - max 0 (z - M) + max 0 (-z - M)


noncomputable def stdUnfold_uToV (u R : ℝ) : ℝ :=
  u - (1 / 2 : ℝ) * max 0 (u - R) + (3 / 2 : ℝ) * max 0 (u - 3 * R) +
    22 * max 0 (u - (7 / 2 : ℝ) * R) - 12 * max 0 (u - (15 / 4 : ℝ) * R)


noncomputable def stdUnfold_vToU (v R : ℝ) : ℝ :=
  v + max 0 (v - R) - (3 / 2 : ℝ) * max 0 (v - 2 * R) -
    (11 / 24 : ℝ) * max 0 (v - 3 * R) + (1 / 24 : ℝ) * max 0 (v - 9 * R)


noncomputable def stdUnfold_Omega (x : R3) : R3 :=
  let R : ℝ := bdryCubeNorm x
  let M : ℝ := max (|x 0|) (|x 1|)
  let u : ℝ := stdUnfold_contourU M (x 2) R
  let v : ℝ := stdUnfold_uToV u R
  let Mp : ℝ := min v (min (3 * R) (12 * R - v))
  let w₂ : ℝ := max (-3 * R) (min (3 * R) (6 * R - v))
  BraidClosure.mkR3 (stdUnfold_scale12 M Mp (x 0)) (stdUnfold_scale12 M Mp (x 1)) w₂


noncomputable def stdUnfold_OmegaInv (w : R3) : R3 :=
  let R : ℝ := (1 / 3 : ℝ) * bdryCubeNorm w
  let Mp : ℝ := max (|w 0|) (|w 1|)
  let v : ℝ := stdUnfold_contourU Mp (w 2) (3 * R)
  let u : ℝ := stdUnfold_vToU v R
  let M : ℝ := min u (min R (4 * R - u))
  let x₂ : ℝ := max (-R) (min R (2 * R - u))
  BraidClosure.mkR3 (stdUnfold_unscale12 M Mp (w 0)) (stdUnfold_unscale12 M Mp (w 1)) x₂


noncomputable def stdUnfold_fundNormals : List R3 :=
  [BraidClosure.mkR3 (-1) 0 1,
   BraidClosure.mkR3 1 0 1,
   BraidClosure.mkR3 2 0 1,
   BraidClosure.mkR3 4 0 1,
   BraidClosure.mkR3 (-1) 22 1,
   BraidClosure.mkR3 3 11 4,
   BraidClosure.mkR3 1 11 3]


noncomputable def stdUnfold_horizNormals : List R3 :=
  [BraidClosure.mkR3 1 0 0,
   BraidClosure.mkR3 0 1 0,
   BraidClosure.mkR3 1 (-1) 0,
   BraidClosure.mkR3 1 1 0]


noncomputable def stdUnfold_allD4 : List (ℝ × ℝ × Bool) :=
  [(1, 1, false), (1, -1, false), (-1, 1, false), (-1, -1, false),
   (1, 1, true),  (1, -1, true),  (-1, 1, true),  (-1, -1, true)]


noncomputable def stdUnfold_d4Act (g : ℝ × ℝ × Bool) (x : R3) : R3 :=
  match g.2.2 with
  | true => BraidClosure.mkR3 (g.1 * x 1) (g.2.1 * x 0) (x 2)
  | false => BraidClosure.mkR3 (g.1 * x 0) (g.2.1 * x 1) (x 2)


noncomputable def stdUnfold_d4Adj (g : ℝ × ℝ × Bool) (n : R3) : R3 :=
  match g.2.2 with
  | true => BraidClosure.mkR3 (g.2.1 * n 1) (g.1 * n 0) (n 2)
  | false => BraidClosure.mkR3 (g.1 * n 0) (g.2.1 * n 1) (n 2)


noncomputable def stdUnfold_planes : List (R3 × ℝ) :=
  (stdUnfold_horizNormals ++
    stdUnfold_allD4.flatMap (fun g => stdUnfold_fundNormals.map (stdUnfold_d4Adj g))).map
    (fun n => (n, (0 : ℝ)))


noncomputable def stdUnfold_mkLin3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℝ) : R3 →ₗ[ℝ] R3 where
  toFun y := BraidClosure.mkR3
    (a00 * y 0 + a01 * y 1 + a02 * y 2)
    (a10 * y 0 + a11 * y 1 + a12 * y 2)
    (a20 * y 0 + a21 * y 1 + a22 * y 2)
  map_add' x y := by
    ext i
    fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
  map_smul' r x := by
    ext i
    fin_cases i <;> simp [BraidClosure.mkR3] <;> ring


noncomputable def stdUnfold_d4ActLin (g : ℝ × ℝ × Bool) : R3 →ₗ[ℝ] R3 where
  toFun x := stdUnfold_d4Act g x
  map_add' x y := by
    rcases g with ⟨s0, s1, b⟩
    cases b <;> ext i <;> fin_cases i <;> simp [stdUnfold_d4Act, BraidClosure.mkR3] <;> ring
  map_smul' r x := by
    rcases g with ⟨s0, s1, b⟩
    cases b <;> ext i <;> fin_cases i <;> simp [stdUnfold_d4Act, BraidClosure.mkR3] <;> ring


noncomputable def stdUnfold_d4AdjLin (g : ℝ × ℝ × Bool) : R3 →ₗ[ℝ] R3 where
  toFun n := stdUnfold_d4Adj g n
  map_add' x y := by
    rcases g with ⟨s0, s1, b⟩
    cases b <;> ext i <;> fin_cases i <;> simp [stdUnfold_d4Adj, BraidClosure.mkR3] <;> ring
  map_smul' r x := by
    rcases g with ⟨s0, s1, b⟩
    cases b <;> ext i <;> fin_cases i <;> simp [stdUnfold_d4Adj, BraidClosure.mkR3] <;> ring

def annFixedTail2D (R₀ y_L y_R : ℝ) (c_k d_k : ℝ × ℝ) (ρ_d ρ_n : ℝ) : List (ℝ × ℝ) :=
  [vboxPtDN c_k d_k (-ρ_d) (-ρ_n),
   vboxPtDN c_k d_k ρ_d (-ρ_n),
   vboxPtDN c_k d_k ρ_d ρ_n,
   vboxPtDN c_k d_k (-ρ_d) ρ_n,
   c_k,
   (-R₀, -R₀), (R₀, -R₀), (R₀, y_R), (R₀, R₀), (-R₀, R₀), (-R₀, y_L)]


def annMeshVerts2D (R₀ y_L y_R : ℝ) (c_k d_k : ℝ × ℝ) (ρ_d ρ_n : ℝ)
    (β : List (ℝ × ℝ)) : List (ℝ × ℝ) :=
  β ++ annFixedTail2D R₀ y_L y_R c_k d_k ρ_d ρ_n


def annEvalIdxTri (V : List (ℝ × ℝ)) (e : ℕ × ℕ × ℕ) :
    (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) :=
  (V.getD e.1 (0, 0), V.getD e.2.1 (0, 0), V.getD e.2.2 (0, 0))


def annFanIdxTris (L : ℕ) : List (ℕ × ℕ × ℕ) :=
  [(L + 4, L + 0, L + 1),
   (L + 4, L + 1, 0),
   (L + 4, 0, L + 2),
   (L + 4, L + 2, L + 3),
   (L + 4, L + 3, L - 1),
   (L + 4, L - 1, L + 0)]


def annOuterRimIdx (L : ℕ) : List (ℕ × ℕ) :=
  [(L + 5, L + 6), (L + 6, L + 7), (L + 7, L + 8),
   (L + 8, L + 9), (L + 9, L + 10), (L + 10, L + 5)]


def annBdryIdx (L : ℕ) : List (ℕ × ℕ) :=
  [(L + 0, L + 1), (L + 1, 0), (0, L + 2),
   (L + 2, L + 3), (L + 3, L - 1), (L - 1, L + 0)]


def IsIndexedAnnularMesh2D (R₀ y_L y_R : ℝ) (c_k d_k : ℝ × ℝ) (ρ_d ρ_n : ℝ)
    (β : List (ℝ × ℝ)) (idxTris_Ω : List (ℕ × ℕ × ℕ)) : Prop :=
  let L := β.length
  let V := annMeshVerts2D R₀ y_L y_R c_k d_k ρ_d ρ_n β
  let idxTris_fan := annFanIdxTris L
  let idxTris_full := idxTris_fan ++ idxTris_Ω
  |y_L| < R₀ / 2 ∧ |y_R| < R₀ / 2 ∧
  V.Nodup ∧
  idxTris_Ω ≠ [] ∧
  (∀ e ∈ idxTris_full,
    e.1 < V.length ∧ e.2.1 < V.length ∧ e.2.2 < V.length ∧
    0 < det2D ((annEvalIdxTri V e).2.1 - (annEvalIdxTri V e).1)
              ((annEvalIdxTri V e).2.2 - (annEvalIdxTri V e).1)) ∧
  List.Pairwise (fun e₁ e₂ =>
    Disjoint (triInt2D (annEvalIdxTri V e₁)) (triInt2D (annEvalIdxTri V e₂))) idxTris_full ∧
  (⋃ e ∈ idxTris_Ω, triHull2D (annEvalIdxTri V e)) =
    closedSquare2 R₀ \ openRotRect2D c_k d_k (-d_k.2, d_k.1) ρ_d ρ_n ∧
  (⋃ e ∈ idxTris_fan, triHull2D (annEvalIdxTri V e)) =
    rotRect2D c_k d_k (-d_k.2, d_k.1) ρ_d ρ_n ∧
  (⋃ e ∈ idxTris_full, triHull2D (annEvalIdxTri V e)) = closedSquare2 R₀ ∧
  (∀ e₁ ∈ idxTris_full, ∀ e₂ ∈ idxTris_full,
    triHull2D (annEvalIdxTri V e₁) ∩ triHull2D (annEvalIdxTri V e₂) =
      convexHull ℝ
        (({V.getD e₁.1 (0, 0), V.getD e₁.2.1 (0, 0), V.getD e₁.2.2 (0, 0)} : Set (ℝ × ℝ)) ∩
         {V.getD e₂.1 (0, 0), V.getD e₂.2.1 (0, 0), V.getD e₂.2.2 (0, 0)})) ∧
  (∀ i : Fin (L - 1), ∃ e ∈ idxTris_Ω,
    ({i.val, i.val + 1} : Set ℕ) ⊆ ({e.1, e.2.1, e.2.2} : Set ℕ)) ∧
  (∀ k : Fin 6,
    let r := (annOuterRimIdx L)[k.val]'(by simp [annOuterRimIdx])
    ∃ e ∈ idxTris_Ω, ({r.1, r.2} : Set ℕ) ⊆ ({e.1, e.2.1, e.2.2} : Set ℕ)) ∧
  (∀ k : Fin 6,
    let b := (annBdryIdx L)[k.val]'(by simp [annBdryIdx])
    ∃ e ∈ idxTris_Ω, ({b.1, b.2} : Set ℕ) ⊆ ({e.1, e.2.1, e.2.2} : Set ℕ))


noncomputable def annLexSortTriple {α : Type*} (ka kb kc : ℝ × ℝ) (a b c : α) :
    α × α × α :=
  let lab := @decide (LexLt2D ka kb) (Classical.propDecidable _)
  let lbc := @decide (LexLt2D kb kc) (Classical.propDecidable _)
  let lac := @decide (LexLt2D ka kc) (Classical.propDecidable _)
  if lab then
    if lbc then (a, b, c)
    else if lac then (a, c, b)
    else (c, a, b)
  else
    if lac then (b, a, c)
    else if lbc then (b, c, a)
    else (c, b, a)


noncomputable def annLexSortPos (ka kb kc : ℝ × ℝ) : Bool :=
  let lab := @decide (LexLt2D ka kb) (Classical.propDecidable _)
  let lbc := @decide (LexLt2D kb kc) (Classical.propDecidable _)
  let lac := @decide (LexLt2D ka kc) (Classical.propDecidable _)
  if lab then
    if lbc then true else if lac then false else true
  else
    if lac then false else if lbc then true else false


noncomputable def annLexKfPrismPairs (V_lo V_hi : List (ℝ × ℝ))
    (e : ℕ × ℕ × ℕ) (z_lo z_hi : ℝ) : List (Tet3 × Tet3) :=
  let ka := V_lo.getD e.1 (0, 0)
  let kb := V_lo.getD e.2.1 (0, 0)
  let kc := V_lo.getD e.2.2 (0, 0)
  let s_lo := annLexSortTriple ka kb kc ka kb kc
  let s_hi := annLexSortTriple ka kb kc
    (V_hi.getD e.1 (0, 0)) (V_hi.getD e.2.1 (0, 0)) (V_hi.getD e.2.2 (0, 0))
  let U₀ := liftPt2D z_lo s_lo.1
  let V₀ := liftPt2D z_lo s_lo.2.1
  let W₀ := liftPt2D z_lo s_lo.2.2
  let U₁ := liftPt2D z_hi s_hi.1
  let V₁ := liftPt2D z_hi s_hi.2.1
  let W₁ := liftPt2D z_hi s_hi.2.2
  let U₁' := liftPt2D z_hi s_lo.1
  let V₁' := liftPt2D z_hi s_lo.2.1
  let W₁' := liftPt2D z_hi s_lo.2.2
  if annLexSortPos ka kb kc then
    [((U₀, V₀, W₀, W₁), (U₀, V₀, W₀, W₁')),
     ((U₀, V₀, W₁, V₁), (U₀, V₀, W₁', V₁')),
     ((U₀, U₁, V₁, W₁), (U₀, U₁', V₁', W₁'))]
  else
    [((U₀, V₀, W₁, W₀), (U₀, V₀, W₁', W₀)),
     ((U₀, V₀, V₁, W₁), (U₀, V₀, V₁', W₁')),
     ((U₀, U₁, W₁, V₁), (U₀, U₁', W₁', V₁'))]


noncomputable def annBary2 (U V W p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let D := det2D (V - U) (W - U)
  let bV := det2D (p - U) (W - U) / D
  let bW := det2D (V - U) (p - U) / D
  (1 - bV - bW, bV, bW)


noncomputable def annKfSliceDisp (U V W dU dV dW : ℝ × ℝ) (lam : ℝ) (p : ℝ × ℝ) :
    ℝ × ℝ :=
  let b := annBary2 U V W p
  let bV := b.2.1
  let bW := b.2.2
  let cU := max 0 (lam - bV - bW)
  let cV := max 0 (min lam (bV + bW) - bW)
  let cW := min lam bW
  cU • dU + cV • dV + cW • dW

def arrEulerLocalCone (planes : List (R3 × ℝ)) (v τ : ArrSign planes.length) : Set R3 :=
  {u : R3 | ∀ i : Fin planes.length, v i = 1 →
    let n := (planes[i.val]'i.isLt).1
    (τ i ≠ 2 → inner ℝ n u ≤ 0) ∧
    (τ i ≠ 0 → 0 ≤ inner ℝ n u)}


noncomputable def arrEulerLocalSign (planes : List (R3 × ℝ)) (v : ArrSign planes.length)
    (u : R3) (i : Fin planes.length) : Fin 3 :=
  if v i = 1 then
    let n := (planes[i.val]'i.isLt).1
    if inner ℝ n u < 0 then 0
    else if inner ℝ n u = 0 then 1
    else 2
  else v i


noncomputable def arrEulerSuppVec (planes : List (R3 × ℝ))
    (v τ : ArrSign planes.length) : R3 :=
  ∑ i : Fin planes.length,
    if v i = 1 then
      if τ i = 0 then -(planes[i.val]'i.isLt).1
      else if τ i = 2 then (planes[i.val]'i.isLt).1
      else 0
    else 0


def arrEulerSlice (planes : List (R3 × ℝ)) (v τ : ArrSign planes.length) : Set R3 :=
  {u : R3 | u ∈ arrEulerLocalCone planes v τ ∧ inner ℝ (arrEulerSuppVec planes v τ) u = 1}


noncomputable def arrEulerEdgeRayPt (planes : List (R3 × ℝ)) (R_box : ℝ)
    (v τ e : ArrSign planes.length) : R3 :=
  let diff := arrBary planes R_box e - arrBary planes R_box v
  (inner ℝ (arrEulerSuppVec planes v τ) diff)⁻¹ • diff


def ArrLocalSliceHullSpec (planes : List (R3 × ℝ)) (R_box : ℝ) : Prop :=
  ∀ τ ∈ arrRealizable planes R_box, ∀ v ∈ arrVerts0 planes R_box τ,
    let p_v := arrBary planes R_box v
    let ξ := arrEulerSuppVec planes v τ
    let E_v := @Finset.filter _
      (fun e : ArrSign planes.length => arrRank planes e = 1 ∧ arrSignLe v e ∧ arrSignLe e τ)
      (Classical.decPred _) (arrRealizable planes R_box)
    (∀ x ∈ arrClosedFace planes R_box τ, x - p_v ∈ arrEulerLocalCone planes v τ) ∧
    (∀ u ∈ arrEulerLocalCone planes v τ, u ≠ 0 → 0 < inner ℝ ξ u) ∧
    IsCompact (arrEulerSlice planes v τ) ∧
    Convex ℝ (arrEulerSlice planes v τ) ∧
    (∀ u ∈ arrEulerLocalCone planes v τ,
      let σ := arrEulerLocalSign planes v u
      σ ∈ arrRealizable planes R_box ∧
      arrSignLe v σ ∧
      arrSignLe σ τ ∧
      u ∈ arrDirSubmod planes σ ∧
      (u ≠ 0 → 1 ≤ arrRank planes σ)) ∧
    (∀ σ ∈ arrRealizable planes R_box, arrSignLe v σ → arrSignLe σ τ →
      ∀ x ∈ arrRelInt planes R_box σ, ∀ c : ℝ, 0 < c →
        arrEulerLocalSign planes v (c • (x - p_v)) = σ) ∧
    (∀ e ∈ E_v,
      arrEulerEdgeRayPt planes R_box v τ e ∈ arrEulerSlice planes v τ ∧
      arrEulerLocalSign planes v (arrEulerEdgeRayPt planes R_box v τ e) = e ∧
      ∃ w ∈ arrVerts0 planes R_box e,
        w ≠ v ∧
        arrVerts0 planes R_box e = {v, w} ∧
        ∃ c : ℝ, 0 < c ∧ arrEulerEdgeRayPt planes R_box v τ e = c • (arrBary planes R_box w - p_v)) ∧
    (∀ u ∈ arrEulerSlice planes v τ,
      arrRank planes (arrEulerLocalSign planes v u) = 1 →
      let e := arrEulerLocalSign planes v u
      e ∈ E_v ∧ u = arrEulerEdgeRayPt planes R_box v τ e) ∧
    (∀ f ∈ arrRealizable planes R_box, arrSignLe v f → arrSignLe f τ →
      {u : R3 | u ∈ arrEulerSlice planes v τ ∧ arrSignLe (arrEulerLocalSign planes v u) f} =
        convexHull ℝ ((arrEulerEdgeRayPt planes R_box v τ) ''
          ({e : ArrSign planes.length | e ∈ E_v ∧ arrSignLe e f})))


noncomputable def arrHomSign (normals : List R3) (v : R3) (i : Fin normals.length) : Fin 3 :=
  let n := normals[i.val]'i.isLt
  if inner ℝ n v < 0 then 0
  else if inner ℝ n v = 0 then 1
  else 2


def arrHomDirSubmod (normals : List R3) (σ : ArrSign normals.length) : Submodule ℝ R3 where
  carrier := {v : R3 | ∀ i : Fin normals.length, σ i = 1 → inner ℝ (normals[i.val]'i.isLt) v = 0}
  add_mem' {a b} ha hb i hi := by rw [inner_add_right, ha i hi, hb i hi, add_zero]
  zero_mem' i _ := inner_zero_right _
  smul_mem' r {a} ha i hi := by rw [inner_smul_right, ha i hi, mul_zero]


noncomputable def arrHomRank (normals : List R3) (σ : ArrSign normals.length) : ℕ :=
  Module.finrank ℝ (arrHomDirSubmod normals σ)


noncomputable def arrHomRealizable (normals : List R3) : Finset (ArrSign normals.length) :=
  @Finset.filter _ (fun σ : ArrSign normals.length => ∃ v : R3, arrHomSign normals v = σ)
    (Classical.decPred _) Finset.univ

def phiBisect {n : ℕ} (oldV u : Fin n) : Fin (n + 1) :=
  if u = oldV then Fin.last n else u.castSucc


def mapTet4 {n₁ n₂ : ℕ} (φ : Fin n₁ → Fin n₂)
    (t : Fin n₁ × Fin n₁ × Fin n₁ × Fin n₁) :
    Fin n₂ × Fin n₂ × Fin n₂ × Fin n₂ :=
  (φ t.1, φ t.2.1, φ t.2.2.1, φ t.2.2.2)


def stellarBisectEmitTet {n : ℕ} (a b : Fin n)
    (t : Fin n × Fin n × Fin n × Fin n) :
    List (Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1)) :=
  if decide (a ∈ tetFinset t ∧ b ∈ tetFinset t) then
    [mapTet4 (phiBisect b) t, mapTet4 (phiBisect a) t]
  else
    [mapTet4 Fin.castSucc t]


noncomputable def stellarBisectPos (K : CombMan3) (a b : Fin K.n) (lam : ℝ) :
    Fin (K.n + 1) → R3 :=
  Fin.lastCases (lam • K.pos a + (1 - lam) • K.pos b) K.pos


noncomputable abbrev stellarBisectMan (K : CombMan3) (a b : Fin K.n) (lam : ℝ) : CombMan3 where
  n := K.n + 1
  pos := stellarBisectPos K a b lam
  tets := K.tets.flatMap (stellarBisectEmitTet a b)
  oldBdry := []


noncomputable def stellarBisectIncl (K : CombMan3) (a b : Fin K.n) (lam : ℝ) :
    (Fin (K.n + 1) → ℝ) →ₗ[ℝ] (Fin K.n → ℝ) where
  toFun := fun w i =>
    w i.castSucc + w (Fin.last K.n) * (if i = a then lam else if i = b then 1 - lam else 0)
  map_add' := fun w₁ w₂ => by
    funext i; simp only [Pi.add_apply]; ring
  map_smul' := fun r w => by
    funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring


noncomputable def stellarBisectInv (K : CombMan3) (a b : Fin K.n) (lam : ℝ)
    (z : Fin K.n → ℝ) : Fin (K.n + 1) → ℝ :=
  let theta : ℝ := max 0 (min (z a / lam) (z b / (1 - lam)))
  Fin.lastCases theta (fun i =>
    z i - (if i = a then lam else if i = b then 1 - lam else 0) * theta)

noncomputable def sedp_earU (A B C p : ℝ × ℝ) : ℝ :=
  let M : ℝ × ℝ := (1 / 2 : ℝ) • (A + C)
  2 * det2D (p - M) (B - M) / det2D (C - A) (B - M)


noncomputable def sedp_earT (A B C p : ℝ × ℝ) : ℝ :=
  let M : ℝ × ℝ := (1 / 2 : ℝ) • (A + C)
  det2D (C - A) (p - M) / det2D (C - A) (B - M)


def sedp_earDiamond (A B C : ℝ × ℝ) (η : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ |
    let u := sedp_earU A B C p
    let t := sedp_earT A B C p
    |u| ≤ 1 ∧ -η * (1 - |u|) ≤ t ∧ t ≤ (1 + η) * (1 - |u|)}


noncomputable def sedp_phiEar (η h t : ℝ) : ℝ :=
  t - (1 / (1 + η)) * max 0 (t + η * h) +
    ((1 + 2 * η) / (η * (1 + η))) * max 0 (t - h) -
    (1 / η) * max 0 (t - (1 + η) * h)


noncomputable def sedp_phiEarInv (η h w : ℝ) : ℝ :=
  w + (1 / η) * max 0 (w + η * h) -
    ((1 + 2 * η) / (η * (1 + η))) * max 0 w +
    (1 / (1 + η)) * max 0 (w - (1 + η) * h)


noncomputable def sedp_psiEar (A B C : ℝ × ℝ) (η : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let M : ℝ × ℝ := (1 / 2 : ℝ) • (A + C)
  let h : ℝ := max 0 (1 - |sedp_earU A B C p|)
  let t : ℝ := sedp_earT A B C p
  p + (sedp_phiEar η h t - t) • (B - M)


noncomputable def sedp_psiEarInv (A B C : ℝ × ℝ) (η : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  let M : ℝ × ℝ := (1 / 2 : ℝ) • (A + C)
  let h : ℝ := max 0 (1 - |sedp_earU A B C q|)
  let t : ℝ := sedp_earT A B C q
  q + (sedp_phiEarInv η h t - t) • (B - M)

def IsOneDimLinkSubdiv {n₀ n₁ : ℕ}
    (lkEdges₀ : List (Finset (Fin n₀)))
    (lkEdges : List (Finset (Fin n₁)))
    (ι : Fin n₀ → Fin n₁)
    (Sub : Finset (Fin n₀) → Prop)
    (μ : Finset (Fin n₀) → Fin n₁)
    (emit : Finset (Fin n₀) → List (Finset (Fin n₁))) : Prop :=
  let lkVerts₀ := Finset.univ.filter (fun w => ∃ s₀ ∈ lkEdges₀, w ∈ s₀)
  lkEdges = lkEdges₀.flatMap emit ∧
  Set.InjOn ι (lkVerts₀ : Set (Fin n₀)) ∧
  (∀ s₁ ∈ lkEdges₀, ∀ s₂ ∈ lkEdges₀, Sub s₁ → Sub s₂ → μ s₁ = μ s₂ → s₁ = s₂) ∧
  (∀ w ∈ lkVerts₀, ∀ s₀ ∈ lkEdges₀, Sub s₀ → ι w ≠ μ s₀) ∧
  (∀ s₀ ∈ lkEdges₀, ¬ Sub s₀ →
    ∃ p q : Fin n₀, p ≠ q ∧ s₀ = {p, q} ∧ emit s₀ = [{ι p, ι q}]) ∧
  (∀ s₀ ∈ lkEdges₀, Sub s₀ →
    ∃ p q : Fin n₀, p ≠ q ∧ s₀ = {p, q} ∧ emit s₀ = [{ι p, μ s₀}, {ι q, μ s₀}])

def IsCoplanarPlanePair (h₁ h₂ : R3 × ℝ) : Prop :=
  crossR3 h₁.1 h₂.1 = 0 ∧ h₁.2 • h₂.1 = h₂.2 • h₁.1


noncomputable def pullbackPlane3 (M : R3 →ᵃ[ℝ] R3) (h : R3 × ℝ) : R3 × ℝ :=
  (LinearMap.adjoint M.linear h.1, h.2 - inner ℝ h.1 (M 0))


def IsCleanDeckChamberSystem (d₀ : ℝ) (D_til : Set R3) (Θ : R3 → R3)
    (planes_til : List (R3 × ℝ))
    (cleanPieces : List (PolyCell3 × (R3 →ᵃ[ℝ] R3)))
    (deckPlanes richPlanes : List (R3 × ℝ)) : Prop :=
  0 < d₀ ∧ d₀ < 1 / 2 ∧
  D_til ⊆ closedCube3 1 ∧
  Set.MapsTo Θ D_til D_til ∧
  (∀ x ∈ D_til, Θ (Θ x) = x ∧ ∃ i : Fin 3, d₀ ≤ |Θ x i - x i|) ∧
  (∀ x ∈ D_til, max (|Θ x 0|) (|Θ x 1|) = 1 ↔ max (|x 0|) (|x 1|) = 1) ∧
  (∀ h ∈ pullbackCubePlanes 1, h ∈ deckPlanes) ∧
  (∀ h ∈ deckPlanes, h.1 ≠ 0 ∧ h ∈ richPlanes) ∧
  (∀ p ∈ planes_til, p.1 ≠ 0 → p ∈ richPlanes) ∧
  (∀ h ∈ richPlanes, h.1 ≠ 0) ∧
  (∀ P ∈ cleanPieces,
    (interior (polyCellSet P.1)).Nonempty ∧
    (∀ h ∈ P.1, h.1 ≠ 0 ∧ (h ∈ deckPlanes ∨ (-h.1, -h.2) ∈ deckPlanes)) ∧
    polyCellSet P.1 ⊆ D_til ∧
    Function.Bijective P.2 ∧
    Set.EqOn Θ P.2 (polyCellSet P.1) ∧
    (∀ h ∈ deckPlanes, pullbackPlane3 P.2 h ∈ richPlanes ∧
      ∃ h_push ∈ richPlanes, ∀ y : R3,
        inner ℝ h_push.1 y = h_push.2 ↔ ∃ x : R3, P.2 x = y ∧ inner ℝ h.1 x = h.2) ∧
    (∀ p ∈ planes_til, p.1 ≠ 0 → pullbackPlane3 P.2 p ∈ richPlanes ∧
      ∃ p_push ∈ richPlanes, ∀ y : R3,
        inner ℝ p_push.1 y = p_push.2 ↔ ∃ x : R3, P.2 x = y ∧ inner ℝ p.1 x = p.2)) ∧
  (∀ i j : Fin cleanPieces.length, i ≠ j →
    Disjoint (interior (polyCellSet cleanPieces[i].1))
             (interior (polyCellSet cleanPieces[j].1))) ∧
  (∀ y₁ ∈ D_til, |y₁ 2| < 1 → |Θ y₁ 2| < 1 →
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ closedCube3 1, ‖x - y₁‖ < δ →
      (∃ P ∈ cleanPieces, x ∈ polyCellSet P.1) ∧ |Θ x 2| < 1) ∧
  (∀ y₁ ∈ D_til ∩ openCube3 1, |Θ y₁ 2| < 1 →
    (∀ h ∈ deckPlanes, inner ℝ h.1 y₁ ≠ h.2) →
    ∃! i : Fin cleanPieces.length, y₁ ∈ polyCellSet cleanPieces[i].1) ∧
  (∀ y₁ ∈ D_til ∩ openCube3 1, |Θ y₁ 2| < 1 →
    ∀ h₀ ∈ deckPlanes, inner ℝ h₀.1 y₁ = h₀.2 →
    (∀ h ∈ deckPlanes, inner ℝ h.1 y₁ = h.2 → IsCoplanarPlanePair h₀ h) →
    ∃ (r : ℝ) (i_pos i_neg : Fin cleanPieces.length),
      0 < r ∧ i_pos ≠ i_neg ∧
      Metric.ball y₁ r ⊆ openCube3 1 ∧
      {x ∈ Metric.ball y₁ r | inner ℝ h₀.1 x ≤ h₀.2} ⊆ polyCellSet cleanPieces[i_pos].1 ∧
      {x ∈ Metric.ball y₁ r | h₀.2 ≤ inner ℝ h₀.1 x} ⊆ polyCellSet cleanPieces[i_neg].1 ∧
      (∀ j : Fin cleanPieces.length, (Metric.ball y₁ r ∩ polyCellSet cleanPieces[j].1).Nonempty →
        j = i_pos ∨ j = i_neg) ∧
      (∀ z ∈ Metric.ball y₁ r, inner ℝ h₀.1 z < h₀.2 →
        ∀ w : R3, cleanPieces[i_neg].2 w = cleanPieces[i_pos].2 z → inner ℝ h₀.1 w < h₀.2)) ∧
  (∀ y₁ ∈ D_til, |y₁ 2| < 1 → |Θ y₁ 2| < 1 →
    ∀ h_wall ∈ pullbackCubePlanes 1,
      (h_wall.1 2 = 0 ∧ inner ℝ h_wall.1 y₁ = 1 ∧ |y₁ 0| ≠ |y₁ 1|) →
      (∀ h ∈ deckPlanes, inner ℝ h.1 y₁ = h.2 → IsCoplanarPlanePair h_wall h) →
      (∃! i : Fin cleanPieces.length, y₁ ∈ polyCellSet cleanPieces[i].1) ∧
      (∀ i : Fin cleanPieces.length, y₁ ∈ polyCellSet cleanPieces[i].1 →
        ∃ r : ℝ, 0 < r ∧ Metric.ball y₁ r ∩ closedCube3 1 ⊆ polyCellSet cleanPieces[i].1))


noncomputable def gridVertNom2D (m : ℕ) (u : GridVert m) : ℝ × ℝ :=
  (-1 + (u.1.val : ℝ) / (m : ℝ), -1 + (u.2.val : ℝ) / (m : ℝ))


noncomputable def sqCenterNom2D (m : ℕ) (c : Fin (2 * m) × Fin (2 * m)) : ℝ × ℝ :=
  (-1 + ((c.1.val : ℝ) + 1 / 2) / (m : ℝ), -1 + ((c.2.val : ℝ) + 1 / 2) / (m : ℝ))


def sqSideVerts (m : ℕ) (c : Fin (2 * m) × Fin (2 * m)) (q : Fin 4) :
    GridVert m × GridVert m :=
  let v00 : GridVert m :=
    (⟨c.1.val, Nat.lt_succ_of_lt c.1.isLt⟩, ⟨c.2.val, Nat.lt_succ_of_lt c.2.isLt⟩)
  let v10 : GridVert m :=
    (⟨c.1.val + 1, Nat.succ_lt_succ c.1.isLt⟩, ⟨c.2.val, Nat.lt_succ_of_lt c.2.isLt⟩)
  let v11 : GridVert m :=
    (⟨c.1.val + 1, Nat.succ_lt_succ c.1.isLt⟩, ⟨c.2.val + 1, Nat.succ_lt_succ c.2.isLt⟩)
  let v01 : GridVert m :=
    (⟨c.1.val, Nat.lt_succ_of_lt c.1.isLt⟩, ⟨c.2.val + 1, Nat.succ_lt_succ c.2.isLt⟩)
  match q.val with
  | 0 => (v00, v10)
  | 1 => (v10, v11)
  | 2 => (v11, v01)
  | _ => (v01, v00)


def allCrossTriIndices (m : ℕ) : List ((Fin (2 * m) × Fin (2 * m)) × Fin 4) :=
  (List.finRange (2 * m)).flatMap fun ix =>
    (List.finRange (2 * m)).flatMap fun iy =>
      (List.finRange 4).map fun q => ((ix, iy), q)


noncomputable def crossDomTri2D (m : ℕ) (τ : (Fin (2 * m) × Fin (2 * m)) × Fin 4) :
    (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) :=
  let sv := sqSideVerts m τ.1 τ.2
  (sqCenterNom2D m τ.1, gridVertNom2D m sv.1, gridVertNom2D m sv.2)


noncomputable def crossLiftTri3D (m : ℕ) (gv : GridVert m → R3)
    (cv : Fin (2 * m) × Fin (2 * m) → R3)
    (τ : (Fin (2 * m) × Fin (2 * m)) × Fin 4) : R3 × R3 × R3 :=
  let sv := sqSideVerts m τ.1 τ.2
  (cv τ.1, gv sv.1, gv sv.2)


noncomputable def crossedGridTris (m : ℕ) : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
  (allCrossTriIndices m).map (crossDomTri2D m)


noncomputable def crossedGridBicollar (m : ℕ) (ε_bic : ℝ)
    (gv : GridVert m → R3) (cv : Fin (2 * m) × Fin (2 * m) → R3) (x : R3) : R3 :=
  if hm : 1 ≤ m then
    let ux : ℝ := (m : ℝ) * (x 0 + 1)
    let uy : ℝ := (m : ℝ) * (x 1 + 1)
    let ix : ℕ := min (2 * m - 1) (Int.floor ux).toNat
    let iy : ℕ := min (2 * m - 1) (Int.floor uy).toNat
    have hix : ix < 2 * m := by omega
    have hiy : iy < 2 * m := by omega
    let c : Fin (2 * m) × Fin (2 * m) := (⟨ix, hix⟩, ⟨iy, hiy⟩)
    let pc := sqCenterNom2D m c
    let u : ℝ := (x 0 - pc.1) * (2 * (m : ℝ))
    let v : ℝ := (x 1 - pc.2) * (2 * (m : ℝ))
    let q : Fin 4 :=
      if |v| ≤ |u| then (if 0 ≤ u then ⟨1, by decide⟩ else ⟨3, by decide⟩)
      else (if 0 ≤ v then ⟨2, by decide⟩ else ⟨0, by decide⟩)
    let lams : ℝ × ℝ × ℝ :=
      match q.val with
      | 0 => (1 + v, (-v - u) / 2, (-v + u) / 2)
      | 1 => (1 - u, (u - v) / 2, (u + v) / 2)
      | 2 => (1 - v, (v + u) / 2, (v - u) / 2)
      | _ => (1 + u, (-u + v) / 2, (-u - v) / 2)
    let sv := sqSideVerts m c q
    lams.1 • cv c + lams.2.1 • gv sv.1 + lams.2.2 • gv sv.2 +
      BraidClosure.mkR3 0 0 (ε_bic * x 2)
  else x


def IsValidCrossedGridPerturb (m : ℕ) (ρ_gp : ℝ)
    (gv : GridVert m → R3) (cv : Fin (2 * m) × Fin (2 * m) → R3) : Prop :=
  (∀ u : GridVert m,
    (∀ k : Fin 3, |gv u k - (mkCubePt (gridVertNom2D m u) 0) k| < ρ_gp) ∧
    (u.1.val = 0 → gv u 0 = -1) ∧
    (u.1.val = 2 * m → gv u 0 = 1) ∧
    (u.2.val = 0 → gv u 1 = -1) ∧
    (u.2.val = 2 * m → gv u 1 = 1)) ∧
  (∀ c : Fin (2 * m) × Fin (2 * m),
    ∀ k : Fin 3, |cv c k - (mkCubePt (sqCenterNom2D m c) 0) k| < ρ_gp)


def DisjointCrossTri (m : ℕ)
    (τ₁ τ₂ : (Fin (2 * m) × Fin (2 * m)) × Fin 4) : Prop :=
  let sv₁ := sqSideVerts m τ₁.1 τ₁.2
  let sv₂ := sqSideVerts m τ₂.1 τ₂.2
  τ₁.1 ≠ τ₂.1 ∧
  Disjoint ({sv₁.1, sv₁.2} : Set (GridVert m)) {sv₂.1, sv₂.2}


abbrev isBdryCrossTri (m : ℕ) (τ : (Fin (2 * m) × Fin (2 * m)) × Fin 4) : Prop :=
  let sv := sqSideVerts m τ.1 τ.2
  (sv.1.1.val = 0 ∧ sv.2.1.val = 0) ∨
  (sv.1.1.val = 2 * m ∧ sv.2.1.val = 2 * m) ∨
  (sv.1.2.val = 0 ∧ sv.2.2.val = 0) ∨
  (sv.1.2.val = 2 * m ∧ sv.2.2.val = 2 * m)


def IsGeneralPositionGridLift (m : ℕ)
    (cleanPieces : List (PolyCell3 × (R3 →ᵃ[ℝ] R3)))
    (richPlanes : List (R3 × ℝ))
    (gv : GridVert m → R3) (cv : Fin (2 * m) × Fin (2 * m) → R3) : Prop :=
  (∀ c : Fin (2 * m) × Fin (2 * m), ∀ h ∈ richPlanes, inner ℝ h.1 (cv c) ≠ h.2) ∧
  (∀ u : GridVert m, ¬ isGridBdryVert m u → ∀ h ∈ richPlanes, inner ℝ h.1 (gv u) ≠ h.2) ∧
  (∀ u : GridVert m, ∀ h_wall ∈ pullbackCubePlanes 1,
    (h_wall.1 2 = 0 ∧ inner ℝ h_wall.1 (mkCubePt (gridVertNom2D m u) 0) = 1 ∧
      |(gridVertNom2D m u).1| ≠ |(gridVertNom2D m u).2|) →
    ∀ h ∈ richPlanes, ¬ IsCoplanarPlanePair h_wall h → inner ℝ h.1 (gv u) ≠ h.2) ∧
  (∀ u : GridVert m,
    (u.1.val = 0 ∨ u.1.val = 2 * m) → (u.2.val = 0 ∨ u.2.val = 2 * m) →
    ∀ h ∈ richPlanes, h.1 2 ≠ 0 → inner ℝ h.1 (gv u) ≠ h.2) ∧
  (∀ τ : (Fin (2 * m) × Fin (2 * m)) × Fin 4,
    let Δ := crossLiftTri3D m gv cv τ
    let n_Δ := crossR3 (Δ.2.1 - Δ.1) (Δ.2.2 - Δ.1)
    n_Δ ≠ 0 ∧
    (∀ h ∈ richPlanes,
      crossR3 n_Δ h.1 ≠ 0 ∧
      inner ℝ h.1 (Δ.2.1 - Δ.1) ≠ 0 ∧
      inner ℝ h.1 (Δ.2.2 - Δ.1) ≠ 0 ∧
      (¬ isBdryCrossTri m τ → inner ℝ h.1 (Δ.2.2 - Δ.2.1) ≠ 0))) ∧
  (∀ τ₁ τ₂ : (Fin (2 * m) × Fin (2 * m)) × Fin 4,
    DisjointCrossTri m τ₁ τ₂ →
    ∀ P ∈ cleanPieces,
      let M := P.2
      let Δ₁ := crossLiftTri3D m gv cv τ₁
      let Δ₂ := crossLiftTri3D m gv cv τ₂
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
      ((¬ isBdryCrossTri m τ₁ ∨ ¬ isBdryCrossTri m τ₂) →
        Disjoint (segment ℝ Δ₁.2.1 Δ₁.2.2) (segment ℝ (M Δ₂.2.1) (M Δ₂.2.2))) ∧
      (isBdryCrossTri m τ₁ → isBdryCrossTri m τ₂ →
        ∀ x ∈ segment ℝ Δ₁.2.1 Δ₁.2.2 ∩ segment ℝ (M Δ₂.2.1) (M Δ₂.2.2),
          crossR3 (Δ₁.2.2 - Δ₁.2.1) (M Δ₂.2.2 - M Δ₂.2.1) ≠ 0 ∧
          ∀ h_wall ∈ pullbackCubePlanes 1,
            (h_wall.1 2 = 0 ∧ inner ℝ h_wall.1 x = 1) →
            ∀ h ∈ richPlanes, ¬ IsCoplanarPlanePair h_wall h → inner ℝ h.1 x ≠ h.2) ∧
      (∀ e₁ ∈ ([segment ℝ Δ₁.1 Δ₁.2.1, segment ℝ Δ₁.1 Δ₁.2.2] ++
                if isBdryCrossTri m τ₁ then [] else [segment ℝ Δ₁.2.1 Δ₁.2.2]),
       ∀ h ∈ richPlanes, ∀ x ∈ e₁, inner ℝ h.1 x = h.2 → x ∉ aff₂') ∧
      (∀ e₂ ∈ ([segment ℝ Δ₂.1 Δ₂.2.1, segment ℝ Δ₂.1 Δ₂.2.2] ++
                if isBdryCrossTri m τ₂ then [] else [segment ℝ Δ₂.2.1 Δ₂.2.2]),
       ∀ h ∈ richPlanes, ∀ y ∈ e₂, inner ℝ h.1 y = h.2 → M y ∉ aff₁) ∧
      (∀ h₁ ∈ richPlanes, ∀ h₂ ∈ richPlanes, ¬ IsCoplanarPlanePair h₁ h₂ →
        ∀ x ∈ aff₁ ∩ aff₂', ¬ (inner ℝ h₁.1 x = h₁.2 ∧ inner ℝ h₂.1 x = h₂.2)) ∧
      (∀ h ∈ richPlanes, det3Vec n₁ n₂' h.1 ≠ 0))


def IsCrossedGridBicollarCore (m : ℕ) (ε_bic : ℝ)
    (gv : GridVert m → R3) (cv : Fin (2 * m) × Fin (2 * m) → R3) : Prop :=
  let tris₀ := crossedGridTris m
  let Ψ := crossedGridBicollar m ε_bic gv cv
  IsSquareTri2 tris₀ ∧
  (∀ τ₁ τ₂ : (Fin (2 * m) × Fin (2 * m)) × Fin 4,
    let T₁ := crossDomTri2D m τ₁
    let T₂ := crossDomTri2D m τ₂
    triHull2D T₁ ∩ triHull2D T₂ =
      convexHull ℝ (({T₁.1, T₁.2.1, T₁.2.2} : Set (ℝ × ℝ)) ∩ {T₂.1, T₂.2.1, T₂.2.2})) ∧
  (∀ τ : (Fin (2 * m) × Fin (2 * m)) × Fin 4,
    let T := crossDomTri2D m τ
    let Δ := crossLiftTri3D m gv cv τ
    ∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 → ∀ z : ℝ,
      Ψ (mkCubePt (α • T.1 + β • T.2.1 + γ • T.2.2) z) =
        α • Δ.1 + β • Δ.2.1 + γ • Δ.2.2 + BraidClosure.mkR3 0 0 (ε_bic * z)) ∧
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
    {y : R3 | y ∈ closedCube3 1 ∧ |y 2| ≤ ε_slab} ⊆ Ψ '' closedCube3 1)


def IsValidDoubleSegGraph (tris₀ : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
    (planes_til : List (R3 × ℝ)) (Ψ : R3 → R3) (S_sing : Set (ℝ × ℝ))
    (rawSegs : List ((ℝ × ℝ) × (ℝ × ℝ))) : Prop :=
  (∀ s ∈ rawSegs, s.1 ≠ s.2 ∧ s.1 ∈ closedSquare2 1 ∧ s.2 ∈ closedSquare2 1) ∧
  S_sing = (⋃ s ∈ rawSegs, segment ℝ s.1 s.2) ∧
  (∀ i j : Fin rawSegs.length, i ≠ j →
    let s₁ := rawSegs[i]
    let s₂ := rawSegs[j]
    s₁ ≠ s₂ ∧ s₁ ≠ (s₂.2, s₂.1) ∧
    segment ℝ s₁.1 s₁.2 ∩ segment ℝ s₂.1 s₂.2 =
      (({s₁.1, s₁.2} : Set (ℝ × ℝ)) ∩ {s₂.1, s₂.2})) ∧
  (∀ s ∈ rawSegs,
    (∀ p ∈ openSegment ℝ s.1 s.2, max (|p.1|) (|p.2|) < 1) ∧
    (∃ T ∈ tris₀, ∀ α ∈ Set.Ioo (0 : ℝ) 1,
      (1 - α) • s.1 + α • s.2 ∈ interior (triHull2D T)) ∧
    (∀ p ∈ planes_til, p.1 ≠ 0 →
      ¬ ∀ α ∈ Set.Ioo (0 : ℝ) 1,
        inner ℝ p.1 (Ψ (mkCubePt ((1 - α) • s.1 + α • s.2) 0)) = p.2)) ∧
  (∀ v : ℝ × ℝ, (∃ s ∈ rawSegs, v = s.1 ∨ v = s.2) →
    (max (|v.1|) (|v.2|) = 1 →
      ∃! i : Fin rawSegs.length, v = (rawSegs[i]).1 ∨ v = (rawSegs[i]).2) ∧
    (max (|v.1|) (|v.2|) < 1 →
      |v.1| < 1 ∧ |v.2| < 1 ∧
      ∃ i₁ i₂ : Fin rawSegs.length, i₁ ≠ i₂ ∧
        (v = (rawSegs[i₁]).1 ∨ v = (rawSegs[i₁]).2) ∧
        (v = (rawSegs[i₂]).1 ∨ v = (rawSegs[i₂]).2) ∧
        ∀ j : Fin rawSegs.length,
          (v = (rawSegs[j]).1 ∨ v = (rawSegs[j]).2) → j = i₁ ∨ j = i₂))

def ZHLoopMan3.isSimplexOf {N_base : ℕ} (K : ZHLoopMan3 N_base) (s : Finset (Fin K.n)) : Prop :=
  s.Nonempty ∧ ∃ t ∈ K.tets, s ⊆ tetFinset t


def ZHLoopMan3.carrier {N_base : ℕ} (K : ZHLoopMan3 N_base) : Set (Fin K.n → ℝ) :=
  {w : Fin K.n → ℝ | ∃ t ∈ K.tets, w ∈ simplexCarrier K.n (tetFinset t)}


def ZHLoopMan3.closedStar {N_base : ℕ} (K : ZHLoopMan3 N_base) (v : Fin K.n) : Set (Fin K.n → ℝ) :=
  {w : Fin K.n → ℝ | ∃ t ∈ K.tets, v ∈ tetFinset t ∧ w ∈ simplexCarrier K.n (tetFinset t)}


def ZHLoopMan3.isBdryFace {N_base : ℕ} (K : ZHLoopMan3 N_base) (f : Finset (Fin K.n)) : Prop :=
  f.card = 3 ∧ (K.tets.filter (fun t => decide (f ⊆ tetFinset t))).length = 1


def ZHLoopMan3.bdryCarrier {N_base : ℕ} (K : ZHLoopMan3 N_base) : Set (Fin K.n → ℝ) :=
  {w : Fin K.n → ℝ | ∃ f : Finset (Fin K.n), K.isBdryFace f ∧ w ∈ simplexCarrier K.n f}


def ZHLoopMan3.newBdryCarrier {N_base : ℕ} (K : ZHLoopMan3 N_base) : Set (Fin K.n → ℝ) :=
  {w : Fin K.n → ℝ | ∃ f : Finset (Fin K.n),
    K.isBdryFace f ∧ f ∉ K.oldBdry ∧ w ∈ simplexCarrier K.n f}


noncomputable def ZHLoopMan3.starGeom {N_base : ℕ} (K : ZHLoopMan3 N_base)
    (v : Fin K.n) (w : Fin K.n → ℝ) : R3 :=
  ∑ i : Fin K.n, (w i) • K.starPos v i


noncomputable def ZHLoopMan3.baseMap {N_base : ℕ} (K : ZHLoopMan3 N_base)
    (w : Fin K.n → ℝ) : Fin N_base → ℝ :=
  ∑ i : Fin K.n, (w i) • K.baseVert i


def IsValidZHLoopMan3 {N_base : ℕ} (M_carr M_bdry : Set (Fin N_base → ℝ))
    (K : ZHLoopMan3 N_base) : Prop :=
  K.tets ≠ [] ∧
  (K.tets.map tetFinset).Nodup ∧
  (∀ t ∈ K.tets, (tetFinset t).card = 4) ∧
  (∀ v : Fin K.n, ∃ t ∈ K.tets, v ∈ tetFinset t) ∧
  (∀ t₁ ∈ K.tets, ∀ t₂ ∈ K.tets, t₁ ≠ t₂ → ∀ a b c : Fin K.n,
    ¬ (zhTetHasOrientedFace t₁ a b c = true ∧ zhTetHasOrientedFace t₂ a b c = true)) ∧
  (∀ v : Fin K.n,
    (∀ t ∈ K.tets, v ∈ tetFinset t →
      0 < det3Vec (K.starPos v t.2.1 - K.starPos v t.1)
        (K.starPos v t.2.2.1 - K.starPos v t.1)
        (K.starPos v t.2.2.2 - K.starPos v t.1)) ∧
    Set.InjOn (K.starGeom v) (K.closedStar v)) ∧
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
  Set.MapsTo K.baseMap K.carrier M_carr ∧
  (∀ f ∈ K.oldBdry, K.isBdryFace f ∧ K.baseMap '' (simplexCarrier K.n f) ⊆ M_bdry)


def IsValidZHGridDiskMap {N_base : ℕ} (O_B M_bdry : Set (Fin N_base → ℝ)) (m : ℕ)
    (K : ZHLoopMan3 N_base) (f : GridVert m → Fin K.n) : Prop :=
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
    f_b ∈ K.oldBdry ∧ K.baseMap '' (simplexCarrier K.n f_b) ⊆ O_B) ∧
  ¬ IsZHNullhomotopicLoopIn (O_B ∩ M_bdry)
    (fun t => K.baseMap (gridDiskBary m f (sqPerimParam 1 (8 * t))))


def IsZHZMod2Cocycle1 {N_base : ℕ} (V : ZHLoopMan3 N_base)
    (ε : Fin V.n → Fin V.n → ZMod 2) : Prop :=
  (∀ u : Fin V.n, ε u u = 0) ∧
  (∀ u v : Fin V.n, ε u v = ε v u) ∧
  (∀ t ∈ V.tets, ∀ u ∈ tetFinset t, ∀ v ∈ tetFinset t, ∀ w ∈ tetFinset t,
    ε u v + ε v w + ε u w = 0)


def HasTrivialZHZMod2H1 {N_base : ℕ} (V : ZHLoopMan3 N_base) : Prop :=
  ∀ ε : Fin V.n → Fin V.n → ZMod 2, IsZHZMod2Cocycle1 V ε →
    ∃ φ : Fin V.n → ZMod 2,
      ∀ t ∈ V.tets, ∀ u ∈ tetFinset t, ∀ v ∈ tetFinset t, ε u v = φ v - φ u


def IsZHSubmanifoldInclusion {N_base : ℕ} (V K : ZHLoopMan3 N_base)
    (ι : (Fin V.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ)) : Prop :=
  Set.MapsTo ι V.carrier K.carrier ∧
  Set.InjOn ι V.carrier ∧
  (∀ w : Fin V.n → ℝ, K.baseMap (ι w) = V.baseMap w) ∧
  (∀ t_V ∈ V.tets, ∃ t_K ∈ K.tets,
    ι '' (simplexCarrier V.n (tetFinset t_V)) ⊆ simplexCarrier K.n (tetFinset t_K)) ∧
  (∀ w ∈ V.carrier, ι w ∈ K.bdryCarrier → w ∈ V.bdryCarrier) ∧
  (∀ w ∈ V.bdryCarrier, w ∉ V.newBdryCarrier →
    ι w ∈ K.bdryCarrier ∧ ι w ∉ K.newBdryCarrier)


def IsZHZMod2DoubleCover {N_base : ℕ} (V V_tilde : ZHLoopMan3 N_base)
    (p_cov : Fin V_tilde.n → Fin V.n)
    (τ_cov : Fin V_tilde.n → Fin V_tilde.n) : Prop :=
  (∀ w : Fin V_tilde.n, τ_cov (τ_cov w) = w ∧ τ_cov w ≠ w ∧ p_cov (τ_cov w) = p_cov w) ∧
  (∀ u : Fin V.n, ∃ w : Fin V_tilde.n, p_cov w = u ∧
    ∀ w' : Fin V_tilde.n, p_cov w' = u ↔ (w' = w ∨ w' = τ_cov w)) ∧
  (∀ w : Fin V_tilde.n, V_tilde.baseVert w = V.baseVert (p_cov w)) ∧
  (∀ w w' : Fin V_tilde.n, V_tilde.starPos w w' = V.starPos (p_cov w) (p_cov w')) ∧
  (∀ t_til ∈ V_tilde.tets,
    (p_cov t_til.1, p_cov t_til.2.1, p_cov t_til.2.2.1, p_cov t_til.2.2.2) ∈ V.tets ∧
    (τ_cov t_til.1, τ_cov t_til.2.1, τ_cov t_til.2.2.1, τ_cov t_til.2.2.2) ∈ V_tilde.tets) ∧
  (∀ t ∈ V.tets, ∃ t_til ∈ V_tilde.tets,
    (p_cov t_til.1, p_cov t_til.2.1, p_cov t_til.2.2.1, p_cov t_til.2.2.2) = t) ∧
  (∀ w : Fin V_tilde.n, Set.BijOn (pushBary p_cov)
    (V_tilde.closedStar w) (V.closedStar (p_cov w))) ∧
  (∀ f : Finset (Fin V_tilde.n),
    f ∈ V_tilde.oldBdry ↔ (V_tilde.isBdryFace f ∧ f.image p_cov ∈ V.oldBdry))


def ZHProperEmbeddedDisk {N_base : ℕ} (O_B M_bdry : Set (Fin N_base → ℝ))
    (K : ZHLoopMan3 N_base) : Prop :=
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
      g p ∉ K.newBdryCarrier ∧ K.baseMap (g p) ∈ O_B) ∧
    ¬ IsZHNullhomotopicLoopIn (O_B ∩ M_bdry)
      (fun t => K.baseMap (g (sqPerimParam 1 (8 * t))))


def ZHProperDiskBicollarProp : Prop :=
  ∀ (N_base : ℕ) (M_carr M_bdry O_B : Set (Fin N_base → ℝ)) (K : ZHLoopMan3 N_base),
    IsValidZHLoopMan3 M_carr M_bdry K →
    IsOpen O_B →
    ZHProperEmbeddedDisk O_B M_bdry K →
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
        B x ∉ K.newBdryCarrier ∧ K.baseMap (B x) ∈ O_B) ∧
      ¬ IsZHNullhomotopicLoopIn (O_B ∩ M_bdry)
        (fun t => K.baseMap (B (zhSqRim t)))

noncomputable def triLevelPts3D (c : ℝ) (t : R3 × R3 × R3) : List R3 :=
  ((surfTriVertList t).filter (fun v => @decide (v 2 = c) (Classical.propDecidable _))) ++
  ([(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)].filterMap (fun e =>
    if @decide ((e.1 2 < c ∧ c < e.2 2) ∨ (e.2 2 < c ∧ c < e.1 2)) (Classical.propDecidable _) then
      some (((e.2 2 - c) / (e.2 2 - e.1 2)) • e.1 + ((c - e.1 2) / (e.2 2 - e.1 2)) • e.2)
    else none))


noncomputable def triLevelSegs2D (c : ℝ) (t : R3 × R3 × R3) : List ((ℝ × ℝ) × (ℝ × ℝ)) :=
  let pts := triLevelPts3D c t
  pts.flatMap (fun p => pts.map (fun q => (projXY p, projXY q)))

def IsOneHandleTightAnnulusCut (η : ℝ) (h_tilde h_tilde_inv : R3 → R3) (m : ℕ)
    (B_m : Set R3) (cells_Bm : List PolyCell3) (α_m α_m_inv : R3 → R3) : Prop :=
  let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
  let δ_x : ℝ := η / 16
  let R_m : ℝ := (4 * m : ℝ)
  let C_ann : Set R3 := oneHandleAnnCollarDom c₁ δ_x R_m (1 / 8)
  IsCompact B_m ∧
  IsPolyCellPartition B_m cells_Bm ∧
  h_tilde '' oneHandleCoreDom c₁ (R_m - 1 / 16) ⊆ B_m ∧
  B_m ⊆ h_tilde '' oneHandleCoreDom c₁ (R_m + 1 / 4) ∧
  h_tilde '' {x : R3 | |x 0| < c₁ ∧ max (|x 1|) (|x 2|) < R_m - 1 / 16} ⊆ interior B_m ∧
  (∀ x : R3, c₁ - δ_x < |x 0| → |x 0| < c₁ → max (|x 1|) (|x 2|) < R_m → h_tilde x ∈ interior B_m) ∧
  (∀ x : R3, c₁ - δ_x ≤ |x 0| → |x 0| ≤ c₁ → (h_tilde x ∈ B_m ↔ max (|x 1|) (|x 2|) ≤ R_m)) ∧
  (∀ y ∈ B_m, c₁ - δ_x ≤ |h_tilde_inv y 0| → max (|h_tilde_inv y 1|) (|h_tilde_inv y 2|) ≤ R_m) ∧
  IsPLHomeoOn C_ann (α_m '' C_ann) α_m α_m_inv ∧
  α_m '' C_ann ⊆ h_tilde '' {x : R3 | |x 0| ≤ c₁ + δ_x ∧ R_m - 1 / 2 < max (|x 1|) (|x 2|) ∧ max (|x 1|) (|x 2|) < R_m + 1 / 2} ∧
  (∀ x ∈ C_ann, c₁ - δ_x ≤ |x 0| → α_m x = h_tilde x) ∧
  (∀ x ∈ C_ann, |x 0| < c₁ - δ_x → |h_tilde_inv (α_m x) 0| < c₁ - δ_x) ∧
  (∀ x ∈ C_ann, |x 0| < c₁ → |h_tilde_inv (α_m x) 0| < c₁) ∧
  (∀ x ∈ C_ann, |x 0| ≤ c₁ → (α_m x ∈ B_m ↔ max (|x 1|) (|x 2|) ≤ R_m)) ∧
  (∀ x ∈ C_ann, |x 0| < c₁ → max (|x 1|) (|x 2|) < R_m → α_m x ∈ interior B_m) ∧
  (∀ x ∈ C_ann, c₁ < |x 0| → α_m x ∉ B_m) ∧
  B_m \ interior B_m =
    α_m '' {x : R3 | |x 0| ≤ c₁ ∧ max (|x 1|) (|x 2|) = R_m} ∪
    h_tilde '' {x : R3 | |x 0| = c₁ ∧ max (|x 1|) (|x 2|) ≤ R_m} ∧
  (∀ x ∈ C_ann, |h_tilde_inv (α_m x) 0 - x 0| ≤ 2 ∧
    |h_tilde_inv (α_m x) 1 - x 1| ≤ 1 / 4 ∧
    |h_tilde_inv (α_m x) 2 - x 2| ≤ 1 / 4)

noncomputable def mkBridgeBot2D (R₀ : ℝ) (Q : List (ℝ × ℝ)) (d : ℕ) : List (ℝ × ℝ) :=
  [(-R₀, 0), (-R₀, -R₀), (R₀, -R₀), (R₀, 0)] ++ (Q.take (d + 1)).reverse


noncomputable def mkBridgeTop2D (R₀ : ℝ) (Q : List (ℝ × ℝ)) (d : ℕ) : List (ℝ × ℝ) :=
  [(R₀, 0), (R₀, R₀), (-R₀, R₀), (-R₀, 0)] ++ (Q.drop d ++ Q.take 1).reverse


def IsExtremalInnerPoly2D (R₀ : ℝ) (Q : List (ℝ × ℝ)) (d : ℕ) : Prop :=
  IsSimplePoly2D Q ∧
  Q.Nodup ∧
  2 ≤ d ∧
  d + 2 ≤ Q.length ∧
  (∃ x₀ : ℝ × ℝ, x₀ ∉ polyEdgeSet2D Q ∧ wRay Q x₀ = 1) ∧
  (∀ v ∈ Q, |v.1| < R₀ / 2 ∧ |v.2| < R₀ / 2) ∧
  ∀ (h0 : 0 < Q.length) (hd : d < Q.length),
    (Q[0]'h0).1 < (Q[d]'hd).1 ∧
    ∀ v ∈ Q, (Q[0]'h0).1 ≤ v.1 ∧ v.1 ≤ (Q[d]'hd).1


def IsThreeRegionBridgePartition2D (R₀ : ℝ) (d : ℕ) (Q : List (ℝ × ℝ))
    (tris_in tris_bot tris_top : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) : Prop :=
  let P_bot := mkBridgeBot2D R₀ Q d
  let P_top := mkBridgeTop2D R₀ Q d
  let D_in : Set (ℝ × ℝ) := ⋃ t ∈ tris_in, triHull2D t
  let D_bot : Set (ℝ × ℝ) := ⋃ t ∈ tris_bot, triHull2D t
  let D_top : Set (ℝ × ℝ) := ⋃ t ∈ tris_top, triHull2D t
  IsSimplePoly2D Q ∧
  IsSimplePoly2D P_bot ∧
  IsSimplePoly2D P_top ∧
  PolyTriangulationData Q 1 tris_in ∧
  PolyTriangulationData P_bot 1 tris_bot ∧
  PolyTriangulationData P_top 1 tris_top ∧
  D_in ∪ D_bot ∪ D_top = closedSquare2 R₀ ∧
  (∀ p ∈ D_in, |p.1| < R₀ / 2 ∧ |p.2| < R₀ / 2) ∧
  (∀ p ∈ D_in ∩ D_bot,
    p ∈ polyEdgeSet2D Q ∧ p ∈ polyEdgeSet2D P_bot ∧
    ∃ m : ℕ, m < d ∧ ∀ hm1 : m + 1 < Q.length,
      p ∈ segment ℝ (Q[m]'(Nat.lt_of_succ_lt hm1)) (Q[m + 1]'hm1)) ∧
  (∀ p ∈ D_in ∩ D_top,
    p ∈ polyEdgeSet2D Q ∧ p ∈ polyEdgeSet2D P_top ∧
    ∃ m : ℕ, d ≤ m ∧ m < Q.length ∧ ∀ hm : m < Q.length,
      p ∈ segment ℝ (Q[m]'hm) (Q[(m + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hm)))) ∧
  (∀ p ∈ D_bot ∩ D_top,
    p ∈ polyEdgeSet2D P_bot ∧ p ∈ polyEdgeSet2D P_top ∧
    ∀ (h0 : 0 < Q.length) (hd : d < Q.length),
      p ∈ segment ℝ (-R₀, (0 : ℝ)) (Q[0]'h0) ∨ p ∈ segment ℝ (Q[d]'hd) (R₀, (0 : ℝ))) ∧
  (∀ p ∈ closedSquare2 R₀, |p.1| = R₀ ∨ |p.2| = R₀ →
    (p ∈ D_bot → p ∈ segment ℝ (-R₀, (0 : ℝ)) (-R₀, -R₀) ∨
                 p ∈ segment ℝ (-R₀, -R₀) (R₀, -R₀) ∨
                 p ∈ segment ℝ (R₀, -R₀) (R₀, (0 : ℝ))) ∧
    (p ∈ D_top → p ∈ segment ℝ (R₀, (0 : ℝ)) (R₀, R₀) ∨
                 p ∈ segment ℝ (R₀, R₀) (-R₀, R₀) ∨
                 p ∈ segment ℝ (-R₀, R₀) (-R₀, (0 : ℝ))))


noncomputable def nebMidPrismTets (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) : List Tet3 :=
  let a0 := liftPt2D (-1 / 2) t.1
  let b0 := liftPt2D (-1 / 2) t.2.1
  let c0 := liftPt2D (-1 / 2) t.2.2
  let a1 := liftPt2D (1 / 2) t.1
  let b1 := liftPt2D (1 / 2) t.2.1
  let c1 := liftPt2D (1 / 2) t.2.2
  [(a0, b0, c0, c1), (a0, b0, c1, b1), (a0, a1, b1, c1)]


noncomputable def nebTopOuter10Tets (R₀ : ℝ) : List Tet3 :=
  let c_top := BraidClosure.mkR3 0 0 1
  let mk := BraidClosure.mkR3
  [(c_top, mk (-R₀) (-R₀) 2, mk R₀ (-R₀) 2, mk R₀ R₀ 2),
   (c_top, mk (-R₀) (-R₀) 2, mk R₀ R₀ 2, mk (-R₀) R₀ 2),
   (c_top, mk (-R₀) (-R₀) (1 / 2), mk R₀ (-R₀) (1 / 2), mk R₀ (-R₀) 2),
   (c_top, mk (-R₀) (-R₀) (1 / 2), mk R₀ (-R₀) 2, mk (-R₀) (-R₀) 2),
   (c_top, mk R₀ R₀ (1 / 2), mk (-R₀) R₀ (1 / 2), mk (-R₀) R₀ 2),
   (c_top, mk R₀ R₀ (1 / 2), mk (-R₀) R₀ 2, mk R₀ R₀ 2),
   (c_top, mk (-R₀) R₀ (1 / 2), mk (-R₀) (-R₀) (1 / 2), mk (-R₀) (-R₀) 2),
   (c_top, mk (-R₀) R₀ (1 / 2), mk (-R₀) (-R₀) 2, mk (-R₀) R₀ 2),
   (c_top, mk R₀ (-R₀) (1 / 2), mk R₀ R₀ (1 / 2), mk R₀ R₀ 2),
   (c_top, mk R₀ (-R₀) (1 / 2), mk R₀ R₀ 2, mk R₀ (-R₀) 2)]


noncomputable def nebTopSlabTets (R₀ : ℝ)
    (tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) : List Tet3 :=
  let c_top := BraidClosure.mkR3 0 0 1
  (tris.map (fun t =>
    (c_top, liftPt2D (1 / 2) t.1, liftPt2D (1 / 2) t.2.2, liftPt2D (1 / 2) t.2.1))) ++
  nebTopOuter10Tets R₀


noncomputable def nebReflTet3 (T : Tet3) : Tet3 :=
  let rz : R3 → R3 := fun u => BraidClosure.mkR3 (u 0) (u 1) (-u 2)
  (rz T.1, rz T.2.1, rz T.2.2.2, rz T.2.2.1)


noncomputable def nebBuildBox3DTets (R₀ : ℝ)
    (tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) : List Tet3 :=
  tris.flatMap nebMidPrismTets ++
  nebTopSlabTets R₀ tris ++
  (nebTopSlabTets R₀ tris).map nebReflTet3

def pbtcOpenPuncture3 (r : ℝ) : Set Torus3 :=
  torus3Proj '' {x : R3 | ∀ i : Fin 3, |x i - (1 / 2 : ℝ)| < r}


noncomputable def pbtcPunctureCenter : Torus3 :=
  torus3Proj (BraidClosure.mkR3 (1 / 2) (1 / 2) (1 / 2))


def pbtcTriFinset {n : ℕ} (f : Fin n × Fin n × Fin n) : Finset (Fin n) :=
  {f.1, f.2.1, f.2.2}


def pbtcTriHasDirEdge {n : ℕ} (f : Fin n × Fin n × Fin n) (a b : Fin n) : Bool :=
  decide ((a = f.1 ∧ b = f.2.1) ∨ (a = f.2.1 ∧ b = f.2.2) ∨ (a = f.2.2 ∧ b = f.1))


def PBTCCombSurf2.carrier (S : PBTCCombSurf2) : Set (Fin S.n → ℝ) :=
  {w : Fin S.n → ℝ | ∃ f ∈ S.tris, w ∈ zhSimplexCarrier S.n (pbtcTriFinset f)}


def PBTCCombSurf2.edgeSet (S : PBTCCombSurf2) : Finset (Finset (Fin S.n)) :=
  (Finset.univ.powersetCard 2).filter
    (fun e => 0 < (S.tris.filter (fun f => decide (e ⊆ pbtcTriFinset f))).length)


def IsPBTCClosedOrientSurf2 (S : PBTCCombSurf2) : Prop :=
  S.tris ≠ [] ∧
  (S.tris.map pbtcTriFinset).Nodup ∧
  (∀ f ∈ S.tris, (pbtcTriFinset f).card = 3) ∧
  (∀ v : Fin S.n, ∃ f ∈ S.tris, v ∈ pbtcTriFinset f) ∧
  (∀ e ∈ S.edgeSet, (S.tris.filter (fun f => decide (e ⊆ pbtcTriFinset f))).length = 2) ∧
  (∀ f₁ ∈ S.tris, ∀ f₂ ∈ S.tris, f₁ ≠ f₂ → ∀ a b : Fin S.n,
    ¬ (pbtcTriHasDirEdge f₁ a b = true ∧ pbtcTriHasDirEdge f₂ a b = true)) ∧
  (∀ v : Fin S.n,
    IsPreconnected {w : Fin S.n → ℝ |
      ∃ f ∈ S.tris, v ∈ pbtcTriFinset f ∧ w ∈ zhSimplexCarrier S.n (pbtcTriFinset f \ {v})})


def IsPBTCComb2Sphere (S : PBTCCombSurf2) : Prop :=
  IsPBTCClosedOrientSurf2 S ∧
  IsPreconnected S.carrier ∧
  (S.n : ℤ) - (S.edgeSet.card : ℤ) + (S.tris.length : ℤ) = 2


noncomputable def pbtcPushLinear {m n : ℕ} (ι : Fin m → Fin n) :
    (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun u := ∑ i : Fin m, u i • Pi.single (ι i) (1 : ℝ)
  map_add' u v := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r u := by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]


def pbtcMapTet {m n : ℕ} (ι : Fin m → Fin n)
    (t : Fin m × Fin m × Fin m × Fin m) : Fin n × Fin n × Fin n × Fin n :=
  (ι t.1, ι t.2.1, ι t.2.2.1, ι t.2.2.2)


noncomputable def pbtcLiftZero {n : ℕ} (w : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  fun i => if h : i.val < n then w ⟨i.val, h⟩ else 0


noncomputable def pbtcConeMap {n : ℕ} (β : R3 → (Fin n → ℝ)) (x : R3) : Fin (n + 1) → ℝ :=
  let r := max (|x 0|) (max (|x 1|) (|x 2|))
  if r = 0 then Pi.single (Fin.last n) 1
  else (1 - r) • Pi.single (Fin.last n) 1 + r • pbtcLiftZero (β (r⁻¹ • x))


def IsPBTCValidBuffer (K : ZHCombMan3)
    (Q_buf : List (Fin K.n × Fin K.n × Fin K.n × Fin K.n))
    (t₀ : Fin K.n × Fin K.n × Fin K.n × Fin K.n)
    (ψ_buf : R3 → (Fin K.n → ℝ))
    (φ_buf : (Fin K.n → ℝ) → R3)
    (A_t0 : R3 →ᵃ[ℝ] R3) : Prop :=
  let B_buf := {w : Fin K.n → ℝ | ∃ t ∈ Q_buf, w ∈ zhSimplexCarrier K.n (zhTetFinset t)}
  let E_ext := {w : Fin K.n → ℝ | ∃ t ∈ K.tets, t ∉ Q_buf ∧ w ∈ zhSimplexCarrier K.n (zhTetFinset t)}
  (∀ t ∈ Q_buf, t ∈ K.tets) ∧
  t₀ ∈ Q_buf ∧
  Disjoint B_buf K.bdryCarrier ∧
  IsZHChartPAOn (closedCube3 1) ψ_buf ∧
  ContinuousOn φ_buf B_buf ∧
  Set.MapsTo ψ_buf (closedCube3 1) B_buf ∧
  Set.MapsTo φ_buf B_buf (closedCube3 1) ∧
  (∀ x ∈ closedCube3 1, φ_buf (ψ_buf x) = x) ∧
  (∀ w ∈ B_buf, ψ_buf (φ_buf w) = w) ∧
  B_buf ∩ E_ext = ψ_buf '' (closedCube3 1 \ openCube3 1) ∧
  Function.Injective A_t0 ∧
  A_t0 '' stdTetSet3 ⊆ openCube3 (1 / 2) ∧
  (∀ u ∈ stdTetSet3, ψ_buf (A_t0 u) = zhStdTetEmbed K.n t₀ u)


def IsPBTCSphereSliceIn (K : ZHCombMan3)
    (Q_buf : List (Fin K.n × Fin K.n × Fin K.n × Fin K.n))
    (S : PBTCCombSurf2)
    (ι_S : Fin S.n → Fin K.n)
    (bic : (Fin S.n → ℝ) × ℝ → (Fin K.n → ℝ)) : Prop :=
  let B_buf := {w : Fin K.n → ℝ | ∃ t ∈ Q_buf, w ∈ zhSimplexCarrier K.n (zhTetFinset t)}
  IsPBTCComb2Sphere S ∧
  Function.Injective ι_S ∧
  ContinuousOn bic (S.carrier ×ˢ Set.Icc (-1 : ℝ) 1) ∧
  Set.InjOn bic (S.carrier ×ˢ Set.Icc (-1 : ℝ) 1) ∧
  Set.MapsTo bic (S.carrier ×ˢ Set.Icc (-1 : ℝ) 1) (K.carrier \ (K.bdryCarrier ∪ B_buf)) ∧
  (∀ u ∈ S.carrier, bic (u, 0) = pbtcPushLinear ι_S u) ∧
  (∃ U_open : Set (Fin K.n → ℝ),
    IsOpen U_open ∧ U_open ∩ K.carrier = bic '' (S.carrier ×ˢ Set.Ioo (-1 : ℝ) 1))

noncomputable def wtBary3 : R3 :=
  BraidClosure.mkR3 (1 / 4) (1 / 4) (1 / 4)


def wtOpenTet3 : Set R3 :=
  {u : R3 | 0 < u 0 ∧ 0 < u 1 ∧ 0 < u 2 ∧ u 0 + u 1 + u 2 < 1}


def wtClosedHomTet (α : ℝ) : Set R3 :=
  {u : R3 | ∃ v ∈ stdTetSet3, u = (1 - α) • wtBary3 + α • v}


def wtOpenHomTet (α : ℝ) : Set R3 :=
  {u : R3 | ∃ v ∈ wtOpenTet3, u = (1 - α) • wtBary3 + α • v}


def wtBdryHomTet (α : ℝ) : Set R3 :=
  wtClosedHomTet α \ wtOpenHomTet α


noncomputable def wtInnerTetVert (j : Fin 4) : R3 :=
  (3 / 4 : ℝ) • wtBary3 + (1 / 4 : ℝ) •
    (![BraidClosure.mkR3 0 0 0, BraidClosure.mkR3 1 0 0,
       BraidClosure.mkR3 0 1 0, BraidClosure.mkR3 0 0 1] j)


abbrev wtTorus2 : Type := AddCircle (1 : ℝ) × AddCircle (1 : ℝ)


def wtBaseFace3 : Set R3 :=
  {x : R3 | |x 0| < 1 / 8 ∧ |x 1| < 1 / 8 ∧ x 2 = -(1 / 8 : ℝ)}


def wtNonCollinearBase (B₀ B₁ B₂ : R3) : Prop :=
  B₀ ∈ wtBaseFace3 ∧ B₁ ∈ wtBaseFace3 ∧ B₂ ∈ wtBaseFace3 ∧
  0 < (B₁ 0 - B₀ 0) * (B₂ 1 - B₀ 1) - (B₁ 1 - B₀ 1) * (B₂ 0 - B₀ 0)


def wtRelOpenTri3 (P₀ P₁ P₂ : R3) : Set R3 :=
  {x : R3 | ∃ α₀ α₁ α₂ : ℝ, 0 < α₀ ∧ 0 < α₁ ∧ 0 < α₂ ∧
    α₀ + α₁ + α₂ = 1 ∧ x = α₀ • P₀ + α₁ • P₁ + α₂ • P₂}


noncomputable def wtTabApex (B₀ B₁ B₂ : R3) : R3 :=
  BraidClosure.mkR3 ((B₀ 0 + B₁ 0 + B₂ 0) / 3) ((B₀ 1 + B₁ 1 + B₂ 1) / 3) (-(1 / 16 : ℝ))


noncomputable def wtTabMid (B₀ B₁ B₂ P : R3) : R3 :=
  (1 / 2 : ℝ) • (wtTabApex B₀ B₁ B₂ + P)


def wtDeltaTop (B₀ B₁ B₂ : R3) : Set R3 :=
  convexHull ℝ {wtTabMid B₀ B₁ B₂ B₀, wtTabMid B₀ B₁ B₂ B₁,
    wtTabMid B₀ B₁ B₂ B₂, wtTabApex B₀ B₁ B₂}


noncomputable def wtDeltaTopBary (B₀ B₁ B₂ : R3) : R3 :=
  (1 / 4 : ℝ) • (wtTabMid B₀ B₁ B₂ B₀ + wtTabMid B₀ B₁ B₂ B₁ +
    wtTabMid B₀ B₁ B₂ B₂ + wtTabApex B₀ B₁ B₂)

noncomputable def collarCutHeight (Φ₂₁ : R3 → R3) (σ_side κ ε : ℝ) (x : R3) : ℝ :=
  σ_side * (Φ₂₁ (scaleZ3 ε x)) 2 - κ * ε * (x 2)


noncomputable def evalIdxVert2D (intV bdryV : List (ℝ × ℝ)) (idx : ℕ) : ℝ × ℝ :=
  if idx < intV.length then intV.getD idx (0, 0)
  else bdryV.getD (idx - intV.length) (0, 0)


noncomputable def evalIdxTri2D (intV bdryV : List (ℝ × ℝ)) (t : ℕ × ℕ × ℕ) :
    (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) :=
  (evalIdxVert2D intV bdryV t.1,
   evalIdxVert2D intV bdryV t.2.1,
   evalIdxVert2D intV bdryV t.2.2)


def PairedPolyHomeoProp : Prop :=
  ∀ (P₁ P₂ : List (ℝ × ℝ)),
    IsSimplePoly2D P₁ →
    IsSimplePoly2D P₂ →
    P₁.length = P₂.length →
    (∀ x : ℝ × ℝ, x ∉ polyEdgeSet2D P₁ → wRay P₁ x = 0 ∨ wRay P₁ x = 1) →
    ∃ (σ₂ : ℤ) (centStart : ℕ) (intDom intTgt : List (ℝ × ℝ))
      (idxTris : List (ℕ × ℕ × ℕ)) (φ φ_inv : ℝ × ℝ → ℝ × ℝ),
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


def WedgeHalfSlabSpec (K₀ Γ₀ : List (ℝ × ℝ)) (ε₁ : ℝ)
    (M_s : ℕ) (ownerK : Fin M_s → Fin K₀.length)
    (firstIdx lastIdx : Fin K₀.length → Fin M_s)
    (vDom vTgt : Fin M_s → ℝ × ℝ)
    (ν_par : Fin K₀.length → ℝ) : Prop :=
  K₀.length = Γ₀.length ∧
  3 ≤ K₀.length ∧
  K₀.length ≤ M_s ∧
  0 < ε₁ ∧
  Monotone (fun m : Fin M_s => (ownerK m).val) ∧
  (∀ k : Fin K₀.length,
    (firstIdx k).val ≤ (lastIdx k).val ∧
    (∀ m : Fin M_s, ownerK m = k ↔ (firstIdx k).val ≤ m.val ∧ m.val ≤ (lastIdx k).val)) ∧
  (∀ h0 : 0 < K₀.length, (firstIdx ⟨0, h0⟩).val = 0) ∧
  (∀ (k : Fin K₀.length) (hk1 : k.val + 1 < K₀.length),
    (lastIdx k).val + 1 = (firstIdx ⟨k.val + 1, hk1⟩).val) ∧
  (∀ hL : 0 < K₀.length,
    (lastIdx ⟨K₀.length - 1, Nat.sub_lt hL Nat.zero_lt_one⟩).val + 1 = M_s) ∧
  (∀ k : Fin K₀.length,
    let kp1 : Fin K₀.length := ⟨(k.val + 1) % K₀.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
    let m₀ := lastIdx k
    let m₁ := firstIdx kp1
    vDom m₁ - vDom m₀ = (ν_par k) • (K₀[kp1.val]'kp1.isLt - K₀[k.val]'k.isLt) ∧
    vTgt m₁ - vTgt m₀ = (ν_par k) • (Γ₀.getD kp1.val (0, 0) - Γ₀.getD k.val (0, 0))) ∧
  (∀ s ∈ Set.Ioc (0 : ℝ) ε₁,
    let Ks : List (ℝ × ℝ) := List.ofFn (fun m : Fin M_s =>
      K₀[(ownerK m).val]'(ownerK m).isLt + s • vDom m)
    let Γs : List (ℝ × ℝ) := List.ofFn (fun m : Fin M_s =>
      Γ₀.getD (ownerK m).val (0, 0) + s • vTgt m)
    IsSimplePoly2D Ks ∧
    IsSimplePoly2D Γs ∧
    (∀ x : ℝ × ℝ, x ∉ polyEdgeSet2D Ks → wRay Ks x = 0 ∨ wRay Ks x = 1))

def ZHImmersedDiskBicollar {N_base : ℕ} (O_B M_bdry : Set (Fin N_base → ℝ))
    (V : ZHLoopMan3 N_base)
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
    F x ∉ V.newBdryCarrier ∧ V.baseMap (F x) ∈ O_B) ∧
  ¬ IsZHNullhomotopicLoopIn (O_B ∩ M_bdry)
    (fun t => V.baseMap (F (mkCubePt (sqPerimParam 1 (8 * t)) 0))) ∧
  (∃ r_loc : ℝ, 0 < r_loc ∧
    (∀ x₁ ∈ closedCube3 1, ∀ x₂ ∈ closedCube3 1, ‖x₁ - x₂‖ < r_loc → F x₁ = F x₂ → x₁ = x₂) ∧
    (∀ p ∈ diskSingSet F, ∀ q ∈ closedSquare2 1, q ≠ p →
      F (mkCubePt p 0) = F (mkCubePt q 0) →
      2 * r_loc ≤ ‖mkCubePt p 0 - mkCubePt q 0‖ ∧
      ∀ r₁ : ℝ, 0 < r₁ →
        ∃ δ : ℝ, 0 < δ ∧ ∀ q' ∈ closedSquare2 1, ∀ s : ℝ,
          |s| ≤ 1 → ‖mkCubePt q' s - mkCubePt q 0‖ < δ →
          ∃ x₁ ∈ closedCube3 1, ‖x₁ - mkCubePt p 0‖ < r₁ ∧ F (mkCubePt q' s) = F x₁)) ∧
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

def ZHClopenStarChartSpec (M : ZHCombMan3)
    (T₀ : List (Fin M.n × Fin M.n × Fin M.n × Fin M.n))
    (C₀ : Set (Fin M.n → ℝ))
    (φ_star : Fin M.n → (Fin M.n → ℝ) → R3)
    (cells_vt : Fin M.n → (Fin M.n × Fin M.n × Fin M.n × Fin M.n) → List PolyCell3) : Prop :=
  T₀ ≠ [] ∧
  (T₀.map zhTetFinset).Nodup ∧
  (∀ t ∈ T₀, t ∈ M.tets ∧ (zhTetFinset t).card = 4) ∧
  (∀ t ∈ M.tets, ∀ v ∈ zhTetFinset t, (∃ t₀ ∈ T₀, v ∈ zhTetFinset t₀) → t ∈ T₀) ∧
  (∀ t₁ ∈ T₀, ∀ t₂ ∈ T₀, t₁ ≠ t₂ → ∀ a b c : Fin M.n,
    ¬ (zhTetHasOrientedFace t₁ a b c = true ∧ zhTetHasOrientedFace t₂ a b c = true)) ∧
  C₀ = {w : Fin M.n → ℝ | ∃ t ∈ T₀, w ∈ zhSimplexCarrier M.n (zhTetFinset t)} ∧
  C₀ ⊆ M.carrier ∧
  IsCompact C₀ ∧
  IsPreconnected C₀ ∧
  (∀ t ∈ T₀, ∀ v ∈ zhTetFinset t,
    IsPolyCellPartition stdTetSet3 (cells_vt v t) ∧
    ∀ H ∈ cells_vt v t, ∃ A : R3 →ᵃ[ℝ] R3,
      Set.EqOn (φ_star v ∘ zhStdTetEmbed M.n t) A (polyCellSet H)) ∧
  (∀ v : Fin M.n, (∃ t ∈ T₀, v ∈ zhTetFinset t) →
    Set.InjOn (φ_star v) (M.closedStar v)) ∧
  (∀ z₀ ∈ C₀, ∀ v₀ : Fin M.n, 0 < z₀ v₀ →
    (z₀ ∉ M.bdryCarrier →
      ∀ δ_U : ℝ, 0 < δ_U → ∃ r : ℝ, 0 < r ∧
        ∀ x ∈ Metric.ball (φ_star v₀ z₀) r,
          ∃ z ∈ C₀, dist z z₀ < δ_U ∧ 0 < z v₀ ∧ z ∉ M.bdryCarrier ∧ φ_star v₀ z = x) ∧
    (z₀ ∈ M.bdryCarrier →
      (φ_star v₀ z₀) 2 = 0 ∧
      (∀ z ∈ M.closedStar v₀,
        0 ≤ (φ_star v₀ z) 2 ∧ ((φ_star v₀ z) 2 = 0 ↔ z ∈ M.bdryCarrier)) ∧
      ∀ δ_U : ℝ, 0 < δ_U → ∃ r : ℝ, 0 < r ∧
        ∀ x ∈ Metric.ball (φ_star v₀ z₀) r, 0 ≤ x 2 →
          ∃ z ∈ C₀, dist z z₀ < δ_U ∧ 0 < z v₀ ∧ φ_star v₀ z = x))


def ZHRawStarRefinementSpec (M : ZHCombMan3) (C₀ : Set (Fin M.n → ℝ))
    (δ_mesh : ℝ) (K : ZHLoopMan3 M.n) : Prop :=
  K.tets ≠ [] ∧
  (K.tets.map tetFinset).Nodup ∧
  (∀ t ∈ K.tets, (tetFinset t).card = 4) ∧
  (∀ v : Fin K.n, ∃ t ∈ K.tets, v ∈ tetFinset t) ∧
  (∀ t₁ ∈ K.tets, ∀ t₂ ∈ K.tets, t₁ ≠ t₂ → ∀ a b c : Fin K.n,
    ¬ (zhTetHasOrientedFace t₁ a b c = true ∧ zhTetHasOrientedFace t₂ a b c = true)) ∧
  Set.InjOn K.baseMap K.carrier ∧
  K.baseMap '' K.carrier = C₀ ∧
  (∀ t ∈ K.tets, ∀ u ∈ tetFinset t, ∀ v ∈ tetFinset t,
    ‖K.baseVert u - K.baseVert v‖ < δ_mesh) ∧
  (∀ u : Fin K.n,
    let z_u := K.baseVert u
    let p_u := K.starPos u u
    Set.InjOn (K.starGeom u) (K.closedStar u) ∧
    (z_u ∉ M.bdryCarrier →
      ∃ r : ℝ, 0 < r ∧ Metric.ball p_u r ⊆ K.starGeom u '' (K.closedStar u)) ∧
    (z_u ∈ M.bdryCarrier →
      p_u 2 = 0 ∧
      (∀ w ∈ K.closedStar u,
        0 ≤ (K.starGeom u w) 2 ∧ ((K.starGeom u w) 2 = 0 ↔ K.baseMap w ∈ M.bdryCarrier)) ∧
      ∃ r : ℝ, 0 < r ∧
        {x ∈ Metric.ball p_u r | 0 ≤ x 2} ⊆ K.starGeom u '' (K.closedStar u)))

def zhDualStarCarrier3D {N_base : ℕ} (K₁ : ZHLoopMan3 N_base)
    (u : Fin K₁.n) : Set (Fin K₁.n → ℝ) :=
  {w : Fin K₁.n → ℝ | w ∈ K₁.carrier ∧ ∀ i : Fin K₁.n, w i ≤ w u}


def IsZHConformedFullDisk {N_base : ℕ} (O_B : Set (Fin N_base → ℝ))
    (K K₁ : ZHLoopMan3 N_base)
    (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
    (g : ℝ × ℝ → (Fin K.n → ℝ))
    (DVerts : Finset (Fin K₁.n))
    (qPos : Fin K₁.n → ℝ × ℝ)
    (dTris : List (Fin K₁.n × Fin K₁.n × Fin K₁.n))
    (g₁ : ℝ × ℝ → (Fin K₁.n → ℝ)) : Prop :=
  Set.MapsTo ι₁ K₁.carrier K.carrier ∧
  Set.InjOn ι₁ K₁.carrier ∧
  (∀ w : Fin K₁.n → ℝ, K.baseMap (ι₁ w) = K₁.baseMap w) ∧
  (∀ t₁ ∈ K₁.tets, ∃ t ∈ K.tets,
    ι₁ '' (simplexCarrier K₁.n (tetFinset t₁)) ⊆ simplexCarrier K.n (tetFinset t)) ∧
  (∀ w ∈ K₁.carrier, ι₁ w ∈ K.bdryCarrier ↔ w ∈ K₁.bdryCarrier) ∧
  K₁.tets ≠ [] ∧
  (K₁.tets.map tetFinset).Nodup ∧
  (∀ t₁ ∈ K₁.tets, (tetFinset t₁).card = 4) ∧
  (∀ t₁ ∈ K₁.tets, ∀ t₂ ∈ K₁.tets, t₁ ≠ t₂ → ∀ a b c : Fin K₁.n,
    ¬ (zhTetHasOrientedFace t₁ a b c = true ∧ zhTetHasOrientedFace t₂ a b c = true)) ∧
  (∀ v : Fin K₁.n,
    (∀ t₁ ∈ K₁.tets, v ∈ tetFinset t₁ →
      0 < det3Vec (K₁.starPos v t₁.2.1 - K₁.starPos v t₁.1)
        (K₁.starPos v t₁.2.2.1 - K₁.starPos v t₁.1)
        (K₁.starPos v t₁.2.2.2 - K₁.starPos v t₁.1)) ∧
    Set.InjOn (K₁.starGeom v) (K₁.closedStar v)) ∧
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
    ∀ w ∈ K₁.closedStar u, ι₁ w ∉ K.newBdryCarrier ∧ K.baseMap (ι₁ w) ∈ O_B) ∧
  (∀ u ∈ DVerts,
    let lkTris := (K₁.tets.filter (fun t => decide (u ∈ tetFinset t))).map (fun t => tetFinset t \ {u})
    let lkVerts := Finset.univ.filter (fun w => ∃ f ∈ lkTris, w ∈ f)
    IsSimpleGraphConn lkVerts lkTris ∧
    ∃ ρ : ℝ, 0 < ρ ∧
      (∀ t₁ ∈ K₁.tets, u ∈ tetFinset t₁ →
        Disjoint {y : R3 | y - K₁.starPos u u ∈ closedCube3 ρ}
          (K₁.starGeom u '' simplexCarrier K₁.n (tetFinset t₁ \ {u}))) ∧
      (max (|(qPos u).1|) (|(qPos u).2|) < 1 →
        {y : R3 | y - K₁.starPos u u ∈ closedCube3 ρ} ⊆ K₁.starGeom u '' (K₁.closedStar u)) ∧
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
          q_out - K₁.starPos u u ∈ plCubeBdry ρ ∧
          |q_out i₀ - K₁.starPos u u i₀| = ρ ∧
          (∀ j : Fin 3, j ≠ i₀ → |q_out j - K₁.starPos u u j| < ρ) ∧
          q_out ∉ K₁.starGeom u '' (K₁.closedStar u)))


def ValidZHDualCupFamily {N_base : ℕ} (K₁ : ZHLoopMan3 N_base)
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
        Ψ_cup u b y ∈ zhDualStarCarrier3D K₁ v →
          (y 0, y 1) ∈ dualGammaInt2D qPos dTris u ∩ dualGammaInt2D qPos dTris v) ∧
      (∀ y ∈ dualCup3D qPos dTris u b ∩ dualCup3D qPos dTris v b,
        Ψ_cup u b y = Ψ_cup v b y)) ∧
    (∀ y ∈ dualCup3D qPos dTris u b,
      Ψ_cup u b y ∈ K₁.bdryCarrier ↔ max (|y 0|) (|y 1|) = 1)

def sje_sdSimplexChains3 (K : CombMan3) : Finset (Finset (Finset (Fin K.n))) :=
  (combSimplices K).powerset.filter (fun γ =>
    γ.Nonempty ∧
    (∀ a ∈ γ, ∀ b ∈ γ, a ⊆ b ∨ b ⊆ a) ∧
    (∃ t ∈ K.tets, ∀ a ∈ γ, a ⊆ tetFinset t))


def sje_sdMixedChains3 (K : CombMan3) (tris_D : List (Finset (Fin K.n))) :
    Finset (Finset (Finset (Fin K.n))) :=
  let I₀ := sdIntVerts K.n tris_D
  (sje_sdSimplexChains3 K).filter (fun γ => (γ ∩ I₀).Nonempty ∧ (γ \ I₀).Nonempty)


def sje_sdIntChains (n : ℕ) (tris_D : List (Finset (Fin n))) :
    Finset (Finset (Finset (Fin n))) :=
  (sdIntVerts n tris_D).powerset.filter (fun α =>
    α.Nonempty ∧ ∀ a ∈ α, ∀ b ∈ α, a ⊆ b ∨ b ⊆ a)


def sje_sdUpperChains3 (K : CombMan3) (tris_D : List (Finset (Fin K.n)))
    (σ : Finset (Fin K.n)) : Finset (Finset (Finset (Fin K.n))) :=
  (combSimplices K \ sdIntVerts K.n tris_D).powerset.filter (fun β =>
    (∀ x ∈ β, σ ⊂ x) ∧
    (∀ x ∈ β, ∀ y ∈ β, x ⊆ y ∨ y ⊆ x) ∧
    (∃ t ∈ K.tets, σ ⊆ tetFinset t ∧ ∀ x ∈ β, x ⊆ tetFinset t))

noncomputable def nobsSideSign (σ_side_sel : Bool) : ℝ :=
  if σ_side_sel then 1 else -1


def nobsCollar2D (σ ρ₀ : ℝ) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | q ∈ closedSquare2 1 ∧ 0 ≤ σ * (q.1 + 1 / 2) ∧ σ * (q.1 + 1 / 2) ≤ ρ₀}


noncomputable def nobsCollarCutoff (σ ρ₀ x₀ : ℝ) : ℝ :=
  max (0 : ℝ) (min 1 (2 - (σ * (x₀ + 1 / 2)) / (ρ₀ / 2)))


noncomputable def nobsCollarShear3 (σ ρ₀ s_star ε : ℝ) (x : R3) : R3 :=
  BraidClosure.mkR3 (x 0) (x 1) (s_star * nobsCollarCutoff σ ρ₀ (x 0) + ε * x 2)

def pcr_triVerts2D (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {t.1, t.2.1, t.2.2}


def pcr_triHasEdgeVerts (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (u v : ℝ × ℝ) : Prop :=
  (t.1 = u ∧ t.2.1 = v) ∨ (t.2.1 = u ∧ t.2.2 = v) ∨ (t.2.2 = u ∧ t.1 = v) ∨
  (t.1 = v ∧ t.2.1 = u) ∨ (t.2.1 = v ∧ t.2.2 = u) ∨ (t.2.2 = v ∧ t.1 = u)


def pcr_planeEval2D (n : ℝ × ℝ) (c : ℝ) (x : ℝ × ℝ) : ℝ :=
  n.1 * x.1 + n.2 * x.2 - c


noncomputable def pcr_edgeCutPt2D (n : ℝ × ℝ) (c : ℝ) (x y : ℝ × ℝ) : ℝ × ℝ :=
  let lx := pcr_planeEval2D n c x
  let ly := pcr_planeEval2D n c y
  (ly / (ly - lx)) • x + ((-lx) / (ly - lx)) • y


def pcr_rotTri2D (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) :=
  (t.2.1, t.2.2, t.1)


noncomputable def pcr_cutCase1Head2D (n : ℝ × ℝ) (c : ℝ)
    (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :
    List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
  let p := pcr_edgeCutPt2D n c t.2.1 t.2.2
  [(t.1, t.2.1, p), (t.1, p, t.2.2)]


noncomputable def pcr_cutCase2Head2D (n : ℝ × ℝ) (c : ℝ)
    (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :
    List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
  let pab := pcr_edgeCutPt2D n c t.1 t.2.1
  let pac := pcr_edgeCutPt2D n c t.1 t.2.2
  [(t.1, pab, pac), (pab, t.2.1, pac), (t.2.1, t.2.2, pac)]


noncomputable def pcr_cutSingleTri2D (n : ℝ × ℝ) (c : ℝ)
    (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :
    List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
  by classical exact
    let lA := pcr_planeEval2D n c t.1
    let lB := pcr_planeEval2D n c t.2.1
    let lC := pcr_planeEval2D n c t.2.2
    if (lA ≤ 0 ∧ lB ≤ 0 ∧ lC ≤ 0) ∨ (0 ≤ lA ∧ 0 ≤ lB ∧ 0 ≤ lC) then
      [t]
    else if lA = 0 then
      pcr_cutCase1Head2D n c t
    else if lB = 0 then
      pcr_cutCase1Head2D n c (pcr_rotTri2D t)
    else if lC = 0 then
      pcr_cutCase1Head2D n c (pcr_rotTri2D (pcr_rotTri2D t))
    else if (0 < lB ∧ 0 < lC) ∨ (lB < 0 ∧ lC < 0) then
      pcr_cutCase2Head2D n c t
    else if (0 < lC ∧ 0 < lA) ∨ (lC < 0 ∧ lA < 0) then
      pcr_cutCase2Head2D n c (pcr_rotTri2D t)
    else
      pcr_cutCase2Head2D n c (pcr_rotTri2D (pcr_rotTri2D t))


def pcr_parabolaPt (m : ℕ) : ℝ × ℝ :=
  ((m : ℝ), (m : ℝ) ^ 2)


def pcr_RelPolyTri1 (Q : List (ℝ × ℝ)) (ε : ℤ)
    (tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) : Prop :=
  PolyTriangulationData Q ε tris ∧
  tris ≠ [] ∧
  (∀ t₁ ∈ tris, ∀ t₂ ∈ tris,
    triHull2D t₁ ∩ triHull2D t₂ =
      convexHull ℝ (pcr_triVerts2D t₁ ∩ pcr_triVerts2D t₂)) ∧
  (∀ t ∈ tris, ∀ q ∈ Q, q ∈ triHull2D t → q ∈ pcr_triVerts2D t) ∧
  (∀ i : Fin Q.length, ∃ t ∈ tris,
    segment ℝ (Q[i.val]'i.isLt)
      (Q[(i.val + 1) % Q.length]'(Nat.zero_lt_of_lt i.isLt |> Nat.mod_lt _)) ∈
      ({segment ℝ t.1 t.2.1, segment ℝ t.2.1 t.2.2, segment ℝ t.2.2 t.1} :
        Set (Set (ℝ × ℝ))))


def pcr_IsParabolaMesh (M : ℕ)
    (K : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) : Prop :=
  K ≠ [] ∧
  (∀ s ∈ K, 0 < det2D (s.2.1 - s.1) (s.2.2 - s.1)) ∧
  (⋃ s ∈ K, triHull2D s) = convexHull ℝ {p | p ∈ parabolaPoly M} ∧
  List.Pairwise (fun s₁ s₂ => Disjoint (triInt2D s₁) (triInt2D s₂)) K ∧
  (∀ s₁ ∈ K, ∀ s₂ ∈ K,
    triHull2D s₁ ∩ triHull2D s₂ =
      convexHull ℝ (pcr_triVerts2D s₁ ∩ pcr_triVerts2D s₂)) ∧
  (∀ s ∈ K, ∀ w ∈ pcr_triVerts2D s,
    w ∈ polyEdgeSet2D (parabolaPoly M) → w ∈ parabolaPoly M) ∧
  (∀ i : Fin M, ∃ s ∈ K,
    pcr_triHasEdgeVerts s (pcr_parabolaPt i.val) (pcr_parabolaPt ((i.val + 1) % M)))


noncomputable def pcr_bary1 (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (x : ℝ × ℝ) : ℝ :=
  det2D (x - t.1) (t.2.2 - t.1) / det2D (t.2.1 - t.1) (t.2.2 - t.1)


noncomputable def pcr_bary2 (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (x : ℝ × ℝ) : ℝ :=
  det2D (t.2.1 - t.1) (x - t.1) / det2D (t.2.1 - t.1) (t.2.2 - t.1)


noncomputable def pcr_bary0 (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (x : ℝ × ℝ) : ℝ :=
  1 - pcr_bary1 t x - pcr_bary2 t x


noncomputable def pcr_mkLin2D (m00 m01 m10 m11 : ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (m00 * p.1 + m01 * p.2, m10 * p.1 + m11 * p.2)
  map_add' p q := by ext <;> dsimp <;> ring
  map_smul' r p := by ext <;> dsimp <;> ring


noncomputable def pcr_mkAff2D (m00 m01 m10 m11 b0 b1 : ℝ) : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) :=
  (pcr_mkLin2D m00 m01 m10 m11).toAffineMap + AffineMap.const ℝ (ℝ × ℝ) (b0, b1)


noncomputable def pcr_mkAffInv2D (m00 m01 m10 m11 b0 b1 : ℝ) : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) :=
  let d := m00 * m11 - m01 * m10
  (pcr_mkLin2D (m11 / d) (-m01 / d) (-m10 / d) (m00 / d)).toAffineMap +
    AffineMap.const ℝ (ℝ × ℝ) (-(m11 * b0 - m01 * b1) / d, -(-m10 * b0 + m00 * b1) / d)

def IsSimpleChain2D (L : List (ℝ × ℝ)) : Prop :=
  2 ≤ L.length ∧
  L.Nodup ∧
  (∀ i : Fin (L.length - 2),
    segment ℝ (L[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)))
        (L[i.val + 1]'(Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub i.isLt : i.val + 2 < L.length))) ∩
      segment ℝ (L[i.val + 1]'(Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub i.isLt : i.val + 2 < L.length)))
        (L[i.val + 2]'(Nat.add_lt_of_lt_sub i.isLt)) ⊆
      {L[i.val + 1]'(Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub i.isLt : i.val + 2 < L.length))}) ∧
  (∀ i j : Fin (L.length - 1),
    i.val ≠ j.val → i.val + 1 ≠ j.val → j.val + 1 ≠ i.val →
    Disjoint
      (segment ℝ (L[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)))
        (L[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt)))
      (segment ℝ (L[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)))
        (L[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt))))


noncomputable def chainCrossInt (L : List (ℝ × ℝ)) (x : ℝ × ℝ) : ℤ :=
  ((List.finRange (L.length - 1)).map (fun i =>
    edgeCrossInt
      (L[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)))
      (L[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt)) x)).sum


noncomputable def slabRestPoly (u_a1 u_b1 : ℝ) (A₁_dir : List (ℝ × ℝ)) : List (ℝ × ℝ) :=
  (bdryChain2D u_b1 (u_a1 + 8)).dropLast ++ A₁_dir.dropLast

noncomputable def euce_cylTriTets (z_a z_b : ℝ)
    (d : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) : List Tet3 :=
  let A₀ := liftPt2D z_a d.1
  let B₀ := liftPt2D z_a d.2.1
  let C₀ := liftPt2D z_a d.2.2
  let A₁ := liftPt2D z_b d.1
  let B₁ := liftPt2D z_b d.2.1
  let C₁ := liftPt2D z_b d.2.2
  [(A₀, B₀, C₀, C₁), (A₀, B₀, C₁, B₁), (A₀, A₁, B₁, C₁)]


noncomputable def euce_cylSlabMap (φ : ℝ × ℝ → ℝ × ℝ) (x : R3) : R3 :=
  liftPt2D (x 2) (φ (x 0, x 1))


noncomputable def euce_pairGauge (v a b t : ℝ) : ℝ :=
  max ((t - v) / a) ((v - t) / b)


noncomputable def euce_upperBoxGauge (R₀ z_hi : ℝ) (v_top x : R3) : ℝ :=
  let z_top : ℝ := v_top 2 + 1
  max (euce_pairGauge (v_top 0) (R₀ - v_top 0) (R₀ + v_top 0) (x 0))
    (max (euce_pairGauge (v_top 1) (R₀ - v_top 1) (R₀ + v_top 1) (x 1))
      (euce_pairGauge (v_top 2) (z_top - v_top 2) (v_top 2 - z_hi) (x 2)))


noncomputable def euce_outerTets (R₀ z_hi : ℝ) (v_top : R3) : List Tet3 :=
  let z_top : ℝ := v_top 2 + 1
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
   (v_top, BraidClosure.mkR3 (-R₀) R₀ z_hi, BraidClosure.mkR3 (-R₀) (-R₀) z_hi,
      BraidClosure.mkR3 (-R₀) (-R₀) z_top),
   (v_top, BraidClosure.mkR3 (-R₀) R₀ z_hi, BraidClosure.mkR3 (-R₀) (-R₀) z_top,
      BraidClosure.mkR3 (-R₀) R₀ z_top),
   (v_top, BraidClosure.mkR3 R₀ (-R₀) z_hi, BraidClosure.mkR3 R₀ R₀ z_hi,
      BraidClosure.mkR3 R₀ R₀ z_top),
   (v_top, BraidClosure.mkR3 R₀ (-R₀) z_hi, BraidClosure.mkR3 R₀ R₀ z_top,
      BraidClosure.mkR3 R₀ (-R₀) z_top)]


noncomputable def euce_botCone (z_hi : ℝ) (v_top : R3)
    (d : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) : Tet3 :=
  (v_top, liftPt2D z_hi d.1, liftPt2D z_hi d.2.2, liftPt2D z_hi d.2.1)


noncomputable def euce_coneTets (R₀ z_hi : ℝ) (v_top : R3)
    (tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) : List Tet3 :=
  tris.map (euce_botCone z_hi v_top) ++ euce_outerTets R₀ z_hi v_top


noncomputable def euce_upperConeMap (R₀ z_hi : ℝ) (v_top : R3)
    (φ : ℝ × ℝ → ℝ × ℝ) (x : R3) : R3 :=
  let s := euce_upperBoxGauge R₀ z_hi v_top x
  if @decide (s = 0) (Classical.propDecidable _) then v_top
  else
    let b := v_top + s⁻¹ • (x - v_top)
    if @decide (b 2 = z_hi) (Classical.propDecidable _) then
      (1 - s) • v_top + s • liftPt2D z_hi (φ (b 0, b 1))
    else x

noncomputable def mcLinePlaneHit (p₀ d : R3) (h : R3 × ℝ) : R3 :=
  p₀ + ((h.2 - inner ℝ h.1 p₀) / inner ℝ h.1 d) • d


noncomputable def mcPlaneInterPt (h₁ h₂ : R3 × ℝ) : R3 :=
  let d := crossR3 h₁.1 h₂.1
  let D := inner ℝ d d
  (h₁.2 / D) • crossR3 h₂.1 d + (h₂.2 / D) • crossR3 d h₁.1


noncomputable def mcLineLineHit (p₁ d₁ p₂ d₂ : R3) : R3 :=
  let nc := crossR3 d₁ d₂
  let D := inner ℝ nc nc
  p₁ + (inner ℝ (crossR3 (p₂ - p₁) d₂) nc / D) • d₁


noncomputable def mcAvoidDirPlanes3 (Q d : R3) : List (R3 × ℝ) :=
  [ (crossR3 d (BraidClosure.mkR3 1 0 0), inner ℝ (crossR3 d (BraidClosure.mkR3 1 0 0)) Q),
    (crossR3 d (BraidClosure.mkR3 0 1 0), inner ℝ (crossR3 d (BraidClosure.mkR3 0 1 0)) Q),
    (crossR3 d (BraidClosure.mkR3 0 0 1), inner ℝ (crossR3 d (BraidClosure.mkR3 0 0 1)) Q) ]


noncomputable def mcAvoidLineFromPtPlanes3 (Q pL dL : R3) : List (R3 × ℝ) :=
  let nQL := crossR3 dL (Q - pL)
  (nQL, inner ℝ nQL Q) :: mcAvoidDirPlanes3 Q dL


def mcSqLinIdx (m : ℕ) (c : Fin (2 * m) × Fin (2 * m)) : ℕ :=
  c.1.val * (2 * m) + c.2.val


def IsMomentCurveAvoidEngine : Prop :=
  (∀ (x₀ : R3) (ρ : ℝ) (planes : List (R3 × ℝ)),
    0 < ρ →
    ∃ x : R3,
      x 0 = x₀ 0 ∧ x 1 = x₀ 1 ∧
      (∀ k : Fin 3, |x k - x₀ k| < ρ) ∧
      (∀ p ∈ planes, p.1 2 ≠ 0 → inner ℝ p.1 x ≠ p.2)) ∧
  (∀ (x₀ : R3) (pinAx : Fin 3) (ρ : ℝ) (planes : List (R3 × ℝ)),
    0 < ρ →
    ∃ x : R3,
      x pinAx = x₀ pinAx ∧
      (∀ k : Fin 3, |x k - x₀ k| < ρ) ∧
      (∀ p ∈ planes, (∃ j : Fin 3, j ≠ pinAx ∧ p.1 j ≠ 0) → inner ℝ p.1 x ≠ p.2)) ∧
  (∀ (x₀ : R3) (ρ : ℝ) (planes : List (R3 × ℝ)),
    0 < ρ →
    ∃ x : R3,
      (∀ k : Fin 3, |x k - x₀ k| < ρ) ∧
      (∀ p ∈ planes, p.1 ≠ 0 → inner ℝ p.1 x ≠ p.2))


def MCAlgebraicToolkit : Prop :=
  (∀ (M : R3 →ᵃ[ℝ] R3) (h : R3 × ℝ) (x v : R3),
    inner ℝ (pullbackPlane3 M h).1 v = inner ℝ h.1 (M.linear v) ∧
    (inner ℝ (pullbackPlane3 M h).1 x = (pullbackPlane3 M h).2 ↔ inner ℝ h.1 (M x) = h.2)) ∧
  (∀ h₁ h₂ : R3 × ℝ, h₁.1 ≠ 0 → h₂.1 ≠ 0 →
    (IsCoplanarPlanePair h₁ h₂ ↔
      ({x : R3 | inner ℝ h₁.1 x = h₁.2} = {x : R3 | inner ℝ h₂.1 x = h₂.2}))) ∧
  (∀ (p₀ d : R3) (h : R3 × ℝ) (t : ℝ),
    inner ℝ h.1 d ≠ 0 → inner ℝ h.1 (p₀ + t • d) = h.2 →
    p₀ + t • d = mcLinePlaneHit p₀ d h) ∧
  (∀ (h₁ h₂ : R3 × ℝ), crossR3 h₁.1 h₂.1 ≠ 0 →
    inner ℝ h₁.1 (mcPlaneInterPt h₁ h₂) = h₁.2 ∧
    inner ℝ h₂.1 (mcPlaneInterPt h₁ h₂) = h₂.2 ∧
    (∀ x : R3, (inner ℝ h₁.1 x = h₁.2 ∧ inner ℝ h₂.1 x = h₂.2) ↔
      ∃ t : ℝ, x = mcPlaneInterPt h₁ h₂ + t • crossR3 h₁.1 h₂.1)) ∧
  (∀ (p₁ d₁ p₂ d₂ x : R3), crossR3 d₁ d₂ ≠ 0 →
    (∃ s : ℝ, x = p₁ + s • d₁) → (∃ t : ℝ, x = p₂ + t • d₂) →
    x = mcLineLineHit p₁ d₁ p₂ d₂) ∧
  (∀ (Q d X : R3), d ≠ 0 →
    (∀ p ∈ mcAvoidDirPlanes3 Q d, p.1 ≠ 0 → inner ℝ p.1 X ≠ p.2) →
    crossR3 (X - Q) d ≠ 0) ∧
  (∀ (Q pL dL X : R3), dL ≠ 0 → crossR3 dL (Q - pL) ≠ 0 →
    (∀ p ∈ mcAvoidLineFromPtPlanes3 Q pL dL, p.1 ≠ 0 → inner ℝ p.1 X ≠ p.2) →
    ∀ s t : ℝ, Q + s • (X - Q) ≠ pL + t • dL) ∧
  (∀ (M M_inv : R3 →ᵃ[ℝ] R3),
    (∀ x : R3, M_inv (M x) = x) → (∀ y : R3, M (M_inv y) = y) →
    ∃ c_det : ℝ, c_det ≠ 0 ∧
      (∀ (A B C y : R3),
        inner ℝ (crossR3 (M B - M A) (M C - M A)) (y - M A) =
          c_det * inner ℝ (crossR3 (B - A) (C - A)) (M_inv y - A)) ∧
      (∀ (A₁ B₁ C₁ A₂ B₂ C₂ n_h : R3),
        det3Vec (crossR3 (B₁ - A₁) (C₁ - A₁))
                (crossR3 (M B₂ - M A₂) (M C₂ - M A₂)) n_h =
          - c_det * det3Vec (crossR3 (B₂ - A₂) (C₂ - A₂))
                            (crossR3 (M_inv B₁ - M_inv A₁) (M_inv C₁ - M_inv A₁))
                            (LinearMap.adjoint M.linear n_h)))


def IsEnlargedMapPlaneSystem
    (cleanPieces : List (PolyCell3 × (R3 →ᵃ[ℝ] R3)))
    (richPlanes : List (R3 × ℝ))
    (allMaps : List (R3 →ᵃ[ℝ] R3))
    (extPlanes₁ extPlanes₂ : List (R3 × ℝ)) : Prop :=
  AffineMap.id ℝ R3 ∈ allMaps ∧
  (∀ P ∈ cleanPieces, P.2 ∈ allMaps) ∧
  (∀ M ∈ allMaps,
    Function.Bijective M ∧
    ∃ M_inv ∈ allMaps, (∀ x : R3, M_inv (M x) = x) ∧ (∀ y : R3, M (M_inv y) = y)) ∧
  (∀ h ∈ richPlanes, h ∈ extPlanes₁) ∧
  (∀ h ∈ pullbackCubePlanes 1, h ∈ extPlanes₁) ∧
  (∀ h ∈ extPlanes₁, h ∈ extPlanes₂) ∧
  (∀ h ∈ extPlanes₂, h.1 ≠ 0) ∧
  (∀ M ∈ allMaps, ∀ h ∈ richPlanes, pullbackPlane3 M h ∈ extPlanes₁) ∧
  (∀ M ∈ allMaps, ∀ h ∈ pullbackCubePlanes 1, pullbackPlane3 M h ∈ extPlanes₁) ∧
  (∀ M ∈ allMaps, ∀ h ∈ extPlanes₁, pullbackPlane3 M h ∈ extPlanes₂)


def IsGrid1SkeletonGP (m : ℕ) (ρ_gp : ℝ)
    (allMaps : List (R3 →ᵃ[ℝ] R3))
    (extPlanes₁ extPlanes₂ : List (R3 × ℝ))
    (gv : GridVert m → R3) : Prop :=
  (∀ u : GridVert m,
    (∀ k : Fin 3, |gv u k - (mkCubePt (gridVertNom2D m u) 0) k| < ρ_gp) ∧
    (u.1.val = 0 → gv u 0 = -1) ∧
    (u.1.val = 2 * m → gv u 0 = 1) ∧
    (u.2.val = 0 → gv u 1 = -1) ∧
    (u.2.val = 2 * m → gv u 1 = 1)) ∧
  (∀ u : GridVert m, ¬ isGridBdryVert m u → ∀ h ∈ extPlanes₂, inner ℝ h.1 (gv u) ≠ h.2) ∧
  (∀ u : GridVert m, ∀ h_wall ∈ pullbackCubePlanes 1,
    (h_wall.1 2 = 0 ∧ inner ℝ h_wall.1 (mkCubePt (gridVertNom2D m u) 0) = 1 ∧
      |(gridVertNom2D m u).1| ≠ |(gridVertNom2D m u).2|) →
    ∀ h ∈ extPlanes₂, ¬ IsCoplanarPlanePair h_wall h → inner ℝ h.1 (gv u) ≠ h.2) ∧
  (∀ u : GridVert m,
    (u.1.val = 0 ∨ u.1.val = 2 * m) → (u.2.val = 0 ∨ u.2.val = 2 * m) →
    ∀ h ∈ extPlanes₂, h.1 2 ≠ 0 → inner ℝ h.1 (gv u) ≠ h.2) ∧
  (∀ τ : (Fin (2 * m) × Fin (2 * m)) × Fin 4,
    let sv := sqSideVerts m τ.1 τ.2
    gv sv.2 - gv sv.1 ≠ 0 ∧
    (¬ isBdryCrossTri m τ → ∀ h ∈ extPlanes₂, inner ℝ h.1 (gv sv.2 - gv sv.1) ≠ 0)) ∧
  (∀ M ∈ allMaps,
    (∀ u v : GridVert m, u ≠ v → gv u ≠ M (gv v)) ∧
    (∀ (w : GridVert m) (τ : (Fin (2 * m) × Fin (2 * m)) × Fin 4),
      let sv := sqSideVerts m τ.1 τ.2
      w ∉ ({sv.1, sv.2} : Set (GridVert m)) →
      crossR3 (M (gv w) - gv sv.1) (gv sv.2 - gv sv.1) ≠ 0)) ∧
  (∀ τ₁ τ₂ : (Fin (2 * m) × Fin (2 * m)) × Fin 4,
    let sv₁ := sqSideVerts m τ₁.1 τ₁.2
    let sv₂ := sqSideVerts m τ₂.1 τ₂.2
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
            ∀ h ∈ extPlanes₁, ¬ IsCoplanarPlanePair h_wall h → inner ℝ h.1 x ≠ h.2) ∧
      (isBdryCrossTri m τ₁ → isBdryCrossTri m τ₂ →
        ∀ x ∈ segment ℝ (gv sv₁.1) (gv sv₁.2) ∩ segment ℝ (M (gv sv₂.1)) (M (gv sv₂.2)),
          crossR3 (gv sv₁.2 - gv sv₁.1) (M (gv sv₂.2) - M (gv sv₂.1)) ≠ 0 ∧
          ∀ h_wall ∈ pullbackCubePlanes 1,
            (h_wall.1 2 = 0 ∧ inner ℝ h_wall.1 x = 1) →
            ∀ h ∈ extPlanes₁, ¬ IsCoplanarPlanePair h_wall h → inner ℝ h.1 x ≠ h.2))


def IsOrderedSquareCenterGP (m : ℕ) (ρ_gp : ℝ)
    (allMaps : List (R3 →ᵃ[ℝ] R3))
    (extPlanes₁ extPlanes₂ : List (R3 × ℝ))
    (gv : GridVert m → R3)
    (cv : Fin (2 * m) × Fin (2 * m) → R3) : Prop :=
  (∀ c : Fin (2 * m) × Fin (2 * m),
    (∀ k : Fin 3, |cv c k - (mkCubePt (sqCenterNom2D m c) 0) k| < ρ_gp) ∧
    (∀ h ∈ extPlanes₂, inner ℝ h.1 (cv c) ≠ h.2)) ∧
  (∀ τ : (Fin (2 * m) × Fin (2 * m)) × Fin 4,
    let Δ := crossLiftTri3D m gv cv τ
    let n_Δ := crossR3 (Δ.2.1 - Δ.1) (Δ.2.2 - Δ.1)
    n_Δ ≠ 0 ∧
    ∀ h ∈ extPlanes₂,
      crossR3 n_Δ h.1 ≠ 0 ∧
      inner ℝ h.1 (Δ.2.1 - Δ.1) ≠ 0 ∧
      inner ℝ h.1 (Δ.2.2 - Δ.1) ≠ 0) ∧
  (∀ τ₁ τ₂ : (Fin (2 * m) × Fin (2 * m)) × Fin 4,
    DisjointCrossTri m τ₁ τ₂ →
    mcSqLinIdx m τ₂.1 < mcSqLinIdx m τ₁.1 →
    ∀ M ∈ allMaps,
      let Δ₁ := crossLiftTri3D m gv cv τ₁
      let Δ₂ := crossLiftTri3D m gv cv τ₂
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
      (∀ h ∈ extPlanes₁, det3Vec n₁ n₂' h.1 ≠ 0))

def pbtcStarConeSet {N : ℕ} (D₀ : Set (Fin N → ℝ)) : Set (Fin (N + 1) → ℝ) :=
  {w : Fin (N + 1) → ℝ | ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ z ∈ D₀,
    w = (1 - s) • Pi.single (Fin.last N) 1 + s • pbtcLiftZero z}

def IsLocallyInjZHBicollar {N_base : ℕ} (V : ZHLoopMan3 N_base)
    (F : R3 → (Fin V.n → ℝ)) (r_loc : ℝ) : Prop :=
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

noncomputable def zhBicollarRimLoop {N_base : ℕ} (V : ZHLoopMan3 N_base)
    (G : R3 → (Fin V.n → ℝ)) (t : ℝ) : Fin N_base → ℝ :=
  V.baseMap (G (mkCubePt (sqPerimParam 1 (8 * t)) 0))


noncomputable def zhCandModelLoopLeft {α : Type} (γ_bdry : ℝ × ℝ → α) (σ_ori : ℝ) (t : ℝ) : α :=
  if t ≤ 1 / 4 then
    γ_bdry (sqPerimParam 1 (15 / 2 + (3 / 2) * (σ_ori * (-1 + 8 * t) + 1)))
  else
    γ_bdry (sqPerimParam 1 (7 / 2 + 4 * (t - 1 / 4)))


noncomputable def zhCandModelLoopRight {α : Type} (γ_bdry : ℝ × ℝ → α) (σ_ori : ℝ) (t : ℝ) : α :=
  if t ≤ 1 / 2 then
    γ_bdry (sqPerimParam 1 (13 / 2 + (20 / 3) * (t + 1 / 4)))
  else if t ≤ 3 / 4 then
    γ_bdry (sqPerimParam 1 (15 / 2 + (3 / 2) * (σ_ori * (5 - 8 * t) + 1)))
  else
    γ_bdry (sqPerimParam 1 (13 / 2 + (20 / 3) * (t - 3 / 4)))


def ZHImmersedDiskBicollarGeom {N_base : ℕ} (O_B : Set (Fin N_base → ℝ))
    (V : ZHLoopMan3 N_base)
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
    F x ∉ V.newBdryCarrier ∧ V.baseMap (F x) ∈ O_B) ∧
  (∃ r_loc : ℝ, 0 < r_loc ∧
    (∀ x₁ ∈ closedCube3 1, ∀ x₂ ∈ closedCube3 1, ‖x₁ - x₂‖ < r_loc → F x₁ = F x₂ → x₁ = x₂) ∧
    (∀ p ∈ diskSingSet F, ∀ q ∈ closedSquare2 1, q ≠ p →
      F (mkCubePt p 0) = F (mkCubePt q 0) →
      2 * r_loc ≤ ‖mkCubePt p 0 - mkCubePt q 0‖ ∧
      ∀ r₁ : ℝ, 0 < r₁ →
        ∃ δ : ℝ, 0 < δ ∧ ∀ q' ∈ closedSquare2 1, ∀ s : ℝ,
          |s| ≤ 1 → ‖mkCubePt q' s - mkCubePt q 0‖ < δ →
          ∃ x₁ ∈ closedCube3 1, ‖x₁ - mkCubePt p 0‖ < r₁ ∧ F (mkCubePt q' s) = F x₁)) ∧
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

def zhTruncX0 {N_base : ℕ} (m : ℕ) (K' : ZHLoopMan3 N_base)
    (f' : GridVert m → Fin K'.n) : Finset (Fin K'.n) :=
  Finset.univ.image f'


def zhTruncVertFinset {N_base : ℕ} (m : ℕ) (K' : ZHLoopMan3 N_base)
    (f' : GridVert m → Fin K'.n) : Finset (Finset (Fin K'.n)) :=
  let X₀ := zhTruncX0 m K' f'
  (X₀.image (fun a => ({a} : Finset (Fin K'.n)))) ∪
  (((X₀ ×ˢ (Finset.univ \ X₀)).filter (fun p =>
    decide (∃ t ∈ K'.tets, p.1 ∈ tetFinset t ∧ p.2 ∈ tetFinset t))).image
    (fun p => ({p.1, p.2} : Finset (Fin K'.n))))


def zhTruncVertCard {N_base : ℕ} (m : ℕ) (K' : ZHLoopMan3 N_base)
    (f' : GridVert m → Fin K'.n) : ℕ :=
  Fintype.card ↥(zhTruncVertFinset m K' f')


noncomputable def zhTruncVertEquiv {N_base : ℕ} (m : ℕ) (K' : ZHLoopMan3 N_base)
    (f' : GridVert m → Fin K'.n) :
    ↥(zhTruncVertFinset m K' f') ≃ Fin (zhTruncVertCard m K' f') :=
  Fintype.equivFin ↥(zhTruncVertFinset m K' f')


noncomputable def zhTruncVertSupp {N_base : ℕ} (m : ℕ) (K' : ZHLoopMan3 N_base)
    (f' : GridVert m → Fin K'.n)
    (u : Fin (zhTruncVertCard m K' f')) : Finset (Fin K'.n) :=
  ((zhTruncVertEquiv m K' f').symm u).1


noncomputable def zhTruncMkVert {N_base : ℕ} (m : ℕ) (K' : ZHLoopMan3 N_base)
    (f' : GridVert m → Fin K'.n)
    (s : Finset (Fin K'.n)) : Fin (zhTruncVertCard m K' f') :=
  if hs : s ∈ zhTruncVertFinset m K' f' then
    zhTruncVertEquiv m K' f' ⟨s, hs⟩
  else
    let u₀ : GridVert m := (⟨0, Nat.zero_lt_succ (2 * m)⟩, ⟨0, Nat.zero_lt_succ (2 * m)⟩)
    have hu₀ : ({f' u₀} : Finset (Fin K'.n)) ∈ zhTruncVertFinset m K' f' :=
      Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem f' (Finset.mem_univ u₀)))
    zhTruncVertEquiv m K' f' ⟨{f' u₀}, hu₀⟩


noncomputable def zhTruncAnchorX {N_base : ℕ} (m : ℕ) (K' : ZHLoopMan3 N_base)
    (f' : GridVert m → Fin K'.n)
    (w : Fin (zhTruncVertCard m K' f')) : Fin K'.n :=
  let sX := zhTruncVertSupp m K' f' w ∩ zhTruncX0 m K' f'
  if h : sX.Nonempty then sX.min' h
  else f' (⟨0, Nat.zero_lt_succ (2 * m)⟩, ⟨0, Nat.zero_lt_succ (2 * m)⟩)


noncomputable def zhTruncStarPos {N_base : ℕ} (m : ℕ) (K' : ZHLoopMan3 N_base)
    (f' : GridVert m → Fin K'.n)
    (w u : Fin (zhTruncVertCard m K' f')) : R3 :=
  let s := zhTruncVertSupp m K' f' u
  let a := zhTruncAnchorX m K' f' w
  ((s.card : ℝ))⁻¹ • ∑ i ∈ s, K'.starPos a i


noncomputable def zhTruncBaseVert {N_base : ℕ} (m : ℕ) (K' : ZHLoopMan3 N_base)
    (f' : GridVert m → Fin K'.n)
    (u : Fin (zhTruncVertCard m K' f')) : Fin N_base → ℝ :=
  let s := zhTruncVertSupp m K' f' u
  ((s.card : ℝ))⁻¹ • ∑ i ∈ s, K'.baseVert i


noncomputable def zhTruncTetCoord {N_base : ℕ} (m : ℕ) (K' : ZHLoopMan3 N_base)
    (f' : GridVert m → Fin K'.n)
    (t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n)
    (u : Fin (zhTruncVertCard m K' f')) : R3 :=
  let s := zhTruncVertSupp m K' f' u
  let c : Fin K'.n → ℝ := fun i => if i ∈ s then (s.card : ℝ)⁻¹ else 0
  BraidClosure.mkR3 (c t.2.1) (c t.2.2.1) (c t.2.2.2)


noncomputable def zhTruncOrientByTet {N_base : ℕ} (m : ℕ) (K' : ZHLoopMan3 N_base)
    (f' : GridVert m → Fin K'.n)
    (t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n)
    (q : Fin (zhTruncVertCard m K' f') × Fin (zhTruncVertCard m K' f') ×
      Fin (zhTruncVertCard m K' f') × Fin (zhTruncVertCard m K' f')) :
    Fin (zhTruncVertCard m K' f') × Fin (zhTruncVertCard m K' f') ×
      Fin (zhTruncVertCard m K' f') × Fin (zhTruncVertCard m K' f') :=
  let Φ := zhTruncTetCoord m K' f' t
  if 0 < det3Vec (Φ q.2.1 - Φ q.1) (Φ q.2.2.1 - Φ q.1) (Φ q.2.2.2 - Φ q.1) then
    q
  else
    (q.1, q.2.2.1, q.2.1, q.2.2.2)


noncomputable def zhTruncTetEmit {N_base : ℕ} (m : ℕ) (K' : ZHLoopMan3 N_base)
    (f' : GridVert m → Fin K'.n)
    (t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) :
    List (Fin (zhTruncVertCard m K' f') × Fin (zhTruncVertCard m K' f') ×
      Fin (zhTruncVertCard m K' f') × Fin (zhTruncVertCard m K' f')) :=
  let X₀ := zhTruncX0 m K' f'
  let mk := zhTruncMkVert m K' f'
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
  raw.map (zhTruncOrientByTet m K' f' t)


noncomputable def zhTruncTets {N_base : ℕ} (m : ℕ) (K' : ZHLoopMan3 N_base)
    (f' : GridVert m → Fin K'.n) :
    List (Fin (zhTruncVertCard m K' f') × Fin (zhTruncVertCard m K' f') ×
      Fin (zhTruncVertCard m K' f') × Fin (zhTruncVertCard m K' f')) :=
  K'.tets.flatMap (zhTruncTetEmit m K' f')


noncomputable def zhTruncOldBdry {N_base : ℕ} (m : ℕ) (K' : ZHLoopMan3 N_base)
    (f' : GridVert m → Fin K'.n) :
    List (Finset (Fin (zhTruncVertCard m K' f'))) :=
  let nV := zhTruncVertCard m K' f'
  let tetsV := zhTruncTets m K' f'
  ((Finset.univ : Finset (Finset (Fin nV))).filter (fun fb =>
    fb.card = 3 ∧
    (tetsV.filter (fun t => decide (fb ⊆ tetFinset t))).length = 1 ∧
    fb.biUnion (zhTruncVertSupp m K' f') ∈ K'.oldBdry)).toList


noncomputable abbrev zhTruncMan {N_base : ℕ} (m : ℕ) (K' : ZHLoopMan3 N_base)
    (f' : GridVert m → Fin K'.n) : ZHLoopMan3 N_base where
  n := zhTruncVertCard m K' f'
  starPos := zhTruncStarPos m K' f'
  baseVert := zhTruncBaseVert m K' f'
  tets := zhTruncTets m K' f'
  oldBdry := zhTruncOldBdry m K' f'


noncomputable def zhTruncInclusion {N_base : ℕ} (m : ℕ) (K' : ZHLoopMan3 N_base)
    (f' : GridVert m → Fin K'.n) :
    (Fin (zhTruncMan m K' f').n → ℝ) →ₗ[ℝ] (Fin K'.n → ℝ) where
  toFun := fun w i =>
    ∑ u : Fin (zhTruncMan m K' f').n,
      w u * (if i ∈ zhTruncVertSupp m K' f' u then
        ((zhTruncVertSupp m K' f' u).card : ℝ)⁻¹ else 0)
  map_add' := fun w₁ w₂ => by
    funext i
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' := fun r w => by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum]


noncomputable def zhTruncDiskMap {N_base : ℕ} (m : ℕ) (K' : ZHLoopMan3 N_base)
    (f' : GridVert m → Fin K'.n)
    (u : GridVert m) : Fin (zhTruncMan m K' f').n :=
  zhTruncMkVert m K' f' {f' u}

abbrev PKSTZ3 : Type := ℤ × ℤ × ℤ


def pkstZAdd (a b : PKSTZ3) : PKSTZ3 :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)


noncomputable def pkstGridPt (c₀ : R3) (ε : ℝ) (m : PKSTZ3) : R3 :=
  c₀ + ε • BraidClosure.mkR3 ((m.1 : ℝ) - 3 / 4) ((m.2.1 : ℝ) - 1 / 2) ((m.2.2 : ℝ) - 1 / 4)


def pkstIdTetVert (j : Fin 4) : PKSTZ3 :=
  match j.val with
  | 0 => (0, 0, 0)
  | 1 => (1, 0, 0)
  | 2 => (1, 1, 0)
  | _ => (1, 1, 1)


def pkstKuhnTet (m : PKSTZ3) (k : Fin 6) : PKSTZ3 × PKSTZ3 × PKSTZ3 × PKSTZ3 :=
  match k.val with
  | 0 => (m, pkstZAdd m (1, 0, 0), pkstZAdd m (1, 1, 0), pkstZAdd m (1, 1, 1))
  | 1 => (m, pkstZAdd m (0, 1, 0), pkstZAdd m (0, 1, 1), pkstZAdd m (1, 1, 1))
  | 2 => (m, pkstZAdd m (0, 0, 1), pkstZAdd m (1, 0, 1), pkstZAdd m (1, 1, 1))
  | 3 => (m, pkstZAdd m (1, 0, 0), pkstZAdd m (1, 1, 1), pkstZAdd m (1, 0, 1))
  | 4 => (m, pkstZAdd m (0, 0, 1), pkstZAdd m (1, 1, 1), pkstZAdd m (0, 1, 1))
  | _ => (m, pkstZAdd m (0, 1, 0), pkstZAdd m (1, 1, 1), pkstZAdd m (1, 1, 0))


def pkstTetZFinset (qt : PKSTZ3 × PKSTZ3 × PKSTZ3 × PKSTZ3) : Finset PKSTZ3 :=
  {qt.1, qt.2.1, qt.2.2.1, qt.2.2.2}


def pkstTetHull (c₀ : R3) (ε : ℝ) (qt : PKSTZ3 × PKSTZ3 × PKSTZ3 × PKSTZ3) : Set R3 :=
  {y : R3 | ∃ lam : Fin 4 → ℝ, (∀ j, 0 ≤ lam j) ∧ (∑ j, lam j = 1) ∧
    y = lam 0 • pkstGridPt c₀ ε qt.1 +
        lam 1 • pkstGridPt c₀ ε qt.2.1 +
        lam 2 • pkstGridPt c₀ ε qt.2.2.1 +
        lam 3 • pkstGridPt c₀ ε qt.2.2.2}


def pkstStar24Offsets : List (PKSTZ3 × Fin 6) :=
  ([(-1 : ℤ), 0].flatMap fun d₀ =>
   [(-1 : ℤ), 0].flatMap fun d₁ =>
   [(-1 : ℤ), 0].flatMap fun d₂ =>
   (List.finRange 6).map fun k => ((d₀, d₁, d₂), k)).filter
    (fun dk => decide ((0, 0, 0) ∈ pkstTetZFinset (pkstKuhnTet dk.1 dk.2)))


noncomputable def pkstTetDetL {n : ℕ} (L : (Fin n → ℝ) →ₗ[ℝ] R3)
    (t : Fin n × Fin n × Fin n × Fin n) : ℝ :=
  det3Vec
    (L (Pi.single t.2.1 1) - L (Pi.single t.1 1))
    (L (Pi.single t.2.2.1 1) - L (Pi.single t.1 1))
    (L (Pi.single t.2.2.2 1) - L (Pi.single t.1 1))


def pkstMapTet {α β : Type} (f : α → β) (t : α × α × α × α) : β × β × β × β :=
  (f t.1, f t.2.1, f t.2.2.1, f t.2.2.2)


def IsPKSTFullStar24 (K_raw : ZHCombMan3) (m_of : Fin K_raw.n → PKSTZ3) (v : Fin K_raw.n) : Prop :=
  (∀ u₁ : Fin K_raw.n, ∀ u₂ : Fin K_raw.n,
    (∃ t₁ ∈ K_raw.tets, v ∈ zhTetFinset t₁ ∧ u₁ ∈ zhTetFinset t₁) →
    (∃ t₂ ∈ K_raw.tets, v ∈ zhTetFinset t₂ ∧ u₂ ∈ zhTetFinset t₂) →
    m_of u₁ = m_of u₂ → u₁ = u₂) ∧
  (∀ t ∈ K_raw.tets, v ∈ zhTetFinset t →
    ∃ dk ∈ pkstStar24Offsets, pkstMapTet m_of t = pkstKuhnTet (pkstZAdd (m_of v) dk.1) dk.2) ∧
  (∀ dk ∈ pkstStar24Offsets,
    ∃ t ∈ K_raw.tets, v ∈ zhTetFinset t ∧
      pkstMapTet m_of t = pkstKuhnTet (pkstZAdd (m_of v) dk.1) dk.2)

def doubleSingSet2D (D_til : Set R3) (Θ : R3 → R3)
    (m : ℕ) (ε_bic : ℝ) (gv : GridVert m → R3) (cv : Fin (2 * m) × Fin (2 * m) → R3) :
    Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p ∈ closedSquare2 1 ∧
    ∃ q ∈ closedSquare2 1, q ≠ p ∧
      crossedGridBicollar m ε_bic gv cv (mkCubePt p 0) ∈ D_til ∧
      Θ (crossedGridBicollar m ε_bic gv cv (mkCubePt p 0)) =
        crossedGridBicollar m ε_bic gv cv (mkCubePt q 0)}


def cellPairDoubleSet (cleanPieces : List (PolyCell3 × (R3 →ᵃ[ℝ] R3)))
    (m : ℕ) (ε_bic : ℝ) (gv : GridVert m → R3) (cv : Fin (2 * m) × Fin (2 * m) → R3)
    (τ₁ τ₂ : (Fin (2 * m) × Fin (2 * m)) × Fin 4)
    (i₁ i₂ : Fin cleanPieces.length) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ |
    let Ψ := crossedGridBicollar m ε_bic gv cv
    let P₁ := cleanPieces[i₁.val]'i₁.isLt
    let P₂ := cleanPieces[i₂.val]'i₂.isLt
    p ∈ triHull2D (crossDomTri2D m τ₁) ∧
    Ψ (mkCubePt p 0) ∈ polyCellSet P₁.1 ∧
    P₁.2 (Ψ (mkCubePt p 0)) ∈
      polyCellSet P₂.1 ∩ (fun q => Ψ (mkCubePt q 0)) '' triHull2D (crossDomTri2D m τ₂)}


def IsSharedInteriorCrossEdgePt (m : ℕ) (p₀ : ℝ × ℝ)
    (τ_a τ_b : (Fin (2 * m) × Fin (2 * m)) × Fin 4) : Prop :=
  τ_a ≠ τ_b ∧
  (∀ τ : (Fin (2 * m) × Fin (2 * m)) × Fin 4,
    p₀ ∈ triHull2D (crossDomTri2D m τ) ↔ τ = τ_a ∨ τ = τ_b) ∧
  ∃ e_X e_Y p_Za p_Zb : ℝ × ℝ,
    let T_a := crossDomTri2D m τ_a
    let T_b := crossDomTri2D m τ_b
    e_X ≠ e_Y ∧
    p₀ ∈ openSegment ℝ e_X e_Y ∧
    ({T_a.1, T_a.2.1, T_a.2.2} : Set (ℝ × ℝ)) = {e_X, e_Y, p_Za} ∧
    ({T_b.1, T_b.2.1, T_b.2.2} : Set (ℝ × ℝ)) = {e_X, e_Y, p_Zb} ∧
    (¬ isBdryCrossTri m τ_a ∨ e_X = T_a.1 ∨ e_Y = T_a.1) ∧
    (¬ isBdryCrossTri m τ_b ∨ e_X = T_b.1 ∨ e_Y = T_b.1) ∧
    0 < det2D (e_Y - e_X) (p_Za - e_X) ∧
    det2D (e_Y - e_X) (p_Zb - e_X) < 0


def HasCrossedGridMeshProps (_d₀ : ℝ) (D_til : Set R3) (Θ : R3 → R3)
    (m : ℕ) (ε_bic ρ_gp : ℝ)
    (gv : GridVert m → R3) (cv : Fin (2 * m) × Fin (2 * m) → R3) : Prop :=
  let Ψ := crossedGridBicollar m ε_bic gv cv
  let ψ₀ : ℝ × ℝ → R3 := fun p => Ψ (mkCubePt p 0)
  (allCrossTriIndices m).Nodup ∧
  (∀ τ : (Fin (2 * m) × Fin (2 * m)) × Fin 4, τ ∈ allCrossTriIndices m) ∧
  (∀ τ₁ τ₂ : (Fin (2 * m) × Fin (2 * m)) × Fin 4,
    ({(crossDomTri2D m τ₁).1, (crossDomTri2D m τ₁).2.1, (crossDomTri2D m τ₁).2.2} : Set (ℝ × ℝ)) =
      {(crossDomTri2D m τ₂).1, (crossDomTri2D m τ₂).2.1, (crossDomTri2D m τ₂).2.2} →
    τ₁ = τ₂) ∧
  (∀ τ : (Fin (2 * m) × Fin (2 * m)) × Fin 4,
    let T := crossDomTri2D m τ
    let Δ := crossLiftTri3D m gv cv τ
    T ∈ crossedGridTris m ∧
    interior (triHull2D T) = triInt2D T ∧
    (∀ p ∈ interior (triHull2D T), max (|p.1|) (|p.2|) < 1) ∧
    interior (triHull2D T) =
      {p : ℝ × ℝ | ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 ∧
        p = α • T.1 + β • T.2.1 + γ • T.2.2} ∧
    (crossR3 (Δ.2.1 - Δ.1) (Δ.2.2 - Δ.1) ≠ 0 →
      ∃ (L_τ : (ℝ × ℝ) →ᵃ[ℝ] R3) (π_τ : R3 →ᵃ[ℝ] (ℝ × ℝ)),
        (∀ p : ℝ × ℝ, π_τ (L_τ p) = p) ∧
        Set.EqOn ψ₀ L_τ (triHull2D T) ∧
        L_τ T.1 = Δ.1 ∧ L_τ T.2.1 = Δ.2.1 ∧ L_τ T.2.2 = Δ.2.2 ∧
        Set.range L_τ = {y : R3 | inner ℝ (crossR3 (Δ.2.1 - Δ.1) (Δ.2.2 - Δ.1)) (y - Δ.1) = 0})) ∧
  Set.InjOn ψ₀ (closedSquare2 1) ∧
  (∀ p ∈ closedSquare2 1, |ψ₀ p 2| < 1 ∧ ∀ k : Fin 3, |ψ₀ p k - (mkCubePt p 0) k| < ρ_gp) ∧
  (∀ τ₁ τ₂ : (Fin (2 * m) × Fin (2 * m)) × Fin 4,
    ∀ p ∈ triHull2D (crossDomTri2D m τ₁),
    ∀ q ∈ triHull2D (crossDomTri2D m τ₂),
    ψ₀ p ∈ D_til → Θ (ψ₀ p) = ψ₀ q →
    q ≠ p ∧ DisjointCrossTri m τ₁ τ₂) ∧
  (∀ p₀ ∈ closedSquare2 1,
    (∀ τ : (Fin (2 * m) × Fin (2 * m)) × Fin 4,
      p₀ ∉ ({(crossDomTri2D m τ).1, (crossDomTri2D m τ).2.1, (crossDomTri2D m τ).2.2} : Set (ℝ × ℝ))) →
    (max (|p₀.1|) (|p₀.2|) = 1 →
      |p₀.1| ≠ |p₀.2| ∧
      |ψ₀ p₀ 0| ≠ |ψ₀ p₀ 1| ∧
      (∃ τ : (Fin (2 * m) × Fin (2 * m)) × Fin 4,
        isBdryCrossTri m τ ∧
        p₀ ∈ openSegment ℝ (crossDomTri2D m τ).2.1 (crossDomTri2D m τ).2.2 ∧
        ∀ τ' : (Fin (2 * m) × Fin (2 * m)) × Fin 4,
          p₀ ∈ triHull2D (crossDomTri2D m τ') ↔ τ' = τ)) ∧
    (max (|p₀.1|) (|p₀.2|) < 1 →
      ψ₀ p₀ ∈ openCube3 1 ∧
      ((∃ τ : (Fin (2 * m) × Fin (2 * m)) × Fin 4,
          p₀ ∈ interior (triHull2D (crossDomTri2D m τ)) ∧
          ∀ τ' : (Fin (2 * m) × Fin (2 * m)) × Fin 4,
            p₀ ∈ triHull2D (crossDomTri2D m τ') ↔ τ' = τ) ∨
       (∃ τ_a τ_b : (Fin (2 * m) × Fin (2 * m)) × Fin 4,
          IsSharedInteriorCrossEdgePt m p₀ τ_a τ_b))))

noncomputable def clipEdgeCut2D (n : ℝ × ℝ) (c : ℝ) (X Y : ℝ × ℝ) : ℝ × ℝ :=
  let lx := dot2D n X - c
  let ly := dot2D n Y - c
  let t := lx / (lx - ly)
  (1 - t) • X + t • Y


def rotTri2D (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) :=
  (T.2.1, T.2.2, T.1)


noncomputable def clipTriCanonical2D (n : ℝ × ℝ) (c : ℝ)
    (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :
    Option (List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) :=
  let X := T.1; let Y := T.2.1; let Z := T.2.2
  let lx := dot2D n X - c
  let ly := dot2D n Y - c
  let lz := dot2D n Z - c
  if @decide (lx = 0 ∧ 0 < ly ∧ lz < 0) (Classical.propDecidable _) then
    some [(X, Y, clipEdgeCut2D n c Y Z)]
  else if @decide (lx = 0 ∧ ly < 0 ∧ 0 < lz) (Classical.propDecidable _) then
    some [(X, clipEdgeCut2D n c Y Z, Z)]
  else if @decide (0 < lx ∧ ly < 0 ∧ lz < 0) (Classical.propDecidable _) then
    some [(X, clipEdgeCut2D n c X Y, clipEdgeCut2D n c X Z)]
  else if @decide (lx < 0 ∧ 0 < ly ∧ 0 < lz) (Classical.propDecidable _) then
    let P1 := clipEdgeCut2D n c X Y
    let P2 := clipEdgeCut2D n c X Z
    some [(P1, Y, Z), (P1, Z, P2)]
  else none


noncomputable def clipTriHalfPlane2D (n : ℝ × ℝ) (c : ℝ)
    (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :
    List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
  let lx := dot2D n T.1 - c
  let ly := dot2D n T.2.1 - c
  let lz := dot2D n T.2.2 - c
  if @decide (0 ≤ lx ∧ 0 ≤ ly ∧ 0 ≤ lz) (Classical.propDecidable _) then [T]
  else if @decide (lx ≤ 0 ∧ ly ≤ 0 ∧ lz ≤ 0) (Classical.propDecidable _) then []
  else match clipTriCanonical2D n c T with
    | some L => L
    | none => match clipTriCanonical2D n c (rotTri2D T) with
      | some L => L
      | none => (clipTriCanonical2D n c (rotTri2D (rotTri2D T))).getD []


noncomputable def clipTriPair2D (T U : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :
    List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
  let A := U.1; let B := U.2.1; let D := U.2.2
  let n1 : ℝ × ℝ := (-(B.2 - A.2), B.1 - A.1)
  let n2 : ℝ × ℝ := (-(D.2 - B.2), D.1 - B.1)
  let n3 : ℝ × ℝ := (-(A.2 - D.2), A.1 - D.1)
  let L1 := clipTriHalfPlane2D n1 (dot2D n1 A) T
  let L2 := L1.flatMap (clipTriHalfPlane2D n2 (dot2D n2 B))
  L2.flatMap (clipTriHalfPlane2D n3 (dot2D n3 D))


def mapTri2D (f : ℝ × ℝ → ℝ × ℝ) (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :
    (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) :=
  (f T.1, f T.2.1, f T.2.2)


def CommonTriRefinementProp : Prop :=
  ∀ (K : Set (ℝ × ℝ)) (tris₁ tris₂ : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
    (∀ T ∈ tris₁, 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1)) →
    (∀ i j : Fin tris₁.length, i ≠ j →
      Disjoint (interior (triHull2D (tris₁[i.val]'i.isLt)))
               (interior (triHull2D (tris₁[j.val]'j.isLt)))) →
    K = (⋃ T ∈ tris₁, triHull2D T) →
    (∀ U ∈ tris₂, 0 < det2D (U.2.1 - U.1) (U.2.2 - U.1)) →
    (∀ i j : Fin tris₂.length, i ≠ j →
      Disjoint (interior (triHull2D (tris₂[i.val]'i.isLt)))
               (interior (triHull2D (tris₂[j.val]'j.isLt)))) →
    K = (⋃ U ∈ tris₂, triHull2D U) →
    let refTris := tris₁.flatMap (fun T => tris₂.flatMap (fun U => clipTriPair2D T U))
    (∀ τ ∈ refTris, 0 < det2D (τ.2.1 - τ.1) (τ.2.2 - τ.1)) ∧
    (∀ i j : Fin refTris.length, i ≠ j →
      Disjoint (interior (triHull2D (refTris[i.val]'i.isLt)))
               (interior (triHull2D (refTris[j.val]'j.isLt)))) ∧
    K = (⋃ τ ∈ refTris, triHull2D τ) ∧
    (∀ τ ∈ refTris,
      (∃ T ∈ tris₁, triHull2D τ ⊆ triHull2D T) ∧
      (∃ U ∈ tris₂, triHull2D τ ⊆ triHull2D U))


noncomputable def vertSubdiv2D (x₀ : ℝ) (n : ℕ) : List (ℝ × ℝ) :=
  List.ofFn (fun j : Fin (n + 1) => (x₀, -1 + 2 * (j.val : ℝ) / (n : ℝ)))


noncomputable def modelParamClean (k : ℕ) : List ℝ :=
  List.ofFn (fun j : Fin (k - 1) => -1 / 2 + (1 / 2) * (j.val : ℝ) / ((k - 2 : ℕ) : ℝ)) ++
    ([(2 : ℝ), 5 / 2] : List ℝ)


noncomputable def modelParamTop (k : ℕ) : List ℝ :=
  List.ofFn (fun j : Fin (k + 1) => 5 / 2 + (j.val : ℝ) / (k : ℝ))


noncomputable def modelParamFar (k : ℕ) : List ℝ :=
  List.ofFn (fun j : Fin (k - 1) => 7 / 2 + (1 / 2) * (j.val : ℝ) / ((k - 2 : ℕ) : ℝ)) ++
    ([(6 : ℝ), 13 / 2] : List ℝ)


noncomputable def modelParamBot (k : ℕ) : List ℝ :=
  List.ofFn (fun j : Fin (k + 1) => 13 / 2 + (j.val : ℝ) / (k : ℝ))


noncomputable def slabModelPolyFar (k_far n₂ : ℕ) : List (ℝ × ℝ) :=
  ((modelParamFar k_far).map (sqPerimParam 1)).dropLast ++
    (vertSubdiv2D (-1 / 2) n₂).dropLast


noncomputable def slabModelPolyMid (k_bot n₁ k_top n₂ : ℕ) : List (ℝ × ℝ) :=
  ((modelParamBot k_bot).map (sqPerimParam 1)).dropLast ++
    (vertSubdiv2D (1 / 2) n₁).dropLast ++
    ((modelParamTop k_top).map (sqPerimParam 1)).dropLast ++
    (vertSubdiv2D (-1 / 2) n₂).reverse.dropLast


noncomputable def slabModelPolyClean (k_clean n₁ : ℕ) : List (ℝ × ℝ) :=
  ((modelParamClean k_clean).map (sqPerimParam 1)).dropLast ++
    (vertSubdiv2D (1 / 2) n₁).reverse.dropLast


def RectCenterFanData (x_lo x_hi : ℝ) (R : List (ℝ × ℝ)) : Prop :=
  let c_S : ℝ × ℝ := ((x_lo + x_hi) / 2, 0)
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | x_lo ≤ p.1 ∧ p.1 ≤ x_hi ∧ |p.2| ≤ 1}
  let M := R.length
  x_lo < x_hi ∧
  4 ≤ M ∧
  IsSimplePoly2D R ∧
  polyEdgeSet2D R = {p ∈ S | p.1 = x_lo ∨ p.1 = x_hi ∨ |p.2| = 1} ∧
  ∀ i : Fin M,
    0 < det2D ((R[i.val]'i.isLt) - c_S)
              ((R[(i.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) - c_S)


def PolyBdryEdgeAffOn (R Q : List (ℝ × ℝ)) (Φ_s : ℝ × ℝ → ℝ × ℝ) : Prop :=
  R.length = Q.length ∧
  ∀ (i : Fin R.length) (hq : i.val < Q.length),
    ∀ α ∈ Set.Icc (0 : ℝ) 1,
      let i1R := (i.val + 1) % R.length
      let i1Q := (i.val + 1) % Q.length
      Φ_s ((1 - α) • (R[i.val]'i.isLt) +
        α • (R[i1R]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) =
      (1 - α) • (Q[i.val]'hq) +
        α • (Q[i1Q]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hq)))


def SlabPLHomeoData (S : Set (ℝ × ℝ)) (R Q : List (ℝ × ℝ)) (D : Set (ℝ × ℝ))
    (Φ_s Φ_s_inv : ℝ × ℝ → ℝ × ℝ)
    (domT tgtT : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) : Prop :=
  PolyBdryEdgeAffOn R Q Φ_s ∧
  (∀ T ∈ domT, 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1)) ∧
  (∀ i j : Fin domT.length, i ≠ j →
    Disjoint (interior (triHull2D (domT[i.val]'i.isLt)))
             (interior (triHull2D (domT[j.val]'j.isLt)))) ∧
  S = (⋃ T ∈ domT, triHull2D T) ∧
  (∀ T ∈ tgtT, 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1)) ∧
  (∀ i j : Fin tgtT.length, i ≠ j →
    Disjoint (interior (triHull2D (tgtT[i.val]'i.isLt)))
             (interior (triHull2D (tgtT[j.val]'j.isLt)))) ∧
  D = (⋃ T ∈ tgtT, triHull2D T) ∧
  Set.MapsTo Φ_s S D ∧
  Set.MapsTo Φ_s_inv D S ∧
  (∀ p ∈ S, Φ_s_inv (Φ_s p) = p) ∧
  (∀ q ∈ D, Φ_s (Φ_s_inv q) = q) ∧
  (∀ T ∈ domT, ∃ A : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ), Set.EqOn Φ_s A (triHull2D T)) ∧
  (∀ T ∈ tgtT, ∃ B : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ), Set.EqOn Φ_s_inv B (triHull2D T))

noncomputable def zhRefGridM (δ_mesh : ℝ) : ℕ :=
  Nat.ceil (6 / δ_mesh) + 1


noncomputable def zhRefEvalLin {n : ℕ} (α w : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, α j * w j


noncomputable def zhRefCoordFuncs (n M_grid : ℕ) : List (Fin n → ℝ) :=
  (List.finRange n).flatMap (fun i : Fin n =>
    (List.range (M_grid + 1)).map (fun k : ℕ =>
      fun j : Fin n => (if j = i then (M_grid : ℝ) else 0) - (k : ℝ)))


noncomputable def zhRefCellFuncs (n : ℕ)
    (T₀ : List (Fin n × Fin n × Fin n × Fin n))
    (cells_vt : Fin n → (Fin n × Fin n × Fin n × Fin n) → List PolyCell3) :
    List (Fin n → ℝ) :=
  T₀.flatMap (fun t =>
    ((List.finRange n).filter (fun v => decide (v ∈ zhTetFinset t))).flatMap (fun v =>
      (cells_vt v t).flatMap (fun H =>
        H.map (fun p =>
          fun j : Fin n =>
            (if j = t.2.1 then p.1 0 else 0) +
            (if j = t.2.2.1 then p.1 1 else 0) +
            (if j = t.2.2.2 then p.1 2 else 0) - p.2))))


noncomputable def zhRefFuncList (n M_grid : ℕ)
    (T₀ : List (Fin n × Fin n × Fin n × Fin n))
    (cells_vt : Fin n → (Fin n × Fin n × Fin n × Fin n) → List PolyCell3) :
    List (Fin n → ℝ) :=
  zhRefCoordFuncs n M_grid ++ zhRefCellFuncs n T₀ cells_vt


noncomputable def zhRefGlobSign {n : ℕ} (ℒ : List (Fin n → ℝ))
    (w : Fin n → ℝ) (idx : Fin ℒ.length) : Fin 3 :=
  let val := zhRefEvalLin (ℒ[idx.val]'idx.isLt) w
  if val < 0 then 0
  else if val = 0 then 1
  else 2


noncomputable def zhRefPullPlane {n : ℕ}
    (t : Fin n × Fin n × Fin n × Fin n) (α : Fin n → ℝ) : R3 × ℝ :=
  (BraidClosure.mkR3 (α t.2.1 - α t.1) (α t.2.2.1 - α t.1) (α t.2.2.2 - α t.1), -(α t.1))


noncomputable def zhRefTetPlanes {n : ℕ} (M_grid : ℕ) (ℒ : List (Fin n → ℝ))
    (t : Fin n × Fin n × Fin n × Fin n) : List (R3 × ℝ) :=
  arrGridPlanes 2 (2 * M_grid) ++
    (ℒ.map (zhRefPullPlane t)).filter (fun p => @decide (p.1 ≠ 0) (Classical.propDecidable _))


noncomputable def zhRefTetChambers {n : ℕ} (M_grid : ℕ) (ℒ : List (Fin n → ℝ))
    (t : Fin n × Fin n × Fin n × Fin n) :
    Finset (ArrSign (zhRefTetPlanes M_grid ℒ t).length) :=
  let planes_t := zhRefTetPlanes M_grid ℒ t
  @Finset.filter _
    (fun τ : ArrSign planes_t.length =>
      arrRank planes_t τ = 3 ∧ arrBary planes_t 2 τ ∈ stdTetSet3)
    (Classical.decPred _) (arrRealizable planes_t 2)


noncomputable def zhRefTetComb {n : ℕ} (M_grid : ℕ) (ℒ : List (Fin n → ℝ))
    (t : Fin n × Fin n × Fin n × Fin n) : CombMan3 :=
  arrBuildCombMan3 (zhRefTetPlanes M_grid ℒ t) 2 (zhRefTetChambers M_grid ℒ t)


noncomputable def zhRefActiveGlobVerts {n : ℕ} (M_grid : ℕ) (ℒ : List (Fin n → ℝ))
    (T₀ : List (Fin n × Fin n × Fin n × Fin n)) : Finset (ArrSign ℒ.length) :=
  T₀.toFinset.biUnion (fun t =>
    let K_t := zhRefTetComb M_grid ℒ t
    Finset.univ.image (fun v : Fin K_t.n =>
      zhRefGlobSign ℒ (zhStdTetEmbed n t (K_t.pos v))))


noncomputable def zhRefVertIdx {n : ℕ} (M_grid : ℕ) (ℒ : List (Fin n → ℝ))
    (T₀ : List (Fin n × Fin n × Fin n × Fin n))
    (t : Fin n × Fin n × Fin n × Fin n) (ht : t ∈ T₀)
    (v : Fin (zhRefTetComb M_grid ℒ t).n) :
    Fin (zhRefActiveGlobVerts M_grid ℒ T₀).card :=
  (zhRefActiveGlobVerts M_grid ℒ T₀).equivFin
    ⟨zhRefGlobSign ℒ (zhStdTetEmbed n t ((zhRefTetComb M_grid ℒ t).pos v)),
     Finset.mem_biUnion.mpr ⟨t, List.mem_toFinset.mpr ht,
       Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩⟩


noncomputable def zhRefBaseVert {n : ℕ} (M_grid : ℕ) (ℒ : List (Fin n → ℝ))
    (T₀ : List (Fin n × Fin n × Fin n × Fin n))
    (u : Fin (zhRefActiveGlobVerts M_grid ℒ T₀).card) : Fin n → ℝ :=
  let ω_sub := (zhRefActiveGlobVerts M_grid ℒ T₀).equivFin.symm u
  let hex := Finset.mem_biUnion.mp ω_sub.2
  let t_u := Classical.choose hex
  let hv_ex := Finset.mem_image.mp (Classical.choose_spec hex).2
  zhStdTetEmbed n t_u ((zhRefTetComb M_grid ℒ t_u).pos (Classical.choose hv_ex))


noncomputable def zhRefChoosePivot {n : ℕ} (M_grid : ℕ) (ℒ : List (Fin n → ℝ))
    (T₀ : List (Fin n × Fin n × Fin n × Fin n))
    (u : Fin (zhRefActiveGlobVerts M_grid ℒ T₀).card) : Fin n :=
  let z_u := zhRefBaseVert M_grid ℒ T₀ u
  let ω_sub := (zhRefActiveGlobVerts M_grid ℒ T₀).equivFin.symm u
  let t_u := Classical.choose (Finset.mem_biUnion.mp ω_sub.2)
  @dite (Fin n) (∃ j : Fin n, 0 < z_u j) (Classical.propDecidable _)
    (fun h => Classical.choose h) (fun _ => t_u.1)


def zhRefMapTet4 {m k : ℕ} (f : Fin m → Fin k)
    (q : Fin m × Fin m × Fin m × Fin m) : Fin k × Fin k × Fin k × Fin k :=
  (f q.1, f q.2.1, f q.2.2.1, f q.2.2.2)


noncomputable def zhRefBuildRaw (M : ZHCombMan3)
    (T₀ : List (Fin M.n × Fin M.n × Fin M.n × Fin M.n))
    (φ_star : Fin M.n → (Fin M.n → ℝ) → R3)
    (cells_vt : Fin M.n → (Fin M.n × Fin M.n × Fin M.n × Fin M.n) → List PolyCell3)
    (δ_mesh : ℝ) : ZHLoopMan3 M.n :=
  let M_grid := zhRefGridM δ_mesh
  let ℒ := zhRefFuncList M.n M_grid T₀ cells_vt
  let baseV := zhRefBaseVert M_grid ℒ T₀
  { n := (zhRefActiveGlobVerts M_grid ℒ T₀).card
    starPos := fun u w => φ_star (zhRefChoosePivot M_grid ℒ T₀ u) (baseV w)
    baseVert := baseV
    tets := T₀.attach.flatMap (fun ⟨t, ht⟩ =>
      (zhRefTetComb M_grid ℒ t).tets.map (zhRefMapTet4 (zhRefVertIdx M_grid ℒ T₀ t ht)))
    oldBdry := [] }


def ZHRefLocalGlueSpec (M : ZHCombMan3)
    (T₀ : List (Fin M.n × Fin M.n × Fin M.n × Fin M.n))
    (φ_star : Fin M.n → (Fin M.n → ℝ) → R3)
    (cells_vt : Fin M.n → (Fin M.n × Fin M.n × Fin M.n × Fin M.n) → List PolyCell3)
    (δ_mesh : ℝ) : Prop :=
  let M_grid := zhRefGridM δ_mesh
  let ℒ := zhRefFuncList M.n M_grid T₀ cells_vt
  let K_raw := zhRefBuildRaw M T₀ φ_star cells_vt δ_mesh
  (∀ t ∈ T₀, HasCubeGridPlanes (zhRefTetPlanes M_grid ℒ t) 2 (2 * M_grid)) ∧
  (∀ t ∈ T₀,
    let planes_t := zhRefTetPlanes M_grid ℒ t
    let ch_t := zhRefTetChambers M_grid ℒ t
    ch_t.Nonempty ∧
    (∀ τ ∈ ch_t,
      τ ∈ arrRealizable planes_t 2 ∧
      arrRank planes_t τ = 3 ∧
      arrBary planes_t 2 τ ∈ wtOpenTet3 ∧
      arrClosedFace planes_t 2 τ ⊆ stdTetSet3) ∧
    (⋃ τ ∈ ch_t, arrClosedFace planes_t 2 τ) = stdTetSet3) ∧
  (∀ t ∈ T₀, ∀ u ∈ stdTetSet3, ∀ u' ∈ stdTetSet3,
    arrSignLe (arrPtSign (zhRefTetPlanes M_grid ℒ t) u)
              (arrPtSign (zhRefTetPlanes M_grid ℒ t) u') ↔
    arrSignLe (zhRefGlobSign ℒ (zhStdTetEmbed M.n t u))
              (zhRefGlobSign ℒ (zhStdTetEmbed M.n t u'))) ∧
  (∀ (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n) (ht : t ∈ T₀),
    Function.Injective (zhRefVertIdx M_grid ℒ T₀ t ht) ∧
    ∀ v : Fin (zhRefTetComb M_grid ℒ t).n,
      K_raw.baseVert (zhRefVertIdx M_grid ℒ T₀ t ht v) =
        zhStdTetEmbed M.n t ((zhRefTetComb M_grid ℒ t).pos v)) ∧
  (∀ u : Fin K_raw.n,
    ((zhRefActiveGlobVerts M_grid ℒ T₀).equivFin.symm u).1 =
      zhRefGlobSign ℒ (K_raw.baseVert u)) ∧
  (∀ t ∈ T₀, ∀ v ∈ zhTetFinset t, ∀ H ∈ cells_vt v t, ∀ p ∈ H,
    p.1 ≠ 0 → p ∈ zhRefTetPlanes M_grid ℒ t)

noncomputable def pecsPunctureDist (p : Torus3) : ℝ :=
  letI := Classical.propDecidable
  if hp : ∃ x : R3, (∀ i : Fin 3, |x i - (1 / 2 : ℝ)| < 1 / 4) ∧ torus3Proj x = p then
    let x := Classical.choose hp
    max (|x 0 - (1 / 2 : ℝ)|) (max (|x 1 - (1 / 2 : ℝ)|) (|x 2 - (1 / 2 : ℝ)|))
  else
    (1 / 4 : ℝ)


noncomputable def pecsLinEval {n : ℕ} (u : Fin n → ℝ) (w : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, u i * w i


noncomputable def pecsTetBary (n : ℕ) (t : Fin n × Fin n × Fin n × Fin n) : Fin n → ℝ :=
  zhTetBaryComb n t (fun _ => (1 / 4 : ℝ))


noncomputable def pecsTriBary (n : ℕ) (f : Fin n × Fin n × Fin n) : Fin n → ℝ :=
  (1 / 3 : ℝ) • (Pi.single f.1 (1 : ℝ) + Pi.single f.2.1 (1 : ℝ) + Pi.single f.2.2 (1 : ℝ))


def pecsStdTriPrism3 (a b : ℝ) : Set R3 :=
  {x : R3 | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 ∧ a ≤ x 2 ∧ x 2 ≤ b}


noncomputable def pecsStdTriEmbed (n : ℕ) (f : Fin n × Fin n × Fin n) (x : R3) : Fin n → ℝ :=
  (1 - x 0 - x 1) • Pi.single f.1 (1 : ℝ) +
  x 0 • Pi.single f.2.1 (1 : ℝ) +
  x 1 • Pi.single f.2.2 (1 : ℝ)


def pecsSurfEuler (S : PBTCCombSurf2) : ℤ :=
  (S.n : ℤ) - (S.edgeSet.card : ℤ) + (S.tris.length : ℤ)


def pecsSurfBetti1 (S : PBTCCombSurf2) : ℕ :=
  (2 - pecsSurfEuler S).toNat


def pecsSurfCompMu (S : PBTCCombSurf2) : ℕ :=
  let b := pecsSurfBetti1 S
  if b = 0 then 0 else 2 * b - 1


def pecsFamMu {m : ℕ} (S_fam : Fin m → PBTCCombSurf2) : ℕ :=
  ∑ j : Fin m, pecsSurfCompMu (S_fam j)


def PECSPunctured2SphereContractibleProp : Prop :=
  ∀ (S : PBTCCombSurf2),
    IsPBTCComb2Sphere S →
    (∀ γ : ℝ → (Fin S.n → ℝ),
      ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
      γ 0 = γ 1 →
      Set.MapsTo γ (Set.Icc (0 : ℝ) 1) S.carrier →
      IsZHNullhomotopicLoopIn S.carrier γ) ∧
    (∀ f₀ ∈ S.tris, ∀ γ : ℝ → (Fin S.n → ℝ),
      ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
      γ 0 = γ 1 →
      Set.MapsTo γ (Set.Icc (0 : ℝ) 1) (S.carrier \ {pecsTriBary S.n f₀}) →
      IsZHNullhomotopicLoopIn (S.carrier \ {pecsTriBary S.n f₀}) γ)


def IsPECSStarAffineMan3 (N : ZHCombMan3) : Prop :=
  IsZHOrientablePLMan3 N ∧
  ∀ v : Fin N.n, ∃ starPos : Fin N.n → R3,
    let starMap : (Fin N.n → ℝ) → R3 := fun w => ∑ i : Fin N.n, w i • starPos i
    starPos v = 0 ∧
    Set.InjOn starMap (N.closedStar v) ∧
    ((∀ f : Finset (Fin N.n), N.isBdryFace f → v ∉ f) →
      ∃ ε > 0, Metric.ball (0 : R3) ε ⊆ starMap '' N.closedStar v) ∧
    ((∃ f : Finset (Fin N.n), N.isBdryFace f ∧ v ∈ f) →
      (∀ w ∈ N.closedStar v, 0 ≤ (starMap w) 2) ∧
      (∀ w ∈ N.closedStar v, (starMap w) 2 = 0 ↔ w ∈ N.bdryCarrier) ∧
      ∃ ε > 0, {x : R3 | ‖x‖ < ε ∧ 0 ≤ x 2} ⊆ starMap '' N.closedStar v)


def IsPECSSepBicollaredSurf (N : ZHCombMan3)
    (B_in B_out : Set (Fin N.n → ℝ))
    (m : ℕ)
    (S_fam : Fin m → PBTCCombSurf2)
    (ι_fam : (j : Fin m) → Fin (S_fam j).n → Fin N.n)
    (bic_fam : (j : Fin m) → (Fin (S_fam j).n → ℝ) × ℝ → (Fin N.n → ℝ))
    (U_in U_out : Set (Fin N.n → ℝ)) : Prop :=
  IsClosed B_in ∧
  IsClosed B_out ∧
  Disjoint B_in B_out ∧
  B_in ∪ B_out = N.bdryCarrier ∧
  (∃ O_in O_out : Set (Fin N.n → ℝ),
    IsOpen O_in ∧ IsOpen O_out ∧ U_in = O_in ∩ N.carrier ∧ U_out = O_out ∩ N.carrier) ∧
  Disjoint U_in U_out ∧
  N.carrier \ (⋃ j : Fin m, pbtcPushLinear (ι_fam j) '' (S_fam j).carrier) = U_in ∪ U_out ∧
  B_in ⊆ U_in ∧
  B_out ⊆ U_out ∧
  (∀ j : Fin m,
    IsPBTCClosedOrientSurf2 (S_fam j) ∧
    IsPreconnected (S_fam j).carrier ∧
    Function.Injective (ι_fam j) ∧
    (∀ f ∈ (S_fam j).tris, ∃ t ∈ N.tets, (pbtcTriFinset f).image (ι_fam j) ⊆ zhTetFinset t) ∧
    ContinuousOn (bic_fam j) ((S_fam j).carrier ×ˢ Set.Icc (-2 : ℝ) 2) ∧
    Set.InjOn (bic_fam j) ((S_fam j).carrier ×ˢ Set.Icc (-2 : ℝ) 2) ∧
    Set.MapsTo (bic_fam j) ((S_fam j).carrier ×ˢ Set.Icc (-2 : ℝ) 2) (N.carrier \ N.bdryCarrier) ∧
    (∀ u ∈ (S_fam j).carrier, bic_fam j (u, 0) = pbtcPushLinear (ι_fam j) u) ∧
    (∃ O_bic1 : Set (Fin N.n → ℝ), IsOpen O_bic1 ∧
      O_bic1 ∩ N.carrier = bic_fam j '' ((S_fam j).carrier ×ˢ Set.Ioo (-1 : ℝ) 1)) ∧
    (∃ O_bic2 : Set (Fin N.n → ℝ), IsOpen O_bic2 ∧
      O_bic2 ∩ N.carrier = bic_fam j '' ((S_fam j).carrier ×ˢ Set.Ioo (-2 : ℝ) 2)) ∧
    (∀ f ∈ (S_fam j).tris,
      IsZHChartPAOn (pecsStdTriPrism3 (-2) 2)
        (fun x => bic_fam j (pecsStdTriEmbed (S_fam j).n f x, x 2))) ∧
    (∀ s₀ ∈ ({(-1 : ℝ), 0, 1} : Set ℝ),
      (∀ t ∈ N.tets,
        Disjoint {w ∈ zhSimplexCarrier N.n (zhTetFinset t) | ∀ v ∈ zhTetFinset t, 0 < w v}
          (bic_fam j '' ((S_fam j).carrier ×ˢ {s₀}))) ∧
      (∀ v : Fin N.n, Pi.single v (1 : ℝ) ∈ bic_fam j '' ((S_fam j).carrier ×ˢ {s₀}) →
        N.closedStar v ⊆ bic_fam j '' ((S_fam j).carrier ×ˢ Set.Icc (s₀ - 1) (s₀ + 1)) ∧
        ∃ slicePos : Fin N.n → R3,
          let sliceMap : (Fin N.n → ℝ) → R3 := fun w => ∑ i : Fin N.n, w i • slicePos i
          slicePos v = 0 ∧
          Set.InjOn sliceMap (N.closedStar v) ∧
          (∀ w ∈ N.closedStar v,
            (sliceMap w) 2 = 0 ↔ w ∈ bic_fam j '' ((S_fam j).carrier ×ˢ {s₀})) ∧
          (∀ w ∈ N.closedStar v,
            0 ≤ (sliceMap w) 2 ↔ w ∈ bic_fam j '' ((S_fam j).carrier ×ˢ Set.Icc s₀ (s₀ + 1))) ∧
          (∃ ε > 0, Metric.ball (0 : R3) ε ⊆ sliceMap '' N.closedStar v)))) ∧
  (∀ j₁ j₂ : Fin m, j₁ ≠ j₂ →
    Disjoint (bic_fam j₁ '' ((S_fam j₁).carrier ×ˢ Set.Icc (-2 : ℝ) 2))
             (bic_fam j₂ '' ((S_fam j₂).carrier ×ˢ Set.Icc (-2 : ℝ) 2))) ∧
  (∀ j : Fin m,
    ((∀ u ∈ (S_fam j).carrier,
        (∀ s ∈ Set.Ico (-2 : ℝ) 0, bic_fam j (u, s) ∈ U_in) ∧
        (∀ s ∈ Set.Ioc (0 : ℝ) 2, bic_fam j (u, s) ∈ U_out)) ∨
     (∀ u ∈ (S_fam j).carrier,
        (∀ s ∈ Set.Ico (-2 : ℝ) 0, bic_fam j (u, s) ∈ U_out) ∧
        (∀ s ∈ Set.Ioc (0 : ℝ) 2, bic_fam j (u, s) ∈ U_in))))

noncomputable def diskTriSeedDet (K₁ : CombMan3) (τ : Fin K₁.n × Fin K₁.n × Fin K₁.n) (w : Fin K₁.n) : ℝ :=
  det3Vec (K₁.pos τ.2.1 - K₁.pos τ.1) (K₁.pos τ.2.2 - K₁.pos τ.1) (K₁.pos w - K₁.pos τ.1)


def IsDiskSeedTet (K₁ : CombMan3) (DVerts : Finset (Fin K₁.n))
    (τ : Fin K₁.n × Fin K₁.n × Fin K₁.n) (b : Bool)
    (t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) : Prop :=
  t₁ ∈ K₁.tets ∧ dTriFinset τ ⊆ tetFinset t₁ ∧
  ∀ w ∈ tetFinset t₁ \ dTriFinset τ, w ∉ DVerts ∧
    (if b then 0 < diskTriSeedDet K₁ τ w else diskTriSeedDet K₁ τ w < 0)


def NonDiskDualStep (K₁ : CombMan3) (DVerts : Finset (Fin K₁.n)) (u : Fin K₁.n)
    (x y : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) : Prop :=
  x ∈ K₁.tets ∧ y ∈ K₁.tets ∧ u ∈ tetFinset x ∧ u ∈ tetFinset y ∧
  (tetFinset x ∩ tetFinset y).card = 3 ∧ ¬ (tetFinset x ∩ tetFinset y ⊆ DVerts)


def ValidDiskStarFans (K₁ : CombMan3) (DVerts : Finset (Fin K₁.n))
    (qPos : Fin K₁.n → ℝ × ℝ) (dTris : List (Fin K₁.n × Fin K₁.n × Fin K₁.n))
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

noncomputable abbrev zhToDummyCombMan {N_base : ℕ} (W : ZHLoopMan3 N_base) : CombMan3 where
  n := W.n
  pos := 0
  tets := W.tets
  oldBdry := W.oldBdry


def IsZHCarrierManifoldRefinement {N_base : ℕ} (M_carr M_bdry : Set (Fin N_base → ℝ))
    (K K' : ZHLoopMan3 N_base)
    (ι : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
    (Ψ : (Fin K.n → ℝ) → (Fin K'.n → ℝ)) : Prop :=
  IsValidZHLoopMan3 M_carr M_bdry K' ∧
  Set.MapsTo ι K'.carrier K.carrier ∧
  Set.MapsTo Ψ K.carrier K'.carrier ∧
  (∀ w ∈ K'.carrier, Ψ (ι w) = w) ∧
  (∀ z ∈ K.carrier, ι (Ψ z) = z) ∧
  (∀ w : Fin K'.n → ℝ, K.baseMap (ι w) = K'.baseMap w) ∧
  (∀ t' ∈ K'.tets, ∃ t ∈ K.tets,
    ι '' (simplexCarrier K'.n (tetFinset t')) ⊆ simplexCarrier K.n (tetFinset t)) ∧
  (∀ w ∈ K'.carrier, ι w ∈ K.bdryCarrier ↔ w ∈ K'.bdryCarrier)

def ZHCoherentTwoSidedLinkData {N_base : ℕ} (K₁ : ZHLoopMan3 N_base)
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
        (if b then zhTetHasOrientedFace t₁ τ.1 τ.2.2 τ.2.1 = true
         else zhTetHasOrientedFace t₁ τ.1 τ.2.1 τ.2.2 = true) ∧
        (∀ v ∈ tetFinset t₁,
          if b then 0 < det3Vec (K₁.starPos v τ.2.1 - K₁.starPos v τ.1)
                           (K₁.starPos v τ.2.2 - K₁.starPos v τ.1)
                           (K₁.starPos v w - K₁.starPos v τ.1)
          else det3Vec (K₁.starPos v τ.2.1 - K₁.starPos v τ.1)
                 (K₁.starPos v τ.2.2 - K₁.starPos v τ.1)
                 (K₁.starPos v w - K₁.starPos v τ.1) < 0)) ∧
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
    let lkB := K₁.tets.filter (fun t => decide (u ∈ tetFinset t) && (sideOfTet t == b))
    let pd := puncData u b
    let q_c := pd.1
    let i₀ := pd.2.1
    let σ₀ := pd.2.2.1
    let ρ := pd.2.2.2.1
    let η := pd.2.2.2.2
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
      Disjoint {y : R3 | y - K₁.starPos u u ∈ closedCube3 ρ}
        (K₁.starGeom u '' simplexCarrier K₁.n (tetFinset t₁ \ {u}))) ∧
    (∀ t₁ ∈ lkB, ∀ w ∈ simplexCarrier K₁.n (tetFinset t₁ \ {u}),
      let v := K₁.starGeom u w - K₁.starPos u u
      0 < cubeNorm3 v ∧ cubeSphereProj ρ v ∉ cubeFacePatchOpen ρ i₀ σ₀ q_c η))


def ZHValidWallFanFamily {N_base : ℕ} (K₁ : ZHLoopMan3 N_base)
    (DVerts : Finset (Fin K₁.n))
    (qPos : Fin K₁.n → ℝ × ℝ)
    (dTris : List (Fin K₁.n × Fin K₁.n × Fin K₁.n))
    (g₁ : ℝ × ℝ → (Fin K₁.n → ℝ))
    (sideOfTet : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Bool)
    (dStarVerts : Fin K₁.n → List (Fin K₁.n))
    (wallTris : Fin K₁.n → Bool → List (R3 × R3 × R3))
    (Ψ_wall : Fin K₁.n → Bool → R3 → (Fin K₁.n → ℝ))
    (rimSegs : Fin K₁.n → Bool →
      List ((ℝ × ℝ) × (ℝ × ℝ) × Finset (Fin K₁.n) × Finset (Fin K₁.n))) : Prop :=
  ∀ u ∈ DVerts, ∀ b : Bool,
    let O_u : R3 := BraidClosure.mkR3 (qPos u).1 (qPos u).2 0
    dualWall3D qPos dTris u b = (⋃ F ∈ wallTris u b, surfTriHull F) ∧
    (∀ F ∈ wallTris u b, 0 < tetDet (O_u, F.1, F.2.1, F.2.2) ∧
      ∀ x ∈ interior (polyCellSet (tetCell (O_u, F.1, F.2.1, F.2.2))),
        ∃ τ ∈ dTris, u ∈ dTriFinset τ ∧ ∃ v ∈ dTriFinset τ \ {u},
          ∃ μ₀ μ₁ μ₂ : ℝ, 0 ≤ μ₀ ∧ 0 ≤ μ₁ ∧ 0 ≤ μ₂ ∧ μ₀ + μ₁ + μ₂ = 1 ∧
            (x 0, x 1) = μ₀ • qPos u + μ₁ • ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v) +
              μ₂ • dTriCentroid2D qPos τ ∧
            |x 2| < μ₁ + μ₂) ∧
    (∀ i j : Fin (wallTris u b).length, i ≠ j →
      let F₁ := (wallTris u b)[i.val]'i.isLt
      let F₂ := (wallTris u b)[j.val]'j.isLt
      Disjoint (interior (polyCellSet (tetCell (O_u, F₁.1, F₁.2.1, F₁.2.2))))
               (interior (polyCellSet (tetCell (O_u, F₂.1, F₂.2.1, F₂.2.2))))) ∧
    ContinuousOn (Ψ_wall u b) (dualWall3D qPos dTris u b) ∧
    Set.InjOn (Ψ_wall u b) (dualWall3D qPos dTris u b) ∧
    (∀ F ∈ wallTris u b,
      (∃ A : R3 →ᵃ[ℝ] (Fin K₁.n → ℝ), Set.EqOn (Ψ_wall u b) A (surfTriHull F)) ∧
      (∃ (v : Fin K₁.n) (s₂ : Finset (Fin K₁.n))
          (t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
        v ∈ DVerts ∧ v ≠ u ∧ t₁ ∈ K₁.tets ∧ sideOfTet t₁ = b ∧
        ({u, v} : Finset (Fin K₁.n)) ⊂ s₂ ∧ s₂ ⊂ tetFinset t₁ ∧
        Ψ_wall u b '' (surfTriHull F) ⊆
          convexHull ℝ ({simpBarycenter K₁.n {u, v}, simpBarycenter K₁.n s₂,
            simpBarycenter K₁.n (tetFinset t₁)} : Set (Fin K₁.n → ℝ)))) ∧
    (∀ p ∈ dualGammaInt2D qPos dTris u, Ψ_wall u b (BraidClosure.mkR3 p.1 p.2 0) = g₁ p) ∧
    (∀ y ∈ dualWall3D qPos dTris u b, y 2 ≠ 0 → ∃ w ∉ DVerts, 0 < Ψ_wall u b y w) ∧
    (∀ v ∈ DVerts, v ≠ u →
      (∀ y ∈ dualWall3D qPos dTris u b,
        Ψ_wall u b y ∈ zhDualStarCarrier3D K₁ v →
          (y 0, y 1) ∈ dualGammaInt2D qPos dTris u ∩ dualGammaInt2D qPos dTris v) ∧
      (∀ y ∈ dualWall3D qPos dTris u b ∩ dualWall3D qPos dTris v b,
        Ψ_wall u b y = Ψ_wall v b y)) ∧
    (∀ y ∈ dualWall3D qPos dTris u b,
      Ψ_wall u b y ∈ K₁.bdryCarrier ↔ max (|y 0|) (|y 1|) = 1) ∧
    (let z_b : ℝ := if b then 1 else -1
     let rs := rimSegs u b
     rs ≠ [] ∧
     dualGammaInt2D qPos dTris u = (⋃ seg ∈ rs, segment ℝ seg.1 seg.2.1) ∧
     dualStar2D qPos dTris u = (⋃ seg ∈ rs, triHull2D (qPos u, seg.1, seg.2.1)) ∧
     (∀ seg ∈ rs, 0 < det2D (seg.1 - qPos u) (seg.2.1 - qPos u)) ∧
     (∀ i j : Fin rs.length, i ≠ j →
       Disjoint (interior (triHull2D (qPos u, (rs[i.val]'i.isLt).1, (rs[i.val]'i.isLt).2.1)))
                (interior (triHull2D (qPos u, (rs[j.val]'j.isLt).1, (rs[j.val]'j.isLt).2.1)))) ∧
     (∀ k : ℕ, ∀ hk : k + 1 < rs.length,
       (rs[k]'(by omega)).2.1 = (rs[k + 1]'hk).1 ∧
       (rs[k]'(by omega)).2.2.2 = (rs[k + 1]'hk).2.2.1) ∧
     (max (|(qPos u).1|) (|(qPos u).2|) < 1 →
       3 ≤ rs.length ∧
       (rs.map (fun seg => seg.2.2.1)).Nodup ∧
       IsPosOrientedSimplePoly2D (rs.map (fun seg => seg.1)) ∧
       ∀ hne : 0 < rs.length,
         (rs[rs.length - 1]'(by omega)).2.1 = (rs[0]'hne).1 ∧
         (rs[rs.length - 1]'(by omega)).2.2.2 = (rs[0]'hne).2.2.1) ∧
     (max (|(qPos u).1|) (|(qPos u).2|) = 1 →
       ∀ hne : 0 < rs.length, ∀ hzs : 2 ≤ (dStarVerts u).length,
         let w_first := (dStarVerts u)[0]'(by omega)
         let w_last := (dStarVerts u)[(dStarVerts u).length - 1]'(by omega)
         let p_first := (rs[0]'hne).1
         let p_last := (rs[rs.length - 1]'(by omega)).2.1
         let s_first := (rs[0]'hne).2.2.1
         let s_last := (rs[rs.length - 1]'(by omega)).2.2.2
         p_first = (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos w_first ∧
         p_last = (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos w_last ∧
         ((rs.map (fun seg => seg.2.2.1)) ++ [s_last]).Nodup ∧
         IsPosOrientedSimplePoly2D ([qPos u] ++ rs.map (fun seg => seg.1) ++ [p_last]) ∧
         K₁.isBdryFace s_first ∧ ({u, w_first} : Finset (Fin K₁.n)) ⊆ s_first ∧
         K₁.isBdryFace s_last ∧ ({u, w_last} : Finset (Fin K₁.n)) ⊆ s_last) ∧
     (∀ t₁ ∈ K₁.tets, sideOfTet t₁ = b → u ∈ tetFinset t₁ →
       ∀ v ∈ tetFinset t₁, v ∈ DVerts → v ≠ u →
       ∀ w ∈ tetFinset t₁, w ∉ DVerts →
         ∃! k : Fin rs.length,
           let seg := rs[k.val]'k.isLt
           ({seg.2.2.1, seg.2.2.2} : Set (Finset (Fin K₁.n))) =
             ({({u, v, w} : Finset (Fin K₁.n)), tetFinset t₁} : Set (Finset (Fin K₁.n)))) ∧
     (∀ seg ∈ rs,
       let p_a := seg.1
       let p_b := seg.2.1
       let s_a := seg.2.2.1
       let s_b := seg.2.2.2
       p_a ≠ p_b ∧
       ((s_a.card = 3 ∧ s_b.card = 4 ∧ s_a ⊂ s_b) ∨ (s_a.card = 4 ∧ s_b.card = 3 ∧ s_b ⊂ s_a)) ∧
       (∃ t₁ ∈ K₁.tets, sideOfTet t₁ = b ∧ u ∈ tetFinset t₁ ∧
         (s_a = tetFinset t₁ ∨ s_b = tetFinset t₁) ∧
         (∃ w ∈ s_a ∩ s_b, w ∉ DVerts) ∧ (∃ v ∈ s_a ∩ s_b, v ∈ DVerts ∧ v ≠ u)) ∧
       ∀ α ∈ Set.Icc (0 : ℝ) 1,
         let p := (1 - α) • p_a + α • p_b
         Ψ_wall u b (BraidClosure.mkR3 p.1 p.2 z_b) =
           (1 - α) • simpBarycenter K₁.n s_a + α • simpBarycenter K₁.n s_b))


def ZHValidLidCapFamily {N_base : ℕ} (K₁ : ZHLoopMan3 N_base)
    (DVerts : Finset (Fin K₁.n))
    (qPos : Fin K₁.n → ℝ × ℝ)
    (dTris : List (Fin K₁.n × Fin K₁.n × Fin K₁.n))
    (sideOfTet : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Bool)
    (Ψ_wall : Fin K₁.n → Bool → R3 → (Fin K₁.n → ℝ))
    (lidTris : Fin K₁.n → Bool → List (R3 × R3 × R3))
    (Ψ_lid : Fin K₁.n → Bool → R3 → (Fin K₁.n → ℝ)) : Prop :=
  ∀ u ∈ DVerts, ∀ b : Bool,
    let O_u : R3 := BraidClosure.mkR3 (qPos u).1 (qPos u).2 0
    let z_b : ℝ := if b then 1 else -1
    dualLid3D qPos dTris u b = (⋃ F ∈ lidTris u b, surfTriHull F) ∧
    (∀ F ∈ lidTris u b, 0 < tetDet (O_u, F.1, F.2.1, F.2.2) ∧
      ∀ x ∈ interior (polyCellSet (tetCell (O_u, F.1, F.2.1, F.2.2))),
        ∀ τ ∈ dTris, u ∈ dTriFinset τ → ∀ v ∈ dTriFinset τ \ {u},
          ∀ μ₀ μ₁ μ₂ : ℝ, 0 ≤ μ₀ → 0 ≤ μ₁ → 0 ≤ μ₂ → μ₀ + μ₁ + μ₂ = 1 →
            (x 0, x 1) = μ₀ • qPos u + μ₁ • ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v) +
              μ₂ • dTriCentroid2D qPos τ →
            μ₁ + μ₂ < |x 2|) ∧
    (∀ i j : Fin (lidTris u b).length, i ≠ j →
      let F₁ := (lidTris u b)[i.val]'i.isLt
      let F₂ := (lidTris u b)[j.val]'j.isLt
      Disjoint (interior (polyCellSet (tetCell (O_u, F₁.1, F₁.2.1, F₁.2.2))))
               (interior (polyCellSet (tetCell (O_u, F₂.1, F₂.2.1, F₂.2.2))))) ∧
    ContinuousOn (Ψ_lid u b) (dualLid3D qPos dTris u b) ∧
    Set.InjOn (Ψ_lid u b) (dualLid3D qPos dTris u b) ∧
    (∀ F ∈ lidTris u b,
      (∃ A : R3 →ᵃ[ℝ] (Fin K₁.n → ℝ), Set.EqOn (Ψ_lid u b) A (surfTriHull F)) ∧
      (∃ (w : Fin K₁.n) (s₂ : Finset (Fin K₁.n))
          (t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
        w ∉ DVerts ∧ w ≠ u ∧ t₁ ∈ K₁.tets ∧ sideOfTet t₁ = b ∧
        ({u, w} : Finset (Fin K₁.n)) ⊂ s₂ ∧ s₂ ⊂ tetFinset t₁ ∧
        Ψ_lid u b '' (surfTriHull F) ⊆
          convexHull ℝ ({simpBarycenter K₁.n {u, w}, simpBarycenter K₁.n s₂,
            simpBarycenter K₁.n (tetFinset t₁)} : Set (Fin K₁.n → ℝ)))) ∧
    (∀ p ∈ dualGammaInt2D qPos dTris u,
      Ψ_lid u b (BraidClosure.mkR3 p.1 p.2 z_b) = Ψ_wall u b (BraidClosure.mkR3 p.1 p.2 z_b)) ∧
    (∀ y ∈ dualLid3D qPos dTris u b, ∀ y_w ∈ dualWall3D qPos dTris u b,
      Ψ_lid u b y = Ψ_wall u b y_w → (y 0, y 1) ∈ dualGammaInt2D qPos dTris u ∧ y_w = y) ∧
    (∀ v ∈ DVerts, v ≠ u → ∀ y ∈ dualLid3D qPos dTris u b,
      Ψ_lid u b y ∈ zhDualStarCarrier3D K₁ v →
        (y 0, y 1) ∈ dualGammaInt2D qPos dTris u ∩ dualGammaInt2D qPos dTris v) ∧
    (∀ y ∈ dualLid3D qPos dTris u b,
      Ψ_lid u b y ∈ K₁.bdryCarrier ↔ max (|y 0|) (|y 1|) = 1)

noncomputable def parabolaPt2D (k : ℕ) : ℝ × ℝ :=
  ((k : ℝ), (k : ℝ) ^ 2)


noncomputable def parabolaRevLin (M : ℕ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (-p.1, -2 * ((M : ℝ) - 1) * p.1 + p.2)
  map_add' p q := by ext <;> dsimp <;> ring
  map_smul' r p := by ext <;> dsimp <;> ring


noncomputable def parabolaRevAff (M : ℕ) : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) :=
  (parabolaRevLin M).toAffineMap +
    AffineMap.const ℝ (ℝ × ℝ) ((M : ℝ) - 1, ((M : ℝ) - 1) ^ 2)

