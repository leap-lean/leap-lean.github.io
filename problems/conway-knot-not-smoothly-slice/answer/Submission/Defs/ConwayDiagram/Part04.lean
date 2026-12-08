import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part03

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

def fc1s1EmbNeg (K₁ : ZHCombMan3) (X₀₁ : Finset (Fin K₁.n)) (w : Fin K₁.n) :
    Fin (K₁.n + X₀₁.card) :=
  Fin.castAdd X₀₁.card w


noncomputable def fc1s1EmbPos (K₁ : ZHCombMan3) (X₀₁ : Finset (Fin K₁.n)) (w : Fin K₁.n) :
    Fin (K₁.n + X₀₁.card) :=
  if hw : w ∈ X₀₁ then
    Fin.natAdd K₁.n (X₀₁.equivFin ⟨w, hw⟩)
  else
    Fin.castAdd X₀₁.card w


noncomputable def fc1s1ProjVert (K₁ : ZHCombMan3) (X₀₁ : Finset (Fin K₁.n)) :
    Fin (K₁.n + X₀₁.card) → Fin K₁.n :=
  Fin.addCases id (fun j => (X₀₁.equivFin.symm j).1)


noncomputable def fc1s1SplitTet (K₁ : ZHCombMan3) (X₀₁ : Finset (Fin K₁.n)) (σ₁ : Fin K₁.n → ℤ)
    (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) :
    Fin (K₁.n + X₀₁.card) × Fin (K₁.n + X₀₁.card) ×
      Fin (K₁.n + X₀₁.card) × Fin (K₁.n + X₀₁.card) :=
  if @decide ((zhTetFinset t ∩ X₀₁).Nonempty ∧ ∃ v ∈ zhTetFinset t \ X₀₁, σ₁ v = 1)
      (Classical.propDecidable _) then
    fc1iMapTet4 (fc1s1EmbPos K₁ X₀₁) t
  else
    fc1iMapTet4 (fc1s1EmbNeg K₁ X₀₁) t


noncomputable def fc1s1BuildSplitMan (K₁ : ZHCombMan3) (X₀₁ : Finset (Fin K₁.n))
    (σ₁ : Fin K₁.n → ℤ) : ZHCombMan3 where
  n := K₁.n + X₀₁.card
  tets := K₁.tets.map (fc1s1SplitTet K₁ X₀₁ σ₁)


noncomputable def fc1s1SplitPi (K₁ : ZHCombMan3) (X₀₁ : Finset (Fin K₁.n)) :
    (Fin (K₁.n + X₀₁.card) → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ) where
  toFun z := ∑ u : Fin (K₁.n + X₀₁.card), z u • Pi.single (fc1s1ProjVert K₁ X₀₁ u) (1 : ℝ)
  map_add' x y := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]


def fc1s1LkTris (M : ZHCombMan3) (u : Fin M.n) : List (Finset (Fin M.n)) :=
  (M.tets.filter (fun t => decide (u ∈ zhTetFinset t))).map (fun t => zhTetFinset t \ {u})

def fc1bwNumVerts (M : ℕ) : ℕ :=
  (2 * M + 2) * (2 * M + 1)


def fc1bwMkVert (M hx hy : ℕ) : Fin (fc1bwNumVerts M) :=
  if h : hx < 2 * M + 2 ∧ hy < 2 * M + 1 then
    ⟨hx + (2 * M + 2) * hy, by
      have h1 : hx + (2 * M + 2) * hy < (2 * M + 2) * (hy + 1) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
        exact Nat.add_lt_add_left h.1 _
      exact lt_of_lt_of_le h1 (Nat.mul_le_mul_left _ h.2)⟩
  else
    ⟨0, by unfold fc1bwNumVerts; nlinarith⟩


def fc1bwCenVert (M : ℕ) (c : Fin M × Fin M) : Fin (fc1bwNumVerts M) :=
  fc1bwMkVert M (2 * c.1.val + c.2.val % 2 + 1) (2 * c.2.val + 1)


def fc1bwPerimVert (M : ℕ) (c : Fin M × Fin M) (r : Fin 6) : Fin (fc1bwNumVerts M) :=
  let hx0 := 2 * c.1.val + c.2.val % 2
  let hy0 := 2 * c.2.val
  match r.val with
  | 0 => fc1bwMkVert M hx0 hy0
  | 1 => fc1bwMkVert M (hx0 + 1) hy0
  | 2 => fc1bwMkVert M (hx0 + 2) hy0
  | 3 => fc1bwMkVert M (hx0 + 2) (hy0 + 2)
  | 4 => fc1bwMkVert M (hx0 + 1) (hy0 + 2)
  | _ => fc1bwMkVert M hx0 (hy0 + 2)


def fc1bwNext6 (r : Fin 6) : Fin 6 :=
  ⟨(r.val + 1) % 6, Nat.mod_lt _ (by decide)⟩


def fc1bwPrev6 (r : Fin 6) : Fin 6 :=
  ⟨(r.val + 5) % 6, Nat.mod_lt _ (by decide)⟩


def fc1bwOpp6 (r : Fin 6) : Fin 6 :=
  ⟨(r.val + 3) % 6, Nat.mod_lt _ (by decide)⟩


def fc1bwRot4 (r : Fin 6) : Fin 6 :=
  ⟨(r.val + 4) % 6, Nat.mod_lt _ (by decide)⟩


def fc1bwPerimEdge (M : ℕ) (c : Fin M × Fin M) (r : Fin 6) : Finset (Fin (fc1bwNumVerts M)) :=
  {fc1bwPerimVert M c r, fc1bwPerimVert M c (fc1bwNext6 r)}


def fc1bwBrickTri (M : ℕ) (c : Fin M × Fin M) (r : Fin 6) : Finset (Fin (fc1bwNumVerts M)) :=
  {fc1bwCenVert M c, fc1bwPerimVert M c r, fc1bwPerimVert M c (fc1bwNext6 r)}


def fc1bwSortedCells (M : ℕ) (S : Finset (Fin M × Fin M)) : List (Fin M × Fin M) :=
  ((List.finRange M).flatMap (fun j =>
    (List.finRange M).map (fun i => (i, j)))).filter (fun c => decide (c ∈ S))


def fc1bwTris (M : ℕ) (S : Finset (Fin M × Fin M)) : List (Finset (Fin (fc1bwNumVerts M))) :=
  (fc1bwSortedCells M S).flatMap (fun c =>
    (List.finRange 6).map (fun r => fc1bwBrickTri M c r))


def fc1bwStep (jOdd : Bool) (r : Fin 6) : ℤ × ℤ :=
  match r.val with
  | 0 => if jOdd then (0, -1) else (-1, -1)
  | 1 => if jOdd then (1, -1) else (0, -1)
  | 2 => (1, 0)
  | 3 => if jOdd then (1, 1) else (0, 1)
  | 4 => if jOdd then (0, 1) else (-1, 1)
  | _ => (-1, 0)


def fc1bwAdjAt (M : ℕ) (c₁ : Fin M × Fin M) (r : Fin 6) (c₂ : Fin M × Fin M) : Prop :=
  let d := fc1bwStep (c₁.2.val % 2 == 1) r
  (c₂.1.val : ℤ) = (c₁.1.val : ℤ) + d.1 ∧
  (c₂.2.val : ℤ) = (c₁.2.val : ℤ) + d.2


def fc1bwAdj (M : ℕ) (c₁ c₂ : Fin M × Fin M) : Prop :=
  ∃ r : Fin 6, fc1bwAdjAt M c₁ r c₂


def fc1bwIntCells (M : ℕ) : Finset (Fin M × Fin M) :=
  Finset.univ.filter (fun c =>
    1 ≤ c.1.val ∧ c.1.val + 1 < M ∧ 1 ≤ c.2.val ∧ c.2.val + 1 < M)


def fc1bwBdryCells (M : ℕ) : Finset (Fin M × Fin M) :=
  Finset.univ.filter (fun c =>
    c.1.val = 0 ∨ c.1.val + 1 = M ∨ c.2.val = 0 ∨ c.2.val + 1 = M)


def fc1bwIntNbr (M : ℕ) (c : Fin M × Fin M) (r : Fin 6) : Fin M × Fin M :=
  let d := fc1bwStep (c.2.val % 2 == 1) r
  let ni : ℤ := (c.1.val : ℤ) + d.1
  let nj : ℤ := (c.2.val : ℤ) + d.2
  if h : 0 ≤ ni ∧ ni < (M : ℤ) ∧ 0 ≤ nj ∧ nj < (M : ℤ) then
    (⟨ni.toNat, by omega⟩, ⟨nj.toNat, by omega⟩)
  else c


def fc1bwIsConn (M : ℕ) (S : Finset (Fin M × Fin M)) : Prop :=
  S.Nonempty ∧
  ∀ c₁ ∈ S, ∀ c₂ ∈ S,
    Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ fc1bwAdj M a b) c₁ c₂


noncomputable def fc1bwCompOf (M : ℕ) (S : Finset (Fin M × Fin M)) (c : Fin M × Fin M) :
    Finset (Fin M × Fin M) :=
  @Finset.filter (Fin M × Fin M)
    (fun d => Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ fc1bwAdj M a b) c d)
    (Classical.decPred _) S


def fc1bwEuler (M : ℕ) (S : Finset (Fin M × Fin M)) : ℤ :=
  let Nv := fc1bwNumVerts M
  let T := fc1bwTris M S
  ((surf2Verts Nv T).card : ℤ) - ((surf2Edges Nv T).card : ℤ) + (T.length : ℤ)


def IsFC1bwPseudoDisk2 (M : ℕ) (S : Finset (Fin M × Fin M)) : Prop :=
  let Nv := fc1bwNumVerts M
  let T := fc1bwTris M S
  T ≠ [] ∧
  T.Nodup ∧
  (∀ f ∈ T, f.card = 3) ∧
  (∀ e ∈ surf2Edges Nv T,
    (T.filter (fun f => decide (e ⊆ f))).length = 1 ∨
    (T.filter (fun f => decide (e ⊆ f))).length = 2) ∧
  (∀ v ∈ surf2Verts Nv T,
    let lkEdges := (T.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
    let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
    IsSimpleGraphConn lkVerts lkEdges ∧
    ((∃ e ∈ surf2BdryEdges Nv T, v ∈ e) →
      (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
      ∀ u ∈ lkVerts,
        (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
        (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
    ((¬ ∃ e ∈ surf2BdryEdges Nv T, v ∈ e) →
      ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2)) ∧
  IsSimpleGraphConn (surf2Verts Nv T) T ∧
  (surf2BdryEdges Nv T).Nonempty ∧
  (∀ e : Finset (Fin Nv),
    e ∈ surf2BdryEdges Nv T ↔
      ∃ c ∈ S, ∃ r : Fin 6, fc1bwIntNbr M c r ∉ S ∧ e = fc1bwPerimEdge M c r)


def FC1bwStarAndPseudoSpec (M : ℕ) : Prop :=
  (∀ (c₁ c₂ : Fin M × Fin M) (r : Fin 6),
    fc1bwAdjAt M c₁ r c₂ ↔ fc1bwAdjAt M c₂ (fc1bwOpp6 r) c₁) ∧
  (∀ c ∈ fc1bwIntCells M,
    Function.Injective (fc1bwIntNbr M c) ∧
    ∀ r : Fin 6,
      fc1bwIntNbr M c r ≠ c ∧
      (∀ c' : Fin M × Fin M, fc1bwAdjAt M c r c' ↔ c' = fc1bwIntNbr M c r) ∧
      fc1bwAdj M (fc1bwIntNbr M c r) (fc1bwIntNbr M c (fc1bwNext6 r)) ∧
      fc1bwPerimVert M (fc1bwIntNbr M c r) (fc1bwRot4 r) = fc1bwPerimVert M c r ∧
      fc1bwPerimVert M (fc1bwIntNbr M c r) (fc1bwOpp6 r) = fc1bwPerimVert M c (fc1bwNext6 r) ∧
      (∀ b : Fin M × Fin M,
        (∃ s : Fin 6, fc1bwPerimVert M b s = fc1bwPerimVert M c r) ↔
          b = c ∨ b = fc1bwIntNbr M c r ∨ b = fc1bwIntNbr M c (fc1bwPrev6 r))) ∧
  (∀ S : Finset (Fin M × Fin M),
    S ⊆ fc1bwIntCells M →
    fc1bwIsConn M S →
    IsFC1bwPseudoDisk2 M S) ∧
  (∀ S₁ S₂ : Finset (Fin M × Fin M),
    S₁ ⊆ fc1bwIntCells M →
    S₂ ⊆ fc1bwIntCells M →
    Disjoint S₁ S₂ →
    (∀ c₁ ∈ S₁, ∀ c₂ ∈ S₂, ¬ fc1bwAdj M c₁ c₂) →
    Disjoint (surf2Verts (fc1bwNumVerts M) (fc1bwTris M S₁))
             (surf2Verts (fc1bwNumVerts M) (fc1bwTris M S₂)))


noncomputable def fc1bwGridPt (N hx hy : ℕ) : ℝ × ℝ :=
  (-1 + ((hx + 2 : ℕ) : ℝ) / (2 * (N : ℝ)),
   -1 + ((hy + 2 : ℕ) : ℝ) / (2 * (N : ℝ)))


noncomputable def fc1bwVertPos (N : ℕ) (v : Fin (fc1bwNumVerts (2 * N - 2))) : ℝ × ℝ :=
  let M := 2 * N - 2
  fc1bwGridPt N (v.val % (2 * M + 2)) (v.val / (2 * M + 2))


noncomputable def fc1bwBox (N : ℕ) (c : Fin (2 * N - 2) × Fin (2 * N - 2)) : Set (ℝ × ℝ) :=
  let hx0 := 2 * c.1.val + c.2.val % 2
  let hy0 := 2 * c.2.val
  let p0 := fc1bwGridPt N hx0 hy0
  let p1 := fc1bwGridPt N (hx0 + 2) (hy0 + 2)
  Set.Icc p0.1 p1.1 ×ˢ Set.Icc p0.2 p1.2


def fc1bwOpenMid (N : ℕ) : Set (ℝ × ℝ) :=
  Set.Ioo (-1 + 3 / (2 * (N : ℝ))) (1 - 1 / (N : ℝ)) ×ˢ
  Set.Ioo (-1 + 1 / (N : ℝ)) (1 - 1 / (N : ℝ))


def fc1bwFrame (N : ℕ) : Set (ℝ × ℝ) :=
  closedSquare2 1 \ fc1bwOpenMid N


noncomputable def fc1bwGeom (N : ℕ) :
    (Fin (fc1bwNumVerts (2 * N - 2)) → ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun w := ∑ v : Fin (fc1bwNumVerts (2 * N - 2)), w v • fc1bwVertPos N v
  map_add' w₁ w₂ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r w := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]

noncomputable def shwSlicePt3D (σ_side sgn : ℝ) (Φ₂₁ : R3 → R3)
    (u v : ℝ × ℝ) (W : R3) (τ c : ℝ) : R3 :=
  let U := mkCubePt u 0
  let V := mkCubePt v 0
  let hv := σ_side * (Φ₂₁ V) 2
  let z_m := sgn * (W 2)
  let h_m := σ_side * (Φ₂₁ W) 2
  let γ := τ / z_m
  let β := (c - γ * h_m) / hv
  let α := 1 - β - γ
  α • U + β • V + γ • W


noncomputable def shwDomVel3D (σ_side sgn : ℝ) (Φ₂₁ : R3 → R3)
    (u v : ℝ × ℝ) (W : R3) (μ : ℝ) : R3 :=
  let U := mkCubePt u 0
  let V := mkCubePt v 0
  let hv := σ_side * (Φ₂₁ V) 2
  let z_m := sgn * (W 2)
  let h_m := σ_side * (Φ₂₁ W) 2
  let f_m := h_m - μ * z_m
  (1 / z_m) • (W - U) - (f_m / (z_m * hv)) • (V - U)


noncomputable def shwTgtVel3D (σ_side sgn : ℝ) (Φ₂₁ : R3 → R3)
    (u v : ℝ × ℝ) (W : R3) (μ : ℝ) : R3 :=
  let U := mkCubePt u 0
  let V := mkCubePt v 0
  let hv := σ_side * (Φ₂₁ V) 2
  let z_m := sgn * (W 2)
  let h_m := σ_side * (Φ₂₁ W) 2
  let f_m := h_m - μ * z_m
  (1 / z_m) • (Φ₂₁ W - Φ₂₁ U) - (f_m / (z_m * hv)) • (Φ₂₁ V - Φ₂₁ U)


noncomputable def shwNuScalar (σ_side sgn : ℝ) (Φ₂₁ : R3 → R3)
    (u₀ u₁ v₀ : ℝ × ℝ) (W_ap : R3) (δ₀ μ : ℝ) : ℝ :=
  letI := Classical.decEq (ℝ × ℝ)
  let hv := σ_side * (Φ₂₁ (mkCubePt v₀ 0)) 2
  let z_top := sgn * (W_ap 2)
  let f_top := σ_side * (Φ₂₁ W_ap) 2 - μ * z_top
  if u₀ = u₁ then
    -f_top / (z_top * δ₀)
  else
    (f_top - hv) / (z_top * (hv - δ₀))


def ShwTet3MinFaceProp : Prop :=
  ∀ T : Tet3, 0 < tetDet T →
    polyCellSet (tetCell T) = convexHull ℝ (tetVertSet3 T) ∧
    (∀ x : R3,
      tetBary0 T x + tetBary1 T x + tetBary2 T x + tetBary3 T x = 1 ∧
      tetBary0 T x • T.1 + tetBary1 T x • T.2.1 +
        tetBary2 T x • T.2.2.1 + tetBary3 T x • T.2.2.2 = x ∧
      (x ∈ polyCellSet (tetCell T) ↔
        0 ≤ tetBary0 T x ∧ 0 ≤ tetBary1 T x ∧ 0 ≤ tetBary2 T x ∧ 0 ≤ tetBary3 T x)) ∧
    (∀ a : Fin 4 → R3, tetVertSet3 T = Set.range a →
      Function.Injective a ∧
      (∀ x ∈ polyCellSet (tetCell T), ∃ μ : Fin 4 → ℝ,
        (∀ r : Fin 4, 0 ≤ μ r) ∧ ∑ r : Fin 4, μ r = 1 ∧ ∑ r : Fin 4, μ r • a r = x) ∧
      (∀ μ₁ μ₂ : Fin 4 → ℝ,
        ∑ r : Fin 4, μ₁ r = 1 → ∑ r : Fin 4, μ₂ r = 1 →
        ∑ r : Fin 4, μ₁ r • a r = ∑ r : Fin 4, μ₂ r • a r → μ₁ = μ₂) ∧
      (∀ S : Set R3, S ⊆ tetVertSet3 T →
        ∀ μ : Fin 4 → ℝ, (∀ r : Fin 4, 0 ≤ μ r) → ∑ r : Fin 4, μ r = 1 →
          ((∑ r : Fin 4, μ r • a r) ∈ convexHull ℝ S ↔ ∀ r : Fin 4, 0 < μ r → a r ∈ S)))


def ShwFanTetBundle
    (isPos : Bool) (tets : List Tet3)
    (mainApex : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → R3)
    (M₀ : ℕ) (u_base v_out : Fin M₀ → ℝ × ℝ)
    (Δ_ring : Fin M₀ → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))
    (M_s : ℕ) (owner : Fin M_s → Fin M₀)
    (firstIdx lastIdx : Fin M₀ → Fin M_s)
    (W_top : Fin M_s → R3) (T_of : Fin M_s → Tet3) : Prop :=
  let sgn : ℝ := if isPos then 1 else -1
  3 ≤ M₀ ∧
  M₀ ≤ M_s ∧
  IsContigBlockIdx M₀ M_s owner firstIdx lastIdx ∧
  (∀ m₁ m₂ : Fin M_s, owner m₁ = owner m₂ → W_top m₁ = W_top m₂ → m₁ = m₂) ∧
  (∀ m : Fin M_s,
    let mp1 : Fin M_s := ⟨(m.val + 1) % M_s, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
    let k0 : Fin M₀ := owner m
    let k1 : Fin M₀ := owner mp1
    0 < sgn * ((W_top m) 2) ∧
    T_of m ∈ tets ∧
    ({mkCubePt (u_base k0) 0, mkCubePt (v_out k0) 0, W_top m} : Set R3) ⊆
      tetVertSet3 (T_of m) ∧
    ({mkCubePt (u_base k1) 0, mkCubePt (v_out k1) 0, W_top mp1} : Set R3) ⊆
      tetVertSet3 (T_of m) ∧
    (m = lastIdx k0 →
      W_top m = mainApex (Δ_ring k0) ∧
      W_top mp1 = mainApex (Δ_ring k0) ∧
      tetVertSet3 (T_of m) =
        {mkCubePt (Δ_ring k0).1 0, mkCubePt (Δ_ring k0).2.1 0,
         mkCubePt (Δ_ring k0).2.2 0, mainApex (Δ_ring k0)}) ∧
    (m ≠ lastIdx k0 →
      owner mp1 = k0 ∧
      tetVertSet3 (T_of m) =
        {mkCubePt (u_base k0) 0, mkCubePt (v_out k0) 0, W_top m, W_top mp1})) ∧
  (∀ k : Fin M₀,
    let km1 : Fin M₀ := ⟨(k.val + M₀ - 1) % M₀, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
    ∀ T ∈ tets,
      ({mkCubePt (u_base k) 0, mkCubePt (v_out k) 0} : Set R3) ⊆ tetVertSet3 T →
      tetVertSet3 T = tetVertSet3 (T_of (lastIdx km1)) ∨
      tetVertSet3 T = tetVertSet3 (T_of (lastIdx k)) ∨
      ∃ m : Fin M_s, owner m = k ∧ m ≠ lastIdx k ∧
        tetVertSet3 T = tetVertSet3 (T_of m))

def zhWalkEdgeLink {N_base : ℕ} (K₁ : ZHLoopMan3 N_base) (DVerts e : Finset (Fin K₁.n)) :
    ℕ → Finset (Fin K₁.n) → (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) →
      List (Finset (Fin K₁.n))
  | 0, _, t_cur => [tetFinset t_cur]
  | fuel + 1, f_prev, t_cur =>
      let f_next := e ∪ (tetFinset t_cur \ f_prev)
      if decide (f_next ⊆ DVerts) then
        [tetFinset t_cur]
      else
        match K₁.tets.filter (fun t =>
          decide (f_next ⊆ tetFinset t ∧ tetFinset t ≠ tetFinset t_cur)) with
        | [] => [tetFinset t_cur, f_next]
        | t_next :: _ =>
            tetFinset t_cur :: f_next :: zhWalkEdgeLink K₁ DVerts e fuel f_next t_next


def zhEdgeHalfChain {N_base : ℕ} (K₁ : ZHLoopMan3 N_base) (DVerts : Finset (Fin K₁.n))
    (sideOfTet : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Bool)
    (e dTriSet : Finset (Fin K₁.n)) (b : Bool) : List (Finset (Fin K₁.n)) :=
  match K₁.tets.filter (fun t => decide (dTriSet ⊆ tetFinset t) && (sideOfTet t == b)) with
  | [] => []
  | t_seed :: _ =>
      let raw := zhWalkEdgeLink K₁ DVerts e K₁.tets.length dTriSet t_seed
      if raw.length % 2 = 1 then
        (raw.take ((raw.length + 1) / 2)).reverse
      else
        raw.reverse


def ZHValidEdgeHalfChainSpec {N_base : ℕ} (K₁ : ZHLoopMan3 N_base)
    (DVerts : Finset (Fin K₁.n))
    (dTris : List (Fin K₁.n × Fin K₁.n × Fin K₁.n))
    (sideOfTet : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Bool) : Prop :=
  ∀ u ∈ DVerts, ∀ v ∈ DVerts, u ≠ v →
    ∀ τ ∈ dTris, ({u, v} : Finset (Fin K₁.n)) ⊆ dTriFinset τ →
    ∀ b : Bool,
      let e : Finset (Fin K₁.n) := {u, v}
      let W := zhEdgeHalfChain K₁ DVerts sideOfTet e (dTriFinset τ) b
      2 ≤ W.length ∧
      W.Nodup ∧
      (∀ hlast : W.length - 1 < W.length,
        ∃ t_s ∈ K₁.tets, dTriFinset τ ⊆ tetFinset t_s ∧ sideOfTet t_s = b ∧
          W[W.length - 1]'hlast = tetFinset t_s ∧
          W[W.length - 1]'hlast ∩ DVerts = dTriFinset τ ∧
          ∃ w_s ∈ tetFinset t_s, w_s ∉ DVerts) ∧
      (∀ k : ℕ, ∀ hk : k + 1 < W.length,
        let s_a := W[k]'(Nat.lt_of_succ_lt hk)
        let s_b := W[k + 1]'hk
        ((s_a.card = 3 ∧ s_b.card = 4 ∧ s_a ⊂ s_b) ∨
         (s_a.card = 4 ∧ s_b.card = 3 ∧ s_b ⊂ s_a)) ∧
        ∃ t₁ ∈ K₁.tets, sideOfTet t₁ = b ∧ e ⊆ tetFinset t₁ ∧
          (s_a = tetFinset t₁ ∨ s_b = tetFinset t₁) ∧
          ∃ w ∈ s_a ∩ s_b, w ∉ DVerts ∧ (s_a ∩ s_b : Finset (Fin K₁.n)) = {u, v, w}) ∧
      (∀ j : Fin W.length,
        ((W[j.val]'j.isLt).card = 3 →
          ∃ w ∉ DVerts, W[j.val]'j.isLt = {u, v, w}) ∧
        ((W[j.val]'j.isLt).card = 4 →
          (∃ t₁ ∈ K₁.tets, sideOfTet t₁ = b ∧ W[j.val]'j.isLt = tetFinset t₁ ∧
            ∃ w ∈ tetFinset t₁, w ∉ DVerts) ∧
          (j.val + 1 < W.length → W[j.val]'j.isLt ∩ DVerts = e))) ∧
      ((¬ ∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ e ⊆ f) →
        (∀ s ∈ W, ¬ K₁.isBdryFace s) ∧
        ∃ τ' ∈ dTris, dTriFinset τ' ≠ dTriFinset τ ∧ e ⊆ dTriFinset τ' ∧
          (∀ τ'' ∈ dTris, e ⊆ dTriFinset τ'' →
            dTriFinset τ'' = dTriFinset τ ∨ dTriFinset τ'' = dTriFinset τ') ∧
          let W' := zhEdgeHalfChain K₁ DVerts sideOfTet e (dTriFinset τ') b
          2 ≤ W'.length ∧
          (∀ h0 : 0 < W.length, ∀ h0' : 0 < W'.length, W[0]'h0 = W'[0]'h0') ∧
          (∀ s ∈ W.drop 1, s ∉ W'.drop 1) ∧
          (∀ t₁ ∈ K₁.tets, sideOfTet t₁ = b → e ⊆ tetFinset t₁ →
            ∀ w ∈ tetFinset t₁, w ∉ DVerts →
              (∃! k : Fin (W.length - 1),
                let s_a := W[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))
                let s_b := W[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)
                ({s_a, s_b} : Set (Finset (Fin K₁.n))) =
                  ({({u, v, w} : Finset (Fin K₁.n)), tetFinset t₁} : Set (Finset (Fin K₁.n))) ∧
                ∀ k' : Fin (W'.length - 1),
                  let s'_a := W'[k'.val]'(Nat.lt_of_lt_of_le k'.isLt (Nat.sub_le _ _))
                  let s'_b := W'[k'.val + 1]'(Nat.add_lt_of_lt_sub k'.isLt)
                  ({s'_a, s'_b} : Set (Finset (Fin K₁.n))) ≠
                    ({({u, v, w} : Finset (Fin K₁.n)), tetFinset t₁} : Set (Finset (Fin K₁.n)))) ∨
              (∃! k' : Fin (W'.length - 1),
                let s'_a := W'[k'.val]'(Nat.lt_of_lt_of_le k'.isLt (Nat.sub_le _ _))
                let s'_b := W'[k'.val + 1]'(Nat.add_lt_of_lt_sub k'.isLt)
                ({s'_a, s'_b} : Set (Finset (Fin K₁.n))) =
                  ({({u, v, w} : Finset (Fin K₁.n)), tetFinset t₁} : Set (Finset (Fin K₁.n))) ∧
                ∀ k : Fin (W.length - 1),
                  let s_a := W[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))
                  let s_b := W[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)
                  ({s_a, s_b} : Set (Finset (Fin K₁.n))) ≠
                    ({({u, v, w} : Finset (Fin K₁.n)), tetFinset t₁} : Set (Finset (Fin K₁.n)))))) ∧
      ((∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ e ⊆ f) →
        (∀ τ'' ∈ dTris, e ⊆ dTriFinset τ'' → dTriFinset τ'' = dTriFinset τ) ∧
        (∀ h0 : 0 < W.length, K₁.isBdryFace (W[0]'h0) ∧ e ⊆ W[0]'h0) ∧
        (∀ j : Fin W.length, 0 < j.val → ¬ K₁.isBdryFace (W[j.val]'j.isLt)) ∧
        (∀ t₁ ∈ K₁.tets, sideOfTet t₁ = b → e ⊆ tetFinset t₁ →
          ∀ w ∈ tetFinset t₁, w ∉ DVerts →
            ∃! k : Fin (W.length - 1),
              let s_a := W[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))
              let s_b := W[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)
              ({s_a, s_b} : Set (Finset (Fin K₁.n))) =
                ({({u, v, w} : Finset (Fin K₁.n)), tetFinset t₁} : Set (Finset (Fin K₁.n)))))


noncomputable def zhFinsetCentroid2D {n : ℕ} (qPos : Fin n → ℝ × ℝ)
    (s : Finset (Fin n)) : ℝ × ℝ :=
  ((s.card : ℝ))⁻¹ • ∑ i ∈ s, qPos i


noncomputable def zhWallFanPt2D (m_e c_τ : ℝ × ℝ) (N k : ℕ) : ℝ × ℝ :=
  (1 - (k : ℝ) / (N : ℝ)) • m_e + ((k : ℝ) / (N : ℝ)) • c_τ


noncomputable def zhOrientWallTri3D (O_u : R3) (F : R3 × R3 × R3) : R3 × R3 × R3 :=
  if 0 < tetDet (O_u, F.1, F.2.1, F.2.2) then F else (F.1, F.2.2, F.2.1)


noncomputable def zhRectWallFanTris (O_u : R3) (m_e c_τ : ℝ × ℝ) (z_b : ℝ) (N : ℕ) :
    List (R3 × R3 × R3) :=
  let F₀ : R3 × R3 × R3 :=
    (BraidClosure.mkR3 m_e.1 m_e.2 0,
     BraidClosure.mkR3 c_τ.1 c_τ.2 0,
     BraidClosure.mkR3 c_τ.1 c_τ.2 z_b)
  let topFan := (List.range N).map (fun j =>
    let p_hi := zhWallFanPt2D m_e c_τ N (j + 1)
    let p_lo := zhWallFanPt2D m_e c_τ N j
    zhOrientWallTri3D O_u
      (BraidClosure.mkR3 m_e.1 m_e.2 0,
       BraidClosure.mkR3 p_hi.1 p_hi.2 z_b,
       BraidClosure.mkR3 p_lo.1 p_lo.2 z_b))
  zhOrientWallTri3D O_u F₀ :: topFan


noncomputable def zhSegCoord2D (m_e c_τ p : ℝ × ℝ) : ℝ :=
  ((p.1 - m_e.1) * (c_τ.1 - m_e.1) + (p.2 - m_e.2) * (c_τ.2 - m_e.2)) /
    ((c_τ.1 - m_e.1) ^ 2 + (c_τ.2 - m_e.2) ^ 2)


noncomputable def zhRectWallFanEval (n : ℕ) (m_e c_τ : ℝ × ℝ) (z_b : ℝ)
    (e dTriSet : Finset (Fin n)) (W : List (Finset (Fin n))) (y : R3) : Fin n → ℝ :=
  let N : ℕ := W.length - 1
  let lam : ℝ := zhSegCoord2D m_e c_τ (y 0, y 1)
  let t : ℝ := z_b * (y 2)
  let s : ℝ := (N : ℝ) * lam
  let w_e : ℝ := 1 - max lam t
  let w_tau : ℝ := max 0 (lam - t)
  let w_0 : ℝ := max 0 (min t (t - s))
  let w_N : ℝ := max 0 (min t (s - ((N - 1 : ℕ) : ℝ) * t))
  w_e • simpBarycenter n e +
  w_tau • simpBarycenter n dTriSet +
  w_0 • simpBarycenter n (W.headD ∅) +
  ((List.range (N - 1)).map (fun r =>
    let j : ℕ := r + 1
    max 0 (t - |s - (j : ℝ) * t|) • simpBarycenter n (W.getD j ∅))).sum +
  w_N • simpBarycenter n (W.getD N ∅)

def IsFC1S1PreSelectedSurf (W₁₁ K : ZHCombMan3)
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

def FC1SCKuhnSd1LaminarSpec (m : ℕ) (Deep : Finset (GridVert m))
    (N_D : ℕ)
    (geom_D : (Fin N_D → ℝ) →ₗ[ℝ] (ℝ × ℝ))
    (tris_of : Finset (GridVert m) → List (Finset (Fin N_D)))
    (cyc_of : Finset (GridVert m) → List (Fin N_D))
    (comps : List (Finset (GridVert m)))
    (filled_of : Finset (GridVert m) → Finset (GridVert m))
    (holes_of : Finset (GridVert m) → List (Finset (GridVert m)))
    (tris_int_of tris_col_of : Finset (GridVert m) → List (Finset (Fin N_D)))
    (lam_bdry : Finset (GridVert m) → (Fin N_D → ℝ) → ℝ) : Prop :=
  let S_sq := surf2Carrier N_D (tris_of Finset.univ)
  Set.InjOn geom_D S_sq ∧
  geom_D '' S_sq = closedSquare2 1 ∧
  geom_D '' surf2BdryCarrier N_D (tris_of Finset.univ) =
    {p : ℝ × ℝ | p ∈ closedSquare2 1 ∧ max (|p.1|) (|p.2|) = 1} ∧
  (∀ A : Finset (GridVert m),
    IsCompact (surf2Carrier N_D (tris_of A)) ∧
    surf2Carrier N_D (tris_of A) ⊆ S_sq ∧
    ∀ w ∈ surf2Carrier N_D (tris_of A),
      ∃ u ∈ A,
        |(geom_D w).1 - (gridVertNom2D m u).1| ≤ 1 / (m : ℝ) ∧
        |(geom_D w).2 - (gridVertNom2D m u).2| ≤ 1 / (m : ℝ)) ∧
  comps.Nodup ∧
  (Deep.Nonempty → comps ≠ []) ∧
  (∀ U ∈ comps, U.Nonempty ∧ U ⊆ Deep ∧ U ⊆ filled_of U ∧
    ∀ u ∈ filled_of U, ¬ isGridBdryVert m u) ∧
  (let M_top := comps.filter
     (fun U => decide (∀ U' ∈ comps, U' ≠ U → ¬ (U ⊆ filled_of U')))
   let W_ext := Finset.univ \ (M_top.foldr (fun U acc => filled_of U ∪ acc) ∅)
   Disjoint W_ext Deep ∧
   (∀ i j : Fin M_top.length, i ≠ j →
     Disjoint (surf2Carrier N_D (tris_of (filled_of (M_top[i.val]'i.isLt))))
              (surf2Carrier N_D (tris_of (filled_of (M_top[j.val]'j.isLt))))) ∧
   (∀ U ∈ M_top,
     surf2Carrier N_D (tris_of (filled_of U)) ∩ surf2Carrier N_D (tris_of W_ext) =
       surf2BdryCarrier N_D (tris_of (filled_of U))) ∧
   surf2BdryCarrier N_D (tris_of Finset.univ) ⊆ surf2Carrier N_D (tris_of W_ext) ∧
   S_sq = surf2Carrier N_D (tris_of W_ext) ∪
     ⋃ U ∈ M_top, surf2Carrier N_D (tris_of (filled_of U))) ∧
  (∀ U ∈ comps,
    let hs := holes_of U
    IsCombDisk2 N_D (tris_of (filled_of U)) ∧
    IsBdryCycleWalk2 N_D (tris_of (filled_of U)) (cyc_of (filled_of U)) ∧
    surf2BdryCarrier N_D (tris_of (filled_of U)) ⊆
      surf2Carrier N_D (tris_of U) ∩ surf2Carrier N_D (tris_of (Finset.univ \ Deep)) ∧
    hs.Nodup ∧
    (∀ i j : Fin hs.length, i ≠ j →
      Disjoint (surf2Carrier N_D (tris_of (hs[i.val]'i.isLt)))
               (surf2Carrier N_D (tris_of (hs[j.val]'j.isLt)))) ∧
    surf2Carrier N_D (tris_of (filled_of U)) =
      surf2Carrier N_D (tris_of U) ∪ ⋃ H ∈ hs, surf2Carrier N_D (tris_of H) ∧
    (∀ H ∈ hs,
      let M_H := comps.filter (fun U' =>
        decide (U' ⊆ H ∧ ∀ U'' ∈ comps, U'' ⊆ H → U'' ≠ U' → ¬ (U' ⊆ filled_of U'')))
      let W_H := H \ (M_H.foldr (fun U' acc => filled_of U' ∪ acc) ∅)
      IsCombDisk2 N_D (tris_of H) ∧
      IsBdryCycleWalk2 N_D (tris_of H) (cyc_of H) ∧
      surf2Carrier N_D (tris_of U) ∩ surf2Carrier N_D (tris_of H) =
        surf2BdryCarrier N_D (tris_of H) ∧
      Disjoint (surf2Carrier N_D (tris_of H))
        (surf2BdryCarrier N_D (tris_of (filled_of U))) ∧
      (∀ U' ∈ M_H, (filled_of U').card < (filled_of U).card) ∧
      Disjoint W_H Deep ∧
      (∀ i j : Fin M_H.length, i ≠ j →
        Disjoint (surf2Carrier N_D (tris_of (filled_of (M_H[i.val]'i.isLt))))
                 (surf2Carrier N_D (tris_of (filled_of (M_H[j.val]'j.isLt))))) ∧
      (∀ U' ∈ M_H,
        surf2Carrier N_D (tris_of (filled_of U')) ∩ surf2Carrier N_D (tris_of W_H) =
          surf2BdryCarrier N_D (tris_of (filled_of U'))) ∧
      surf2BdryCarrier N_D (tris_of H) ⊆ surf2Carrier N_D (tris_of W_H) ∧
      surf2Carrier N_D (tris_of H) = surf2Carrier N_D (tris_of W_H) ∪
        ⋃ U' ∈ M_H, surf2Carrier N_D (tris_of (filled_of U'))) ∧
    IsCompact (surf2Carrier N_D (tris_int_of U)) ∧
    IsCompact (surf2Carrier N_D (tris_col_of U)) ∧
    surf2Carrier N_D (tris_of U) =
      surf2Carrier N_D (tris_int_of U) ∪ surf2Carrier N_D (tris_col_of U) ∧
    ContinuousOn (lam_bdry U) (surf2Carrier N_D (tris_of U)) ∧
    (∀ w ∈ surf2Carrier N_D (tris_of U), lam_bdry U w ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ w ∈ surf2Carrier N_D (tris_int_of U), lam_bdry U w = 0) ∧
    (∀ w ∈ surf2BdryCarrier N_D (tris_of (filled_of U)), lam_bdry U w = 1) ∧
    (∀ H ∈ hs, ∀ w ∈ surf2BdryCarrier N_D (tris_of H), lam_bdry U w = 1) ∧
    (∀ w ∈ surf2Carrier N_D (tris_col_of U),
      ∃ u₀ : GridVert m, u₀ ∉ Deep ∧
        |(geom_D w).1 - (gridVertNom2D m u₀).1| ≤ 1 / (m : ℝ) ∧
        |(geom_D w).2 - (gridVertNom2D m u₀).2| ≤ 1 / (m : ℝ)))


def FC1SCSafePlusChartSpec (W₁₁ : ZHCombMan3)
    (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
    (K₁ : ZHCombMan3)
    (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
    (X₀₁ : Finset (Fin K₁.n))
    (σ₁ : Fin K₁.n → ℤ)
    (M_split : ZHCombMan3)
    (π_split : (Fin M_split.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ))
    (emb_neg emb_pos : Fin K₁.n → Fin M_split.n)
    (C_star : Finset (Fin K₁.n))
    (ε_star : ℤ)
    (α₁ η_col : ℝ)
    (E_plus : R3 → (Fin M_split.n → ℝ))
    (E_safe : R3 → (Fin K₁.n → ℝ))
    (cells_E : List PolyCell3)
    (t_of_cell : PolyCell3 → (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n)) : Prop :=
  let S_all := surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁)
  let S_Cstar := surf2Carrier K₁.n ((fc1SurfTris K₁ X₀₁).filter (fun f => decide (f ⊆ C_star)))
  let emb_opp : Fin K₁.n → Fin M_split.n := if ε_star = 1 then emb_neg else emb_pos
  let tris_side := (fc1SurfTris K₁ X₀₁).map
    (fun f => f.image (if ε_star = 1 then emb_pos else emb_neg))
  let S_side_all := surf2Carrier M_split.n tris_side
  C_star ∈ fc1SurfComps K₁ X₀₁ ∧
  (ε_star = -1 ∨ ε_star = 1) ∧
  3 / 8 < α₁ ∧ α₁ < 1 / 2 ∧
  η_col ∈ Set.Ioo (0 : ℝ) (1 / 4) ∧
  (∀ q ∈ closedCube3 1, E_safe q = π_split (E_plus q)) ∧
  ContinuousOn E_plus (closedCube3 1) ∧
  Set.InjOn E_plus (closedCube3 1) ∧
  E_plus '' closedCube3 1 ⊆ M_split.carrier ∧
  (∀ q ∈ closedCube3 1, E_plus q ∈ M_split.bdryCarrier ↔ max (|q 0|) (|q 1|) = 1) ∧
  (∀ q ∈ closedCube3 1, max (|q 0|) (|q 1|) = 1 → E_plus q ∈ S_side_all) ∧
  (∀ q ∈ closedCube3 1, (∑ x ∈ X₀₁, E_plus q (emb_opp x)) ≤ 1 - 4 * η_col) ∧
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
    (∃ A_H : R3 →ᵃ[ℝ] (Fin K₁.n → ℝ), Set.EqOn E_safe A_H (polyCellSet H)) ∧
    (∃ t'_H ∈ M_split.tets,
      E_plus '' polyCellSet H ⊆ zhSimplexCarrier M_split.n (zhTetFinset t'_H) ∧
      ∃ A'_H : R3 →ᵃ[ℝ] (Fin M_split.n → ℝ), Set.EqOn E_plus A'_H (polyCellSet H))) ∧
  (∀ q ∈ closedCube3 1, E_safe q ∈ S_all ↔ max (|q 0|) (|q 1|) = 1) ∧
  (∀ q ∈ closedCube3 1, max (|q 0|) (|q 1|) = 1 → E_safe q ∈ S_Cstar) ∧
  ¬ IsZHNullhomotopicLoopIn S_Cstar (fun s => E_safe (zhSqRim s)) ∧
  (∀ q ∈ closedCube3 1, max (|q 0|) (|q 1|) < 1 →
    1 - 2 * η_col ≤ fc1sMu K₁ X₀₁ (E_safe q) →
    ∀ t ∈ K₁.tets, (zhTetFinset t ∩ X₀₁).Nonempty →
      E_safe q ∈ zhSimplexCarrier K₁.n (zhTetFinset t) →
      ∀ v ∈ zhTetFinset t \ X₀₁, σ₁ v = ε_star)

open Classical in
noncomputable def fc1saCellInvAff {n : ℕ}
    (E_safe : R3 → (Fin n → ℝ))
    (t_H : Fin n × Fin n × Fin n × Fin n)
    (H : PolyCell3) : (Fin n → ℝ) →ᵃ[ℝ] R3 :=
  let π_t : (Fin n → ℝ) →ₗ[ℝ] R3 :=
    { toFun := fun w => BraidClosure.mkR3 (w t_H.2.1) (w t_H.2.2.1) (w t_H.2.2.2)
      map_add' := fun x y => by
        ext i; fin_cases i <;> simp [BraidClosure.mkR3, PiLp.add_apply]
      map_smul' := fun r x => by
        ext i; fin_cases i <;> simp [BraidClosure.mkR3, PiLp.smul_apply, smul_eq_mul] }
  if hEx : ∃ A_H : R3 →ᵃ[ℝ] (Fin n → ℝ),
      Set.EqOn E_safe A_H (polyCellSet H) ∧ Function.Injective (π_t.comp A_H.linear) then
    let A_H := Classical.choose hEx
    let hSpec := Classical.choose_spec hEx
    let eL : R3 ≃ₗ[ℝ] R3 := LinearEquiv.ofInjectiveEndo (π_t.comp A_H.linear) hSpec.2
    let C_H : R3 →ᵃ[ℝ] R3 :=
      eL.symm.toLinearMap.toAffineMap +
        AffineMap.const ℝ R3 (- eL.symm (π_t (A_H 0)))
    C_H.comp π_t.toAffineMap
  else
    AffineMap.const ℝ (Fin n → ℝ) 0


noncomputable def fc1saHandleFuncs {n : ℕ}
    (E_safe : R3 → (Fin n → ℝ))
    (cells_E : List PolyCell3)
    (t_of_cell : PolyCell3 → (Fin n × Fin n × Fin n × Fin n)) :
    List (Fin n → ℝ) :=
  let slicePlanes : List (R3 × ℝ) :=
    [(BraidClosure.mkR3 1 0 0, -1), (BraidClosure.mkR3 1 0 0, 0), (BraidClosure.mkR3 1 0 0, 1),
     (BraidClosure.mkR3 0 1 0, -1), (BraidClosure.mkR3 0 1 0, 0), (BraidClosure.mkR3 0 1 0, 1),
     (BraidClosure.mkR3 0 0 1, -1), (BraidClosure.mkR3 0 0 1, -(3 / 4)),
     (BraidClosure.mkR3 0 0 1, -(1 / 2)), (BraidClosure.mkR3 0 0 1, 0),
     (BraidClosure.mkR3 0 0 1, 1 / 2), (BraidClosure.mkR3 0 0 1, 3 / 4),
     (BraidClosure.mkR3 0 0 1, 1)]
  cells_E.flatMap (fun H =>
    let B_H := fc1saCellInvAff E_safe (t_of_cell H) H
    (H ++ slicePlanes).map (fun p => fun j : Fin n =>
      inner ℝ p.1 (B_H (Pi.single j 1)) - p.2))


open Classical in
noncomputable def fc1saAmbSign (K₁ : ZHCombMan3) (X₀₁ : Finset (Fin K₁.n))
    (σ₁ : Fin K₁.n → ℤ) (η_col : ℝ) (w : Fin K₁.n → ℝ) : ℤ :=
  if 1 - 2 * η_col < fc1sMu K₁ X₀₁ w ∧
     ∃ t ∈ K₁.tets, w ∈ zhSimplexCarrier K₁.n (zhTetFinset t) ∧
       ∀ u ∈ zhTetFinset t \ X₀₁, σ₁ u = -1 then -1 else 1


open Classical in
noncomputable def fc1saX0Ref (K₁ : ZHCombMan3) (X₀₁ : Finset (Fin K₁.n))
    (K' : ZHCombMan3) (ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ)) :
    Finset (Fin K'.n) :=
  Finset.univ.filter (fun v =>
    ι_ref (Pi.single v 1) ∈ surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁))


open Classical in
noncomputable def fc1saSigmaRef (K₁ : ZHCombMan3) (X₀₁ : Finset (Fin K₁.n))
    (σ₁ : Fin K₁.n → ℤ) (ε_star : ℤ) (η_col : ℝ) (E_safe : R3 → (Fin K₁.n → ℝ))
    (K' : ZHCombMan3) (ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ))
    (v : Fin K'.n) : ℤ :=
  let w := ι_ref (Pi.single v 1)
  if w ∈ surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁) then 0
  else if w ∈ E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) < 1 ∧ |q 2| < 3 / 4} then
    ε_star
  else
    fc1saAmbSign K₁ X₀₁ σ₁ η_col w


open Classical in
noncomputable def fc1saX0Prime (K₁ : ZHCombMan3) (X₀₁ : Finset (Fin K₁.n))
    (E_safe : R3 → (Fin K₁.n → ℝ))
    (K' : ZHCombMan3) (ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ)) :
    Finset (Fin K'.n) :=
  Finset.univ.filter (fun v =>
    let w := ι_ref (Pi.single v 1)
    (w ∈ surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁) ∧
     w ∉ E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 1 ∧ |q 2| < 1 / 2}) ∨
    w ∈ E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ (q 2 = -(1 / 2 : ℝ) ∨ q 2 = (1 / 2 : ℝ))})


open Classical in
noncomputable def fc1saSigmaPrime (K₁ : ZHCombMan3) (X₀₁ : Finset (Fin K₁.n))
    (σ₁ : Fin K₁.n → ℤ) (ε_star : ℤ) (η_col : ℝ) (E_safe : R3 → (Fin K₁.n → ℝ))
    (K' : ZHCombMan3) (ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ))
    (v : Fin K'.n) : ℤ :=
  let w := ι_ref (Pi.single v 1)
  if v ∈ fc1saX0Prime K₁ X₀₁ E_safe K' ι_ref then 0
  else if w ∈ E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ |q 2| < 1 / 2} then -ε_star
  else if w ∈ E_safe '' {q : R3 | q ∈ closedCube3 1 ∧
      max (|q 0|) (|q 1|) < 1 ∧ 1 / 2 < |q 2| ∧ |q 2| < 3 / 4} then ε_star
  else fc1saAmbSign K₁ X₀₁ σ₁ η_col w


open Classical in
noncomputable def fc1saBeta {n : ℕ} (ε_star : ℤ) (E_safe : R3 → (Fin n → ℝ))
    (K' : ZHCombMan3) (ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (v : Fin K'.n) : ZMod 2 :=
  let w := ι_ref (Pi.single v 1)
  if ε_star = 1 then
    if w ∈ E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) < 1 ∧ |q 2| ≤ 1 / 2}
    then 1 else 0
  else
    if w ∈ E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ |q 2| < 1 / 2}
    then 1 else 0


open Classical in
def FC1SABdryPreservingArrSpec (W₁₁ : ZHCombMan3)
    (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
    (K₁ : ZHCombMan3)
    (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
    (_f_minus₁ : Finset (Fin K₁.n))
    (δ_mesh : ℝ)
    (ℒ_extra : List (Fin K₁.n → ℝ))
    (M_grid : ℕ)
    (ℒ : List (Fin K₁.n → ℝ))
    (K' : ZHCombMan3)
    (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
    (f_minus_K' : Finset (Fin K'.n))
    (ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ)) : Prop :=
  let V_bdry : Finset (Fin K₁.n) :=
    Finset.univ.filter (fun v => ∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ v ∈ f)
  let T_int : List (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) :=
    K₁.tets.filter (fun t => decide (Disjoint (zhTetFinset t) V_bdry))
  IsFC1iManifoldShell W₁₁ t₀ K' ι_K' f_minus_K' ∧
  1 ≤ M_grid ∧
  (∀ α ∈ zhRefCoordFuncs K₁.n M_grid, α ∈ ℒ) ∧
  (∀ α ∈ ℒ_extra, α ∈ ℒ) ∧
  (∀ w : Fin K'.n → ℝ, ι_K' w = ι₁ (ι_ref w)) ∧
  Set.InjOn ι_ref K'.carrier ∧
  ι_ref '' K'.carrier = K₁.carrier ∧
  ι_ref '' K'.bdryCarrier = K₁.bdryCarrier ∧
  (∀ f' : Finset (Fin K'.n),
    K'.isBdryFace f' ↔
      ∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧
        ι_ref '' zhSimplexCarrier K'.n f' = zhSimplexCarrier K₁.n f) ∧
  (∀ v' : Fin K'.n,
    (∃ f' : Finset (Fin K'.n), K'.isBdryFace f' ∧ v' ∈ f') ↔
      ∃ b ∈ V_bdry, ι_ref (Pi.single v' 1) = Pi.single b 1) ∧
  (∀ t' ∈ K'.tets,
    ∃ t ∈ K₁.tets,
      ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t') ⊆ zhSimplexCarrier K₁.n (zhTetFinset t)) ∧
  (∀ t ∈ T_int,
    HasCubeGridPlanes (zhRefTetPlanes M_grid ℒ t) 2 (2 * M_grid) ∧
    ∃ emb_t : Fin (zhRefTetComb M_grid ℒ t).n → Fin K'.n,
      Function.Injective emb_t ∧
      (∀ v : Fin (zhRefTetComb M_grid ℒ t).n,
        ι_ref (Pi.single (emb_t v) 1) =
          zhStdTetEmbed K₁.n t ((zhRefTetComb M_grid ℒ t).pos v)) ∧
      (∀ s_loc ∈ (zhRefTetComb M_grid ℒ t).tets,
        zhRefMapTet4 emb_t s_loc ∈ K'.tets ∧
        ∀ u ∈ zhTetFinset (zhRefMapTet4 emb_t s_loc),
        ∀ v ∈ zhTetFinset (zhRefMapTet4 emb_t s_loc),
          dist (ι_ref (Pi.single u 1)) (ι_ref (Pi.single v 1)) < δ_mesh) ∧
      (∀ t' ∈ K'.tets,
        (ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t') ∩
          zhStdTetEmbed K₁.n t '' wtOpenTet3).Nonempty →
        ∃ s_loc ∈ (zhRefTetComb M_grid ℒ t).tets, t' = zhRefMapTet4 emb_t s_loc)) ∧
  (∀ t' ∈ K'.tets,
    ¬ (ι_K' '' zhSimplexCarrier K'.n (zhTetFinset t') ⊆
        zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (11 / 32)) →
    (∀ u ∈ zhTetFinset t', ∀ v ∈ zhTetFinset t',
      dist (ι_ref (Pi.single u 1)) (ι_ref (Pi.single v 1)) < δ_mesh) ∧
    ∃ t ∈ T_int, ∃ emb_t : Fin (zhRefTetComb M_grid ℒ t).n → Fin K'.n,
      Function.Injective emb_t ∧
      (∀ v : Fin (zhRefTetComb M_grid ℒ t).n,
        ι_ref (Pi.single (emb_t v) 1) =
          zhStdTetEmbed K₁.n t ((zhRefTetComb M_grid ℒ t).pos v)) ∧
      ∃ s_loc ∈ (zhRefTetComb M_grid ℒ t).tets, t' = zhRefMapTet4 emb_t s_loc) ∧
  (∀ (u_old v_old : Fin K₁.n),
    (∃ t ∈ K₁.tets, ({u_old, v_old} : Finset (Fin K₁.n)) ⊆ zhTetFinset t) →
    ∃ ch : List (Fin K'.n),
      1 ≤ ch.length ∧
      ch.Nodup ∧
      (∀ h0 : 0 < ch.length, ι_ref (Pi.single (ch[0]'h0) 1) = Pi.single u_old 1) ∧
      (∀ hL : ch.length - 1 < ch.length,
        ι_ref (Pi.single (ch[ch.length - 1]'hL) 1) = Pi.single v_old 1) ∧
      (∀ m : ℕ, ∀ hm : m + 1 < ch.length,
        let a := ch[m]'(Nat.lt_of_succ_lt hm)
        let b := ch[m + 1]'hm
        (∃ t' ∈ K'.tets, ({a, b} : Finset (Fin K'.n)) ⊆ zhTetFinset t') ∧
        ∃ θ₀ θ₁ : ℝ, 0 ≤ θ₀ ∧ θ₀ < θ₁ ∧ θ₁ ≤ 1 ∧
          ι_ref (Pi.single a 1) = (1 - θ₀) • Pi.single u_old 1 + θ₀ • Pi.single v_old 1 ∧
          ι_ref (Pi.single b 1) = (1 - θ₁) • Pi.single u_old 1 + θ₁ • Pi.single v_old 1))


open Classical in
def FC1SASurgeryCoreSpec (W₁₁ : ZHCombMan3)
    (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
    (K₁ : ZHCombMan3)
    (X₀₁ : Finset (Fin K₁.n))
    (σ₁ : Fin K₁.n → ℤ)
    (ε_star : ℤ)
    (η_col : ℝ)
    (E_safe : R3 → (Fin K₁.n → ℝ))
    (K' : ZHCombMan3)
    (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
    (ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ)) : Prop :=
  let S_all := surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁)
  let A_open := E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 1 ∧ |q 2| < 1 / 2}
  let D_neg := E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ q 2 = -(1 / 2 : ℝ)}
  let D_pos := E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ q 2 = (1 / 2 : ℝ)}
  let K_neck := E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ |q 2| ≤ 1 / 2}
  let N_flip := E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ |q 2| < 1 / 2}
  let U_34 := E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ |q 2| < 3 / 4}
  let X₀_ref := fc1saX0Ref K₁ X₀₁ K' ι_ref
  let X₀' := fc1saX0Prime K₁ X₀₁ E_safe K' ι_ref
  let σ_side' := fc1saSigmaPrime K₁ X₀₁ σ₁ ε_star η_col E_safe K' ι_ref
  IsClosedCombSurf2 K'.n (fc1SurfTris K' X₀') ∧
  surf2Verts K'.n (fc1SurfTris K' X₀') = X₀' ∧
  (∀ t' ∈ K'.tets, ¬ (zhTetFinset t' ⊆ X₀')) ∧
  (∀ e : Finset (Fin K'.n), e.card = 2 → e ⊆ X₀' →
    (∃ t' ∈ K'.tets, e ⊆ zhTetFinset t') → e ∈ surf2Edges K'.n (fc1SurfTris K' X₀')) ∧
  (∀ t' ∈ K'.tets, (zhTetFinset t' ∩ X₀').Nonempty →
    Disjoint (ι_K' '' zhSimplexCarrier K'.n (zhTetFinset t'))
      (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (3 / 8)) ∧
    ∀ v ∈ zhTetFinset t', ∀ f : Finset (Fin K'.n), K'.isBdryFace f → v ∉ f) ∧
  (∀ v : Fin K'.n, σ_side' v = 0 ↔ v ∈ X₀') ∧
  (∀ t' ∈ K'.tets, (zhTetFinset t' ∩ X₀').Nonempty →
    ∀ v ∈ zhTetFinset t', v ∉ X₀' → (σ_side' v = -1 ∨ σ_side' v = 1)) ∧
  (∀ t' ∈ K'.tets, (zhTetFinset t' ∩ X₀').Nonempty →
    ¬ ((∃ u ∈ zhTetFinset t', σ_side' u = -1) ∧ (∃ w ∈ zhTetFinset t', σ_side' w = 1))) ∧
  (∀ f' ∈ fc1SurfTris K' X₀',
    (∃ t_neg ∈ K'.tets, f' ⊆ zhTetFinset t_neg ∧
      ∀ u ∈ zhTetFinset t_neg \ f', σ_side' u = -1) ∧
    (∃ t_pos ∈ K'.tets, f' ⊆ zhTetFinset t_pos ∧
      ∀ u ∈ zhTetFinset t_pos \ f', σ_side' u = 1)) ∧
  IsClosedCombSurf2 K'.n (fc1SurfTris K' X₀_ref) ∧
  surf2Verts K'.n (fc1SurfTris K' X₀_ref) = X₀_ref ∧
  (∀ e : Finset (Fin K'.n), e.card = 2 → e ⊆ X₀_ref →
    (∃ t' ∈ K'.tets, e ⊆ zhTetFinset t') → e ∈ surf2Edges K'.n (fc1SurfTris K' X₀_ref)) ∧
  (∀ f' : Finset (Fin K'.n),
    f' ∈ fc1SurfTris K' X₀_ref ↔
      (f'.card = 3 ∧ (∃ t' ∈ K'.tets, f' ⊆ zhTetFinset t') ∧
       ι_ref '' zhSimplexCarrier K'.n f' ⊆ S_all)) ∧
  ι_ref '' surf2Carrier K'.n (fc1SurfTris K' X₀_ref) = S_all ∧
  (∀ f' : Finset (Fin K'.n),
    f' ∈ fc1SurfTris K' X₀' ↔
      (f'.card = 3 ∧ (∃ t' ∈ K'.tets, f' ⊆ zhTetFinset t') ∧
       (ι_ref '' zhSimplexCarrier K'.n f' ⊆ S_all \ A_open ∨
        ι_ref '' zhSimplexCarrier K'.n f' ⊆ D_neg ∨
        ι_ref '' zhSimplexCarrier K'.n f' ⊆ D_pos))) ∧
  (∀ e' ∈ surf2Edges K'.n (fc1SurfTris K' X₀'),
    ι_ref '' zhSimplexCarrier K'.n e' ⊆ S_all \ A_open ∨
    ι_ref '' zhSimplexCarrier K'.n e' ⊆ D_neg ∨
    ι_ref '' zhSimplexCarrier K'.n e' ⊆ D_pos) ∧
  (∀ f' ∈ fc1SurfTris K' X₀_ref,
    ι_ref '' zhSimplexCarrier K'.n f' ⊆ S_all \ A_open ∨
    ι_ref '' zhSimplexCarrier K'.n f' ⊆
      E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 1 ∧ |q 2| ≤ 1 / 2 ∧ q 0 ≤ 0} ∨
    ι_ref '' zhSimplexCarrier K'.n f' ⊆
      E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 1 ∧ |q 2| ≤ 1 / 2 ∧ 0 ≤ q 0}) ∧
  (∀ t' ∈ K'.tets, ∀ u ∈ zhTetFinset t', ∀ v ∈ zhTetFinset t',
    let w_u := ι_ref (Pi.single u 1)
    let w_v := ι_ref (Pi.single v 1)
    (u ∈ X₀_ref → 1 - η_col < fc1sMu K₁ X₀₁ w_v) ∧
    (w_u ∈ K_neck →
      w_v ∈ U_34 ∨ w_v ∈ S_all ∨
      (w_v ∉ S_all ∧ 1 - η_col < fc1sMu K₁ X₀₁ w_v ∧
        fc1saAmbSign K₁ X₀₁ σ₁ η_col w_v = -ε_star)) ∧
    (w_u ∈ N_flip → w_v ∈ U_34 ∪ S_all → w_v ∈ K_neck) ∧
    (w_u ∈ E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) < 1 ∧ |q 2| ≤ 1 / 2} →
      w_v ∈ U_34))

def IsFC1tTetNormalTri {n₀ m : ℕ} (e_fn : Fin m → Fin n₀ × Fin n₀)
    (t : Fin n₀ × Fin n₀ × Fin n₀ × Fin n₀) (f : Finset (Fin (n₀ + m))) : Prop :=
  let J_t := Finset.univ.filter (fun j : Fin m => fc1tPairFinset (e_fn j) ⊆ zhTetFinset t)
  f.card = 3 ∧
  f ⊆ J_t.image (fc1tMidVert n₀) ∧
  ∀ j_min ∈ J_t, (∀ j' ∈ J_t, j_min ≤ j') →
    ∀ j_opp ∈ J_t,
      fc1tPairFinset (e_fn j_opp) = zhTetFinset t \ fc1tPairFinset (e_fn j_min) →
      ({fc1tMidVert n₀ j_min, fc1tMidVert n₀ j_opp} : Finset (Fin (n₀ + m))) ⊆ f

open Classical in
noncomputable def zhwtpNonzeroNormal (u v : R3) : R3 :=
  let c := crossR3 u v
  if c ≠ 0 then c
  else if u 0 ≠ 0 ∨ u 1 ≠ 0 then BraidClosure.mkR3 (-u 1) (u 0) 0
  else if u 2 ≠ 0 then BraidClosure.mkR3 1 0 0
  else if v 0 ≠ 0 ∨ v 1 ≠ 0 then BraidClosure.mkR3 (-v 1) (v 0) 0
  else BraidClosure.mkR3 1 0 0


def zhwtpRot3 (m i : Fin 3) : Fin 3 :=
  ⟨(i.val + m.val) % 3, Nat.mod_lt _ (by decide)⟩


noncomputable def zhwtpWideMu (u : R3) (i : Fin 3) : ℝ :=
  if i.val = 0 then 2 / 3 - (u 0 + u 1) / 2
  else if i.val = 1 then 1 / 6 + u 0 / 2
  else 1 / 6 + u 1 / 2


open Classical in
noncomputable def zhwtpTet0WeightP (m_rot j_0 : Fin 3) (u : R3) (i : Fin 3) : ℝ :=
  let ε : ℝ := 1 / 32
  if u 2 ≤ 1 then
    let t := u 2
    (1 - ε * t) * ((1 - t) * zhwtpWideMu u (zhwtpRot3 m_rot i) + t * zhwtpWideMu u i)
  else
    let t := u 2 - 1
    if i = j_0 then (1 - t) * (1 - ε) * zhwtpWideMu u j_0
    else (1 - (1 - t) * ε) * zhwtpWideMu u i


open Classical in
noncomputable def zhwtpTet0WeightD (j_0 : Fin 3) (u : R3) : ℝ :=
  let ε : ℝ := 1 / 32
  if u 2 ≤ 1 then
    ε * u 2
  else
    let t := u 2 - 1
    t * zhwtpWideMu u j_0 + (1 - t) * ε


noncomputable def zhwtpTet0Fwd {n : ℕ} (v_plus : Fin 3 → Fin n) (m_rot j_0 : Fin 3) (d_0 : Fin n)
    (u : R3) : Fin n → ℝ :=
  let p_0 : Fin 3 → Fin n := fun i => v_plus (zhwtpRot3 m_rot i)
  (zhwtpTet0WeightP m_rot j_0 u 0) • Pi.single (p_0 0) 1 +
  (zhwtpTet0WeightP m_rot j_0 u 1) • Pi.single (p_0 1) 1 +
  (zhwtpTet0WeightP m_rot j_0 u 2) • Pi.single (p_0 2) 1 +
  (zhwtpTet0WeightD j_0 u) • Pi.single d_0 1


noncomputable def zhwtpTet0InvA {n : ℕ} (v_plus : Fin 3 → Fin n) (m_rot : Fin 3) (d_0 : Fin n)
    (w : Fin n → ℝ) : R3 :=
  let p_0 : Fin 3 → Fin n := fun i => v_plus (zhwtpRot3 m_rot i)
  let ε : ℝ := 1 / 32
  let t : ℝ := w d_0 / ε
  let scale : ℝ := 1 - w d_0
  let rhs : Fin 3 → ℝ := fun i => w (p_0 i) / scale
  let denom : ℝ := t ^ 3 + (1 - t) ^ 3
  let μ : Fin 3 → ℝ := fun i =>
    (t ^ 2 * rhs i - t * (1 - t) * rhs (zhwtpRot3 m_rot i) +
      (1 - t) ^ 2 * rhs (zhwtpRot3 m_rot (zhwtpRot3 m_rot i))) / denom
  BraidClosure.mkR3 (2 * (μ 1 - 1 / 6)) (2 * (μ 2 - 1 / 6)) t


noncomputable def zhwtpTet0InvB {n : ℕ} (v_plus : Fin 3 → Fin n) (m_rot j_0 : Fin 3) (d_0 : Fin n)
    (w : Fin n → ℝ) : R3 :=
  let p_0 : Fin 3 → Fin n := fun i => v_plus (zhwtpRot3 m_rot i)
  let c_0 : Fin n := p_0 j_0
  let ε : ℝ := 1 / 32
  let A : ℝ := w c_0 / (1 - ε)
  let S : ℝ := w d_0 + A
  let D : ℝ := Real.sqrt (S ^ 2 - 4 * ε * A)
  let lam_c : ℝ := (S + D) / 2
  let t : ℝ := 1 - A / lam_c
  let fac : ℝ := 1 - ε * (1 - t)
  let μ : Fin 3 → ℝ := fun i => if i = j_0 then lam_c else w (p_0 i) / fac
  BraidClosure.mkR3 (2 * (μ 1 - 1 / 6)) (2 * (μ 2 - 1 / 6)) (1 + t)


open Classical in
noncomputable def zhwtpTet0Inv {n : ℕ} (v_plus : Fin 3 → Fin n) (m_rot j_0 : Fin 3) (d_0 : Fin n)
    (w : Fin n → ℝ) : R3 :=
  if w d_0 ≤ (1 / 32 : ℝ) then zhwtpTet0InvA v_plus m_rot d_0 w
  else zhwtpTet0InvB v_plus m_rot j_0 d_0 w


def zhwtpDualChainTubeData (M : ZHCombMan3)
    (f_plus f_minus : Finset (Fin M.n))
    (v_plus v_minus : Fin 3 → Fin M.n)
    (k : ℕ) (b_flip : Bool) (m_rot : Fin 3)
    (t_seq : Fin (k + 1) → Fin M.n × Fin M.n × Fin M.n × Fin M.n)
    (p_ord : Fin (k + 2) → Fin 3 → Fin M.n)
    (j_piv : Fin (k + 1) → Fin 3) : Prop :=
  1 ≤ k ∧
  Function.Injective t_seq ∧
  (∀ r : Fin (k + 1), t_seq r ∈ M.tets) ∧
  (∀ s : Fin (k + 2), Function.Injective (p_ord s)) ∧
  (∀ i : Fin 3, p_ord 0 i = v_plus (zhwtpRot3 m_rot i)) ∧
  Finset.univ.image (p_ord 0) = f_plus ∧
  p_ord (Fin.last (k + 1)) 0 = v_minus 0 ∧
  p_ord (Fin.last (k + 1)) 1 = v_minus (if b_flip then 2 else 1) ∧
  p_ord (Fin.last (k + 1)) 2 = v_minus (if b_flip then 1 else 2) ∧
  Finset.univ.image (p_ord (Fin.last (k + 1))) = f_minus ∧
  (∀ r : Fin (k + 1),
    p_ord r.succ (j_piv r) ∉ Finset.univ.image (p_ord r.castSucc) ∧
    (∀ i : Fin 3, i ≠ j_piv r → p_ord r.succ i = p_ord r.castSucc i) ∧
    zhTetFinset (t_seq r) =
      insert (p_ord r.succ (j_piv r)) (Finset.univ.image (p_ord r.castSucc))) ∧
  (∀ s : Fin (k + 2), 0 < s.val → s.val < k + 1 →
    ¬ M.isBdryFace (Finset.univ.image (p_ord s))) ∧
  (∀ (a : Fin (k + 1)) (w : Fin M.n → ℝ) (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n),
    t ∈ M.tets →
    w ∈ zhSimplexCarrier M.n (zhTetFinset (t_seq a)) →
    (∀ i : Fin 3, i ≠ j_piv a → 0 < w (p_ord a.castSucc i)) →
    0 < w (p_ord a.castSucc (j_piv a)) + w (p_ord a.succ (j_piv a)) →
    w ∈ zhSimplexCarrier M.n (zhTetFinset t) →
    t = t_seq a ∨
    (∃ a_prev : Fin (k + 1), a_prev.val + 1 = a.val ∧ t = t_seq a_prev ∧
      w (p_ord a.succ (j_piv a)) = 0 ∧
      w ∈ zhSimplexCarrier M.n (Finset.univ.image (p_ord a.castSucc))) ∨
    (∃ a_next : Fin (k + 1), a.val + 1 = a_next.val ∧ t = t_seq a_next ∧
      w (p_ord a.castSucc (j_piv a)) = 0 ∧
      w ∈ zhSimplexCarrier M.n (Finset.univ.image (p_ord a.succ))))


def zhwtpTet0TwistBendSpec (n : ℕ) (v_plus : Fin 3 → Fin n)
    (m_rot j_0 : Fin 3) (d_0 : Fin n)
    (Φ_0 : R3 → (Fin n → ℝ)) (Ψ_0 : (Fin n → ℝ) → R3) : Prop :=
  let p_0 : Fin 3 → Fin n := fun i => v_plus (zhwtpRot3 m_rot i)
  let p_1 : Fin 3 → Fin n := fun i => if i = j_0 then d_0 else p_0 i
  let c_0 : Fin n := p_0 j_0
  let tet0Set : Finset (Fin n) := insert d_0 (Finset.univ.image p_0)
  let K_0 : Set (Fin n → ℝ) :=
    {w ∈ zhSimplexCarrier n tet0Set |
      (∀ i : Fin 3, i ≠ j_0 → (1 / 16 : ℝ) ≤ w (p_0 i)) ∧
      (1 / 16 : ℝ) ≤ w c_0 + w d_0}
  let D_0 : Set R3 :=
    {u : R3 | -(1 / 12 : ℝ) ≤ u 0 ∧ -(1 / 12 : ℝ) ≤ u 1 ∧
      u 0 + u 1 ≤ 13 / 12 ∧ 0 ≤ u 2 ∧ u 2 ≤ 2}
  Continuous Φ_0 ∧
  ContinuousOn Ψ_0 K_0 ∧
  (∀ u ∈ D_0,
    Φ_0 u ∈ K_0 ∧
    (∀ i : Fin 3, i ≠ j_0 → (1 / 16 : ℝ) < Φ_0 u (p_0 i)) ∧
    (1 / 16 : ℝ) < Φ_0 u c_0 + Φ_0 u d_0 ∧
    Ψ_0 (Φ_0 u) = u ∧
    ((∀ v ∈ tet0Set, 0 < Φ_0 u v) ↔ (0 < u 2 ∧ u 2 < 2)) ∧
    (u 2 = 0 →
      Φ_0 u = (zhwtpWideMu u 0) • Pi.single (v_plus 0) 1 +
              (zhwtpWideMu u 1) • Pi.single (v_plus 1) 1 +
              (zhwtpWideMu u 2) • Pi.single (v_plus 2) 1) ∧
    (u 2 = 2 →
      Φ_0 u = (zhwtpWideMu u 0) • Pi.single (p_1 0) 1 +
              (zhwtpWideMu u 1) • Pi.single (p_1 1) 1 +
              (zhwtpWideMu u 2) • Pi.single (p_1 2) 1)) ∧
  (∀ w ∈ K_0,
    0 ≤ (Ψ_0 w) 2 ∧ (Ψ_0 w) 2 ≤ 2 ∧
    Φ_0 (Ψ_0 w) = w ∧
    (w c_0 = 0 →
      Ψ_0 w = BraidClosure.mkR3 (2 * (w (p_1 1) - 1 / 6)) (2 * (w (p_1 2) - 1 / 6)) 2))

def kstbSwapZ3 (k : Fin 3) (q : PKSTZ3) : PKSTZ3 :=
  match k.val with
  | 0 => (q.2.2, q.2.1, q.1)
  | 1 => (q.1, q.2.2, q.2.1)
  | _ => q


def kstbProj2D (qa q : PKSTZ3) : ℤ × ℤ :=
  let k : Fin 3 := if qa.1 ≠ 0 then 0 else if qa.2.1 ≠ 0 then 1 else 2
  let e := kstbSwapZ3 k (-qa.1, -qa.2.1, -qa.2.2)
  let y := kstbSwapZ3 k q
  (y.1 - e.1 * e.2.2 * y.2.2, y.2.1 - e.2.1 * e.2.2 * y.2.2)


def kstbTetZList (qt : PKSTZ3 × PKSTZ3 × PKSTZ3 × PKSTZ3) : List PKSTZ3 :=
  [qt.1, qt.2.1, qt.2.2.1, qt.2.2.2]


def kstbStar24List : List (PKSTZ3 × Fin 6) :=
  ([(-1 : ℤ), 0].flatMap fun d₀ =>
   [(-1 : ℤ), 0].flatMap fun d₁ =>
   [(-1 : ℤ), 0].flatMap fun d₂ =>
   (List.finRange 6).map fun k => ((d₀, d₁, d₂), k)).filter
    (fun dk => (kstbTetZList (pkstKuhnTet dk.1 dk.2)).contains (0, 0, 0))


def kstbFan4Pairs : List ((ℤ × ℤ) × (ℤ × ℤ)) :=
  [((1, 0), (0, 1)), ((-1, 0), (0, 1)), ((-1, 0), (0, -1)), ((1, 0), (0, -1))]


def kstbFan6Pairs : List ((ℤ × ℤ) × (ℤ × ℤ)) :=
  [((1, 0), (1, 1)), ((0, 1), (1, 1)), ((-1, 0), (0, 1)),
   ((-1, -1), (-1, 0)), ((-1, -1), (0, -1)), ((1, 0), (0, -1))]


def kstbCheckFanBool (qa : PKSTZ3) (F : List ((ℤ × ℤ) × (ℤ × ℤ))) : Bool :=
  let wedges := kstbStar24List.filter
    (fun dk => (kstbTetZList (pkstKuhnTet dk.1 dk.2)).contains qa)
  F.all (fun P =>
    wedges.any (fun dk =>
      let vs := kstbTetZList (pkstKuhnTet dk.1 dk.2)
      vs.any (fun q₁ =>
        vs.any (fun q₂ =>
          (q₁ != (0, 0, 0)) && (q₁ != qa) && (q₂ != (0, 0, 0)) && (q₂ != qa) &&
          (q₁ != q₂) && (kstbProj2D qa q₁ == P.1) && (kstbProj2D qa q₂ == P.2))))) &&
  wedges.all (fun dk =>
    let vs := kstbTetZList (pkstKuhnTet dk.1 dk.2)
    vs.all (fun q₁ =>
      vs.all (fun q₂ =>
        !((q₁ != (0, 0, 0)) && (q₁ != qa) && (q₂ != (0, 0, 0)) && (q₂ != qa) && (q₁ != q₂)) ||
        (F.contains (kstbProj2D qa q₁, kstbProj2D qa q₂) ||
         F.contains (kstbProj2D qa q₂, kstbProj2D qa q₁)))))


def kstbWedgesOf (qa : PKSTZ3) : List (PKSTZ3 × Fin 6) :=
  kstbStar24List.filter (fun dk => (kstbTetZList (pkstKuhnTet dk.1 dk.2)).contains qa)


def kstbActiveQas : List PKSTZ3 :=
  (kstbStar24List.flatMap (fun dk => kstbTetZList (pkstKuhnTet dk.1 dk.2))).filter
    (fun qa => qa != (0, 0, 0))


def kstbCheckZeroBool : Bool :=
  kstbActiveQas.all (fun qa => (kstbProj2D qa (0, 0, 0) == (0, 0)) && (kstbProj2D qa qa == (0, 0)))


def kstbCheckDetBool : Bool :=
  kstbActiveQas.all (fun qa =>
    (kstbWedgesOf qa).all (fun dk =>
      let vs := kstbTetZList (pkstKuhnTet dk.1 dk.2)
      vs.all (fun q₁ =>
        vs.all (fun q₂ =>
          !((q₁ != (0, 0, 0)) && (q₁ != qa) && (q₂ != (0, 0, 0)) && (q₂ != qa) && (q₁ != q₂)) ||
          (let det := (kstbProj2D qa q₁).1 * (kstbProj2D qa q₂).2 -
                      (kstbProj2D qa q₁).2 * (kstbProj2D qa q₂).1
           (det == 1) || (det == -1))))))


def kstbCheckInjBool : Bool :=
  kstbActiveQas.all (fun qa =>
    (kstbWedgesOf qa).all (fun dk₁ =>
      (kstbWedgesOf qa).all (fun dk₂ =>
        let vs₁ := kstbTetZList (pkstKuhnTet dk₁.1 dk₁.2)
        let vs₂ := kstbTetZList (pkstKuhnTet dk₂.1 dk₂.2)
        vs₁.all (fun q₁ =>
          vs₂.all (fun q₂ =>
            !((q₁ != (0, 0, 0)) && (q₁ != qa) && (q₂ != (0, 0, 0)) && (q₂ != qa) &&
              (kstbProj2D qa q₁ == kstbProj2D qa q₂)) ||
            (q₁ == q₂))))))


def kstbCheckFanDichBool : Bool :=
  kstbActiveQas.all (fun qa =>
    kstbCheckFanBool qa kstbFan4Pairs || kstbCheckFanBool qa kstbFan6Pairs)

noncomputable def fc1tpSymmSqPoly (L_a L_b : ℕ) : List (ℝ × ℝ) :=
  (List.range L_a).map (fun k => (-(1 / 2 : ℝ) + (k : ℝ) / (L_a : ℝ), -(1 / 2 : ℝ))) ++
  (List.range L_b).map (fun j => ((1 / 2 : ℝ), -(1 / 2 : ℝ) + (j : ℝ) / (L_b : ℝ))) ++
  (List.range L_a).map (fun k => ((1 / 2 : ℝ) - (k : ℝ) / (L_a : ℝ), (1 / 2 : ℝ))) ++
  (List.range L_b).map (fun j => (-(1 / 2 : ℝ), (1 / 2 : ℝ) - (j : ℝ) / (L_b : ℝ)))


noncomputable def fc1tpMidSubdivOnce
    (pTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) :
    List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
  pTris.flatMap (fun T =>
    let m01 : ℝ × ℝ := (1 / 2 : ℝ) • (T.1 + T.2.1)
    let m12 : ℝ × ℝ := (1 / 2 : ℝ) • (T.2.1 + T.2.2)
    let m20 : ℝ × ℝ := (1 / 2 : ℝ) • (T.2.2 + T.1)
    [(T.1, m01, m20), (m01, T.2.1, m12), (m20, m12, T.2.2), (m12, m20, m01)])


def fc1tpHalfFundSq : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | -(1 / 2 : ℝ) < p.1 ∧ p.1 ≤ 1 / 2 ∧ -(1 / 2 : ℝ) < p.2 ∧ p.2 ≤ 1 / 2}


def fc1tpHalfBdrySet (N_D : ℕ) (cyc_D : List (Fin N_D)) (L_a L_b : ℕ) :
    Set (Fin N_D → ℝ) :=
  {z : Fin N_D → ℝ |
    (∃ h_ne : L_a + L_b < cyc_D.length, z = Pi.single (cyc_D[L_a + L_b]'h_ne) 1) ∨
    (∃ (j : ℕ) (h0 : L_a + j < cyc_D.length) (h1 : L_a + j + 1 < cyc_D.length) (α : ℝ),
      j < L_b ∧ α ∈ Set.Icc (0 : ℝ) 1 ∧ ¬ (j = 0 ∧ α = 0) ∧ ¬ (j + 1 = L_b ∧ α = 1) ∧
      z = (1 - α) • Pi.single (cyc_D[L_a + j]'h0) 1 +
          α • Pi.single (cyc_D[L_a + j + 1]'h1) 1) ∨
    (∃ (k : ℕ) (h0 : L_a + L_b + k < cyc_D.length) (h1 : L_a + L_b + k + 1 < cyc_D.length) (α : ℝ),
      k < L_a ∧ α ∈ Set.Icc (0 : ℝ) 1 ∧ ¬ (k = 0 ∧ α = 0) ∧ ¬ (k + 1 = L_a ∧ α = 1) ∧
      z = (1 - α) • Pi.single (cyc_D[L_a + L_b + k]'h0) 1 +
          α • Pi.single (cyc_D[L_a + L_b + k + 1]'h1) 1)}


def IsFC1TPTransverseTorusCut {N₁ : ℕ} (tris_ori : List (CombTri N₁))
    (N_sd : ℕ) (tris_sd : List (CombTri N_sd))
    (ι_sd : (Fin N_sd → ℝ) →ₗ[ℝ] (Fin N₁ → ℝ))
    (α β : List (Fin N_sd)) : Prop :=
  let F₁_std := tris_ori.map dTriFinset
  let F_sd := tris_sd.map dTriFinset
  IsClosedOriSurf2 N_sd tris_sd ∧
  F_sd.Nodup ∧
  (N_sd : ℤ) - ((combUndirEdges N_sd tris_sd).card : ℤ) + (tris_sd.length : ℤ) = 0 ∧
  Set.InjOn ι_sd (surf2Carrier N_sd F_sd) ∧
  ι_sd '' (surf2Carrier N_sd F_sd) = surf2Carrier N₁ F₁_std ∧
  (∀ v : Fin N₁, ∃ u : Fin N_sd, ι_sd (Pi.single u 1) = Pi.single v 1) ∧
  (∀ t ∈ tris_sd, ∃ σ ∈ tris_ori,
    (∀ u ∈ dTriFinset t, ι_sd (Pi.single u 1) ∈ simplexCarrier N₁ (dTriFinset σ)) ∧
    let p0 := ι_sd (Pi.single t.1 1)
    let p1 := ι_sd (Pi.single t.2.1 1)
    let p2 := ι_sd (Pi.single t.2.2 1)
    0 < det2D (p1 σ.2.1 - p0 σ.2.1, p1 σ.2.2 - p0 σ.2.2)
              (p2 σ.2.1 - p0 σ.2.1, p2 σ.2.2 - p0 σ.2.2)) ∧
  3 ≤ α.length ∧ α.Nodup ∧
  3 ≤ β.length ∧ β.Nodup ∧
  (∀ k : Fin α.length,
    (α[k.val]'k.isLt,
     α[(k.val + 1) % α.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) ∈
      combDirEdges tris_sd) ∧
  (∀ j : Fin β.length,
    (β[j.val]'j.isLt,
     β[(j.val + 1) % β.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) ∈
      combDirEdges tris_sd) ∧
  (∀ hα : 0 < α.length, ∀ hβ : 0 < β.length,
    α[0]'hα = β[0]'hβ ∧
    (∀ u : Fin N_sd, (u ∈ α ∧ u ∈ β) ↔ u = α[0]'hα)) ∧
  (∀ t ∈ tris_sd, ∃ z ∈ dTriFinset t, z ∉ α ∧ z ∉ β) ∧
  (∀ x y : Fin N_sd, (x, y) ∈ combDirEdges tris_sd →
    (x ∈ α ∨ x ∈ β) → (y ∈ α ∨ y ∈ β) →
    (∃ k : Fin α.length,
      ({x, y} : Finset (Fin N_sd)) =
        {α[k.val]'k.isLt, α[(k.val + 1) % α.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))}) ∨
    (∃ j : Fin β.length,
      ({x, y} : Finset (Fin N_sd)) =
        {β[j.val]'j.isLt, β[(j.val + 1) % β.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))})) ∧
  (∀ hα : 2 < α.length, ∀ hβ : 2 < β.length,
    let v_star := α[0]'(by omega)
    ∃ us : List (Fin N_sd),
      us.Nodup ∧ v_star ∉ us ∧ 4 ≤ us.length ∧
      (combLinkArrows tris_sd v_star).Perm ((List.finRange us.length).map fun i =>
        (us[i.val]'i.isLt,
         us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) ∧
      ∃ (ib_in ia_in ib_out : ℕ) (h_ord : 0 < ib_in ∧ ib_in < ia_in ∧ ia_in < ib_out ∧ ib_out < us.length),
        us[0]'(by omega) = α[1]'(by omega) ∧
        us[ib_in]'(by omega) = β[β.length - 1]'(by omega) ∧
        us[ia_in]'(by omega) = α[α.length - 1]'(by omega) ∧
        us[ib_out]'(by omega) = β[1]'(by omega))


def IsFC1TPPeriodicCombDisk {N₁ : ℕ} (tris_ori : List (CombTri N₁))
    (L_a L_b N_D : ℕ) (tris_D : List (Finset (Fin N_D))) (cyc_D : List (Fin N_D))
    (π_gl : (Fin N_D → ℝ) →ₗ[ℝ] (Fin N₁ → ℝ)) : Prop :=
  let F₁_std := tris_ori.map dTriFinset
  3 ≤ L_a ∧ 3 ≤ L_b ∧
  cyc_D.length = 2 * L_a + 2 * L_b ∧
  IsCombDisk2 N_D tris_D ∧
  IsBdryCycleWalk2 N_D tris_D cyc_D ∧
  π_gl '' (surf2Carrier N_D tris_D) = surf2Carrier N₁ F₁_std ∧
  (∀ v : Fin N₁, ∃ w : Fin N_D, w ∈ surf2Verts N_D tris_D ∧ π_gl (Pi.single w 1) = Pi.single v 1) ∧
  (∀ f ∈ tris_D, Set.InjOn π_gl (simplexCarrier N_D f) ∧
    ∃ σ ∈ tris_ori, ∀ w ∈ f, π_gl (Pi.single w 1) ∈ simplexCarrier N₁ (dTriFinset σ)) ∧
  Set.InjOn π_gl
    ((surf2Carrier N_D tris_D \ surf2BdryCarrier N_D tris_D) ∪
     fc1tpHalfBdrySet N_D cyc_D L_a L_b) ∧
  (∀ k : ℕ, k < L_a →
    ∀ (hk0 : k < cyc_D.length) (hk1 : k + 1 < cyc_D.length)
      (hn0 : 2 * L_a + L_b - k < cyc_D.length)
      (hn1 : 2 * L_a + L_b - k - 1 < cyc_D.length) (α : ℝ),
      π_gl ((1 - α) • Pi.single (cyc_D[k]'hk0) 1 + α • Pi.single (cyc_D[k + 1]'hk1) 1) =
        π_gl ((1 - α) • Pi.single (cyc_D[2 * L_a + L_b - k]'hn0) 1 +
              α • Pi.single (cyc_D[2 * L_a + L_b - k - 1]'hn1) 1)) ∧
  (∀ j : ℕ, j < L_b →
    ∀ (hj0 : L_a + j < cyc_D.length) (hj1 : L_a + j + 1 < cyc_D.length)
      (hw0 : (2 * L_a + 2 * L_b - j) % cyc_D.length < cyc_D.length)
      (hw1 : 2 * L_a + 2 * L_b - j - 1 < cyc_D.length) (α : ℝ),
      π_gl ((1 - α) • Pi.single (cyc_D[L_a + j]'hj0) 1 + α • Pi.single (cyc_D[L_a + j + 1]'hj1) 1) =
        π_gl ((1 - α) • Pi.single (cyc_D[(2 * L_a + 2 * L_b - j) % cyc_D.length]'hw0) 1 +
              α • Pi.single (cyc_D[2 * L_a + 2 * L_b - j - 1]'hw1) 1))


def IsFC1TPUnitSqPeriodicMesh {N₁ : ℕ} (tris_ori : List (CombTri N₁))
    (L_a L_b : ℕ)
    (mTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
    (Ψ : ℝ × ℝ → (Fin N₁ → ℝ)) : Prop :=
  let F₁_std := tris_ori.map dTriFinset
  let Q4 := fc1tpSymmSqPoly (4 * L_a) (4 * L_b)
  mTris ≠ [] ∧
  (∀ T ∈ mTris,
    |(T.2.1 - T.1).1| ≤ 1 / 4 ∧ |(T.2.1 - T.1).2| ≤ 1 / 4 ∧
    |(T.2.2 - T.1).1| ≤ 1 / 4 ∧ |(T.2.2 - T.1).2| ≤ 1 / 4 ∧
    |(T.2.2 - T.2.1).1| ≤ 1 / 4 ∧ |(T.2.2 - T.2.1).2| ≤ 1 / 4 ∧
    0 < det2D (T.2.1 - T.1) (T.2.2 - T.1)) ∧
  (∀ r s : Fin mTris.length, r ≠ s →
    tri2Verts (mTris[r.val]'r.isLt) ≠ tri2Verts (mTris[s.val]'s.isLt) ∧
    Disjoint (interior (triHull2D (mTris[r.val]'r.isLt)))
             (interior (triHull2D (mTris[s.val]'s.isLt)))) ∧
  (∀ T₁ ∈ mTris, ∀ T₂ ∈ mTris,
    triHull2D T₁ ∩ triHull2D T₂ = convexHull ℝ (tri2Verts T₁ ∩ tri2Verts T₂)) ∧
  closedSquare2 (1 / 2) = {p : ℝ × ℝ | ∃ T ∈ mTris, p ∈ triHull2D T} ∧
  (∀ i : Fin Q4.length,
    ∃ T ∈ mTris,
      Q4[i.val]'i.isLt ∈ tri2Verts T ∧
      Q4[(i.val + 1) % Q4.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) ∈ tri2Verts T) ∧
  (∃ intEdges : List ((ℝ × ℝ) × (ℝ × ℝ)),
    (triDirEdges mTris).Perm (polyDirEdges Q4 ++ intEdges ++ intEdges.map Prod.swap)) ∧
  ContinuousOn Ψ (closedSquare2 (1 / 2)) ∧
  Ψ '' (closedSquare2 (1 / 2)) = surf2Carrier N₁ F₁_std ∧
  Set.InjOn Ψ fc1tpHalfFundSq ∧
  (∀ x ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Ψ (x, -(1 / 2 : ℝ)) = Ψ (x, (1 / 2 : ℝ))) ∧
  (∀ y ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Ψ (-(1 / 2 : ℝ), y) = Ψ ((1 / 2 : ℝ), y)) ∧
  (∀ v : Fin N₁, ∃ T ∈ mTris, ∃ q ∈ tri2Verts T, q ∈ fc1tpHalfFundSq ∧ Ψ q = Pi.single v 1) ∧
  (∀ T ∈ mTris,
    (∃ A : (ℝ × ℝ) →ᵃ[ℝ] (Fin N₁ → ℝ), Set.EqOn Ψ A (triHull2D T)) ∧
    (∃ σ ∈ tris_ori,
      (∀ q ∈ tri2Verts T, Ψ q ∈ simplexCarrier N₁ (dTriFinset σ)) ∧
      let p0 := Ψ T.1
      let p1 := Ψ T.2.1
      let p2 := Ψ T.2.2
      0 < det2D (p1 σ.2.1 - p0 σ.2.1, p1 σ.2.2 - p0 σ.2.2)
                (p2 σ.2.1 - p0 σ.2.1, p2 σ.2.2 - p0 σ.2.2)))

def pssMidMapTet4 {α β : Type} (g : α → β) (q : α × α × α × α) : β × β × β × β :=
  (g q.1, g q.2.1, g q.2.2.1, g q.2.2.2)


def pssMidInTet4 {m : ℕ} (x : Fin m) (q : Fin m × Fin m × Fin m × Fin m) : Bool :=
  (x == q.1) || (x == q.2.1) || (x == q.2.2.1) || (x == q.2.2.2)


def pssMidSameTet4 {m : ℕ} (q1 q2 : Fin m × Fin m × Fin m × Fin m) : Bool :=
  pssMidInTet4 q1.1 q2 && pssMidInTet4 q1.2.1 q2 &&
  pssMidInTet4 q1.2.2.1 q2 && pssMidInTet4 q1.2.2.2 q2 &&
  pssMidInTet4 q2.1 q1 && pssMidInTet4 q2.2.1 q1 &&
  pssMidInTet4 q2.2.2.1 q1 && pssMidInTet4 q2.2.2.2 q1


def pssMidOldIdx12 (k : Fin 4) : Fin 12 :=
  match k.val with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 3


def pssMidIdx12 (k : Fin 4) : Fin 12 :=
  match k.val with | 0 => 4 | 1 => 5 | 2 => 6 | _ => 7


def pssMidInIdx12 (k : Fin 4) : Fin 12 :=
  match k.val with | 0 => 8 | 1 => 9 | 2 => 10 | _ => 11


def pssMidShell24Idx : List (Fin 12 × Fin 12 × Fin 12 × Fin 12) :=
  pssLayer12 pssMidOldIdx12 pssMidIdx12 ++ pssLayer12 pssMidIdx12 pssMidInIdx12


def pssMidEmbIdx (j0 : Fin 4) (s : Fin 9) : Fin 12 :=
  match j0.val, s.val with
  | 0, 0 => 4 | 0, 1 => 0 | 0, 2 => 5 | 0, 3 => 6 | 0, 4 => 7
  | 0, 5 => 8 | 0, 6 => 9 | 0, 7 => 10 | 0, _ => 11
  | 1, 0 => 5 | 1, 1 => 1 | 1, 2 => 6 | 1, 3 => 7 | 1, 4 => 0
  | 1, 5 => 9 | 1, 6 => 10 | 1, 7 => 11 | 1, _ => 4
  | 2, 0 => 6 | 2, 1 => 2 | 2, 2 => 7 | 2, 3 => 0 | 2, 4 => 1
  | 2, 5 => 10 | 2, 6 => 11 | 2, 7 => 4 | 2, _ => 5
  | _, 0 => 7 | _, 1 => 3 | _, 2 => 0 | _, 3 => 1 | _, 4 => 2
  | _, 5 => 11 | _, 6 => 4 | _, 7 => 5 | _, _ => 6


def pssMidSimplices9Tup : List (Fin 9 × Fin 9 × Fin 9 × Fin 9) :=
  [(0, 1, 2, 3), (0, 1, 2, 4), (0, 1, 3, 4),
   (0, 5, 6, 7), (0, 5, 6, 8), (0, 5, 7, 8),
   (0, 2, 6, 7), (0, 2, 3, 7),
   (0, 2, 6, 8), (0, 2, 4, 8),
   (0, 3, 7, 8), (0, 3, 4, 8)]


def pssMidOrientedTets9 (j0 : Fin 4) : List (Fin 9 × Fin 9 × Fin 9 × Fin 9) :=
  match j0.val with
  | 0 => [(1, 0, 3, 4), (1, 0, 4, 2), (1, 0, 2, 3),
          (0, 3, 4, 8), (0, 3, 8, 7), (0, 5, 7, 8),
          (0, 2, 8, 4), (0, 2, 6, 8), (0, 5, 8, 6),
          (0, 2, 3, 7), (0, 2, 7, 6), (0, 5, 6, 7)]
  | 1 => [(1, 0, 3, 2), (4, 1, 0, 3), (4, 8, 3, 0),
          (4, 1, 2, 0), (4, 8, 0, 2), (0, 2, 7, 3),
          (0, 2, 6, 7), (0, 5, 7, 6), (8, 0, 7, 3),
          (8, 0, 5, 7), (8, 0, 2, 6), (8, 0, 6, 5)]
  | 2 => [(4, 1, 0, 2), (4, 8, 2, 0), (3, 1, 2, 0),
          (3, 7, 0, 2), (3, 4, 1, 0), (3, 4, 0, 8),
          (3, 7, 8, 0), (8, 0, 6, 2), (8, 0, 5, 6),
          (7, 0, 2, 6), (7, 0, 6, 5), (7, 8, 0, 5)]
  | _ => [(3, 4, 0, 1), (3, 4, 8, 0), (3, 7, 0, 8),
          (2, 4, 1, 0), (2, 4, 0, 8), (2, 6, 8, 0),
          (2, 3, 0, 1), (2, 3, 7, 0), (2, 6, 0, 7),
          (7, 8, 5, 0), (6, 8, 0, 5), (6, 7, 5, 0)]


def pssMidPerm (ev : Bool) (q : Fin 4) : Fin 4 :=
  if ev then
    match q.val with | 0 => 0 | 1 => 1 | 2 => 3 | _ => 2
  else
    match q.val with | 0 => 0 | 1 => 3 | 2 => 1 | _ => 2


def pssMidPermInv (ev : Bool) (q : Fin 4) : Fin 4 :=
  if ev then
    match q.val with | 0 => 0 | 1 => 1 | 2 => 3 | _ => 2
  else
    match q.val with | 0 => 0 | 1 => 2 | 2 => 3 | _ => 1


def pssMidBary9Z (s : Fin 9) (q : Fin 4) : ℤ :=
  match s.val, q.val with
  | 0, _ => 3
  | 1, 3 => 12 | 1, _ => 0
  | 2, 0 => 12 | 2, _ => 0
  | 3, 1 => 12 | 3, _ => 0
  | 4, 2 => 12 | 4, _ => 0
  | 5, 3 => 0  | 5, _ => 4
  | 6, 0 => 8  | 6, 3 => 0 | 6, _ => 2
  | 7, 1 => 8  | 7, 3 => 0 | 7, _ => 2
  | _, 2 => 8  | _, 3 => 0 | _, _ => 2


def pssMidSlotPosZ (ev : Bool) (s : Fin 9) : ℤ × ℤ × ℤ :=
  let F2 : ℤ × ℤ × ℤ := if ev then (-3, -3, 3) else (-3, 3, -3)
  let F3 : ℤ × ℤ × ℤ := if ev then (-3, 3, -3) else (-3, -3, 3)
  let G2 : ℤ × ℤ × ℤ := if ev then (-2, -2, 1) else (-2, 1, -2)
  let G3 : ℤ × ℤ × ℤ := if ev then (-2, 1, -2) else (-2, -2, 1)
  match s.val with
  | 0 => (0, 0, 0)
  | 1 => (3, 3, 3)
  | 2 => (3, -3, -3)
  | 3 => F2
  | 4 => F3
  | 5 => (-1, -1, -1)
  | 6 => (1, -2, -2)
  | 7 => G2
  | _ => G3


def pssMidTetDetZ (p0 p1 p2 p3 : ℤ × ℤ × ℤ) : ℤ :=
  let u0 := p1.1 - p0.1; let u1 := p1.2.1 - p0.2.1; let u2 := p1.2.2 - p0.2.2
  let v0 := p2.1 - p0.1; let v1 := p2.2.1 - p0.2.1; let v2 := p2.2.2 - p0.2.2
  let w0 := p3.1 - p0.1; let w1 := p3.2.1 - p0.2.1; let w2 := p3.2.2 - p0.2.2
  u0 * (v1 * w2 - v2 * w1) - u1 * (v0 * w2 - v2 * w0) + u2 * (v0 * w1 - v1 * w0)


noncomputable def pssMidBary9 (s : Fin 9) (q : Fin 4) : ℝ :=
  (pssMidBary9Z s q : ℝ) / 12


noncomputable def pssMidEvalBary9 (u : Fin 9 → ℝ) (q : Fin 4) : ℝ :=
  ∑ s : Fin 9, u s * pssMidBary9 s q


noncomputable def pssMidSlotPos (ev : Bool) (s : Fin 9) : R3 :=
  let p := pssMidSlotPosZ ev s
  BraidClosure.mkR3 ((p.1 : ℝ) / 3) ((p.2.1 : ℝ) / 3) ((p.2.2 : ℝ) / 3)


noncomputable def pssMidExpr9 (σ : Fin 4 → Fin 4) (s : Fin 9) : PSSPAExpr 4 :=
  let subE := fun (a b : PSSPAExpr 4) => PSSPAExpr.add a (.smul (-1) b)
  let f₀ : PSSPAExpr 4 := .var (σ 0)
  let f₁ : PSSPAExpr 4 := .var (σ 1)
  let f₂ : PSSPAExpr 4 := .var (σ 2)
  let f₃ : PSSPAExpr 4 := .var (σ 3)
  let m₀ : PSSPAExpr 4 := .min (.min f₀ f₁) (.min f₂ f₃)
  let u₀ : PSSPAExpr 4 := subE f₀ m₀
  let u₁ : PSSPAExpr 4 := subE f₁ m₀
  let u₂ : PSSPAExpr 4 := subE f₂ m₀
  let mc : PSSPAExpr 4 := .min u₀ (.min u₁ u₂)
  let c  : PSSPAExpr 4 := .smul 3 mc
  let z₀ : PSSPAExpr 4 := subE u₀ mc
  let z₁ : PSSPAExpr 4 := subE u₁ mc
  let z₂ : PSSPAExpr 4 := subE u₂ mc
  let w₄ : PSSPAExpr 4 := .max (.const 0) (subE z₂ c)
  let w₃ : PSSPAExpr 4 := .min z₁ (.max (.const 0) (subE (.add z₁ z₂) c))
  let w₂ : PSSPAExpr 4 := .min z₀ (.max (.const 0) (subE (.add z₀ (.add z₁ z₂)) c))
  match s.val with
  | 0 => .smul 4 m₀
  | 1 => subE f₃ m₀
  | 2 => w₂
  | 3 => w₃
  | 4 => w₄
  | 5 => .max (.const 0) (subE c (.add z₀ (.add z₁ z₂)))
  | 6 => .smul 2 (subE z₀ w₂)
  | 7 => .smul 2 (subE z₁ w₃)
  | _ => .smul 2 (subE z₂ w₄)


noncomputable def pssMidPsi9 (f : Fin 4 → ℝ) (s : Fin 9) : ℝ :=
  pssEvalPAExpr (pssMidExpr9 id s) f

noncomputable def fc1tpPatchTris {N₁ : ℕ} (σ : CombTri N₁) {N₂ : ℕ}
    (tris₂ : List (CombTri N₂)) (ι_surf : (Fin N₂ → ℝ) →ₗ[ℝ] (Fin N₁ → ℝ)) :
    List (CombTri N₂) :=
  letI := Classical.propDecidable
  tris₂.filter (fun τ =>
    decide (∀ u ∈ dTriFinset τ, ι_surf (Pi.single u 1) ∈ simplexCarrier N₁ (dTriFinset σ)))


def IsFC1TSurfPatchSpec {N₁ : ℕ} (tris_ori : List (CombTri N₁))
    (N₂ : ℕ) (tris₂ : List (CombTri N₂))
    (ι_surf : (Fin N₂ → ℝ) →ₗ[ℝ] (Fin N₁ → ℝ)) : Prop :=
  (∀ τ ∈ tris₂, ∃! σ : CombTri N₁, σ ∈ tris_ori ∧ τ ∈ fc1tpPatchTris σ tris₂ ι_surf) ∧
  (∀ σ ∈ tris_ori,
    let P_σ := fc1tpPatchTris σ tris₂ ι_surf
    let P_std := P_σ.map dTriFinset
    P_σ ≠ [] ∧
    IsCombDisk2 N₂ P_std ∧
    ι_surf '' (surf2Carrier N₂ P_std) = simplexCarrier N₁ (dTriFinset σ) ∧
    (∀ e : Finset (Fin N₂),
      e ∈ surf2BdryEdges N₂ P_std ↔
        (e ∈ surf2Edges N₂ P_std ∧
         ∃ a ∈ dTriFinset σ, ∃ b ∈ dTriFinset σ, a ≠ b ∧
           ∀ u ∈ e, ι_surf (Pi.single u 1) ∈ simplexCarrier N₁ {a, b}))) ∧
  (∀ a b : Fin N₁, (a, b) ∈ combDirEdges tris_ori →
    ∀ ch : List (Fin N₂),
      2 ≤ ch.length →
      ch.Nodup →
      (∀ k : ℕ, ∀ hk : k + 1 < ch.length,
        ι_surf (Pi.single (ch[k]'(Nat.lt_of_succ_lt hk)) 1) b <
          ι_surf (Pi.single (ch[k + 1]'hk) 1) b ∧
        (ch[k]'(Nat.lt_of_succ_lt hk), ch[k + 1]'hk) ∈ combDirEdges tris₂) →
      (∀ u : Fin N₂, ι_surf (Pi.single u 1) ∈ simplexCarrier N₁ {a, b} ↔ u ∈ ch) →
      (∀ ch_rev : List (Fin N₂),
        2 ≤ ch_rev.length →
        ch_rev.Nodup →
        (∀ k : ℕ, ∀ hk : k + 1 < ch_rev.length,
          ι_surf (Pi.single (ch_rev[k]'(Nat.lt_of_succ_lt hk)) 1) a <
            ι_surf (Pi.single (ch_rev[k + 1]'hk) 1) a) →
        (∀ u : Fin N₂, ι_surf (Pi.single u 1) ∈ simplexCarrier N₁ {b, a} ↔ u ∈ ch_rev) →
        ch_rev = ch.reverse) ∧
      (∀ σ ∈ tris_ori,
        (a, b) ∈ [(σ.1, σ.2.1), (σ.2.1, σ.2.2), (σ.2.2, σ.1)] →
        (∀ k : ℕ, ∀ hk : k + 1 < ch.length,
          let u₀ := ch[k]'(Nat.lt_of_succ_lt hk)
          let u₁ := ch[k + 1]'hk
          ∃! τ : CombTri N₂, τ ∈ fc1tpPatchTris σ tris₂ ι_surf ∧
            ({u₀, u₁} : Finset (Fin N₂)) ⊆ dTriFinset τ ∧
            (u₀, u₁) ∈ [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)]) ∧
        (∀ τ ∈ fc1tpPatchTris σ tris₂ ι_surf,
          ∀ u₀ ∈ dTriFinset τ, ∀ u₁ ∈ dTriFinset τ, u₀ ≠ u₁ →
            ι_surf (Pi.single u₀ 1) ∈ simplexCarrier N₁ {a, b} →
            ι_surf (Pi.single u₁ 1) ∈ simplexCarrier N₁ {a, b} →
            ∃ k : ℕ, ∃ hk : k + 1 < ch.length,
              ({u₀, u₁} : Finset (Fin N₂)) = {ch[k]'(Nat.lt_of_succ_lt hk), ch[k + 1]'hk} ∧
              (ch[k]'(Nat.lt_of_succ_lt hk), ch[k + 1]'hk) ∈
                [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)])))


def IsFC1TPPushforwardSpec (W₁₁ : ZHCombMan3)
    (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
    (K : ZHCombMan3) (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
    (X₀ C₁ : Finset (Fin K.n)) (σ_side : Fin K.n → ℤ) (W_loop : List (Fin K.n))
    (N₂ : ℕ) (tris₂ : List (CombTri N₂))
    (K' : ZHCombMan3) (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
    (σ'_side : Fin K'.n → ℤ) (vMap : Fin N₂ → Fin K'.n)
    (emb_out : {w : Fin K.n // w ∉ C₁} → Fin K'.n) : Prop :=
  let C'₁ : Finset (Fin K'.n) := Finset.univ.image vMap
  let F₁ := (fc1SurfTris K X₀).filter (fun f => decide (f ⊆ C₁))
  let F'₁ := tris₂.map (fun τ => ({vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset (Fin K'.n)))
  IsFC1TTwoSidedTorusInMan3 K' ι_K' σ'_side N₂ tris₂ vMap ∧
  ι_K' '' K'.carrier = ι_K '' K.carrier ∧
  ι_K' '' K'.bdryCarrier = ι_K '' K.bdryCarrier ∧
  ι_K' '' (surf2Carrier K'.n F'₁) = ι_K '' (surf2Carrier K.n F₁) ∧
  (∀ t' ∈ K'.tets, (zhTetFinset t' ∩ C'₁).Nonempty →
    Disjoint (ι_K' '' zhSimplexCarrier K'.n (zhTetFinset t'))
      (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (3 / 8))) ∧
  (∃ f_minus_K' : Finset (Fin K'.n),
    K'.isBdryFace f_minus_K' ∧
    zhSimplexCarrier K'.n f_minus_K' ⊆ K'.bdryCarrier ∧
    ι_K' '' zhSimplexCarrier K'.n f_minus_K' =
      zhStdTetEmbed W₁₁.n t₀ '' convexHull ℝ
        {wtInnerTetVert 0, wtInnerTetVert 1, wtInnerTetVert 2} ∧
    ∃ A_mK' : R3 →ᵃ[ℝ] (Fin K'.n → ℝ),
      ∀ u ∈ convexHull ℝ {wtInnerTetVert 0, wtInnerTetVert 1, wtInnerTetVert 2},
        A_mK' u ∈ zhSimplexCarrier K'.n f_minus_K' ∧
        ι_K' (A_mK' u) = zhStdTetEmbed W₁₁.n t₀ u) ∧
  Function.Injective emb_out ∧
  (∀ x : {w : Fin K.n // w ∉ C₁}, emb_out x ∉ C'₁ ∧
    ι_K' (Pi.single (emb_out x) 1) = ι_K (Pi.single x.1 1)) ∧
  (∀ k : Fin W_loop.length,
    let L := W_loop.length
    let prev := W_loop[(k.val + L - 1) % L]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
    let cur  := W_loop[k.val]'k.isLt
    let next := W_loop[(k.val + 1) % L]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
    (∀ hc : cur ∉ C₁, ∀ hn : next ∉ C₁,
      ∃ t' ∈ K'.tets,
        ({emb_out ⟨cur, hc⟩, emb_out ⟨next, hn⟩} : Finset (Fin K'.n)) ⊆ zhTetFinset t') ∧
    (cur ∈ C₁ →
      ∃ (hp : prev ∉ C₁) (hn : next ∉ C₁) (u_p u_n : Fin N₂) (t_p t_n :
        Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n),
        t_p ∈ K'.tets ∧ t_n ∈ K'.tets ∧
        σ'_side (emb_out ⟨prev, hp⟩) = σ_side prev ∧
        σ'_side (emb_out ⟨next, hn⟩) = σ_side next ∧
        (σ_side prev = -1 ∨ σ_side prev = 1) ∧
        (σ_side next = -1 ∨ σ_side next = 1) ∧
        ({vMap u_p, emb_out ⟨prev, hp⟩} : Finset (Fin K'.n)) ⊆ zhTetFinset t_p ∧
        ({vMap u_n, emb_out ⟨next, hn⟩} : Finset (Fin K'.n)) ⊆ zhTetFinset t_n))


def IsFC1TPSdRelSpec (K' : ZHCombMan3) (C'₁ : Finset (Fin K'.n))
    (K_sd : ZHCombMan3) (ι_sd : (Fin K_sd.n → ℝ) →ₗ[ℝ] (Fin K'.n → ℝ))
    (sOf : Fin K_sd.n → Finset (Fin K'.n)) : Prop :=
  let T_cut_carr : Set (Fin K_sd.n → ℝ) :=
    {w | ∃ τ_sd ∈ K_sd.tets,
      (∀ q ∈ zhTetFinset τ_sd, ¬ (sOf q ⊆ C'₁)) ∧
      w ∈ zhSimplexCarrier K_sd.n (zhTetFinset τ_sd)}
  IsFC1CombMan3 K_sd ∧
  Set.InjOn ι_sd K_sd.carrier ∧
  ι_sd '' K_sd.carrier = K'.carrier ∧
  Function.Injective sOf ∧
  (∀ q : Fin K_sd.n,
    (sOf q).Nonempty ∧
    (∃ t ∈ K'.tets, sOf q ⊆ zhTetFinset t) ∧
    ι_sd (Pi.single q 1) = simpBarycenter K'.n (sOf q)) ∧
  (∀ z : Fin K'.n, ∃ q : Fin K_sd.n, sOf q = {z}) ∧
  (∀ τ_sd ∈ K_sd.tets,
    (∃ t ∈ K'.tets, ∀ q ∈ zhTetFinset τ_sd, sOf q ⊆ zhTetFinset t) ∧
    ((∃ q ∈ zhTetFinset τ_sd, (sOf q ∩ C'₁).Nonempty) →
      ∃ (t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n)
        (q₀ q₁ q₂ q₃ : Fin K_sd.n),
        t ∈ K'.tets ∧
        zhTetFinset τ_sd = {q₀, q₁, q₂, q₃} ∧
        (sOf q₀).card = 1 ∧
        sOf q₀ ⊂ sOf q₁ ∧ sOf q₁ ⊂ sOf q₂ ∧ sOf q₂ ⊂ sOf q₃ ∧
        sOf q₃ = zhTetFinset t)) ∧
  (∀ t ∈ K'.tets, (zhTetFinset t ∩ C'₁).Nonempty →
    ∀ s₀ s₁ s₂ : Finset (Fin K'.n),
      s₀.card = 1 → s₀ ⊂ s₁ → s₁ ⊂ s₂ → s₂ ⊂ zhTetFinset t →
      ∃ τ_sd ∈ K_sd.tets,
        (zhTetFinset τ_sd).image sOf = {s₀, s₁, s₂, zhTetFinset t}) ∧
  (∀ F : Finset (Fin K_sd.n),
    K_sd.isBdryFace F ↔
      ∃ f : Finset (Fin K'.n), K'.isBdryFace f ∧
        F.image sOf = f.image (fun z => ({z} : Finset (Fin K'.n)))) ∧
  (∀ t ∈ K'.tets, ∀ x ∈ zhTetFinset t \ C'₁, ∀ y ∈ zhTetFinset t \ C'₁,
    segment ℝ (Pi.single x (1 : ℝ)) (Pi.single y (1 : ℝ)) ⊆ ι_sd '' T_cut_carr) ∧
  (∀ t ∈ K'.tets, ∀ u ∈ C'₁, ∀ w ∈ zhTetFinset t \ C'₁,
    ({u, w} : Finset (Fin K'.n)) ⊆ zhTetFinset t →
    segment ℝ (Pi.single w (1 : ℝ)) (simpBarycenter K'.n {u, w}) ⊆ ι_sd '' T_cut_carr)


def IsFC1TPCutGeomSpec {n_amb : ℕ} (K' : ZHCombMan3)
    (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin n_amb → ℝ))
    (σ'_side : Fin K'.n → ℤ) {N₂ : ℕ} (vMap : Fin N₂ → Fin K'.n)
    (M₁ : ZHCombMan3) (ι₁ : (Fin M₁.n → ℝ) →ₗ[ℝ] (Fin n_amb → ℝ))
    (T_minus T_plus B_in₁ : Set (Fin M₁.n → ℝ)) : Prop :=
  let C'₁ : Finset (Fin K'.n) := Finset.univ.image vMap
  let X₁ := fc1tDualBicollarSet K' ι_K' vMap
  IsFC1CombMan3 M₁ ∧
  Set.InjOn ι₁ M₁.carrier ∧
  IsCompact X₁ ∧
  X₁ ∪ (ι₁ '' M₁.carrier) = ι_K' '' K'.carrier ∧
  IsClosed T_minus ∧
  IsClosed T_plus ∧
  IsClosed B_in₁ ∧
  Disjoint T_minus T_plus ∧
  Disjoint T_minus B_in₁ ∧
  Disjoint T_plus B_in₁ ∧
  M₁.bdryCarrier = T_minus ∪ T_plus ∪ B_in₁ ∧
  ι₁ '' B_in₁ = ι_K' '' K'.bdryCarrier ∧
  X₁ ∩ (ι₁ '' M₁.carrier) = ι₁ '' (T_minus ∪ T_plus) ∧
  ι₁ '' T_minus = fc1tDualLidSet K' ι_K' σ'_side vMap false ∧
  ι₁ '' T_plus = fc1tDualLidSet K' ι_K' σ'_side vMap true ∧
  (∀ t ∈ K'.tets, ∀ x ∈ zhTetFinset t \ C'₁, ∀ y ∈ zhTetFinset t \ C'₁,
    segment ℝ (ι_K' (Pi.single x 1)) (ι_K' (Pi.single y 1)) ⊆ ι₁ '' M₁.carrier) ∧
  (∀ t ∈ K'.tets, ∀ u : Fin N₂, ∀ w ∈ zhTetFinset t \ C'₁,
    ({vMap u, w} : Finset (Fin K'.n)) ⊆ zhTetFinset t →
    segment ℝ (ι_K' (Pi.single w 1)) (ι_K' (simpBarycenter K'.n {vMap u, w})) ⊆
      ι₁ '' M₁.carrier)

def hsAdjPairs {α : Type*} : List α → α → List (α × α)
  | [], _ => []
  | [x], nxt => [(x, nxt)]
  | x :: y :: tl, nxt => (x, y) :: hsAdjPairs (y :: tl) nxt

def SSBCConvexSimpEulerOneProp : Prop :=
  ∀ (n : ℕ) (T_Q : Finset (Finset (Fin n))) (pos : Fin n → ℝ × ℝ),
    let V_Q : Finset (Fin n) := T_Q.biUnion id
    let E_Q : Finset (Finset (Fin n)) := T_Q.biUnion (fun s => s.powersetCard 2)
    let K_carr : Set (Fin n → ℝ) := ⋃ s ∈ T_Q, zhSimplexCarrier n s
    let geom : (Fin n → ℝ) → ℝ × ℝ := fun w => ∑ i : Fin n, w i • pos i
    T_Q.Nonempty →
    (∀ s ∈ T_Q, s.card = 3) →
    Set.InjOn geom K_carr →
    Convex ℝ (geom '' K_carr) →
    (V_Q.card : ℤ) - (E_Q.card : ℤ) + (T_Q.card : ℤ) = 1


def ssbcLidSet (z_sgn : ℝ) : Set R3 :=
  {x : R3 | max (|x 0|) (|x 1|) ≤ 3 / 2 ∧ x 2 = z_sgn * (1 / 2)}

def IsEquatorAlignedSphere (K : List (R3 × R3 × R3)) (V : List R3)
    (domTris_eq : List (R3 × R3 × R3)) (f_eq : R3 → R3) : Prop :=
  IsConformingTriList domTris_eq ∧
  surfCarrier domTris_eq = plCubeBdry 1 ∧
  ContinuousOn f_eq (plCubeBdry 1) ∧
  Set.InjOn f_eq (plCubeBdry 1) ∧
  (∀ d ∈ domTris_eq,
    ((∀ x ∈ surfTriHull d, x 2 ≤ 0) ∨ (∀ x ∈ surfTriHull d, 0 ≤ x 2)) ∧
    ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn f_eq A (surfTriHull d)) ∧
  f_eq '' plCubeBdry 1 = surfCarrier K ∧
  f_eq '' plCubeEquator = plEdgeUnion V


def SaddleSliceCurveSpec (K : List (R3 × R3 × R3)) (Q : R3) (W_γ : List R3) : Prop :=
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
      (∃ w ∈ surfTriVertList t, Q 2 < w 2)) ∧
  (∀ t ∈ K,
    (∀ k : Fin W_γ.length,
      let next := (k.val + 1) % W_γ.length
      have hn : next < W_γ.length := Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)
      ¬ (segment ℝ (W_γ[k.val]'k.isLt) (W_γ[next]'hn) ⊆ surfTriHull t)) →
    surfTriHull t ∩ plEdgeUnion W_γ ⊆ {Q})

def pssOldTet0_O8 (q : Fin 4) : Fin 8 :=
  ⟨q.val, by omega⟩


def pssOldTet0_M8 (j : Fin 4) : Fin 8 :=
  ⟨4 + j.val, by omega⟩


noncomputable def pssOldTet0_UnivBary (s : Fin 8) (k : Fin 4) : ℝ :=
  match s.val, k.val with
  | 0, 0 => 1 | 0, _ => 0
  | 1, 1 => 1 | 1, _ => 0
  | 2, 2 => 1 | 2, _ => 0
  | 3, 3 => 1 | 3, _ => 0
  | 4, 0 => 0 | 4, _ => 1 / 3
  | 5, 0 => 0 | 5, 1 => 4 / 9 | 5, 2 => 4 / 9 | 5, _ => 1 / 9
  | 6, 0 => 0 | 6, 1 => 16 / 27 | 6, 2 => 7 / 27 | 6, _ => 4 / 27
  | _, 0 => 0 | _, 1 => 37 / 81 | _, 2 => 28 / 81 | _, _ => 16 / 81


def pssOldTet0_SlotToPerm4 (r q : Fin 4) : Fin 4 :=
  match r.val, q.val with
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, _ => 3
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 2 | 1, _ => 3
  | 2, 0 => 2 | 2, 1 => 0 | 2, 2 => 1 | 2, _ => 3
  | _, 0 => 3 | _, 1 => 0 | _, 2 => 1 | _, _ => 2


def pssOldTet0_Perm4Inv (r q : Fin 4) : Fin 4 :=
  match r.val, q.val with
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, _ => 3
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 2 | 1, _ => 3
  | 2, 0 => 1 | 2, 1 => 2 | 2, 2 => 0 | 2, _ => 3
  | _, 0 => 1 | _, 1 => 2 | _, 2 => 3 | _, _ => 0


def pssOldTet0_SlotToShell8 (r : Fin 4) (s : Fin 8) : Fin 8 :=
  match s.val with
  | 0 => pssOldTet0_O8 (pssOldTet0_SlotToPerm4 r 0)
  | 1 => pssOldTet0_O8 (pssOldTet0_SlotToPerm4 r 1)
  | 2 => pssOldTet0_O8 (pssOldTet0_SlotToPerm4 r 2)
  | 3 => pssOldTet0_O8 (pssOldTet0_SlotToPerm4 r 3)
  | 4 => 7 | 5 => 6 | 6 => 5 | _ => 4


def pssOldTet0_ShellToSlot8 (r : Fin 4) (u : Fin 8) : Fin 8 :=
  match u.val with
  | 0 => pssOldTet0_O8 (pssOldTet0_Perm4Inv r 0)
  | 1 => pssOldTet0_O8 (pssOldTet0_Perm4Inv r 1)
  | 2 => pssOldTet0_O8 (pssOldTet0_Perm4Inv r 2)
  | 3 => pssOldTet0_O8 (pssOldTet0_Perm4Inv r 3)
  | 4 => 7 | 5 => 6 | 6 => 5 | _ => 4


noncomputable def pssOldTet0_ShellBary4 (r : Fin 4) (u : Fin 8) (q : Fin 4) : ℝ :=
  pssOldTet0_UnivBary (pssOldTet0_ShellToSlot8 r u) (pssOldTet0_Perm4Inv r q)


noncomputable def pssOldTet0_Pos8 (r : Fin 4) (u : Fin 8) : R3 :=
  BraidClosure.mkR3
    (pssOldTet0_ShellBary4 r u 1)
    (pssOldTet0_ShellBary4 r u 2)
    (pssOldTet0_ShellBary4 r u 3)


noncomputable def pssOldTet0_B8 (r : Fin 4) (w8 : Fin 8 → ℝ) (q : Fin 4) : ℝ :=
  ∑ u : Fin 8, w8 u * pssOldTet0_ShellBary4 r u q


noncomputable def pssOldTet0_ExprSplit (a b c q : Fin 8)
    (E : Fin 8 → PSSPAExpr 4) : Fin 8 → PSSPAExpr 4 := fun x =>
  let μ := PSSPAExpr.min (E a) (PSSPAExpr.min (E b) (E c))
  if x = a then .add (E a) (.smul (-1) μ)
  else if x = b then .add (E b) (.smul (-1) μ)
  else if x = c then .add (E c) (.smul (-1) μ)
  else if x = q then .smul 3 μ
  else E x


noncomputable def pssOldTet0_Es8 (r : Fin 4) : Fin 8 → PSSPAExpr 4 :=
  let E₀ : Fin 8 → PSSPAExpr 4 := fun s =>
    if hs : s.val < 4 then .var (pssOldTet0_SlotToPerm4 r ⟨s.val, hs⟩) else .const 0
  let E₁ := pssOldTet0_ExprSplit 1 2 3 4 E₀
  let E₂ := pssOldTet0_ExprSplit 1 2 4 5 E₁
  let E₃ := pssOldTet0_ExprSplit 1 4 5 6 E₂
  let E₄ := pssOldTet0_ExprSplit 4 5 6 7 E₃
  let E_fin := match r.val with
    | 0 => E₄
    | 1 => E₃
    | 2 => E₂
    | _ => E₁
  fun u => E_fin (pssOldTet0_ShellToSlot8 r u)


def pssOldTet0_MapPAExpr {a b : ℕ} (f : Fin a → Fin b) : PSSPAExpr a → PSSPAExpr b
  | .var i => .var (f i)
  | .const c => .const c
  | .add e₁ e₂ => .add (pssOldTet0_MapPAExpr f e₁) (pssOldTet0_MapPAExpr f e₂)
  | .smul c e => .smul c (pssOldTet0_MapPAExpr f e)
  | .max e₁ e₂ => .max (pssOldTet0_MapPAExpr f e₁) (pssOldTet0_MapPAExpr f e₂)
  | .min e₁ e₂ => .min (pssOldTet0_MapPAExpr f e₁) (pssOldTet0_MapPAExpr f e₂)


def pssOldTet0_ShellEmb8 (n : ℕ) (t₀ : Fin n × Fin n × Fin n × Fin n) (u : Fin 8) : Fin (n + 8) :=
  match u.val with
  | 0 => pssVertOld n t₀.1
  | 1 => pssVertOld n t₀.2.1
  | 2 => pssVertOld n t₀.2.2.1
  | 3 => pssVertOld n t₀.2.2.2
  | 4 => pssVertMid n 0
  | 5 => pssVertMid n 1
  | 6 => pssVertMid n 2
  | _ => pssVertMid n 3


def pssOldTet0_StepSubdiv8 (a b c q : Fin 8) (T : List (Fin 8 → Bool)) : List (Fin 8 → Bool) :=
  T.flatMap (fun S =>
    if S a && S b && S c then
      [(fun x => if x == q then true else if x == a then false else S x),
       (fun x => if x == q then true else if x == b then false else S x),
       (fun x => if x == q then true else if x == c then false else S x)]
    else
      [S])

def IsSSBCLambdaRefinement (N : ZHCombMan3) (Λ : List (Fin N.n → ℝ))
    (N' : ZHCombMan3) (π' : (Fin N'.n → ℝ) →ₗ[ℝ] (Fin N.n → ℝ)) : Prop :=
  IsPECSStarAffineMan3 N' ∧
  Set.InjOn π' N'.carrier ∧
  π' '' N'.carrier = N.carrier ∧
  π' '' N'.bdryCarrier = N.bdryCarrier ∧
  (∀ t' ∈ N'.tets, ∃ t ∈ N.tets,
    ∃ C ⊆ zhSimplexCarrier N.n (zhTetFinset t),
      IsCompact C ∧
      Convex ℝ C ∧
      π' '' zhSimplexCarrier N'.n (zhTetFinset t') ⊆ C ∧
      (∀ ℓ ∈ Λ, (∀ w ∈ C, pecsLinEval ℓ w ≤ 0) ∨ (∀ w ∈ C, 0 ≤ pecsLinEval ℓ w)) ∧
      ∃ P₃ ⊆ C,
        Convex ℝ P₃ ∧
        (interior ((zhStdTetEmbed N.n t) ⁻¹' P₃)).Nonempty ∧
        (∀ ℓ ∈ Λ, (∀ w ∈ P₃, pecsLinEval ℓ w < 0) ∨ (∀ w ∈ P₃, pecsLinEval ℓ w = 0) ∨
          (∀ w ∈ P₃, 0 < pecsLinEval ℓ w)) ∧
        π' '' {w ∈ zhSimplexCarrier N'.n (zhTetFinset t') | ∀ v ∈ zhTetFinset t', 0 < w v} ⊆ P₃) ∧
  (∀ t' ∈ N'.tets, ∀ s ⊆ zhTetFinset t', s.Nonempty →
    ∃ t ∈ N.tets, ∃ P_s ⊆ zhSimplexCarrier N.n (zhTetFinset t),
      Convex ℝ P_s ∧
      (∀ ℓ ∈ Λ, (∀ w ∈ P_s, pecsLinEval ℓ w < 0) ∨ (∀ w ∈ P_s, pecsLinEval ℓ w = 0) ∨
        (∀ w ∈ P_s, 0 < pecsLinEval ℓ w)) ∧
      π' '' {w ∈ zhSimplexCarrier N'.n s | ∀ v ∈ s, 0 < w v} ⊆ P_s ∧
      π' '' zhSimplexCarrier N'.n s ⊆ closure P_s)


def IsSSBCLocalTwoSidedSlice (M : ZHCombMan3)
    (Sigma_set P_set : Set (Fin M.n → ℝ)) : Prop :=
  IsClosed Sigma_set ∧
  Sigma_set ⊆ M.carrier \ M.bdryCarrier ∧
  (∀ t ∈ M.tets,
    Disjoint {w ∈ zhSimplexCarrier M.n (zhTetFinset t) | ∀ v ∈ zhTetFinset t, 0 < w v} Sigma_set) ∧
  (∀ t ∈ M.tets, ∀ s ⊆ zhTetFinset t, s.Nonempty →
    ({w ∈ zhSimplexCarrier M.n s | ∀ v ∈ s, 0 < w v} ∩ Sigma_set).Nonempty →
    zhSimplexCarrier M.n s ⊆ Sigma_set) ∧
  (∀ v : Fin M.n, Pi.single v (1 : ℝ) ∈ Sigma_set →
    ∃ slicePos : Fin M.n → R3,
      let sliceMap : (Fin M.n → ℝ) → R3 := fun w => ∑ i : Fin M.n, w i • slicePos i
      slicePos v = 0 ∧
      Set.InjOn sliceMap (M.closedStar v) ∧
      (∀ w ∈ M.closedStar v, (sliceMap w) 2 = 0 ↔ w ∈ Sigma_set) ∧
      (∀ w ∈ M.closedStar v, 0 ≤ (sliceMap w) 2 ↔ w ∈ P_set) ∧
      (∃ ε > 0, Metric.ball (0 : R3) ε ⊆ sliceMap '' M.closedStar v))


def IsSSBCExtractedSurfFam (M : ZHCombMan3) (Sigma_set : Set (Fin M.n → ℝ))
    (k : ℕ) (S_comp : Fin k → PBTCCombSurf2)
    (ι_comp : (i : Fin k) → Fin (S_comp i).n → Fin M.n) : Prop :=
  (∀ i : Fin k,
    IsPBTCClosedOrientSurf2 (S_comp i) ∧
    IsPreconnected (S_comp i).carrier ∧
    Function.Injective (ι_comp i) ∧
    (∀ f ∈ (S_comp i).tris, ∃ t ∈ M.tets, (pbtcTriFinset f).image (ι_comp i) ⊆ zhTetFinset t)) ∧
  (∀ i₁ i₂ : Fin k, i₁ ≠ i₂ →
    Disjoint (pbtcPushLinear (ι_comp i₁) '' (S_comp i₁).carrier)
             (pbtcPushLinear (ι_comp i₂) '' (S_comp i₂).carrier)) ∧
  (⋃ i : Fin k, pbtcPushLinear (ι_comp i) '' (S_comp i).carrier) = Sigma_set ∧
  (∀ s : Finset (Fin M.n),
    s ∈ (List.finRange k).flatMap (fun i =>
        (S_comp i).tris.map (fun f => (pbtcTriFinset f).image (ι_comp i))) ↔
      (s.card = 3 ∧ (∃ t ∈ M.tets, s ⊆ zhTetFinset t) ∧ zhSimplexCarrier M.n s ⊆ Sigma_set))

noncomputable def srbCubeNorm (x : R3) : ℝ :=
  max (|x 0|) (max (|x 1|) (|x 2|))


noncomputable def srbRhoTri (u0 u1 : ℝ) : ℝ :=
  max (1 - 3 * u0) (max (1 - 3 * u1) (3 * (u0 + u1) - 2))


noncomputable def srbScaleU (c u0 u1 : ℝ) : ℝ × ℝ :=
  (1 / 3 + c * (u0 - 1 / 3), 1 / 3 + c * (u1 - 1 / 3))


noncomputable def srbClampRho (ρ₀ s : ℝ) : ℝ :=
  max ρ₀ (9 / 8) + s * (ρ₀ - max ρ₀ (9 / 8))


noncomputable def srbClampSigma (σ₀ s : ℝ) : ℝ :=
  max (-(11 / 8 : ℝ)) (min (11 / 8) σ₀) + s * (σ₀ - max (-(11 / 8 : ℝ)) (min (11 / 8) σ₀))


noncomputable def srbInvS (ρ σ : ℝ) : ℝ :=
  8 * max 0 (max (9 / 8 - ρ) (|σ| - 11 / 8))


noncomputable def srbInvRho0 (ρ σ : ℝ) : ℝ :=
  let ra := max ρ (9 / 8)
  ra + (ρ - ra) / srbInvS ρ σ


noncomputable def srbInvSigma0 (ρ σ : ℝ) : ℝ :=
  let sa := max (-(11 / 8 : ℝ)) (min (11 / 8) σ)
  sa + (σ - sa) / srbInvS ρ σ


noncomputable def srbClamp3 (c : R3) (s : ℝ) : R3 :=
  let ρ₀ := srbRhoTri (c 0) (c 1)
  let ρ := srbClampRho ρ₀ s
  let σ := srbClampSigma (c 2) s
  let u' := srbScaleU (ρ / ρ₀) (c 0) (c 1)
  BraidClosure.mkR3 u'.1 u'.2 (σ + 3 / 2)


noncomputable def srbInvClamp3 (w : R3) : R3 × ℝ :=
  let ρ := srbRhoTri (w 0) (w 1)
  let σ := w 2 - 3 / 2
  let ρ₀ := srbInvRho0 ρ σ
  let σ₀ := srbInvSigma0 ρ σ
  let u₀ := srbScaleU (ρ₀ / ρ) (w 0) (w 1)
  (BraidClosure.mkR3 u₀.1 u₀.2 σ₀, srbInvS ρ σ)


def srbDExtWide : Set R3 :=
  {w : R3 | -(1 / 12 : ℝ) ≤ w 0 ∧ -(1 / 12 : ℝ) ≤ w 1 ∧
    w 0 + w 1 ≤ 13 / 12 ∧ 0 ≤ w 2 ∧ w 2 ≤ 3}


noncomputable def srbExtTube {n : ℕ} (Φ_wide : R3 → (Fin n → ℝ)) (w : R3) : (Fin n → ℝ) × ℝ :=
  if w 2 ≤ 1 then (Φ_wide (BraidClosure.mkR3 (w 0) (w 1) 0), w 2 - 1)
  else if w 2 ≤ 2 then (Φ_wide (BraidClosure.mkR3 (w 0) (w 1) (w 2 - 1)), 0)
  else (Φ_wide (BraidClosure.mkR3 (w 0) (w 1) 1), 2 - w 2)


noncomputable def srbPhiTube {n : ℕ} (H_col : ((Fin n → ℝ) × ℝ) → (Fin n → ℝ))
    (Φ_wide : R3 → (Fin n → ℝ)) (u : R3) : Fin n → ℝ :=
  H_col (srbExtTube Φ_wide (BraidClosure.mkR3 (u 0) (u 1) (3 * u 2)))


noncomputable def srbBp (B₀ B₁ B₂ : R3) (k : Fin 3) : R3 :=
  match k.val with
  | 0 => (2 / 3 : ℝ) • B₀ + (1 / 6 : ℝ) • B₁ + (1 / 6 : ℝ) • B₂
  | 1 => (1 / 6 : ℝ) • B₀ + (2 / 3 : ℝ) • B₁ + (1 / 6 : ℝ) • B₂
  | _ => (1 / 6 : ℝ) • B₀ + (1 / 6 : ℝ) • B₁ + (2 / 3 : ℝ) • B₂


noncomputable def srbBetaPlus (B₀ B₁ B₂ : R3) (u0 u1 : ℝ) : R3 :=
  (1 - u0 - u1) • srbBp B₀ B₁ B₂ 0 + u0 • srbBp B₀ B₁ B₂ 1 + u1 • srbBp B₀ B₁ B₂ 2


noncomputable def srbUPlus (B₀ B₁ B₂ y : R3) : ℝ × ℝ :=
  let P₀ := srbBp B₀ B₁ B₂ 0
  let P₁ := srbBp B₀ B₁ B₂ 1
  let P₂ := srbBp B₀ B₁ B₂ 2
  let det := (P₁ 0 - P₀ 0) * (P₂ 1 - P₀ 1) - (P₁ 1 - P₀ 1) * (P₂ 0 - P₀ 0)
  let dx := y 0 - P₀ 0
  let dy := y 1 - P₀ 1
  ((dx * (P₂ 1 - P₀ 1) - dy * (P₂ 0 - P₀ 0)) / det,
   ((P₁ 0 - P₀ 0) * dy - (P₁ 1 - P₀ 1) * dx) / det)


noncomputable def srbRhoHatPlus (B₀ B₁ B₂ y : R3) : ℝ :=
  let u := srbUPlus B₀ B₁ B₂ y
  max (srbRhoTri u.1 u.2) (10 * (y 2 + 1 / 8))


noncomputable def srbBetaIn (u0 u1 : ℝ) : R3 :=
  BraidClosure.mkR3 (11 / 48 + u0 / 8) (11 / 48 + u1 / 8) (3 / 16)


noncomputable def srbUIn (q : R3) : ℝ × ℝ :=
  (8 * (q 0 - 11 / 48), 8 * (q 1 - 11 / 48))


noncomputable def srbRhoHatIn (q : R3) : ℝ :=
  let u := srbUIn q
  max (srbRhoTri u.1 u.2) (48 * (q 2 - 3 / 16))


noncomputable def srbFlip (b_flip : Bool) (u : R3) : R3 :=
  if b_flip then BraidClosure.mkR3 (u 1) (u 0) (u 2) else u


noncomputable def srbPiBic (Ψ_star : R3 → R3) (x : R3) : R3 × ℝ :=
  (Ψ_star ((srbCubeNorm x)⁻¹ • x), 2 * srbCubeNorm x - 1)


noncomputable def srbPiBicInv (Ψ_star_inv : R3 → R3) (y₀ : R3) (s : ℝ) : R3 :=
  ((s + 1) / 2) • Ψ_star_inv y₀

noncomputable def ssbccpBoxCell (a b : ℝ) : PolyCell3 :=
  [(BraidClosure.mkR3 1 0 0, a), (BraidClosure.mkR3 (-1) 0 0, a),
   (BraidClosure.mkR3 0 1 0, a), (BraidClosure.mkR3 0 (-1) 0, a),
   (BraidClosure.mkR3 0 0 1, b), (BraidClosure.mkR3 0 0 (-1), b)]


noncomputable def ssbccpYSym (r u : ℝ) : ℝ :=
  if 0 ≤ u then min (2 * u) (u + r - 1) else max (2 * u) (u - (r - 1))


noncomputable def ssbccpEtaSym (r y : ℝ) : ℝ :=
  if 0 ≤ y then max (y / 2) (y - (r - 1)) else min (y / 2) (y + (r - 1))


noncomputable def ssbccpRhoSym2D (x₀ x₁ : ℝ) : ℝ × ℝ :=
  let r := max (|x₀|) (|x₁|)
  if x₀ = r then (1, ssbccpEtaSym r x₁)
  else if x₁ = r then (ssbccpEtaSym r x₀, 1)
  else if -x₀ = r then (-1, ssbccpEtaSym r x₁)
  else (ssbccpEtaSym r x₀, -1)


noncomputable def ssbccpISym2D (r : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  if q.1 = 1 then (r, ssbccpYSym r q.2)
  else if q.2 = 1 then (ssbccpYSym r q.1, r)
  else if q.1 = -1 then (-r, ssbccpYSym r q.2)
  else (ssbccpYSym r q.1, -r)


noncomputable def ssbccpBicInvPair {N : ZHCombMan3} {m : ℕ}
    (S_fam : Fin m → PBTCCombSurf2)
    (bic_fam : (j : Fin m) → (Fin (S_fam j).n → ℝ) × ℝ → (Fin N.n → ℝ))
    (j : Fin m) (w : Fin N.n → ℝ) : (Fin (S_fam j).n → ℝ) × ℝ :=
  letI := Classical.propDecidable
  if h : ∃ q ∈ (S_fam j).carrier ×ˢ Set.Icc (-2 : ℝ) 2, bic_fam j q = w then
    Classical.choose h
  else
    (0, 0)


noncomputable def ssbccpEHat {N : ZHCombMan3} {m : ℕ}
    (S_fam : Fin m → PBTCCombSurf2)
    (bic_fam : (j : Fin m) → (Fin (S_fam j).n → ℝ) × ℝ → (Fin N.n → ℝ))
    (j_a : Fin m) (E_N : R3 → (Fin N.n → ℝ)) (x : R3) : Fin N.n → ℝ :=
  let r := max (|x 0|) (|x 1|)
  if r ≤ 1 then E_N x
  else
    let q := ssbccpRhoSym2D (x 0) (x 1)
    let q_rim := BraidClosure.mkR3 q.1 q.2 (x 2)
    let u := (ssbccpBicInvPair S_fam bic_fam j_a (E_N q_rim)).1
    bic_fam j_a (u, 3 - 2 * r)


def ssbccpX0 {N : ZHCombMan3} {m : ℕ}
    (S_fam : Fin m → PBTCCombSurf2)
    (ι_fam : (j : Fin m) → Fin (S_fam j).n → Fin N.n)
    (E_hat : R3 → (Fin N.n → ℝ)) (j_a : Fin m) : Set (Fin N.n → ℝ) :=
  ((pbtcPushLinear (ι_fam j_a) '' (S_fam j_a).carrier) \
    E_hat '' {x ∈ ssbcPlugBox | |x 2| < 1 / 2}) ∪
  E_hat '' ssbcLidPos ∪ E_hat '' ssbcLidNeg


def ssbccpSAll {N : ZHCombMan3} {m : ℕ}
    (S_fam : Fin m → PBTCCombSurf2)
    (ι_fam : (j : Fin m) → Fin (S_fam j).n → Fin N.n)
    (E_hat : R3 → (Fin N.n → ℝ)) (j_a : Fin m) : Set (Fin N.n → ℝ) :=
  ssbccpX0 S_fam ι_fam E_hat j_a ∪
    ⋃ j ∈ (Finset.univ.erase j_a), (pbtcPushLinear (ι_fam j) '' (S_fam j).carrier)


def ssbccpCupPlusSet : Set R3 :=
  ssbcLidPos ∪ {x : R3 | max (|x 0|) (|x 1|) = 3 / 2 ∧ 1 / 2 ≤ x 2 ∧ x 2 ≤ 1}


def ssbccpCupMinusSet : Set R3 :=
  ssbcLidNeg ∪ {x : R3 | max (|x 0|) (|x 1|) = 3 / 2 ∧ -1 ≤ x 2 ∧ x 2 ≤ -(1 / 2)}


noncomputable def ssbccpRLid (r tp : ℝ) : ℝ :=
  if 0 ≤ tp then max (r - tp / 8) ((r + 1) / 2) else min (r - tp / 8) (2 * r - 1)


noncomputable def ssbccpRLidInv (rp tp : ℝ) : ℝ :=
  if 0 ≤ tp then min (rp + tp / 8) (2 * rp - 1) else max (rp + tp / 8) ((rp + 1) / 2)


noncomputable def ssbccpZWall34 (z tp : ℝ) : ℝ :=
  if 3 / 4 ≤ z then z
  else if 0 ≤ tp then min (z + tp / 8) ((z + 3 / 4) / 2)
  else max (z + tp / 8) (2 * z - 3 / 4)


noncomputable def ssbccpZWall34Inv (zp tp : ℝ) : ℝ :=
  if 3 / 4 ≤ zp then zp
  else if 0 ≤ tp then max (zp - tp / 8) (2 * zp - 3 / 4)
  else min (zp - tp / 8) ((zp + 3 / 4) / 2)


noncomputable def ssbccpCupPlusFwd (x : R3) (τ : ℝ) : R3 :=
  let tp := τ / 2
  let r := max (|x 0|) (|x 1|)
  if x 2 = 1 / 2 ∧ r ≤ 3 / 2 then
    if r ≤ 1 then BraidClosure.mkR3 (x 0) (x 1) (1 / 2 + tp / 8)
    else
      let q := ssbccpRhoSym2D (x 0) (x 1)
      let xy := ssbccpISym2D (ssbccpRLid r tp) q
      BraidClosure.mkR3 xy.1 xy.2 (1 / 2 + tp / 8)
  else
    let q := ssbccpRhoSym2D (x 0) (x 1)
    let xy := ssbccpISym2D (3 / 2 - tp / 8) q
    BraidClosure.mkR3 xy.1 xy.2 (ssbccpZWall34 (x 2) tp)


noncomputable def ssbccpCupPlusInv (y : R3) : R3 × ℝ :=
  let rp := max (|y 0|) (|y 1|)
  if rp + y 2 ≤ 2 then
    let tp := 8 * (y 2 - 1 / 2)
    if rp ≤ 1 then (BraidClosure.mkR3 (y 0) (y 1) (1 / 2), 2 * tp)
    else
      let q := ssbccpRhoSym2D (y 0) (y 1)
      let xy := ssbccpISym2D (ssbccpRLidInv rp tp) q
      (BraidClosure.mkR3 xy.1 xy.2 (1 / 2), 2 * tp)
  else
    let tp := 8 * (3 / 2 - rp)
    let q := ssbccpRhoSym2D (y 0) (y 1)
    let xy := ssbccpISym2D (3 / 2) q
    (BraidClosure.mkR3 xy.1 xy.2 (ssbccpZWall34Inv (y 2) tp), 2 * tp)


noncomputable def ssbccpPlugInv {N : ZHCombMan3}
    (E_hat : R3 → (Fin N.n → ℝ)) (w : Fin N.n → ℝ) : R3 :=
  letI := Classical.propDecidable
  if h : ∃ x ∈ ssbcPlugBox, E_hat x = w then Classical.choose h else 0


noncomputable def ssbccpBAll {N : ZHCombMan3} {m : ℕ}
    (S_fam : Fin m → PBTCCombSurf2)
    (ι_fam : (j : Fin m) → Fin (S_fam j).n → Fin N.n)
    (bic_fam : (j : Fin m) → (Fin (S_fam j).n → ℝ) × ℝ → (Fin N.n → ℝ))
    (E_hat : R3 → (Fin N.n → ℝ))
    (q : (Fin N.n → ℝ) × ℝ) : Fin N.n → ℝ :=
  letI := Classical.propDecidable
  let p := q.1
  let τ := q.2
  if p ∈ E_hat '' ssbccpCupPlusSet then
    E_hat (ssbccpCupPlusFwd (ssbccpPlugInv E_hat p) τ)
  else if p ∈ E_hat '' ssbccpCupMinusSet then
    E_hat (reflectZ (ssbccpCupPlusFwd (reflectZ (ssbccpPlugInv E_hat p)) τ))
  else if h : ∃ j : Fin m, p ∈ pbtcPushLinear (ι_fam j) '' (S_fam j).carrier then
    let j := Classical.choose h
    bic_fam j ((ssbccpBicInvPair S_fam bic_fam j p).1, τ / 8)
  else p


noncomputable def ssbccpCollarInv {N : ZHCombMan3}
    (S_all : Set (Fin N.n → ℝ))
    (B_all : (Fin N.n → ℝ) × ℝ → (Fin N.n → ℝ))
    (w : Fin N.n → ℝ) : (Fin N.n → ℝ) × ℝ :=
  letI := Classical.propDecidable
  if h : ∃ q ∈ S_all ×ˢ Set.Icc (-2 : ℝ) 2, B_all q = w then Classical.choose h else (w, 0)


def ssbccpUPosNew {N : ZHCombMan3}
    (U_pos : Set (Fin N.n → ℝ)) (E_hat : R3 → (Fin N.n → ℝ)) : Set (Fin N.n → ℝ) :=
  U_pos \ E_hat '' {x ∈ ssbcPlugBox | |x 2| ≤ 1 / 2 ∧ max (|x 0|) (|x 1|) ≤ 3 / 2}


def ssbccpUNegNew {N : ZHCombMan3}
    (U_neg : Set (Fin N.n → ℝ)) (E_hat : R3 → (Fin N.n → ℝ)) : Set (Fin N.n → ℝ) :=
  U_neg ∪ E_hat '' {x : R3 | |x 2| < 1 / 2 ∧ max (|x 0|) (|x 1|) < 7 / 4}


def SSBCCP3DPAEngineSpec : Prop :=
  (∀ (H_X : PolyCell3) (n : ℕ) (F : R3 → (Fin n → ℝ))
     (pieces : List (PolyCell3 × (R3 →ᵃ[ℝ] (Fin n → ℝ)))),
    let X := polyCellSet H_X
    (interior X).Nonempty →
    ContinuousOn F X →
    (∀ x ∈ X, ∃ p ∈ pieces, x ∈ polyCellSet p.1) →
    (∀ p ∈ pieces, Set.EqOn F p.2 (X ∩ polyCellSet p.1)) →
    IsZHChartPAOn X F) ∧
  (∀ (H_X : PolyCell3) (F : R3 → R3)
     (pieces : List (PolyCell3 × (R3 →ᵃ[ℝ] R3))),
    let X := polyCellSet H_X
    (interior X).Nonempty →
    ContinuousOn F X →
    (∀ x ∈ X, ∃ p ∈ pieces, x ∈ polyCellSet p.1) →
    (∀ p ∈ pieces, Set.EqOn F p.2 (X ∩ polyCellSet p.1)) →
    IsPiecewiseAffineMapOn X F) ∧
  (∀ (H_X : PolyCell3) (F : R3 → R3),
    let X := polyCellSet H_X
    (interior X).Nonempty →
    IsPiecewiseAffineMapOn X F →
    Set.InjOn F X →
    ∀ O : Set R3, IsOpen O → O ⊆ interior X → IsOpen (F '' O)) ∧
  (∀ (N : ZHCombMan3) (H_X : PolyCell3) (E : R3 → (Fin N.n → ℝ)),
    let X := polyCellSet H_X
    IsPECSStarAffineMan3 N →
    (interior X).Nonempty →
    IsZHChartPAOn X E →
    Set.InjOn E X →
    Set.MapsTo E X N.carrier →
    ∀ O : Set R3, IsOpen O → O ⊆ interior X →
      ∃ O_amb : Set (Fin N.n → ℝ), IsOpen O_amb ∧ O_amb ∩ N.carrier = E '' O)


def SSBCCPPlugInterface (N : ZHCombMan3) (m : ℕ)
    (S_fam : Fin m → PBTCCombSurf2)
    (ι_fam : (j : Fin m) → Fin (S_fam j).n → Fin N.n)
    (bic_fam : (j : Fin m) → (Fin (S_fam j).n → ℝ) × ℝ → (Fin N.n → ℝ))
    (U_pos U_neg : Set (Fin N.n → ℝ))
    (u_N : Fin N.n → ℝ) (c_in c_out : ℝ) (j_a : Fin m)
    (E_N : R3 → (Fin N.n → ℝ)) : Prop :=
  let S_orig : Fin m → Set (Fin N.n → ℝ) := fun j => pbtcPushLinear (ι_fam j) '' (S_fam j).carrier
  let E_hat := ssbccpEHat S_fam bic_fam j_a E_N
  let X_rem := S_orig j_a \ E_hat '' {x ∈ ssbcPlugBox | |x 2| < 1 / 2}
  let X_0 := ssbccpX0 S_fam ι_fam E_hat j_a
  let S_all := ssbccpSAll S_fam ι_fam E_hat j_a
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
  (∀ q : ℝ × ℝ, max (|q.1|) (|q.2|) = 1 → ∀ z ∈ Set.Icc (-1 : ℝ) 1, ∀ r ∈ Set.Icc (1 : ℝ) 2,
    let q_rim := BraidClosure.mkR3 q.1 q.2 z
    let xy := ssbccpISym2D r q
    let u := (ssbccpBicInvPair S_fam bic_fam j_a (E_N q_rim)).1
    u ∈ (S_fam j_a).carrier ∧ E_hat (BraidClosure.mkR3 xy.1 xy.2 z) = bic_fam j_a (u, 3 - 2 * r)) ∧
  (∀ x ∈ ssbcPlugBox,
    (max (|x 0|) (|x 1|) < 3 / 2 → E_hat x ∈ U_pos) ∧
    (3 / 2 < max (|x 0|) (|x 1|) → E_hat x ∈ U_neg))


def SSBCCPBicollarEvalInterface (N : ZHCombMan3) (m : ℕ)
    (S_fam : Fin m → PBTCCombSurf2)
    (ι_fam : (j : Fin m) → Fin (S_fam j).n → Fin N.n)
    (bic_fam : (j : Fin m) → (Fin (S_fam j).n → ℝ) × ℝ → (Fin N.n → ℝ))
    (U_pos U_neg : Set (Fin N.n → ℝ))
    (u_N : Fin N.n → ℝ) (c_in c_out : ℝ) (j_a : Fin m)
    (E_N : R3 → (Fin N.n → ℝ)) : Prop :=
  let S_orig : Fin m → Set (Fin N.n → ℝ) := fun j => pbtcPushLinear (ι_fam j) '' (S_fam j).carrier
  let E_hat := ssbccpEHat S_fam bic_fam j_a E_N
  let X_0 := ssbccpX0 S_fam ι_fam E_hat j_a
  let S_all := ssbccpSAll S_fam ι_fam E_hat j_a
  let B_all := ssbccpBAll S_fam ι_fam bic_fam E_hat
  let π_surf := fun w => (ssbccpCollarInv S_all B_all w).1
  let τ_B := fun w => (ssbccpCollarInv S_all B_all w).2
  let U_pos_new := ssbccpUPosNew U_pos E_hat
  let U_neg_new := ssbccpUNegNew U_neg E_hat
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
  (∀ x ∈ ssbccpCupPlusSet, ∀ τ ∈ Set.Icc (-2 : ℝ) 2,
    B_all (E_hat x, τ) = E_hat (ssbccpCupPlusFwd x τ)) ∧
  (∀ x ∈ ssbccpCupMinusSet, ∀ τ ∈ Set.Icc (-2 : ℝ) 2,
    B_all (E_hat x, τ) = E_hat (reflectZ (ssbccpCupPlusFwd (reflectZ x) τ))) ∧
  (∀ y ∈ ssbcPlugBox, ∀ I : Set ℝ, I ⊆ Set.Icc (-2 : ℝ) 2 →
    (E_hat y ∈ B_all '' (S_all ×ˢ I) ↔ ssbcTauPlug y ∈ I)) ∧
  (∀ y ∈ ssbcPlugBox, ssbcTauPlug y ∈ Set.Icc (-2 : ℝ) 2 →
    τ_B (E_hat y) = ssbcTauPlug y ∧
    ((0 < y 2 → π_surf (E_hat y) = E_hat (ssbccpCupPlusInv y).1) ∧
     (y 2 < 0 → π_surf (E_hat y) = E_hat (reflectZ (ssbccpCupPlusInv (reflectZ y)).1)))) ∧
  (∀ j : Fin m, ∀ u ∈ (S_fam j).carrier, ∀ τ ∈ Set.Icc (-2 : ℝ) 2,
    (j ≠ j_a ∨ pbtcPushLinear (ι_fam j) u ∉ E_hat '' {x ∈ ssbcPlugBox | |x 2| < 3 / 4}) →
    B_all (pbtcPushLinear (ι_fam j) u, τ) = bic_fam j (u, τ / 8) ∧
    (j = j_a → pbtcPushLinear (ι_fam j) u ∉ E_hat '' {x ∈ ssbcPlugBox | |x 2| < 3 / 4} →
      bic_fam j (u, τ / 8) ∉ E_hat '' {x ∈ ssbcPlugBox | |x 2| < 3 / 4}))

noncomputable def fc1scPrefixShellPush (α₁ α₂ : ℝ) (u : R3) : R3 :=
  let s₀ : ℝ := (α₁ - 1 / 4) / (α₂ - 1 / 4)
  let l₀ : ℝ := 1 - u 0 - u 1 - u 2
  let l₁ : ℝ := u 0
  let l₂ : ℝ := u 1
  let l₃ : ℝ := u 2
  let μ : ℝ := min (min l₀ l₁) (min l₂ l₃)
  let d₀ : ℝ := l₀ - μ
  let d₁ : ℝ := l₁ - μ
  let d₂ : ℝ := l₂ - μ
  let d₃ : ℝ := l₃ - μ
  let P₁ : ℝ := d₀
  let P₂ : ℝ := d₀ + d₁
  let P₃ : ℝ := d₀ + d₁ + d₂
  let r : ℝ := d₀ + d₁ + d₂ + d₃
  let ell : ℝ := max 0 (s₀ * (α₂ - r))
  let P'₁ : ℝ := P₁ + min P₁ ell
  let P'₂ : ℝ := P₂ + min P₂ ell
  let P'₃ : ℝ := P₃ + min P₃ ell
  let r' : ℝ := r + min r ell
  let μ' : ℝ := (1 - r') / 4
  BraidClosure.mkR3 (μ' + (P'₂ - P'₁)) (μ' + (P'₃ - P'₂)) (μ' + (r' - P'₃))


noncomputable def fc1scTetReadout {n : ℕ} (t₀ : Fin n × Fin n × Fin n × Fin n) :
    (Fin n → ℝ) →ₗ[ℝ] R3 where
  toFun y := BraidClosure.mkR3 (y t₀.2.1) (y t₀.2.2.1) (y t₀.2.2.2)
  map_add' x y := by
    ext i; fin_cases i <;> simp [BraidClosure.mkR3, PiLp.add_apply]
  map_smul' r x := by
    ext i; fin_cases i <;> simp [BraidClosure.mkR3, PiLp.smul_apply, smul_eq_mul]


noncomputable def fc1scTetMinCoord {n : ℕ} (t₀ : Fin n × Fin n × Fin n × Fin n)
    (y : Fin n → ℝ) : ℝ :=
  min (min (y t₀.1) (y t₀.2.1)) (min (y t₀.2.2.1) (y t₀.2.2.2))


def FC1SCPushShellGeomSpec (α₁ α₂ : ℝ) : Prop :=
  let ψ := fc1scPrefixShellPush α₁ α₂
  (∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ u : R3,
    (u ∈ wtClosedHomTet α ↔ (u ∈ stdTetSet3 ∧ wtTetGauge u ≤ α)) ∧
    (u ∈ wtOpenHomTet α ↔ (u ∈ stdTetSet3 ∧ wtTetGauge u < α)) ∧
    (u ∈ wtBdryHomTet α ↔ (u ∈ stdTetSet3 ∧ wtTetGauge u = α))) ∧
  (∀ u : R3,
    wtTetGauge u = 1 - 4 * min (min (1 - u 0 - u 1 - u 2) (u 0)) (min (u 1) (u 2))) ∧
  Continuous ψ ∧
  Set.MapsTo ψ (stdTetSet3 \ wtOpenHomTet (1 / 4)) (stdTetSet3 \ wtOpenHomTet α₁) ∧
  Set.InjOn ψ (stdTetSet3 \ wtOpenHomTet (1 / 4)) ∧
  (∀ u ∈ stdTetSet3 \ wtOpenHomTet (1 / 4),
    u ∉ wtBdryHomTet (1 / 4) → ψ u ∉ wtClosedHomTet α₁) ∧
  (∀ u : R3, α₂ ≤ wtTetGauge u → ψ u = u) ∧
  (∀ u ∈ stdTetSet3 \ wtOpenHomTet (1 / 4),
    wtTetGauge u ≤ α₂ → wtTetGauge (ψ u) ≤ α₂) ∧
  (∀ (X : Set R3) (cells : List PolyCell3) (planes : List (R3 × ℝ)),
    IsPolyCellPartition X cells →
    let cells' := ocSplitPolyCellsMany planes cells
    IsPolyCellPartition X cells' ∧
    (∀ H' ∈ cells', ∃ H ∈ cells, polyCellSet H' ⊆ polyCellSet H) ∧
    (∀ H' ∈ cells', ∀ p ∈ planes,
      (∀ q ∈ polyCellSet H', inner ℝ p.1 q ≤ p.2) ∨
      (∀ q ∈ polyCellSet H', p.2 ≤ inner ℝ p.1 q))) ∧
  (∀ (X : Set R3) (cells : List PolyCell3) (F : R3 → R3),
    IsPolyCellPartition X cells →
    (∀ H ∈ cells, ∃ U_H : R3 →ᵃ[ℝ] R3, Set.EqOn F U_H (polyCellSet H)) →
    ∃ cells' : List PolyCell3,
      IsPolyCellPartition X cells' ∧
      (∀ H' ∈ cells', ∃ H ∈ cells, polyCellSet H' ⊆ polyCellSet H) ∧
      (∀ H' ∈ cells', ∃ V_H' : R3 →ᵃ[ℝ] R3, Set.EqOn (ψ ∘ F) V_H' (polyCellSet H'))) ∧
  (∀ T : Tet3,
    Set.InjOn (fun b : Fin 4 → ℝ => b 0 • T.1 + b 1 • T.2.1 + b 2 • T.2.2.1 + b 3 • T.2.2.2)
      {b : Fin 4 → ℝ | (∀ j : Fin 4, 0 ≤ b j) ∧ ∑ j : Fin 4, b j = 1} →
    tetDet T ≠ 0 ∧
    let T_pos : Tet3 := if 0 < tetDet T then T else (T.1, T.2.1, T.2.2.2, T.2.2.1)
    0 < tetDet T_pos ∧
    (∀ b : Fin 4 → ℝ, (∀ j : Fin 4, 0 ≤ b j) → ∑ j : Fin 4, b j = 1 →
      b 0 • T.1 + b 1 • T.2.1 + b 2 • T.2.2.1 + b 3 • T.2.2.2 ∈ polyCellSet (tetCell T_pos)) ∧
    (∀ x ∈ polyCellSet (tetCell T_pos),
      0 ≤ tetBary0 T_pos x ∧ 0 ≤ tetBary1 T_pos x ∧
      0 ≤ tetBary2 T_pos x ∧ 0 ≤ tetBary3 T_pos x ∧
      tetBary0 T_pos x + tetBary1 T_pos x + tetBary2 T_pos x + tetBary3 T_pos x = 1 ∧
      x = tetBary0 T_pos x • T_pos.1 + tetBary1 T_pos x • T_pos.2.1 +
          tetBary2 T_pos x • T_pos.2.2.1 + tetBary3 T_pos x • T_pos.2.2.2))


def FC1SCPushedMapsTopSpec (W₁₁ : ZHCombMan3)
    (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
    (K₁ : ZHCombMan3)
    (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
    (X₀₁ : Finset (Fin K₁.n))
    (σ₁ : Fin K₁.n → ℤ)
    (M_split : ZHCombMan3)
    (π_split : (Fin M_split.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ))
    (emb_neg emb_pos : Fin K₁.n → Fin M_split.n)
    (C_star : Finset (Fin K₁.n))
    (ε_star : ℤ)
    (α₁ α₂ η_col : ℝ)
    (E_Δ E_plus : R3 → (Fin M_split.n → ℝ))
    (E_safe : R3 → (Fin K₁.n → ℝ)) : Prop :=
  let S_all := surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁)
  let S_Cstar := surf2Carrier K₁.n ((fc1SurfTris K₁ X₀₁).filter (fun f => decide (f ⊆ C_star)))
  let emb_opp : Fin K₁.n → Fin M_split.n := if ε_star = 1 then emb_neg else emb_pos
  let tris_side := (fc1SurfTris K₁ X₀₁).map
    (fun f => f.image (if ε_star = 1 then emb_pos else emb_neg))
  let S_side_all := surf2Carrier M_split.n tris_side
  C_star ∈ fc1SurfComps K₁ X₀₁ ∧
  (ε_star = -1 ∨ ε_star = 1) ∧
  3 / 8 < α₁ ∧ α₁ < α₂ ∧ α₂ < 1 / 2 ∧
  η_col ∈ Set.Ioo (0 : ℝ) (1 / 4) ∧
  IsZHChartPAOn (closedCube3 1) E_Δ ∧
  E_Δ '' closedCube3 1 ⊆ M_split.carrier ∧
  (∀ t ∈ K₁.tets, (zhTetFinset t ∩ X₀₁).Nonempty →
    ∀ w ∈ zhSimplexCarrier K₁.n (zhTetFinset t),
      fc1scTetMinCoord t₀ (ι₁ w) < (1 - α₂) / 4) ∧
  (∀ q ∈ closedCube3 1,
    let y := ι₁ (π_split (E_Δ q))
    (fc1scTetMinCoord t₀ y ≤ (1 - α₂) / 4 →
      E_plus q = E_Δ q ∧ E_safe q = π_split (E_Δ q)) ∧
    ((1 - α₂) / 4 ≤ fc1scTetMinCoord t₀ y →
      y ∈ zhSimplexCarrier W₁₁.n (zhTetFinset t₀) ∧
      ι₁ (E_safe q) =
        zhStdTetEmbed W₁₁.n t₀ (fc1scPrefixShellPush α₁ α₂ (fc1scTetReadout t₀ y)) ∧
      (1 - α₂) / 4 ≤ fc1scTetMinCoord t₀ (ι₁ (E_safe q)))) ∧
  (∀ q ∈ closedCube3 1, E_safe q = π_split (E_plus q)) ∧
  ContinuousOn E_plus (closedCube3 1) ∧
  Set.InjOn E_plus (closedCube3 1) ∧
  E_plus '' closedCube3 1 ⊆ M_split.carrier ∧
  (∀ q ∈ closedCube3 1, E_plus q ∈ M_split.bdryCarrier ↔ max (|q 0|) (|q 1|) = 1) ∧
  (∀ q ∈ closedCube3 1, max (|q 0|) (|q 1|) = 1 → E_plus q ∈ S_side_all) ∧
  (∀ q ∈ closedCube3 1, (∑ x ∈ X₀₁, E_plus q (emb_opp x)) ≤ 1 - 4 * η_col) ∧
  ContinuousOn E_safe (closedCube3 1) ∧
  Set.InjOn E_safe (closedCube3 1) ∧
  E_safe '' closedCube3 1 ⊆ K₁.carrier \ K₁.bdryCarrier ∧
  Disjoint (ι₁ '' (E_safe '' closedCube3 1))
    (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α₁) ∧
  (∀ q ∈ closedCube3 1, E_safe q ∈ S_all ↔ max (|q 0|) (|q 1|) = 1) ∧
  (∀ q ∈ closedCube3 1, max (|q 0|) (|q 1|) = 1 → E_safe q ∈ S_Cstar) ∧
  ¬ IsZHNullhomotopicLoopIn S_Cstar (fun s => E_safe (zhSqRim s)) ∧
  (∀ q ∈ closedCube3 1, max (|q 0|) (|q 1|) < 1 →
    1 - 2 * η_col ≤ fc1sMu K₁ X₀₁ (E_safe q) →
    ∀ t ∈ K₁.tets, (zhTetFinset t ∩ X₀₁).Nonempty →
      E_safe q ∈ zhSimplexCarrier K₁.n (zhTetFinset t) →
      ∀ v ∈ zhTetFinset t \ X₀₁, σ₁ v = ε_star)

def fc1tsMidSet (n₀ : ℕ) {m : ℕ} (r : ℕ) (J : Finset (Fin m)) : Finset (Fin (n₀ + r)) :=
  Finset.univ.filter (fun v : Fin (n₀ + r) => ∃ j ∈ J, v.val = n₀ + j.val)


def fc1tsSimplexAt {n₀ m : ℕ} (r : ℕ) (V : Finset (Fin n₀)) (J : Finset (Fin m)) :
    Finset (Fin (n₀ + r)) :=
  V.image (@fc1tCast0 n₀ r) ∪ fc1tsMidSet n₀ r J


def fc1tsSymStep {n₀ m : ℕ} (j : Fin m) (p : Fin n₀ × Fin n₀)
    (P : List (Finset (Fin n₀) × Finset (Fin m))) :
    List (Finset (Fin n₀) × Finset (Fin m)) :=
  P.flatMap (fun vj =>
    if p.1 ∈ vj.1 ∧ p.2 ∈ vj.1 then
      [(vj.1.erase p.2, insert j vj.2), (vj.1.erase p.1, insert j vj.2)]
    else
      [vj])


def fc1tsSymFrom {n₀ m : ℕ} (e_fn : Fin m → Fin n₀ × Fin n₀) (r₀ : ℕ)
    (init : List (Finset (Fin n₀) × Finset (Fin m))) :
    ∀ (r : ℕ), r ≤ m → List (Finset (Fin n₀) × Finset (Fin m))
  | 0, _ => init
  | r + 1, hr1 =>
      if r < r₀ then
        init
      else
        fc1tsSymStep ⟨r, Nat.lt_of_succ_le hr1⟩ (e_fn ⟨r, Nat.lt_of_succ_le hr1⟩)
          (fc1tsSymFrom e_fn r₀ init r (Nat.le_of_succ_le hr1))

abbrev FC1KKuhnTriIdx (m : ℕ) : Type :=
  (Fin (2 * m) × Fin (2 * m)) × Fin 2


def fc1kKuhnTri (m : ℕ) (t : FC1KKuhnTriIdx m) : Finset (GridVert m) :=
  let ix := t.1.1
  let iy := t.1.2
  let v00 : GridVert m := (⟨ix.val, Nat.lt_succ_of_lt ix.isLt⟩, ⟨iy.val, Nat.lt_succ_of_lt iy.isLt⟩)
  let v10 : GridVert m := (⟨ix.val + 1, Nat.succ_lt_succ ix.isLt⟩, ⟨iy.val, Nat.lt_succ_of_lt iy.isLt⟩)
  let v01 : GridVert m := (⟨ix.val, Nat.lt_succ_of_lt ix.isLt⟩, ⟨iy.val + 1, Nat.succ_lt_succ iy.isLt⟩)
  let v11 : GridVert m := (⟨ix.val + 1, Nat.succ_lt_succ ix.isLt⟩, ⟨iy.val + 1, Nat.succ_lt_succ iy.isLt⟩)
  if t.2.val = 0 then {v00, v10, v11} else {v00, v01, v11}


def fc1kSimplices (m : ℕ) : Finset (Finset (GridVert m)) :=
  (Finset.univ : Finset (FC1KKuhnTriIdx m)).biUnion
    (fun t => (fc1kKuhnTri m t).powerset.erase ∅)


def fc1kND (m : ℕ) : ℕ :=
  (fc1kSimplices m).card


noncomputable def fc1kEquiv (m : ℕ) : ↥(fc1kSimplices m) ≃ Fin (fc1kND m) :=
  (fc1kSimplices m).equivFin


noncomputable def fc1kSimpOf (m : ℕ) (v : Fin (fc1kND m)) : Finset (GridVert m) :=
  ((fc1kEquiv m).symm v).1


noncomputable def fc1kCentroid2D (m : ℕ) (v : Fin (fc1kND m)) : ℝ × ℝ :=
  ((fc1kSimpOf m v).card : ℝ)⁻¹ • ∑ u ∈ fc1kSimpOf m v, gridVertNom2D m u


noncomputable def fc1kGeomD (m : ℕ) : (Fin (fc1kND m) → ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  Fintype.linearCombination ℝ (fc1kCentroid2D m)


def fc1kAllFlags (m : ℕ) :
    Finset (GridVert m × Finset (GridVert m) × Finset (GridVert m)) :=
  (Finset.univ : Finset (FC1KKuhnTriIdx m)).biUnion (fun t =>
    let τ := fc1kKuhnTri m t
    (τ.powersetCard 2).biUnion (fun e =>
      e.image (fun u => (u, e, τ))))


noncomputable def fc1kFlagTri (m : ℕ)
    (fl : {x // x ∈ fc1kAllFlags m}) : Finset (Fin (fc1kND m)) :=
  have h : ({fl.1.1} : Finset (GridVert m)) ∈ fc1kSimplices m ∧
      fl.1.2.1 ∈ fc1kSimplices m ∧
      fl.1.2.2 ∈ fc1kSimplices m := by
    rcases Finset.mem_biUnion.mp fl.2 with ⟨t, ht_univ, h_e⟩
    rcases Finset.mem_biUnion.mp h_e with ⟨e, he_pow, h_u⟩
    rcases Finset.mem_image.mp h_u with ⟨u, hu_e, h_eq⟩
    have h1 : fl.1.1 = u := congrArg Prod.fst h_eq.symm
    have h2 : fl.1.2.1 = e := congrArg (fun p => p.2.1) h_eq.symm
    have h3 : fl.1.2.2 = fc1kKuhnTri m t := congrArg (fun p => p.2.2) h_eq.symm
    rcases Finset.mem_powersetCard.mp he_pow with ⟨he_sub, _⟩
    rw [h1, h2, h3]
    exact ⟨Finset.mem_biUnion.mpr ⟨t, ht_univ, Finset.mem_erase.mpr
        ⟨Finset.singleton_ne_empty u, Finset.mem_powerset.mpr
          (Finset.singleton_subset_iff.mpr (he_sub hu_e))⟩⟩,
      Finset.mem_biUnion.mpr ⟨t, ht_univ, Finset.mem_erase.mpr
        ⟨Finset.ne_empty_of_mem hu_e, Finset.mem_powerset.mpr he_sub⟩⟩,
      Finset.mem_biUnion.mpr ⟨t, ht_univ, Finset.mem_erase.mpr
        ⟨Finset.ne_empty_of_mem (he_sub hu_e), Finset.mem_powerset.mpr Finset.Subset.rfl⟩⟩⟩
  {fc1kEquiv m ⟨{fl.1.1}, h.1⟩, fc1kEquiv m ⟨fl.1.2.1, h.2.1⟩, fc1kEquiv m ⟨fl.1.2.2, h.2.2⟩}


noncomputable def fc1kTrisOf (m : ℕ) (A : Finset (GridVert m)) :
    List (Finset (Fin (fc1kND m))) :=
  ((fc1kAllFlags m).attach.filter (fun fl => fl.1.1 ∈ A)).toList.map (fc1kFlagTri m)


noncomputable def fc1kTrisIntOf (m : ℕ) (U : Finset (GridVert m)) :
    List (Finset (Fin (fc1kND m))) :=
  ((fc1kAllFlags m).attach.filter (fun fl => fl.1.1 ∈ U ∧ fl.1.2.2 ⊆ U)).toList.map (fc1kFlagTri m)


noncomputable def fc1kTrisColOf (m : ℕ) (U : Finset (GridVert m)) :
    List (Finset (Fin (fc1kND m))) :=
  ((fc1kAllFlags m).attach.filter (fun fl => fl.1.1 ∈ U ∧ ¬ (fl.1.2.2 ⊆ U))).toList.map (fc1kFlagTri m)


noncomputable def fc1kLamBdry (m : ℕ) (U : Finset (GridVert m)) (w : Fin (fc1kND m) → ℝ) : ℝ :=
  let bdryV := (Finset.univ : Finset (Fin (fc1kND m))).filter
    (fun v => ∃ e ∈ surf2BdryEdges (fc1kND m) (fc1kTrisOf m U), v ∈ e)
  ∑ v ∈ bdryV, w v


noncomputable def fc1kCycOf (m : ℕ) (B : Finset (GridVert m)) : List (Fin (fc1kND m)) :=
  @dite _ (∃ cyc : List (Fin (fc1kND m)), IsBdryCycleWalk2 (fc1kND m) (fc1kTrisOf m B) cyc)
    (Classical.propDecidable _)
    (fun h => Classical.choose h)
    (fun _ => [])


def fc1kAdj (m : ℕ) (u v : GridVert m) : Prop :=
  u ≠ v ∧ ∃ t : FC1KKuhnTriIdx m, u ∈ fc1kKuhnTri m t ∧ v ∈ fc1kKuhnTri m t


def fc1kAdjIn (m : ℕ) (S : Finset (GridVert m)) (u v : GridVert m) : Prop :=
  u ∈ S ∧ v ∈ S ∧ fc1kAdj m u v


noncomputable def fc1kCompOf (m : ℕ) (S : Finset (GridVert m)) (u : GridVert m) :
    Finset (GridVert m) :=
  @Finset.filter _ (fun v => Relation.ReflTransGen (fc1kAdjIn m S) u v)
    (Classical.decPred _) S


noncomputable def fc1kCompsOf (m : ℕ) (S : Finset (GridVert m)) : List (Finset (GridVert m)) :=
  (S.image (fc1kCompOf m S)).toList


noncomputable def fc1kExtOf (m : ℕ) (U : Finset (GridVert m)) : Finset (GridVert m) :=
  let v00 : GridVert m := (⟨0, Nat.zero_lt_succ (2 * m)⟩, ⟨0, Nat.zero_lt_succ (2 * m)⟩)
  fc1kCompOf m (Finset.univ \ U) v00


noncomputable def fc1kFilledOf (m : ℕ) (U : Finset (GridVert m)) : Finset (GridVert m) :=
  Finset.univ \ fc1kExtOf m U


noncomputable def fc1kHolesOf (m : ℕ) (U : Finset (GridVert m)) : List (Finset (GridVert m)) :=
  fc1kCompsOf m (fc1kFilledOf m U \ U)


def IsFC1KPerimEdge0 (m : ℕ) (e : Finset (GridVert m)) : Prop :=
  (∃ ix : Fin (2 * m),
    e = {(⟨ix.val, Nat.lt_succ_of_lt ix.isLt⟩, ⟨0, Nat.zero_lt_succ (2 * m)⟩),
         (⟨ix.val + 1, Nat.succ_lt_succ ix.isLt⟩, ⟨0, Nat.zero_lt_succ (2 * m)⟩)} ∨
    e = {(⟨ix.val, Nat.lt_succ_of_lt ix.isLt⟩, ⟨2 * m, Nat.lt_succ_self (2 * m)⟩),
         (⟨ix.val + 1, Nat.succ_lt_succ ix.isLt⟩, ⟨2 * m, Nat.lt_succ_self (2 * m)⟩)}) ∨
  (∃ iy : Fin (2 * m),
    e = {(⟨0, Nat.zero_lt_succ (2 * m)⟩, ⟨iy.val, Nat.lt_succ_of_lt iy.isLt⟩),
         (⟨0, Nat.zero_lt_succ (2 * m)⟩, ⟨iy.val + 1, Nat.succ_lt_succ iy.isLt⟩)} ∨
    e = {(⟨2 * m, Nat.lt_succ_self (2 * m)⟩, ⟨iy.val, Nat.lt_succ_of_lt iy.isLt⟩),
         (⟨2 * m, Nat.lt_succ_self (2 * m)⟩, ⟨iy.val + 1, Nat.succ_lt_succ iy.isLt⟩)})


def IsFC1KPerimBdryEdge (m : ℕ) (E : Finset (Fin (fc1kND m))) : Prop :=
  ∃ (v_u v_e : Fin (fc1kND m)) (u : GridVert m) (e : Finset (GridVert m)),
    IsFC1KPerimEdge0 m e ∧
    u ∈ e ∧
    fc1kSimpOf m v_u = {u} ∧
    fc1kSimpOf m v_e = e ∧
    E = {v_u, v_e}


def IsFC1KDualBdryEdge (m : ℕ) (B : Finset (GridVert m)) (E : Finset (Fin (fc1kND m))) : Prop :=
  ∃ (v_e v_t : Fin (fc1kND m)) (x y : GridVert m) (t : FC1KKuhnTriIdx m),
    x ∈ B ∧ y ∉ B ∧
    fc1kSimpOf m v_e = {x, y} ∧
    fc1kSimpOf m v_t = fc1kKuhnTri m t ∧
    ({x, y} : Finset (GridVert m)) ⊆ fc1kKuhnTri m t ∧
    E = {v_e, v_t}

def FC1SA1CellInvAndScaleSpec (W₁₁ : ZHCombMan3)
    (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
    (K₁ : ZHCombMan3)
    (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
    (X₀₁ : Finset (Fin K₁.n))
    (η_col δ_sep : ℝ)
    (E_safe : R3 → (Fin K₁.n → ℝ))
    (cells_E : List PolyCell3)
    (t_of_cell : PolyCell3 → (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n))
    (δ_surg : ℝ) : Prop :=
  let S_all := surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁)
  let A_open := E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 1 ∧ |q 2| < 1 / 2}
  let slicePlanes : List (R3 × ℝ) :=
    [(BraidClosure.mkR3 1 0 0, -1), (BraidClosure.mkR3 1 0 0, 0), (BraidClosure.mkR3 1 0 0, 1),
     (BraidClosure.mkR3 0 1 0, -1), (BraidClosure.mkR3 0 1 0, 0), (BraidClosure.mkR3 0 1 0, 1),
     (BraidClosure.mkR3 0 0 1, -1), (BraidClosure.mkR3 0 0 1, -(3 / 4)),
     (BraidClosure.mkR3 0 0 1, -(1 / 2)), (BraidClosure.mkR3 0 0 1, 0),
     (BraidClosure.mkR3 0 0 1, 1 / 2), (BraidClosure.mkR3 0 0 1, 3 / 4),
     (BraidClosure.mkR3 0 0 1, 1)]
  (∀ H ∈ cells_E,
    let B_H := fc1saCellInvAff E_safe (t_of_cell H) H
    (∀ q ∈ polyCellSet H, B_H (E_safe q) = q) ∧
    (∀ w ∈ zhSimplexCarrier K₁.n (zhTetFinset (t_of_cell H)),
      B_H w ∈ polyCellSet H → E_safe (B_H w) = w) ∧
    (∀ p ∈ H ++ slicePlanes,
      ∃ α ∈ fc1saHandleFuncs E_safe cells_E t_of_cell,
        ∀ w : Fin K₁.n → ℝ, (∑ j : Fin K₁.n, w j = 1) →
          zhRefEvalLin α w = inner ℝ p.1 (B_H w) - p.2)) ∧
  (∀ w ∈ K₁.carrier, w ∈ S_all ↔ ∀ j : Fin K₁.n, j ∉ X₀₁ → w j = 0) ∧
  (∀ w₀ ∈ A_open, ∃ r : ℝ, 0 < r ∧ ∀ w ∈ S_all, dist w w₀ < r → w ∈ A_open) ∧
  0 < δ_surg ∧
  δ_surg < δ_sep ∧
  (K₁.n : ℝ) * δ_surg < η_col ∧
  (∀ w_act ∈ S_all ∪ (E_safe '' closedCube3 1), ∀ w ∈ K₁.carrier,
    dist w w_act < δ_surg →
    ι₁ w ∉ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (3 / 8) ∧
    w ∉ K₁.bdryCarrier) ∧
  (∀ q₁ ∈ closedCube3 1, ∀ q₂ ∈ closedCube3 1,
    dist (E_safe q₁) (E_safe q₂) < δ_surg →
    ∀ i : Fin 3, |q₁ i - q₂ i| < 1 / 4)


def FC1SA1SurfacesAndTrichotomySpec (W₁₁ : ZHCombMan3)
    (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
    (K₁ : ZHCombMan3)
    (X₀₁ : Finset (Fin K₁.n))
    (E_safe : R3 → (Fin K₁.n → ℝ))
    (K' : ZHCombMan3)
    (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
    (ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ)) : Prop :=
  let S_all := surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁)
  let A_open := E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 1 ∧ |q 2| < 1 / 2}
  let D_neg := E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ q 2 = -(1 / 2 : ℝ)}
  let D_pos := E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ q 2 = (1 / 2 : ℝ)}
  let X₀_ref := fc1saX0Ref K₁ X₀₁ K' ι_ref
  let X₀' := fc1saX0Prime K₁ X₀₁ E_safe K' ι_ref
  IsClosedCombSurf2 K'.n (fc1SurfTris K' X₀') ∧
  surf2Verts K'.n (fc1SurfTris K' X₀') = X₀' ∧
  (∀ t' ∈ K'.tets, ¬ (zhTetFinset t' ⊆ X₀')) ∧
  (∀ e : Finset (Fin K'.n), e.card = 2 → e ⊆ X₀' →
    (∃ t' ∈ K'.tets, e ⊆ zhTetFinset t') → e ∈ surf2Edges K'.n (fc1SurfTris K' X₀')) ∧
  (∀ t' ∈ K'.tets, (zhTetFinset t' ∩ X₀').Nonempty →
    Disjoint (ι_K' '' zhSimplexCarrier K'.n (zhTetFinset t'))
      (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (3 / 8)) ∧
    ∀ v ∈ zhTetFinset t', ∀ f : Finset (Fin K'.n), K'.isBdryFace f → v ∉ f) ∧
  IsClosedCombSurf2 K'.n (fc1SurfTris K' X₀_ref) ∧
  surf2Verts K'.n (fc1SurfTris K' X₀_ref) = X₀_ref ∧
  (∀ e : Finset (Fin K'.n), e.card = 2 → e ⊆ X₀_ref →
    (∃ t' ∈ K'.tets, e ⊆ zhTetFinset t') → e ∈ surf2Edges K'.n (fc1SurfTris K' X₀_ref)) ∧
  (∀ f' : Finset (Fin K'.n),
    f' ∈ fc1SurfTris K' X₀_ref ↔
      (f'.card = 3 ∧ (∃ t' ∈ K'.tets, f' ⊆ zhTetFinset t') ∧
       ι_ref '' zhSimplexCarrier K'.n f' ⊆ S_all)) ∧
  ι_ref '' surf2Carrier K'.n (fc1SurfTris K' X₀_ref) = S_all ∧
  (∀ f' : Finset (Fin K'.n),
    f' ∈ fc1SurfTris K' X₀' ↔
      (f'.card = 3 ∧ (∃ t' ∈ K'.tets, f' ⊆ zhTetFinset t') ∧
       (ι_ref '' zhSimplexCarrier K'.n f' ⊆ S_all \ A_open ∨
        ι_ref '' zhSimplexCarrier K'.n f' ⊆ D_neg ∨
        ι_ref '' zhSimplexCarrier K'.n f' ⊆ D_pos))) ∧
  (∀ e' ∈ surf2Edges K'.n (fc1SurfTris K' X₀'),
    ι_ref '' zhSimplexCarrier K'.n e' ⊆ S_all \ A_open ∨
    ι_ref '' zhSimplexCarrier K'.n e' ⊆ D_neg ∨
    ι_ref '' zhSimplexCarrier K'.n e' ⊆ D_pos) ∧
  (∀ f' ∈ fc1SurfTris K' X₀_ref,
    ι_ref '' zhSimplexCarrier K'.n f' ⊆ S_all \ A_open ∨
    ι_ref '' zhSimplexCarrier K'.n f' ⊆
      E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 1 ∧ |q 2| ≤ 1 / 2 ∧ q 0 ≤ 0} ∨
    ι_ref '' zhSimplexCarrier K'.n f' ⊆
      E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 1 ∧ |q 2| ≤ 1 / 2 ∧ 0 ≤ q 0})

def fc1tpbMinMaxPair {V : ℕ} (a b : Fin V) : Fin V × Fin V :=
  if a < b then (a, b) else (b, a)


def fc1tpbTriHasDirEdge {V : ℕ} (t : CombTri V) (u w : Fin V) : Prop :=
  (u = t.1 ∧ w = t.2.1) ∨ (u = t.2.1 ∧ w = t.2.2) ∨ (u = t.2.2 ∧ w = t.1)


def fc1tpbDualTreeAdj {V : ℕ} (S : List (CombTri V))
    (T_star : Finset (Fin V × Fin V)) (i j : Fin S.length) : Prop :=
  ∃ e ∈ T_star,
    (fc1tpbTriHasDirEdge (S[i.val]'i.isLt) e.1 e.2 ∧
     fc1tpbTriHasDirEdge (S[j.val]'j.isLt) e.2 e.1) ∨
    (fc1tpbTriHasDirEdge (S[i.val]'i.isLt) e.2 e.1 ∧
     fc1tpbTriHasDirEdge (S[j.val]'j.isLt) e.1 e.2)


def IsFC1TPBTreeCotreeCycle {V : ℕ} (S : List (CombTri V))
    (T_star : Finset (Fin V × Fin V)) (α₀ : List (Fin V)) : Prop :=
  T_star ⊆ combUndirEdges V S ∧
  (∀ i j : Fin S.length, Relation.ReflTransGen (fc1tpbDualTreeAdj S T_star) i j) ∧
  3 ≤ α₀.length ∧ α₀.Nodup ∧
  (∀ k : Fin α₀.length,
    let u := α₀[k.val]'k.isLt
    let w := α₀[(k.val + 1) % α₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
    (u, w) ∈ combDirEdges S ∧ fc1tpbMinMaxPair u w ∉ T_star)


def fc1tpbUndirEdgeList {V : ℕ} (S : List (CombTri V)) : List (Fin V × Fin V) :=
  (combDirEdges S).filter (fun e => decide (e.1 < e.2))


def fc1tpbSdNumVerts (V : ℕ) (S : List (CombTri V)) : ℕ :=
  V + (fc1tpbUndirEdgeList S).length + S.length


def fc1tpbOrigVert {V : ℕ} (S : List (CombTri V)) (v : Fin V) :
    Fin (fc1tpbSdNumVerts V S) :=
  ⟨v.val, by unfold fc1tpbSdNumVerts; omega⟩


def fc1tpbEdgeVert {V : ℕ} (S : List (CombTri V)) (a b : Fin V) :
    Fin (fc1tpbSdNumVerts V S) :=
  let E_L := fc1tpbUndirEdgeList S
  let p := fc1tpbMinMaxPair a b
  let idx := E_L.idxOf p
  if h : idx < E_L.length then
    ⟨V + idx, by unfold fc1tpbSdNumVerts; dsimp only [E_L] at h; omega⟩
  else
    fc1tpbOrigVert S p.1


def fc1tpbFaceVert {V : ℕ} (S : List (CombTri V)) (i : Fin S.length) :
    Fin (fc1tpbSdNumVerts V S) :=
  ⟨V + (fc1tpbUndirEdgeList S).length + i.val, by unfold fc1tpbSdNumVerts; omega⟩


def fc1tpbSdTris {V : ℕ} (S : List (CombTri V)) :
    List (CombTri (fc1tpbSdNumVerts V S)) :=
  (List.finRange S.length).flatMap fun i =>
    let t := S[i.val]'i.isLt
    let va := fc1tpbOrigVert S t.1
    let vb := fc1tpbOrigVert S t.2.1
    let vc := fc1tpbOrigVert S t.2.2
    let eab := fc1tpbEdgeVert S t.1 t.2.1
    let ebc := fc1tpbEdgeVert S t.2.1 t.2.2
    let eca := fc1tpbEdgeVert S t.2.2 t.1
    let fi := fc1tpbFaceVert S i
    [(va, eab, fi), (eab, vb, fi), (vb, ebc, fi),
     (ebc, vc, fi), (vc, eca, fi), (eca, va, fi)]


noncomputable def fc1tpbSdVertBary {V : ℕ} (S : List (CombTri V))
    (u : Fin (fc1tpbSdNumVerts V S)) : Fin V → ℝ :=
  let E_L := fc1tpbUndirEdgeList S
  if h1 : u.val < V then
    (Pi.single ⟨u.val, h1⟩ (1 : ℝ) : Fin V → ℝ)
  else if h2 : u.val < V + E_L.length then
    let e : Fin V × Fin V := E_L[u.val - V]'(by omega)
    (1 / 2 : ℝ) • ((Pi.single e.1 (1 : ℝ) : Fin V → ℝ) +
      (Pi.single e.2 (1 : ℝ) : Fin V → ℝ))
  else
    let t : CombTri V := S[u.val - V - E_L.length]'(by
      have hu := u.isLt; unfold fc1tpbSdNumVerts at hu; dsimp only [E_L] at h2 ⊢; omega)
    (1 / 3 : ℝ) • ((Pi.single t.1 (1 : ℝ) : Fin V → ℝ) +
      (Pi.single t.2.1 (1 : ℝ) : Fin V → ℝ) +
      (Pi.single t.2.2 (1 : ℝ) : Fin V → ℝ))


noncomputable def fc1tpbSdIota {V : ℕ} (S : List (CombTri V)) :
    (Fin (fc1tpbSdNumVerts V S) → ℝ) →ₗ[ℝ] (Fin V → ℝ) where
  toFun w := ∑ u : Fin (fc1tpbSdNumVerts V S), w u • fc1tpbSdVertBary S u
  map_add' x y := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]


def fc1tpbLiftCycle {V : ℕ} (S : List (CombTri V)) (C : List (Fin V)) :
    List (Fin (fc1tpbSdNumVerts V S)) :=
  (List.finRange C.length).flatMap fun k =>
    let u := C[k.val]'k.isLt
    let w := C[(k.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
    [fc1tpbOrigVert S u, fc1tpbEdgeVert S u w]


def FC1TPBSdCombSpec (V : ℕ) (S : List (CombTri V)) : Prop :=
  let V' := fc1tpbSdNumVerts V S
  let E_L := fc1tpbUndirEdgeList S
  let S' := fc1tpbSdTris S
  IsClosedOriSurf2 V' S' ∧
  (S'.map dTriFinset).Nodup ∧
  (V' : ℤ) - ((combUndirEdges V' S').card : ℤ) + (S'.length : ℤ) = 0 ∧
  (∀ a b : Fin V, (a, b) ∈ combDirEdges S →
    V ≤ (fc1tpbEdgeVert S a b).val ∧ (fc1tpbEdgeVert S a b).val < V + E_L.length) ∧
  (∀ a₁ b₁ a₂ b₂ : Fin V, (a₁, b₁) ∈ combDirEdges S → (a₂, b₂) ∈ combDirEdges S →
    (fc1tpbEdgeVert S a₁ b₁ = fc1tpbEdgeVert S a₂ b₂ ↔
      ({a₁, b₁} : Finset (Fin V)) = {a₂, b₂})) ∧
  (∀ u : Fin V',
    (∃ v : Fin V, u = fc1tpbOrigVert S v) ∨
    (∃ a b : Fin V, (a, b) ∈ combDirEdges S ∧ u = fc1tpbEdgeVert S a b) ∨
    (∃ i : Fin S.length, u = fc1tpbFaceVert S i)) ∧
  (∀ τ ∈ S', ∃ i : Fin S.length, τ.2.2 = fc1tpbFaceVert S i) ∧
  (∀ i : Fin S.length,
    let t := S[i.val]'i.isLt
    (fc1tpbOrigVert S t.1, fc1tpbFaceVert S i) ∈ combDirEdges S' ∧
    (fc1tpbOrigVert S t.2.1, fc1tpbFaceVert S i) ∈ combDirEdges S' ∧
    (fc1tpbOrigVert S t.2.2, fc1tpbFaceVert S i) ∈ combDirEdges S' ∧
    (fc1tpbEdgeVert S t.1 t.2.1, fc1tpbFaceVert S i) ∈ combDirEdges S' ∧
    (fc1tpbEdgeVert S t.2.1 t.2.2, fc1tpbFaceVert S i) ∈ combDirEdges S' ∧
    (fc1tpbEdgeVert S t.2.2 t.1, fc1tpbFaceVert S i) ∈ combDirEdges S') ∧
  (∀ x y : Fin V', (x, y) ∈ combDirEdges S' →
    (∀ i : Fin S.length, x ≠ fc1tpbFaceVert S i ∧ y ≠ fc1tpbFaceVert S i) →
    ∃ a b : Fin V, (a, b) ∈ combDirEdges S ∧
      ({x, y} : Finset (Fin V')) = {fc1tpbOrigVert S a, fc1tpbEdgeVert S a b}) ∧
  (∀ (v : Fin V) (us_v : List (Fin V)),
    us_v.Nodup → v ∉ us_v → 3 ≤ us_v.length →
    (combLinkArrows S v).Perm ((List.finRange us_v.length).map fun r =>
      (us_v[r.val]'r.isLt,
       us_v[(r.val + 1) % us_v.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)))) →
    ∃ us' : List (Fin V'),
      us'.length = 2 * us_v.length ∧
      us'.Nodup ∧
      fc1tpbOrigVert S v ∉ us' ∧
      (combLinkArrows S' (fc1tpbOrigVert S v)).Perm ((List.finRange us'.length).map fun r =>
        (us'[r.val]'r.isLt,
         us'[(r.val + 1) % us'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)))) ∧
      (∀ r : Fin us_v.length,
        ∀ h_ev : 2 * r.val < us'.length, ∀ h_od : 2 * r.val + 1 < us'.length,
          us'[2 * r.val]'h_ev = fc1tpbEdgeVert S v (us_v[r.val]'r.isLt) ∧
          ∃ i : Fin S.length, us'[2 * r.val + 1]'h_od = fc1tpbFaceVert S i)) ∧
  (∀ C : List (Fin V),
    3 ≤ C.length → C.Nodup →
    (∀ k : Fin C.length,
      (C[k.val]'k.isLt,
       C[(k.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) ∈ combDirEdges S) →
    let C' := fc1tpbLiftCycle S C
    C'.length = 2 * C.length ∧
    C'.Nodup ∧
    (∀ m : Fin C'.length,
      (C'[m.val]'m.isLt,
       C'[(m.val + 1) % C'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt))) ∈ combDirEdges S') ∧
    (∀ k : Fin C.length,
      ∀ h0 : 2 * k.val < C'.length, ∀ h1 : 2 * k.val + 1 < C'.length,
        C'[2 * k.val]'h0 = fc1tpbOrigVert S (C[k.val]'k.isLt) ∧
        C'[2 * k.val + 1]'h1 =
          fc1tpbEdgeVert S (C[k.val]'k.isLt)
            (C[(k.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))) ∧
    (∀ u : Fin V',
      u ∈ C' ↔
        (∃ v ∈ C, u = fc1tpbOrigVert S v) ∨
        (∃ k : Fin C.length,
          u = fc1tpbEdgeVert S (C[k.val]'k.isLt)
            (C[(k.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))))))


def FC1TPBSdGeomSpec (V : ℕ) (S : List (CombTri V)) : Prop :=
  let V' := fc1tpbSdNumVerts V S
  let S' := fc1tpbSdTris S
  let ι := fc1tpbSdIota S
  Set.InjOn ι (surf2Carrier V' (S'.map dTriFinset)) ∧
  ι '' (surf2Carrier V' (S'.map dTriFinset)) = surf2Carrier V (S.map dTriFinset) ∧
  (∀ v : Fin V, ι (Pi.single (fc1tpbOrigVert S v) 1) = Pi.single v 1) ∧
  (∀ τ ∈ S', ∃ σ ∈ S,
    (∀ u ∈ dTriFinset τ, ι (Pi.single u 1) ∈ simplexCarrier V (dTriFinset σ)) ∧
    let p0 := ι (Pi.single τ.1 1)
    let p1 := ι (Pi.single τ.2.1 1)
    let p2 := ι (Pi.single τ.2.2 1)
    0 < det2D (p1 σ.2.1 - p0 σ.2.1, p1 σ.2.2 - p0 σ.2.2)
              (p2 σ.2.1 - p0 σ.2.1, p2 σ.2.2 - p0 σ.2.2))


def IsFC1TPBCutCyclesOn {N_sd : ℕ} (tris_sd : List (CombTri N_sd))
    (α β : List (Fin N_sd)) : Prop :=
  3 ≤ α.length ∧ α.Nodup ∧
  3 ≤ β.length ∧ β.Nodup ∧
  (∀ k : Fin α.length,
    (α[k.val]'k.isLt,
     α[(k.val + 1) % α.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) ∈
      combDirEdges tris_sd) ∧
  (∀ j : Fin β.length,
    (β[j.val]'j.isLt,
     β[(j.val + 1) % β.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) ∈
      combDirEdges tris_sd) ∧
  (∀ hα : 0 < α.length, ∀ hβ : 0 < β.length,
    α[0]'hα = β[0]'hβ ∧
    (∀ u : Fin N_sd, (u ∈ α ∧ u ∈ β) ↔ u = α[0]'hα)) ∧
  (∀ t ∈ tris_sd, ∃ z ∈ dTriFinset t, z ∉ α ∧ z ∉ β) ∧
  (∀ x y : Fin N_sd, (x, y) ∈ combDirEdges tris_sd →
    (x ∈ α ∨ x ∈ β) → (y ∈ α ∨ y ∈ β) →
    (∃ k : Fin α.length,
      ({x, y} : Finset (Fin N_sd)) =
        {α[k.val]'k.isLt, α[(k.val + 1) % α.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))}) ∨
    (∃ j : Fin β.length,
      ({x, y} : Finset (Fin N_sd)) =
        {β[j.val]'j.isLt, β[(j.val + 1) % β.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))})) ∧
  (∀ hα : 2 < α.length, ∀ hβ : 2 < β.length,
    let v_star := α[0]'(by omega)
    ∃ us : List (Fin N_sd),
      us.Nodup ∧ v_star ∉ us ∧ 4 ≤ us.length ∧
      (combLinkArrows tris_sd v_star).Perm ((List.finRange us.length).map fun i =>
        (us[i.val]'i.isLt,
         us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) ∧
      ∃ (ib_in ia_in ib_out : ℕ)
        (h_ord : 0 < ib_in ∧ ib_in < ia_in ∧ ia_in < ib_out ∧ ib_out < us.length),
        us[0]'(by omega) = α[1]'(by omega) ∧
        us[ib_in]'(by omega) = β[β.length - 1]'(by omega) ∧
        us[ia_in]'(by omega) = α[α.length - 1]'(by omega) ∧
        us[ib_out]'(by omega) = β[1]'(by omega))

def IsCut2ProperSlice (W₁₁ M₁_ext : ZHCombMan3)
    (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
    (ι₁_ext : (Fin M₁_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
    (X₁ : Set (Fin W₁₁.n → ℝ))
    (T'_minus T'_plus : Set (Fin M₁_ext.n → ℝ))
    (g'₁_slab : (Fin W₁₁.n → ℝ) → Torus3)
    (φ₁ : (Fin M₁_ext.n → ℝ) → ℝ × wtTorus2)
    (r₂ r₃ c₁ : ℝ)
    (K : ZHCombMan3)
    (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
    (T_K_m T_K_p S_mid_K : Set (Fin K.n → ℝ))
    (v_r2_K v_r3_K : Fin 4 → Fin K.n)
    (X₀ : Finset (Fin K.n))
    (ψ_K : (Fin K.n → ℝ) → AddCircle (1 : ℝ))
    (y₂_K : (Fin K.n → ℝ) → AddCircle (1 : ℝ)) : Prop :=
  3 / 8 < r₂ ∧ r₂ < r₃ ∧ r₃ < 1 / 2 ∧ 3 / 8 < c₁ ∧ c₁ < 7 / 16 ∧
  IsFC1CombMan3 K ∧
  IsPreconnected K.carrier ∧
  Set.InjOn ι_K K.carrier ∧
  ι_K '' K.carrier = ι₁_ext '' M₁_ext.carrier ∧
  IsClosed T_K_m ∧ IsClosed T_K_p ∧ IsClosed S_mid_K ∧
  Disjoint T_K_m T_K_p ∧ Disjoint T_K_m S_mid_K ∧ Disjoint T_K_p S_mid_K ∧
  K.bdryCarrier = T_K_m ∪ T_K_p ∪ S_mid_K ∧
  ι_K '' T_K_m = ι₁_ext '' T'_minus ∧
  ι_K '' T_K_p = ι₁_ext '' T'_plus ∧
  wtHasOuterShell12 W₁₁ K t₀ ι_K S_mid_K r₂ r₃ v_r2_K v_r3_K ∧
  (∀ t ∈ K.tets, ∃ t₁ ∈ M₁_ext.tets,
    ι_K '' zhSimplexCarrier K.n (zhTetFinset t) ⊆
      ι₁_ext '' zhSimplexCarrier M₁_ext.n (zhTetFinset t₁)) ∧
  (∃ α_safe : ℝ,
    r₃ < α_safe ∧ α_safe < 1 / 2 ∧
    Disjoint X₁ (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α_safe) ∧
    ∀ t ∈ K.tets, (zhTetFinset t ∩ X₀).Nonempty →
      Disjoint (ι_K '' zhSimplexCarrier K.n (zhTetFinset t))
        (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α_safe)) ∧
  ContinuousOn ψ_K K.carrier ∧
  ContinuousOn y₂_K K.carrier ∧
  (∀ w ∈ K.carrier, ∀ w₁ ∈ M₁_ext.carrier, ι_K w = ι₁_ext w₁ → y₂_K w = (φ₁ w₁).2.2) ∧
  (∃ G_K : ℝ × (Fin K.n → ℝ) → AddCircle (1 : ℝ),
    ContinuousOn G_K (Set.Icc (0 : ℝ) 1 ×ˢ K.carrier) ∧
    (∀ w ∈ K.carrier, ∀ w₁ ∈ M₁_ext.carrier, ι_K w = ι₁_ext w₁ → G_K (0, w) = (φ₁ w₁).2.1) ∧
    (∀ w ∈ K.carrier, G_K (1, w) = ψ_K w) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ T_K_m ∪ T_K_p, G_K (s, w) = ψ_K w)) ∧
  (∀ w ∈ T_K_m, (QuotientAddGroup.mk (-(1 / 8 : ℝ)), (ψ_K w, y₂_K w)) = g'₁_slab (ι_K w)) ∧
  (∀ w ∈ T_K_p, (QuotientAddGroup.mk (1 / 8 : ℝ), (ψ_K w, y₂_K w)) = g'₁_slab (ι_K w)) ∧
  (∀ w ∈ K.carrier,
    ι_K w ∈ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₃ → ψ_K w = 0) ∧
  (∀ t ∈ K.tets,
    ∃ (ℓ_t m_t : R3 →ᵃ[ℝ] ℝ),
      (∀ u ∈ stdTetSet3, ∀ v ∈ stdTetSet3, |ℓ_t u - ℓ_t v| < 1 / 8 ∧ |m_t u - m_t v| < 1 / 8) ∧
      (∀ u ∈ stdTetSet3,
        ψ_K (zhStdTetEmbed K.n t u) = QuotientAddGroup.mk (ℓ_t u) ∧
        y₂_K (zhStdTetEmbed K.n t u) = QuotientAddGroup.mk (m_t u))) ∧
  (∀ γ : ℝ → (Fin K.n → ℝ),
    ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
    γ 0 = γ 1 →
    Set.MapsTo γ (Set.Icc (0 : ℝ) 1) K.carrier →
    IsZHNullhomotopicLoopIn Set.univ (fun t => (ψ_K (γ t), y₂_K (γ t))) →
    IsZHNullhomotopicLoopIn K.carrier γ) ∧
  surf2Verts K.n (fc1SurfTris K X₀) = X₀ ∧
  (∀ w ∈ K.carrier,
    ψ_K w = QuotientAddGroup.mk c₁ ↔ w ∈ surf2Carrier K.n (fc1SurfTris K X₀)) ∧
  (∀ t ∈ K.tets, ¬ (zhTetFinset t ⊆ X₀)) ∧
  (∀ e : Finset (Fin K.n), e.card = 2 → e ⊆ X₀ →
    (∃ t ∈ K.tets, e ⊆ zhTetFinset t) → e ∈ surf2Edges K.n (fc1SurfTris K X₀)) ∧
  (∀ v ∈ X₀,
    (∃ f_b : Finset (Fin K.n), K.isBdryFace f_b ∧ v ∈ f_b) ↔
      ∃ e ∈ surf2BdryEdges K.n (fc1SurfTris K X₀), v ∈ e) ∧
  (∀ e : Finset (Fin K.n), e.card = 2 → e ⊆ X₀ →
    ((∃ f_b : Finset (Fin K.n), K.isBdryFace f_b ∧ e ⊆ f_b) ↔
      e ∈ surf2BdryEdges K.n (fc1SurfTris K X₀))) ∧
  (∀ w ∈ surf2BdryCarrier K.n (fc1SurfTris K X₀), w ∈ T_K_m ∪ T_K_p) ∧
  (∃ h_K : Fin K.n → ℝ,
    (∀ v ∈ X₀, h_K v = c₁) ∧
    (∀ t ∈ K.tets, (zhTetFinset t ∩ X₀).Nonempty →
      (∀ v ∈ zhTetFinset t, |h_K v - c₁| < 1 / 8 ∧ (h_K v = c₁ ↔ v ∈ X₀)) ∧
      (∀ w ∈ zhSimplexCarrier K.n (zhTetFinset t),
        ψ_K w = QuotientAddGroup.mk (∑ i : Fin K.n, w i * h_K i)) ∧
      ((∀ v ∈ zhTetFinset t \ X₀, h_K v < c₁) ∨
       (∀ v ∈ zhTetFinset t \ X₀, c₁ < h_K v))) ∧
    (∀ f ∈ fc1SurfTris K X₀,
      ¬ K.isBdryFace f ∧
      (∃ t_neg ∈ K.tets, f ⊆ zhTetFinset t_neg ∧
        ∀ v ∈ zhTetFinset t_neg \ f, h_K v < c₁) ∧
      (∃ t_pos ∈ K.tets, f ⊆ zhTetFinset t_pos ∧
        ∀ v ∈ zhTetFinset t_pos \ f, c₁ < h_K v))) ∧
  (let trisX := fc1SurfTris K X₀
   (∀ e ∈ surf2Edges K.n trisX,
     (trisX.filter (fun f => decide (e ⊆ f))).length = 1 ∨
     (trisX.filter (fun f => decide (e ⊆ f))).length = 2) ∧
   (∀ v ∈ X₀,
     let lkEdges := (trisX.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
     let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
     IsSimpleGraphConn lkVerts lkEdges ∧
     ((∃ e ∈ surf2BdryEdges K.n trisX, v ∈ e) →
       (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
       ∀ u ∈ lkVerts,
         (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
         (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
     ((¬ ∃ e ∈ surf2BdryEdges K.n trisX, v ∈ e) →
       ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2)))


def IsCut2SafeProper2Handle (W₁₁ : ZHCombMan3)
    (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
    (X₁ : Set (Fin W₁₁.n → ℝ))
    (r₃ c₁ : ℝ)
    (K : ZHCombMan3)
    (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
    (X₀ : Finset (Fin K.n))
    (ψ_K : (Fin K.n → ℝ) → AddCircle (1 : ℝ))
    (C_star : Finset (Fin K.n))
    (σ_attach α_mid : ℝ)
    (E_box : R3 → (Fin K.n → ℝ)) : Prop :=
  let S_all := surf2Carrier K.n (fc1SurfTris K X₀)
  let S_Cstar := surf2Carrier K.n ((fc1SurfTris K X₀).filter (fun f => decide (f ⊆ C_star)))
  C_star ∈ fc1SurfComps K X₀ ∧
  0 < cut2CompWeight K X₀ C_star ∧
  (σ_attach = -1 ∨ σ_attach = 1) ∧
  r₃ < α_mid ∧ α_mid < 1 / 2 ∧
  Disjoint X₁ (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α_mid) ∧
  (∀ t ∈ K.tets, (zhTetFinset t ∩ X₀).Nonempty →
    Disjoint (ι_K '' zhSimplexCarrier K.n (zhTetFinset t))
      (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α_mid)) ∧
  ContinuousOn E_box (closedCube3 1) ∧
  Set.InjOn E_box (closedCube3 1) ∧
  E_box '' closedCube3 1 ⊆ K.carrier \ K.bdryCarrier ∧
  Disjoint (ι_K '' (E_box '' closedCube3 1))
    (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α_mid) ∧
  (∃ cells_E : List PolyCell3,
    IsPolyCellPartition (closedCube3 1) cells_E ∧
    ∀ H ∈ cells_E,
      (∃ A_H : R3 →ᵃ[ℝ] (Fin K.n → ℝ), Set.EqOn E_box A_H (polyCellSet H)) ∧
      (∃ t ∈ K.tets, E_box '' polyCellSet H ⊆ zhSimplexCarrier K.n (zhTetFinset t))) ∧
  (∃ O_box : Set (Fin K.n → ℝ),
    IsOpen O_box ∧ O_box ∩ K.carrier = E_box '' openCube3 (31 / 32)) ∧
  (∀ q ∈ closedCube3 1, E_box q ∈ S_all ↔ max (|q 0|) (|q 1|) = 3 / 4) ∧
  (∀ q ∈ closedCube3 1, max (|q 0|) (|q 1|) = 3 / 4 → E_box q ∈ S_Cstar) ∧
  ¬ IsZHNullhomotopicLoopIn S_Cstar (fun s => E_box ((3 / 4 : ℝ) • zhSqRim s)) ∧
  (∃ u_box : R3 → ℝ,
    ContinuousOn u_box (closedCube3 1) ∧
    (∀ q ∈ closedCube3 1, ψ_K (E_box q) = QuotientAddGroup.mk (u_box q)) ∧
    (∀ q ∈ closedCube3 1, max (|q 0|) (|q 1|) = 3 / 4 → u_box q = c₁) ∧
    (∀ q ∈ closedCube3 1, max (|q 0|) (|q 1|) < 3 / 4 →
      0 < σ_attach * (u_box q - c₁) ∧ σ_attach * (u_box q - c₁) < 1) ∧
    (∀ q ∈ closedCube3 1, 3 / 4 < max (|q 0|) (|q 1|) →
      -(1 / 8 : ℝ) < σ_attach * (u_box q - c₁) ∧ σ_attach * (u_box q - c₁) < 0))

def fc1s1h1IsWalkFromTo {nV : ℕ} (tris : List (CombTri nV)) :
    Fin nV → Fin nV → List (Fin nV × Fin nV) → Prop
  | u, v, [] => u = v
  | u, v, e :: es => e.1 = u ∧ e ∈ combDirEdges tris ∧ fc1s1h1IsWalkFromTo tris e.2 v es


def fc1s1h1RevWalk {nV : ℕ} (L : List (Fin nV × Fin nV)) : List (Fin nV × Fin nV) :=
  (L.map Prod.swap).reverse


noncomputable def fc1s1h1GlueChain {X : Type*} (x_def : X) (fs : List (ℝ → X)) (t : ℝ) : X :=
  if hM : fs.length = 0 then x_def
  else
    let M : ℕ := fs.length
    let s : ℝ := max 0 (min (M : ℝ) ((M : ℝ) * t))
    let k : ℕ := min (M - 1) (Int.floor s).toNat
    let α : ℝ := s - (k : ℝ)
    (fs[k]'(by omega)) α


def fc1s1h1EvalSkewInt {nV : ℕ} {tris : List (CombTri nV)}
    (α : ↥(combUndirEdges nV tris) → ℤ) (x y : Fin nV) : ℤ :=
  if hxy : (x, y) ∈ combUndirEdges nV tris then α ⟨(x, y), hxy⟩
  else if hyx : (y, x) ∈ combUndirEdges nV tris then -α ⟨(y, x), hyx⟩
  else 0

def fc1tpsLinkNext {N_sd : ℕ} (tris_sd : List (CombTri N_sd)) (v cur : Fin N_sd) : Fin N_sd :=
  match (combLinkArrows tris_sd v).find? (fun p => p.1 == cur) with
  | some p => p.2
  | none => cur


def fc1tpsLinkWalk {N_sd : ℕ} (tris_sd : List (CombTri N_sd)) (v : Fin N_sd) :
    ℕ → Fin N_sd → List (Fin N_sd)
  | 0, _ => []
  | m + 1, cur => cur :: fc1tpsLinkWalk tris_sd v m (fc1tpsLinkNext tris_sd v cur)


def fc1tpsBdryOrig {N_sd : ℕ} (α β : List (Fin N_sd))
    (m : Fin (2 * α.length + 2 * β.length)) : Fin N_sd :=
  if hm0 : m.val = 0 then
    if hα : 0 < α.length then α[0]'hα else β[0]'(by have := m.isLt; omega)
  else if hm1 : m.val < α.length then
    α[m.val]'hm1
  else if hm2 : m.val = α.length then
    if hα : 0 < α.length then α[0]'hα else β[0]'(by have := m.isLt; omega)
  else if hm3 : m.val < α.length + β.length then
    β[α.length + β.length - m.val]'(by omega)
  else if hm4 : m.val = α.length + β.length then
    if hα : 0 < α.length then α[0]'hα else β[0]'(by have := m.isLt; omega)
  else if hm5 : m.val < 2 * α.length + β.length then
    α[2 * α.length + β.length - m.val]'(by omega)
  else if hm6 : m.val = 2 * α.length + β.length then
    if hα : 0 < α.length then α[0]'hα else β[0]'(by have := m.isLt; omega)
  else
    β[m.val - (2 * α.length + β.length)]'(by have := m.isLt; omega)


def fc1tpsOrig {N_sd : ℕ} (α β : List (Fin N_sd)) :
    Fin (N_sd + (2 * α.length + 2 * β.length)) → Fin N_sd :=
  Fin.addCases id (fc1tpsBdryOrig α β)


noncomputable def fc1tpsPushOrig {N_sd : ℕ} (α β : List (Fin N_sd)) :
    (Fin (N_sd + (2 * α.length + 2 * β.length)) → ℝ) →ₗ[ℝ] (Fin N_sd → ℝ) where
  toFun z := ∑ w : Fin (N_sd + (2 * α.length + 2 * β.length)),
    z w • Pi.single (fc1tpsOrig α β w) (1 : ℝ)
  map_add' x y := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]


def fc1tpsLiftCorner {N_sd : ℕ} (tris_sd : List (CombTri N_sd))
    (α β : List (Fin N_sd)) (v x : Fin N_sd) :
    Fin (N_sd + (2 * α.length + 2 * β.length)) :=
  if hLen : 3 ≤ α.length ∧ 3 ≤ β.length then
    if hv0 : v = α[0]'(by omega) then
      let us := fc1tpsLinkWalk tris_sd v (combLinkArrows tris_sd v).length (α[1]'(by omega))
      let r := List.idxOf x us
      let ib_in := List.idxOf (β[β.length - 1]'(by omega)) us
      let ia_in := List.idxOf (α[α.length - 1]'(by omega)) us
      let ib_out := List.idxOf (β[1]'(by omega)) us
      let m : ℕ :=
        if r < ib_in then 0
        else if r < ia_in then α.length
        else if r < ib_out then α.length + β.length
        else 2 * α.length + β.length
      Fin.natAdd N_sd ⟨m, by dsimp [m]; split_ifs <;> omega⟩
    else if hvα : v ∈ α then
      let k := List.idxOf v α
      have hk_lt : k < α.length := List.idxOf_lt_length_of_mem hvα
      have hk_pos : 0 < k := by
        by_contra hk0
        have hk_eq0 : k = 0 := by omega
        have hv_eq : α[k]'hk_lt = v := List.getElem_idxOf hk_lt
        exact hv0 (by simpa [hk_eq0] using hv_eq.symm)
      let us_v := fc1tpsLinkWalk tris_sd v (combLinkArrows tris_sd v).length
        (α[(k + 1) % α.length]'(Nat.mod_lt _ (by omega)))
      let r := List.idxOf x us_v
      let i_prev := List.idxOf (α[k - 1]'(by omega)) us_v
      let m : ℕ := if r < i_prev then k else 2 * α.length + β.length - k
      Fin.natAdd N_sd ⟨m, by dsimp [m]; split_ifs <;> omega⟩
    else if hvβ : v ∈ β then
      let j := List.idxOf v β
      have hj_lt : j < β.length := List.idxOf_lt_length_of_mem hvβ
      let us_v := fc1tpsLinkWalk tris_sd v (combLinkArrows tris_sd v).length
        (β[(j + 1) % β.length]'(Nat.mod_lt _ (by omega)))
      let r := List.idxOf x us_v
      let i_prev := List.idxOf (β[j - 1]'(by omega)) us_v
      let m : ℕ :=
        if j = 0 then 0
        else if r < i_prev then 2 * α.length + β.length + j
        else α.length + β.length - j
      Fin.natAdd N_sd ⟨m, by dsimp [m]; split_ifs <;> omega⟩
    else
      Fin.castAdd (2 * α.length + 2 * β.length) v
  else
    Fin.castAdd (2 * α.length + 2 * β.length) v


def fc1tpsSlitTri {N_sd : ℕ} (tris_sd : List (CombTri N_sd)) (α β : List (Fin N_sd))
    (t : CombTri N_sd) : Finset (Fin (N_sd + (2 * α.length + 2 * β.length))) :=
  {fc1tpsLiftCorner tris_sd α β t.1 t.2.1,
   fc1tpsLiftCorner tris_sd α β t.2.1 t.2.2,
   fc1tpsLiftCorner tris_sd α β t.2.2 t.1}


def fc1tpsTrisD {N_sd : ℕ} (tris_sd : List (CombTri N_sd)) (α β : List (Fin N_sd)) :
    List (Finset (Fin (N_sd + (2 * α.length + 2 * β.length)))) :=
  tris_sd.map (fc1tpsSlitTri tris_sd α β)


def fc1tpsCycD (N_sd L_a L_b : ℕ) : List (Fin (N_sd + (2 * L_a + 2 * L_b))) :=
  (List.finRange (2 * L_a + 2 * L_b)).map (Fin.natAdd N_sd)


def IsFC1TPSLinkAndSlotSpec {N_sd : ℕ} (tris_sd : List (CombTri N_sd))
    (α β : List (Fin N_sd)) : Prop :=
  let L_a := α.length
  let L_b := β.length
  let tris_D := fc1tpsTrisD tris_sd α β
  (∀ v x : Fin N_sd, fc1tpsOrig α β (fc1tpsLiftCorner tris_sd α β v x) = v) ∧
  tris_D.Nodup ∧
  (∀ t ∈ tris_sd,
    (fc1tpsSlitTri tris_sd α β t).card = 3 ∧
    (fc1tpsSlitTri tris_sd α β t).image (fc1tpsOrig α β) = dTriFinset t) ∧
  (∀ x y u : Fin N_sd,
    (y, u) ∈ combLinkArrows tris_sd x → u ∉ α → u ∉ β →
    fc1tpsLiftCorner tris_sd α β x y = fc1tpsLiftCorner tris_sd α β x u) ∧
  (∀ hα : 3 ≤ L_a, ∀ hβ : 3 ≤ L_b,
    let v_star := α[0]'(by omega)
    let us := fc1tpsLinkWalk tris_sd v_star (combLinkArrows tris_sd v_star).length (α[1]'(by omega))
    let ib_in := List.idxOf (β[L_b - 1]'(by omega)) us
    let ia_in := List.idxOf (α[L_a - 1]'(by omega)) us
    let ib_out := List.idxOf (β[1]'(by omega)) us
    us.Nodup ∧ v_star ∉ us ∧ 8 ≤ us.length ∧
    ∃ (h_ord : 2 ≤ ib_in ∧ ib_in + 2 ≤ ia_in ∧ ia_in + 2 ≤ ib_out ∧ ib_out + 2 ≤ us.length),
      us[0]'(by omega) = α[1]'(by omega) ∧
      us[ib_in]'(by omega) = β[L_b - 1]'(by omega) ∧
      us[ia_in]'(by omega) = α[L_a - 1]'(by omega) ∧
      us[ib_out]'(by omega) = β[1]'(by omega) ∧
      (combLinkArrows tris_sd v_star).Perm ((List.finRange us.length).map fun i =>
        (us[i.val]'i.isLt,
         us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) ∧
      (∀ r : Fin us.length,
        (us[r.val]'r.isLt ∈ α ∨ us[r.val]'r.isLt ∈ β) ↔
          (r.val = 0 ∨ r.val = ib_in ∨ r.val = ia_in ∨ r.val = ib_out))) ∧
  (∀ hα : 3 ≤ L_a, ∀ hβ : 3 ≤ L_b, ∀ k : ℕ, ∀ hk : k < L_a, 0 < k →
    let v := α[k]'hk
    let us_v := fc1tpsLinkWalk tris_sd v (combLinkArrows tris_sd v).length
      (α[(k + 1) % L_a]'(Nat.mod_lt _ (by omega)))
    let i_prev := List.idxOf (α[k - 1]'(by omega)) us_v
    us_v.Nodup ∧ v ∉ us_v ∧ 4 ≤ us_v.length ∧
    ∃ (h_ord : 2 ≤ i_prev ∧ i_prev + 2 ≤ us_v.length),
      us_v[0]'(by omega) = α[(k + 1) % L_a]'(Nat.mod_lt _ (by omega)) ∧
      us_v[i_prev]'(by omega) = α[k - 1]'(by omega) ∧
      (combLinkArrows tris_sd v).Perm ((List.finRange us_v.length).map fun i =>
        (us_v[i.val]'i.isLt,
         us_v[(i.val + 1) % us_v.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) ∧
      (∀ r : Fin us_v.length,
        (us_v[r.val]'r.isLt ∈ α ∨ us_v[r.val]'r.isLt ∈ β) ↔ (r.val = 0 ∨ r.val = i_prev))) ∧
  (∀ hα : 3 ≤ L_a, ∀ hβ : 3 ≤ L_b, ∀ j : ℕ, ∀ hj : j < L_b, 0 < j →
    let v := β[j]'hj
    let us_v := fc1tpsLinkWalk tris_sd v (combLinkArrows tris_sd v).length
      (β[(j + 1) % L_b]'(Nat.mod_lt _ (by omega)))
    let i_prev := List.idxOf (β[j - 1]'(by omega)) us_v
    us_v.Nodup ∧ v ∉ us_v ∧ 4 ≤ us_v.length ∧
    ∃ (h_ord : 2 ≤ i_prev ∧ i_prev + 2 ≤ us_v.length),
      us_v[0]'(by omega) = β[(j + 1) % L_b]'(Nat.mod_lt _ (by omega)) ∧
      us_v[i_prev]'(by omega) = β[j - 1]'(by omega) ∧
      (combLinkArrows tris_sd v).Perm ((List.finRange us_v.length).map fun i =>
        (us_v[i.val]'i.isLt,
         us_v[(i.val + 1) % us_v.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) ∧
      (∀ r : Fin us_v.length,
        (us_v[r.val]'r.isLt ∈ α ∨ us_v[r.val]'r.isLt ∈ β) ↔ (r.val = 0 ∨ r.val = i_prev)))


def IsFC1TPSSlitLinkDecomp {N_sd : ℕ} (tris_sd : List (CombTri N_sd))
    (α β : List (Fin N_sd)) : Prop :=
  let M := 2 * α.length + 2 * β.length
  let N_D := N_sd + M
  let tris_D := fc1tpsTrisD tris_sd α β
  (∀ w : Fin N_D,
    w ∈ surf2Verts N_D tris_D ↔
      (∃ u : Fin N_sd, u ∉ α ∧ u ∉ β ∧ w = Fin.castAdd M u) ∨
      (∃ m : Fin M, w = Fin.natAdd N_sd m)) ∧
  (∀ u : Fin N_sd, u ∉ α → u ∉ β →
    let w := Fin.castAdd M u
    let lkEdges := (tris_D.filter (fun f => decide (w ∈ f))).map (fun f => f \ {w})
    ∃ U : List (Fin N_D),
      3 ≤ U.length ∧ U.Nodup ∧
      lkEdges.Perm ((List.finRange U.length).map (fun r =>
        ({U[r.val]'r.isLt,
          U[(r.val + 1) % U.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))} :
            Finset (Fin N_D))))) ∧
  (∀ m : Fin M,
    let b := Fin.natAdd N_sd m
    let lkEdges := (tris_D.filter (fun f => decide (b ∈ f))).map (fun f => f \ {b})
    ∃ W : List (Fin N_D),
      3 ≤ W.length ∧ W.Nodup ∧
      (∀ h0 : 0 < W.length,
        W[0]'h0 = Fin.natAdd N_sd ⟨(m.val + 1) % M, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩) ∧
      (∀ hL : W.length - 1 < W.length,
        W[W.length - 1]'hL =
          Fin.natAdd N_sd ⟨(m.val + M - 1) % M, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩) ∧
      (∀ s : ℕ, ∀ hs : s + 1 < W.length, 0 < s →
        (W[s]'(Nat.lt_of_succ_lt hs)).val < N_sd) ∧
      lkEdges.Perm ((List.finRange (W.length - 1)).map (fun s =>
        ({W[s.val]'(by have := s.isLt; omega),
          W[s.val + 1]'(by have := s.isLt; omega)} : Finset (Fin N_D)))))

noncomputable def ssbcFuncList (N : ZHCombMan3) (Λ : List (Fin N.n → ℝ)) :
    List (Fin N.n → ℝ) :=
  (List.finRange N.n).map (fun i : Fin N.n => Pi.single i (1 : ℝ)) ++ Λ


noncomputable def ssbcTetPlanes (N : ZHCombMan3) (Λ : List (Fin N.n → ℝ))
    (t : Fin N.n × Fin N.n × Fin N.n × Fin N.n) : List (R3 × ℝ) :=
  arrGridPlanes 2 1 ++
    ((ssbcFuncList N Λ).map (zhRefPullPlane t)).filter
      (fun p => @decide (p.1 ≠ 0) (Classical.propDecidable _))


noncomputable def ssbcTetChambers (N : ZHCombMan3) (Λ : List (Fin N.n → ℝ))
    (t : Fin N.n × Fin N.n × Fin N.n × Fin N.n) :
    Finset (ArrSign (ssbcTetPlanes N Λ t).length) :=
  let planes_t := ssbcTetPlanes N Λ t
  @Finset.filter _
    (fun τ : ArrSign planes_t.length =>
      arrRank planes_t τ = 3 ∧ arrBary planes_t 2 τ ∈ stdTetSet3)
    (Classical.decPred _) (arrRealizable planes_t 2)


noncomputable def ssbcTetComb (N : ZHCombMan3) (Λ : List (Fin N.n → ℝ))
    (t : Fin N.n × Fin N.n × Fin N.n × Fin N.n) : CombMan3 :=
  arrBuildCombMan3 (ssbcTetPlanes N Λ t) 2 (ssbcTetChambers N Λ t)


noncomputable def ssbcActiveGlobVerts (N : ZHCombMan3) (Λ : List (Fin N.n → ℝ)) :
    Finset (ArrSign (ssbcFuncList N Λ).length) :=
  N.tets.toFinset.biUnion (fun t =>
    let K_t := ssbcTetComb N Λ t
    Finset.univ.image (fun v : Fin K_t.n =>
      zhRefGlobSign (ssbcFuncList N Λ) (zhStdTetEmbed N.n t (K_t.pos v))))


noncomputable def ssbcVertIdx (N : ZHCombMan3) (Λ : List (Fin N.n → ℝ))
    (t : Fin N.n × Fin N.n × Fin N.n × Fin N.n) (ht : t ∈ N.tets)
    (v : Fin (ssbcTetComb N Λ t).n) :
    Fin (ssbcActiveGlobVerts N Λ).card :=
  (ssbcActiveGlobVerts N Λ).equivFin
    ⟨zhRefGlobSign (ssbcFuncList N Λ)
      (zhStdTetEmbed N.n t ((ssbcTetComb N Λ t).pos v)),
     Finset.mem_biUnion.mpr ⟨t, List.mem_toFinset.mpr ht,
       Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩⟩


noncomputable def ssbcBaseVert (N : ZHCombMan3) (Λ : List (Fin N.n → ℝ))
    (u : Fin (ssbcActiveGlobVerts N Λ).card) : Fin N.n → ℝ :=
  let ω_sub := (ssbcActiveGlobVerts N Λ).equivFin.symm u
  let hex := Finset.mem_biUnion.mp ω_sub.2
  let t_u := Classical.choose hex
  let hv_ex := Finset.mem_image.mp (Classical.choose_spec hex).2
  zhStdTetEmbed N.n t_u ((ssbcTetComb N Λ t_u).pos (Classical.choose hv_ex))


noncomputable def ssbcRefMan3 (N : ZHCombMan3) (Λ : List (Fin N.n → ℝ)) : ZHCombMan3 :=
  { n := (ssbcActiveGlobVerts N Λ).card
    tets := N.tets.attach.flatMap (fun ⟨t, ht⟩ =>
      (ssbcTetComb N Λ t).tets.map (zhRefMapTet4 (ssbcVertIdx N Λ t ht))) }


noncomputable def ssbcRefProj (N : ZHCombMan3) (Λ : List (Fin N.n → ℝ)) :
    (Fin (ssbcRefMan3 N Λ).n → ℝ) →ₗ[ℝ] (Fin N.n → ℝ) :=
  { toFun := fun w => ∑ u : Fin (ssbcRefMan3 N Λ).n, w u • ssbcBaseVert N Λ u
    map_add' := fun x y => by
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    map_smul' := fun r x => by
      simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }


def SSBCRefLocalGlueSpec (N : ZHCombMan3) (Λ : List (Fin N.n → ℝ)) : Prop :=
  let ℒ := ssbcFuncList N Λ
  let N' := ssbcRefMan3 N Λ
  (∀ t ∈ N.tets, HasCubeGridPlanes (ssbcTetPlanes N Λ t) 2 1) ∧
  (∀ t ∈ N.tets,
    let planes_t := ssbcTetPlanes N Λ t
    let ch_t := ssbcTetChambers N Λ t
    ch_t.Nonempty ∧
    (∀ τ ∈ ch_t,
      τ ∈ arrRealizable planes_t 2 ∧
      arrRank planes_t τ = 3 ∧
      arrBary planes_t 2 τ ∈ wtOpenTet3 ∧
      arrClosedFace planes_t 2 τ ⊆ stdTetSet3) ∧
    (⋃ τ ∈ ch_t, arrClosedFace planes_t 2 τ) = stdTetSet3) ∧
  (∀ t ∈ N.tets, ∀ u ∈ stdTetSet3, ∀ u' ∈ stdTetSet3,
    arrSignLe (arrPtSign (ssbcTetPlanes N Λ t) u)
              (arrPtSign (ssbcTetPlanes N Λ t) u') ↔
    arrSignLe (zhRefGlobSign ℒ (zhStdTetEmbed N.n t u))
              (zhRefGlobSign ℒ (zhStdTetEmbed N.n t u'))) ∧
  (∀ (t : Fin N.n × Fin N.n × Fin N.n × Fin N.n) (ht : t ∈ N.tets),
    Function.Injective (ssbcVertIdx N Λ t ht) ∧
    ∀ v : Fin (ssbcTetComb N Λ t).n,
      ssbcBaseVert N Λ (ssbcVertIdx N Λ t ht v) =
        zhStdTetEmbed N.n t ((ssbcTetComb N Λ t).pos v)) ∧
  (∀ u : Fin N'.n,
    ((ssbcActiveGlobVerts N Λ).equivFin.symm u).1 =
      zhRefGlobSign ℒ (ssbcBaseVert N Λ u))

def fc1tpzOutFinset {n : ℕ} (C₁ : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ \ C₁


def fc1tpzNOut {n : ℕ} (C₁ : Finset (Fin n)) : ℕ :=
  (fc1tpzOutFinset C₁).card


noncomputable def fc1tpzEmbOut {n : ℕ} (C₁ : Finset (Fin n)) (N₂ : ℕ)
    (x : {w : Fin n // w ∉ C₁}) : Fin (fc1tpzNOut C₁ + N₂) :=
  Fin.castAdd N₂ ((fc1tpzOutFinset C₁).equivFin
    ⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x.1, x.2⟩⟩)


def fc1tpzVMap {n : ℕ} (C₁ : Finset (Fin n)) (N₂ : ℕ) (u : Fin N₂) :
    Fin (fc1tpzNOut C₁ + N₂) :=
  Fin.natAdd (fc1tpzNOut C₁) u


noncomputable def fc1tpzChCan {N₁ N₂ : ℕ} (tris₂ : List (CombTri N₂))
    (ι_surf : (Fin N₂ → ℝ) →ₗ[ℝ] (Fin N₁ → ℝ)) (a b : Fin N₁) : List (Fin N₂) :=
  letI := Classical.propDecidable
  let F₂_std := tris₂.map dTriFinset
  if h : ∃ ch : List (Fin N₂),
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
          e = {ch[k]'(Nat.lt_of_succ_lt hk), ch[k + 1]'hk})
  then Classical.choose h
  else []


noncomputable def fc1tpzMapVOpt {n : ℕ} (C₁ : Finset (Fin n)) (N₂ : ℕ)
    (ι_surf : (Fin N₂ → ℝ) →ₗ[ℝ] (Fin C₁.card → ℝ)) (v : Fin n) :
    Option (Fin (fc1tpzNOut C₁ + N₂)) :=
  letI := Classical.propDecidable
  if hv : v ∈ C₁ then
    ((List.finRange N₂).find? (fun u =>
      decide (ι_surf (Pi.single u 1) = Pi.single (C₁.equivFin ⟨v, hv⟩) 1))).map
      (fc1tpzVMap C₁ N₂)
  else
    some (fc1tpzEmbOut C₁ N₂ ⟨v, hv⟩)


noncomputable def fc1tpzEmitTet {n : ℕ} (C₁ : Finset (Fin n))
    (tris_ori : List (CombTri C₁.card)) (N₂ : ℕ) (tris₂ : List (CombTri N₂))
    (ι_surf : (Fin N₂ → ℝ) →ₗ[ℝ] (Fin C₁.card → ℝ))
    (t : Fin n × Fin n × Fin n × Fin n) :
    List (Fin (fc1tpzNOut C₁ + N₂) × Fin (fc1tpzNOut C₁ + N₂) ×
          Fin (fc1tpzNOut C₁ + N₂) × Fin (fc1tpzNOut C₁ + N₂)) :=
  letI := Classical.propDecidable
  let inC : List (Fin C₁.card) :=
    (List.finRange C₁.card).filter (fun i =>
      decide ((C₁.equivFin.symm i).1 ∈ zhTetFinset t))
  let outC : List {w : Fin n // w ∉ C₁} :=
    (List.finRange n).filterMap (fun w =>
      if hw : w ∈ zhTetFinset t ∧ w ∉ C₁ then some ⟨w, hw.2⟩ else none)
  match inC, outC with
  | [], [_, _, _, _] =>
      match fc1tpzMapVOpt C₁ N₂ ι_surf t.1, fc1tpzMapVOpt C₁ N₂ ι_surf t.2.1,
            fc1tpzMapVOpt C₁ N₂ ι_surf t.2.2.1, fc1tpzMapVOpt C₁ N₂ ι_surf t.2.2.2 with
      | some q₀, some q₁, some q₂, some q₃ => [(q₀, q₁, q₂, q₃)]
      | _, _, _, _ => []
  | [_], [_, _, _] =>
      match fc1tpzMapVOpt C₁ N₂ ι_surf t.1, fc1tpzMapVOpt C₁ N₂ ι_surf t.2.1,
            fc1tpzMapVOpt C₁ N₂ ι_surf t.2.2.1, fc1tpzMapVOpt C₁ N₂ ι_surf t.2.2.2 with
      | some q₀, some q₁, some q₂, some q₃ => [(q₀, q₁, q₂, q₃)]
      | _, _, _, _ => []
  | [a, b], [x_a, x_b] =>
      let va := (C₁.equivFin.symm a).1
      let vb := (C₁.equivFin.symm b).1
      let w₀ := if zhTetHasOrientedFace t x_b.1 va vb then x_a else x_b
      let w₁ := if zhTetHasOrientedFace t x_b.1 va vb then x_b else x_a
      let ch := fc1tpzChCan tris₂ ι_surf a b
      (List.finRange (ch.length - 1)).map (fun k =>
        let u₀ := ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))
        let u₁ := ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)
        (fc1tpzEmbOut C₁ N₂ w₀, fc1tpzEmbOut C₁ N₂ w₁,
         fc1tpzVMap C₁ N₂ u₀, fc1tpzVMap C₁ N₂ u₁))
  | [i₀, i₁, i₂], [w] =>
      match tris_ori.find? (fun σ =>
        decide (dTriFinset σ = ({i₀, i₁, i₂} : Finset (Fin C₁.card)))) with
      | some σ =>
          let v₀ := (C₁.equivFin.symm σ.1).1
          let v₁ := (C₁.equivFin.symm σ.2.1).1
          let v₂ := (C₁.equivFin.symm σ.2.2).1
          let posOri := zhTetHasOrientedFace t v₀ v₁ v₂
          (fc1tpPatchTris σ tris₂ ι_surf).map (fun τ =>
            if posOri then
              (fc1tpzEmbOut C₁ N₂ w, fc1tpzVMap C₁ N₂ τ.1,
               fc1tpzVMap C₁ N₂ τ.2.1, fc1tpzVMap C₁ N₂ τ.2.2)
            else
              (fc1tpzEmbOut C₁ N₂ w, fc1tpzVMap C₁ N₂ τ.1,
               fc1tpzVMap C₁ N₂ τ.2.2, fc1tpzVMap C₁ N₂ τ.2.1))
      | none => []
  | _, _ => []


noncomputable def fc1tpzMan (K : ZHCombMan3) (C₁ : Finset (Fin K.n))
    (tris_ori : List (CombTri C₁.card)) (N₂ : ℕ) (tris₂ : List (CombTri N₂))
    (ι_surf : (Fin N₂ → ℝ) →ₗ[ℝ] (Fin C₁.card → ℝ)) : ZHCombMan3 where
  n := fc1tpzNOut C₁ + N₂
  tets := K.tets.flatMap (fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf)


noncomputable def fc1tpzVertVec {n : ℕ} (C₁ : Finset (Fin n)) (N₂ : ℕ)
    (ι_surf : (Fin N₂ → ℝ) →ₗ[ℝ] (Fin C₁.card → ℝ)) :
    Fin (fc1tpzNOut C₁ + N₂) → (Fin n → ℝ) :=
  Fin.addCases
    (fun j => Pi.single (((fc1tpzOutFinset C₁).equivFin.symm j).1) (1 : ℝ))
    (fun u => fc1tEmbedSub C₁ (ι_surf (Pi.single u 1)))


noncomputable def fc1tpzPi {n : ℕ} (C₁ : Finset (Fin n)) (N₂ : ℕ)
    (ι_surf : (Fin N₂ → ℝ) →ₗ[ℝ] (Fin C₁.card → ℝ)) :
    (Fin (fc1tpzNOut C₁ + N₂) → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  Fintype.linearCombination ℝ (fc1tpzVertVec C₁ N₂ ι_surf)


noncomputable def fc1tpzSigma (K : ZHCombMan3) (C₁ : Finset (Fin K.n))
    (σ_side : Fin K.n → ℤ) (N₂ : ℕ) : Fin (fc1tpzNOut C₁ + N₂) → ℤ :=
  letI := Classical.propDecidable
  Fin.addCases
    (fun j =>
      let w := ((fc1tpzOutFinset C₁).equivFin.symm j).1
      if ∃ t ∈ K.tets, w ∈ zhTetFinset t ∧ (zhTetFinset t ∩ C₁).Nonempty then
        σ_side w
      else 1)
    (fun _ => 0)


def IsFC1TPZCarrierSpec (K : ZHCombMan3) (X₀ C₁ : Finset (Fin K.n))
    (tris_ori : List (CombTri C₁.card)) (N₂ : ℕ) (tris₂ : List (CombTri N₂))
    (ι_surf : (Fin N₂ → ℝ) →ₗ[ℝ] (Fin C₁.card → ℝ)) : Prop :=
  let K' := fc1tpzMan K C₁ tris_ori N₂ tris₂ ι_surf
  let π := fc1tpzPi C₁ N₂ ι_surf
  let vMap := fc1tpzVMap C₁ N₂
  let C'₁ : Finset (Fin K'.n) := Finset.univ.image vMap
  let F₁ := (fc1SurfTris K X₀).filter (fun f => decide (f ⊆ C₁))
  let F'₁ := tris₂.map (fun τ => ({vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset (Fin K'.n)))
  Set.InjOn π K'.carrier ∧
  π '' K'.carrier = K.carrier ∧
  π '' (surf2Carrier K'.n F'₁) = surf2Carrier K.n F₁ ∧
  (∀ t' ∈ K'.tets, ∃ t ∈ K.tets,
    t' ∈ fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t ∧
    ((zhTetFinset t' ∩ C'₁).Nonempty ↔ (zhTetFinset t ∩ C₁).Nonempty) ∧
    π '' zhSimplexCarrier K'.n (zhTetFinset t') ⊆ zhSimplexCarrier K.n (zhTetFinset t))


def IsFC1TPZBaseComplexSpec (K : ZHCombMan3) (C₁ : Finset (Fin K.n))
    (tris_ori : List (CombTri C₁.card)) (N₂ : ℕ) (tris₂ : List (CombTri N₂))
    (ι_surf : (Fin N₂ → ℝ) →ₗ[ℝ] (Fin C₁.card → ℝ)) : Prop :=
  let K' := fc1tpzMan K C₁ tris_ori N₂ tris₂ ι_surf
  K'.tets ≠ [] ∧
  (K'.tets.map zhTetFinset).Nodup ∧
  (∀ t' ∈ K'.tets, (zhTetFinset t').card = 4) ∧
  (∀ v : Fin K'.n, ∃ t' ∈ K'.tets, v ∈ zhTetFinset t') ∧
  (∀ f' : Finset (Fin K'.n), f'.card = 3 → (∃ t' ∈ K'.tets, f' ⊆ zhTetFinset t') →
    (K'.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 1 ∨
    (K'.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 2) ∧
  (∀ t'₁ ∈ K'.tets, ∀ t'₂ ∈ K'.tets, t'₁ ≠ t'₂ → ∀ a b c : Fin K'.n,
    ¬ (zhTetHasOrientedFace t'₁ a b c = true ∧ zhTetHasOrientedFace t'₂ a b c = true)) ∧
  (∀ f' : Finset (Fin K'.n),
    K'.isBdryFace f' ↔
      ∃ (f : Finset (Fin K.n)) (hf_disj : ∀ v ∈ f, v ∉ C₁),
        K.isBdryFace f ∧
        f' = f.attach.image (fun v => fc1tpzEmbOut C₁ N₂ ⟨v.1, hf_disj v.1 v.2⟩))

noncomputable def wt2TauTheta (σ₀ θ : ℝ) : ℝ :=
  if 0 ≤ σ₀ then θ else 3 / 4 - θ


noncomputable def wt2TauS (σ₂ z : ℝ) : ℝ :=
  (-σ₂) * (4 / 3 : ℝ) * (z - 1 / 2)


def wt2Is1DPAOn (a b : ℝ) (γ : ℝ → ℝ × ℝ) : Prop :=
  ContinuousOn γ (Set.Icc a b) ∧
  ∃ ts : List ℝ,
    2 ≤ ts.length ∧
    List.Pairwise (· < ·) ts ∧
    ts.head? = some a ∧
    ts.getLast? = some b ∧
    ∀ i : ℕ, ∀ hi : i + 1 < ts.length,
      let t₀ := ts[i]'(Nat.lt_of_succ_lt hi)
      let t₁ := ts[i + 1]'hi
      ∀ α ∈ Set.Icc (0 : ℝ) 1,
        γ ((1 - α) * t₀ + α * t₁) = (1 - α) • γ t₀ + α • γ t₁


def wt2IsZ2EquivBij (Φ Φ_inv : ℝ × ℝ → ℝ × ℝ) : Prop :=
  Continuous Φ ∧
  Continuous Φ_inv ∧
  (∀ p : ℝ × ℝ, Φ_inv (Φ p) = p) ∧
  (∀ q : ℝ × ℝ, Φ (Φ_inv q) = q) ∧
  (∀ (p : ℝ × ℝ) (k n : ℤ),
    Φ (p.1 + (k : ℝ), p.2 + (n : ℝ)) = ((Φ p).1 + (k : ℝ), (Φ p).2 + (n : ℝ)))


def wt2IsZ2EquivIsotopicToId (Φ : ℝ × ℝ → ℝ × ℝ) : Prop :=
  ∃ H : ℝ × (ℝ × ℝ) → ℝ × ℝ,
    ContinuousOn H (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, Function.Bijective (fun p : ℝ × ℝ => H (t, p))) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ (p : ℝ × ℝ) (k n : ℤ),
      H (t, (p.1 + (k : ℝ), p.2 + (n : ℝ))) =
        ((H (t, p)).1 + (k : ℝ), (H (t, p)).2 + (n : ℝ))) ∧
    (∀ p : ℝ × ℝ, H (0, p) = p) ∧
    (∀ p : ℝ × ℝ, H (1, p) = Φ p)


def wt2IsZ2PAHomeo (Ψ Ψ_inv : ℝ × ℝ → ℝ × ℝ) : Prop :=
  wt2IsZ2EquivBij Ψ Ψ_inv ∧
  wt2IsZ2EquivIsotopicToId Ψ ∧
  (∀ (a b : ℝ) (γ : ℝ → ℝ × ℝ), a < b → wt2Is1DPAOn a b γ → wt2Is1DPAOn a b (Ψ ∘ γ))


def wt2LocalMoveToolkit : Prop :=
  (∀ (A : List (ℝ × ℝ)) (E_in E_out : ℝ × ℝ) (δ : ℝ) (W_open : Set (ℝ × ℝ)),
    3 ≤ A.length →
    0 < δ → δ < 1 / 8 →
    (∀ h0 : 0 < A.length, ∀ hL : A.length - 1 < A.length,
      let p₀ := A[0]'h0
      let p_L := A[A.length - 1]'hL
      let K_base := jordanDisk2D A ∪ convexHull ℝ ({E_in, p₀, p_L, E_out} : Set (ℝ × ℝ))
      p₀.1 = 0 ∧ p_L.1 = 0 ∧ p₀.2 ≠ p_L.2 ∧
      |p_L.2 - p₀.2| < 1 ∧ |E_out.2 - E_in.2| < 1 ∧
      E_in.1 = -2 * δ ∧ E_out.1 = -2 * δ ∧
      (p₀.2 < p_L.2 → E_in.2 < E_out.2) ∧
      (p_L.2 < p₀.2 → E_out.2 < E_in.2) ∧
      IsSimplePoly2D A ∧
      (∀ i : ℕ, ∀ hi : i + 1 < A.length, ∀ α ∈ Set.Icc (0 : ℝ) 1,
        let q := (1 - α) • (A[i]'(Nat.lt_of_succ_lt hi)) + α • (A[i + 1]'hi)
        ((i = 0 ∧ α = 0) ∨ (i + 1 = A.length - 1 ∧ α = 1)) ∨ (0 < q.1 ∧ q.1 < 1 - 4 * δ)) ∧
      (∀ α ∈ Set.Ico (0 : ℝ) 1,
        ((1 - α) • E_in + α • p₀).1 < 0 ∧ ((1 - α) • E_out + α • p_L).1 < 0) ∧
      Disjoint (segment ℝ E_in p₀) (segment ℝ p_L E_out) ∧
      (∀ k n : ℤ, (k ≠ 0 ∨ n ≠ 0) →
        Disjoint K_base ((fun p : ℝ × ℝ => (p.1 + (k : ℝ), p.2 + (n : ℝ))) '' K_base)) ∧
      IsOpen W_open ∧
      K_base ⊆ W_open) →
    ∃ (K_supp : Set (ℝ × ℝ)) (Ψ Ψ_inv : ℝ × ℝ → ℝ × ℝ),
      IsCompact K_supp ∧
      K_supp ⊆ W_open ∧
      K_supp ⊆ {p : ℝ × ℝ | -2 * δ ≤ p.1 ∧ p.1 ≤ 1 - 3 * δ} ∧
      (∀ k n : ℤ, (k ≠ 0 ∨ n ≠ 0) →
        Disjoint K_supp ((fun p : ℝ × ℝ => (p.1 + (k : ℝ), p.2 + (n : ℝ))) '' K_supp)) ∧
      wt2IsZ2PAHomeo Ψ Ψ_inv ∧
      (∀ p : ℝ × ℝ,
        (∀ k n : ℤ, (p.1 - (k : ℝ), p.2 - (n : ℝ)) ∉ K_supp) → Ψ p = p) ∧
      (∀ h0 : 0 < A.length, ∀ hL : A.length - 1 < A.length,
        let p₀ := A[0]'h0
        let p_L := A[A.length - 1]'hL
        let M_in : ℝ × ℝ := (1 / 2 : ℝ) • (E_in + p₀)
        let M_out : ℝ × ℝ := (1 / 2 : ℝ) • (E_out + p_L)
        let chainSet :=
          segment ℝ E_in p₀ ∪
            (⋃ i : Fin (A.length - 1),
              segment ℝ (A[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)))
                (A[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt))) ∪
            segment ℝ p_L E_out
        Ψ E_in = E_in ∧ Ψ E_out = E_out ∧
        Ψ '' chainSet =
          segment ℝ E_in M_in ∪
          segment ℝ M_in M_out ∪
          segment ℝ M_out E_out)) ∧
  (∀ (x₀ y_lo y_hi y_star y_tgt Δ_x : ℝ) (γ : ℝ → ℝ × ℝ),
    0 < y_hi - y_lo → y_hi - y_lo ≤ 1 →
    y_star ∈ Set.Ioo y_lo y_hi →
    y_tgt ∈ Set.Ioo y_lo y_hi →
    wt2Is1DPAOn 0 1 γ →
    γ 0 = (x₀, y_star) →
    γ 1 = (x₀ + 1, y_star) →
    Set.InjOn γ (Set.Icc (0 : ℝ) 1) →
    (∀ u ∈ Set.Ioo (0 : ℝ) 1,
      (γ u).1 ∈ Set.Ioo x₀ (x₀ + 1) ∧ (γ u).2 ∈ Set.Ioo y_lo y_hi) →
    ∃ Ψ Ψ_inv : ℝ × ℝ → ℝ × ℝ,
      wt2IsZ2PAHomeo Ψ Ψ_inv ∧
      (∀ p : ℝ × ℝ, (∀ n : ℤ, p.2 - (n : ℝ) ∉ Set.Ioo y_lo y_hi) → Ψ p = p) ∧
      (y_tgt = y_star → Δ_x = x₀ → ∀ p : ℝ × ℝ, (∃ k : ℤ, p.1 = x₀ + (k : ℝ)) → Ψ p = p) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 1, Ψ (γ u) = (Δ_x + u, y_tgt))) ∧
  (∀ Φ Φ_inv : ℝ × ℝ → ℝ × ℝ,
    wt2IsZ2EquivBij Φ Φ_inv →
    (∀ θ : ℝ, Φ (θ, 1 / 8) = (θ, 1 / 8)) →
    (∀ z : ℝ, Φ (0, z) = (0, z)) →
    wt2IsZ2EquivIsotopicToId Φ)

def fc1sawCycSum {n : ℕ} (X₀ : Finset (Fin n)) (σ_side : Fin n → ℤ)
    (W : List (Fin n)) : ZMod 2 :=
  ∑ k : Fin W.length,
    fc1sWalkCocycle X₀ σ_side (W[k.val]'k.isLt)
      (W[(k.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))


def fc1sawOpenStep {α : Type} (R : α → α → Prop) : List α → Prop
  | [] => True
  | [_] => True
  | a :: b :: tl => R a b ∧ fc1sawOpenStep R (b :: tl)


def fc1sawOpenSum {n : ℕ} (X₀ : Finset (Fin n)) (σ_side : Fin n → ℤ) : List (Fin n) → ZMod 2
  | [] => 0
  | [_] => 0
  | a :: b :: tl => fc1sWalkCocycle X₀ σ_side a b + fc1sawOpenSum X₀ σ_side (b :: tl)


def fc1sawSubdivOpen {n₁ n₂ : ℕ} (seg : Fin n₁ → Fin n₁ → List (Fin n₂)) :
    List (Fin n₁) → List (Fin n₂)
  | [] => []
  | [_] => []
  | [a, b] => seg a b
  | a :: b :: c :: tl => (seg a b).dropLast ++ fc1sawSubdivOpen seg (b :: c :: tl)


def fc1sawDedupAdj {n : ℕ} : List (Fin n) → List (Fin n)
  | [] => []
  | [a] => [a]
  | a :: b :: tl => if a = b then fc1sawDedupAdj (b :: tl) else a :: fc1sawDedupAdj (b :: tl)


def fc1sawDetourOpen {n : ℕ} (X₀ : Finset (Fin n)) (apex : Fin n → Fin n → Fin n) :
    List (Fin n) → List (Fin n)
  | [] => []
  | [a] => [a]
  | a :: b :: tl =>
      if a ∈ X₀ ∧ b ∈ X₀ then
        a :: apex a b :: fc1sawDetourOpen X₀ apex (b :: tl)
      else
        a :: fc1sawDetourOpen X₀ apex (b :: tl)


def fc1sawX0RefTab (r : Fin 9) : Bool :=
  match r.val with
  | 3 | 4 | 5 | 6 => true
  | _ => false


def fc1sawSigRefTab (bPos : Bool) (r : Fin 9) : ℤ :=
  let eps : ℤ := if bPos then 1 else -1
  match r.val with
  | 0 | 1 | 2 | 8 => eps
  | 7 => -eps
  | _ => 0


def fc1sawX0PrimeTab (r : Fin 9) : Bool :=
  match r.val with
  | 1 | 4 | 5 | 6 => true
  | _ => false


def fc1sawSigPrimeTab (bPos : Bool) (r : Fin 9) : ℤ :=
  let eps : ℤ := if bPos then 1 else -1
  match r.val with
  | 0 | 3 | 7 => -eps
  | 2 | 8 => eps
  | _ => 0


def fc1sawBetaTab (bPos : Bool) (r : Fin 9) : ZMod 2 :=
  match r.val with
  | 0 => 1
  | 1 => if bPos then 1 else 0
  | 3 => if bPos then 0 else 1
  | _ => 0


def fc1sawCocycleTab (x0 : Fin 9 → Bool) (sig : Fin 9 → ℤ) (ru rv : Fin 9) : ZMod 2 :=
  if (x0 ru && decide (sig rv = 1)) || (decide (sig ru = 1) && x0 rv) then 1 else 0


def fc1sawStepOkTab (ra rb : Fin 9) : Bool :=
  let inKneck := ra.val == 0 || ra.val == 1 || ra.val == 3 || ra.val == 4
  let inNflip := ra.val == 0 || ra.val == 3
  let inKneckInt := ra.val == 0 || ra.val == 1
  let bInKneck := rb.val == 0 || rb.val == 1 || rb.val == 3 || rb.val == 4
  let bInU34 := rb.val < 6
  let bInSall := rb.val == 3 || rb.val == 4 || rb.val == 5 || rb.val == 6
  (!(inKneck && rb.val == 8)) &&
  (!(inNflip && (bInU34 || bInSall) && !bInKneck)) &&
  (!(inKneckInt && !bInU34))

noncomputable def fc1cMkSlabPt (t : ℝ) (q : ℝ × ℝ) : R3 :=
  BraidClosure.mkR3 t q.1 q.2


def fc1cBStd : Set R3 :=
  closedBox3 (BraidClosure.mkR3 0 (-1 / 2) (-1 / 2)) (BraidClosure.mkR3 1 (1 / 2) (1 / 2))


noncomputable def fc1cAffPos : R3 →ᵃ[ℝ] R3 where
  toFun x := BraidClosure.mkR3 ((4 - 8 * x 0) / 3) (x 1) (x 2)
  linear := {
    toFun v := BraidClosure.mkR3 (-(8 / 3 : ℝ) * v 0) (v 1) (v 2)
    map_add' u v := by
      ext i; fin_cases i
      · simp [BraidClosure.mkR3]; ring
      · simp [BraidClosure.mkR3]
      · simp [BraidClosure.mkR3]
    map_smul' r v := by
      ext i; fin_cases i
      · simp [BraidClosure.mkR3]; ring
      · simp [BraidClosure.mkR3]
      · simp [BraidClosure.mkR3] }
  map_vadd' p v := by
    ext i; fin_cases i
    · simp [BraidClosure.mkR3]; ring
    · simp [BraidClosure.mkR3]
    · simp [BraidClosure.mkR3]


noncomputable def fc1cAffNeg : R3 →ᵃ[ℝ] R3 where
  toFun x := BraidClosure.mkR3 ((4 + 8 * x 0) / 3) (x 1) (x 2)
  linear := {
    toFun v := BraidClosure.mkR3 ((8 / 3 : ℝ) * v 0) (v 1) (v 2)
    map_add' u v := by
      ext i; fin_cases i
      · simp [BraidClosure.mkR3]; ring
      · simp [BraidClosure.mkR3]
      · simp [BraidClosure.mkR3]
    map_smul' r v := by
      ext i; fin_cases i
      · simp [BraidClosure.mkR3]; ring
      · simp [BraidClosure.mkR3]
      · simp [BraidClosure.mkR3] }
  map_vadd' p v := by
    ext i; fin_cases i
    · simp [BraidClosure.mkR3]; ring
    · simp [BraidClosure.mkR3]
    · simp [BraidClosure.mkR3]


def fc1cSdFinset (K' : ZHCombMan3) : Finset (Finset (Fin K'.n)) :=
  (Finset.univ : Finset (Finset (Fin K'.n))).filter
    (fun s => s.Nonempty ∧ ∃ t ∈ K'.tets, s ⊆ zhTetFinset t)


def fc1cSdCard (K' : ZHCombMan3) : ℕ :=
  (fc1cSdFinset K').card


noncomputable def fc1cSdEquiv (K' : ZHCombMan3) :
    ↥(fc1cSdFinset K') ≃ Fin (fc1cSdCard K') :=
  (fc1cSdFinset K').equivFin


noncomputable def fc1cSdBaryIncl (K' : ZHCombMan3) :
    (Fin (fc1cSdCard K') → ℝ) →ₗ[ℝ] (Fin K'.n → ℝ) where
  toFun w := ∑ j : Fin (fc1cSdCard K'), w j • simpBarycenter K'.n ((fc1cSdEquiv K').symm j).1
  map_add' x y := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]


noncomputable def fc1cLidFlagFinset (K' : ZHCombMan3) (σ'_side : Fin K'.n → ℤ)
    {N₂ : ℕ} (vMap : Fin N₂ → Fin K'.n) (u : Fin N₂) (b : Bool) :
    Finset (Finset (Fin K'.n) × Finset (Fin K'.n) × Finset (Fin K'.n)) :=
  let sgn : ℤ := if b then 1 else -1
  let S := fc1cSdFinset K'
  (S ×ˢ (S ×ˢ S)).filter (fun fl =>
    fl.1.card = 2 ∧ vMap u ∈ fl.1 ∧ (∃ w ∈ fl.1, σ'_side w = sgn) ∧
    fl.1 ⊂ fl.2.1 ∧ fl.2.1 ⊂ fl.2.2 ∧ (∃ t ∈ K'.tets, fl.2.2 = zhTetFinset t))


noncomputable def fc1cLidTris (K' : ZHCombMan3) (σ'_side : Fin K'.n → ℤ)
    {N₂ : ℕ} (vMap : Fin N₂ → Fin K'.n) (u : Fin N₂) (b : Bool) :
    List (Finset (Fin (fc1cSdCard K'))) :=
  (fc1cLidFlagFinset K' σ'_side vMap u b).attach.toList.map (fun ⟨fl, hfl⟩ =>
    let hmem := (Finset.mem_filter.mp hfl).1
    let hs1 : fl.1 ∈ fc1cSdFinset K' := (Finset.mem_product.mp hmem).1
    let hs23 := (Finset.mem_product.mp hmem).2
    let hs2 : fl.2.1 ∈ fc1cSdFinset K' := (Finset.mem_product.mp hs23).1
    let hs3 : fl.2.2 ∈ fc1cSdFinset K' := (Finset.mem_product.mp hs23).2
    {fc1cSdEquiv K' ⟨fl.1, hs1⟩, fc1cSdEquiv K' ⟨fl.2.1, hs2⟩, fc1cSdEquiv K' ⟨fl.2.2, hs3⟩})


def fc1cLocalHalfCupSet (K' : ZHCombMan3) (σ'_side : Fin K'.n → ℤ)
    {N₂ : ℕ} (vMap : Fin N₂ → Fin K'.n) (u : Fin N₂) (b : Bool) : Set (Fin K'.n → ℝ) :=
  let sgn : ℤ := if b then 1 else -1
  let C'₁ : Finset (Fin K'.n) := Finset.univ.image vMap
  {z : Fin K'.n → ℝ | ∃ (s₁ s₂ : Finset (Fin K'.n))
    (t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n),
    t ∈ K'.tets ∧ (∀ w ∈ zhTetFinset t \ C'₁, σ'_side w = sgn) ∧
    ({vMap u} : Finset (Fin K'.n)) ⊂ s₁ ∧ s₁ ⊂ s₂ ∧ s₂ ⊂ zhTetFinset t ∧
    z ∈ convexHull ℝ ({simpBarycenter K'.n {vMap u}, simpBarycenter K'.n s₁,
      simpBarycenter K'.n s₂, simpBarycenter K'.n (zhTetFinset t)} : Set (Fin K'.n → ℝ))}


def fc1cLocalLidSet (K' : ZHCombMan3) (σ'_side : Fin K'.n → ℤ)
    {N₂ : ℕ} (vMap : Fin N₂ → Fin K'.n) (u : Fin N₂) (b : Bool) : Set (Fin K'.n → ℝ) :=
  let sgn : ℤ := if b then 1 else -1
  {z : Fin K'.n → ℝ | ∃ (w : Fin K'.n) (s₂ : Finset (Fin K'.n))
    (t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n),
    t ∈ K'.tets ∧ σ'_side w = sgn ∧
    ({vMap u, w} : Finset (Fin K'.n)) ⊂ s₂ ∧ s₂ ⊂ zhTetFinset t ∧
    z ∈ convexHull ℝ ({simpBarycenter K'.n {vMap u, w}, simpBarycenter K'.n s₂,
      simpBarycenter K'.n (zhTetFinset t)} : Set (Fin K'.n → ℝ))}


def IsFC1CEdgeLinkChain (K' : ZHCombMan3) (σ'_side : Fin K'.n → ℤ)
    (N₂ : ℕ) (tris₂ : List (CombTri N₂)) (vMap : Fin N₂ → Fin K'.n)
    (u v : Fin N₂) (b : Bool)
    (tChain : List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n))
    (wChain : List (Fin K'.n)) : Prop :=
  let sgn : ℤ := if b then 1 else -1
  let C'₁ : Finset (Fin K'.n) := Finset.univ.image vMap
  (u, v) ∈ combDirEdges tris₂ ∧
  2 ≤ tChain.length ∧
  wChain.length + 1 = tChain.length ∧
  (tChain.map zhTetFinset).Nodup ∧
  wChain.Nodup ∧
  (∀ w ∈ wChain, w ∉ C'₁ ∧ σ'_side w = sgn) ∧
  (∀ t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n,
    (t ∈ K'.tets ∧ ({vMap u, vMap v} : Finset (Fin K'.n)) ⊆ zhTetFinset t ∧
      ∃ z ∈ zhTetFinset t \ C'₁, σ'_side z = sgn) ↔ t ∈ tChain) ∧
  (∀ τ_R ∈ tris₂,
    (v, u) ∈ [(τ_R.1, τ_R.2.1), (τ_R.2.1, τ_R.2.2), (τ_R.2.2, τ_R.1)] →
    ∀ h0 : 0 < tChain.length, ∀ hw0 : 0 < wChain.length,
      zhTetFinset (tChain[0]'h0) = {vMap τ_R.1, vMap τ_R.2.1, vMap τ_R.2.2, wChain[0]'hw0}) ∧
  (∀ r : ℕ, ∀ hr : r + 1 < wChain.length, ∀ htr : r + 1 < tChain.length,
    zhTetFinset (tChain[r + 1]'htr) =
      {vMap u, vMap v, wChain[r]'(Nat.lt_of_succ_lt hr), wChain[r + 1]'hr}) ∧
  (∀ τ_L ∈ tris₂,
    (u, v) ∈ [(τ_L.1, τ_L.2.1), (τ_L.2.1, τ_L.2.2), (τ_L.2.2, τ_L.1)] →
    ∀ hL : tChain.length - 1 < tChain.length, ∀ hwL : wChain.length - 1 < wChain.length,
      zhTetFinset (tChain[tChain.length - 1]'hL) =
        {vMap τ_L.1, vMap τ_L.2.1, vMap τ_L.2.2, wChain[wChain.length - 1]'hwL})


def fc1cEdgeRimSimps {n : ℕ} (v_u v_v : Fin n)
    (tChain : List (Fin n × Fin n × Fin n × Fin n))
    (wChain : List (Fin n)) : List (Finset (Fin n)) :=
  (List.finRange wChain.length).flatMap (fun r =>
    let t_r := tChain.getD r.val (v_u, v_u, v_u, v_u)
    [zhTetFinset t_r, ({v_u, v_v, wChain[r.val]'r.isLt} : Finset (Fin n))]) ++
  (match tChain.getLast? with
   | some tL => [zhTetFinset tL]
   | none => [])


noncomputable def fc1cInterpChain {E : Type*} [AddCommGroup E] [Module ℝ E]
    (pts : List E) (u : ℝ) : E :=
  if h : pts.length ≤ 1 then pts.headD 0
  else
    let n : ℕ := pts.length - 1
    let s : ℝ := max 0 (min (n : ℝ) ((n : ℝ) * u))
    let k : ℕ := min (n - 1) (Int.floor s).toNat
    let α : ℝ := s - (k : ℝ)
    (1 - α) • (pts[k]'(by omega)) + α • (pts[k + 1]'(by omega))


noncomputable def fc1cEvalWallHalf {n : ℕ} (e_edge f_tri : Finset (Fin n))
    (rimHalf : List (Finset (Fin n))) (τ s : ℝ) : Fin n → ℝ :=
  let b_e := simpBarycenter n e_edge
  let b_f := simpBarycenter n f_tri
  let b_last := simpBarycenter n (rimHalf.getLastD f_tri)
  let rimVecs := rimHalf.map (simpBarycenter n)
  letI := Classical.propDecidable
  if max τ s ≤ 0 then b_e
  else if s ≤ τ then
    (1 - τ) • b_e + τ • fc1cInterpChain rimVecs (s / τ)
  else
    (1 - s) • b_e + (s - τ) • b_f + τ • b_last


noncomputable def fc1cDualSectors (p₀ : ℝ × ℝ) (Q : List (ℝ × ℝ)) :
    List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
  (List.finRange Q.length).flatMap (fun i =>
    let B := Q[i.val]'i.isLt
    let C := Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
    let m₁ := (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • B
    let c  := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
    let m₂ := (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • C
    [(p₀, m₁, c), (p₀, c, m₂)])


def fc1cDualStarSet (p₀ : ℝ × ℝ) (Q : List (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  ⋃ S ∈ fc1cDualSectors p₀ Q, triHull2D S


def fc1cDualRimSet (p₀ : ℝ × ℝ) (Q : List (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  ⋃ S ∈ fc1cDualSectors p₀ Q, segment ℝ S.2.1 S.2.2


def fc1cDualWallArc (p₀ : ℝ × ℝ) (Q : List (ℝ × ℝ)) (i : Fin Q.length) : Set (ℝ × ℝ) :=
  let prev := (i.val + Q.length - 1) % Q.length
  let next := (i.val + 1) % Q.length
  let A := Q[prev]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
  let B := Q[i.val]'i.isLt
  let C := Q[next]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
  let c_R := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B
  let m_B := (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • B
  let c_L := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
  segment ℝ c_R m_B ∪ segment ℝ m_B c_L


noncomputable def fc1cDualGaugeAux (p₀ q : ℝ × ℝ) :
    List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → ℝ
  | [] => 0
  | [S] => det2D (S.2.1 - S.2.2) (q - p₀) / det2D (S.2.1 - p₀) (S.2.2 - p₀)
  | S :: rest =>
      letI := Classical.propDecidable
      if 0 ≤ det2D (q - p₀) (S.2.2 - p₀) ∧ 0 ≤ det2D (S.2.1 - p₀) (q - p₀) then
        det2D (S.2.1 - S.2.2) (q - p₀) / det2D (S.2.1 - p₀) (S.2.2 - p₀)
      else
        fc1cDualGaugeAux p₀ q rest


noncomputable def fc1cDualGauge (p₀ : ℝ × ℝ) (Q : List (ℝ × ℝ)) (q : ℝ × ℝ) : ℝ :=
  fc1cDualGaugeAux p₀ q (fc1cDualSectors p₀ Q)


def IsFC1CPeriodicDualStarSys {N₂ : ℕ} (tris₂ : List (CombTri N₂))
    (pFund : Fin N₂ → ℝ × ℝ) (sh₁ sh₂ : CombTri N₂ → ℤ × ℤ)
    (usOf : Fin N₂ → List (Fin N₂))
    (shOf : (u : Fin N₂) → Fin (usOf u).length → ℤ × ℤ) : Prop :=
  let QOf : Fin N₂ → List (ℝ × ℝ) := fun u =>
    List.ofFn (fun i : Fin (usOf u).length =>
      fc1tAddZ2 (pFund ((usOf u)[i.val]'i.isLt)) (shOf u i))
  (∀ u₁ u₂ : Fin N₂, ∀ m₁ m₂ : ℤ × ℤ,
    fc1tAddZ2 (pFund u₁) m₁ = fc1tAddZ2 (pFund u₂) m₂ → u₁ = u₂ ∧ m₁ = m₂) ∧
  (∀ u : Fin N₂,
    let us := usOf u
    let Q := QOf u
    3 ≤ us.length ∧ us.Nodup ∧ u ∉ us ∧ Q.length = us.length ∧
    (combLinkArrows tris₂ u).Perm ((List.finRange us.length).map fun i =>
      (us[i.val]'i.isLt,
       us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) ∧
    (∀ i : Fin us.length, ∀ hiQ : i.val < Q.length,
      ∀ hjQ : (i.val + 1) % us.length < Q.length,
      let B := Q[i.val]'hiQ
      let C := Q[(i.val + 1) % us.length]'hjQ
      0 < det2D (B - pFund u) (C - pFund u) ∧
      |(B - pFund u).1| < 1 / 3 ∧ |(B - pFund u).2| < 1 / 3 ∧
      ∃ τ ∈ tris₂, ∃ m : ℤ × ℤ,
        ((u, us[i.val]'i.isLt,
          us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ∈
          [(τ.1, τ.2.1, τ.2.2), (τ.2.1, τ.2.2, τ.1), (τ.2.2, τ.1, τ.2.1)]) ∧
        tri2Verts (fc1tLiftTri2D pFund sh₁ sh₂ τ m) = {pFund u, B, C}) ∧
    (∀ i : Fin us.length,
      let v := us[i.val]'i.isLt
      ∃ j : Fin (usOf v).length,
        (usOf v)[j.val]'j.isLt = u ∧
        shOf v j = (-(shOf u i).1, -(shOf u i).2)) ∧
    (∀ S ∈ fc1cDualSectors (pFund u) Q, 0 < det2D (S.2.1 - pFund u) (S.2.2 - pFund u)) ∧
    (∀ a b : Fin (fc1cDualSectors (pFund u) Q).length, a ≠ b →
      Disjoint (interior (triHull2D ((fc1cDualSectors (pFund u) Q)[a.val]'a.isLt)))
               (interior (triHull2D ((fc1cDualSectors (pFund u) Q)[b.val]'b.isLt)))) ∧
    Continuous (fc1cDualGauge (pFund u) Q) ∧
    (∀ S ∈ fc1cDualSectors (pFund u) Q, ∀ α₀ α₁ α₂ : ℝ,
      0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
      fc1cDualGauge (pFund u) Q (α₀ • pFund u + α₁ • S.2.1 + α₂ • S.2.2) = α₁ + α₂) ∧
    (∀ q : ℝ × ℝ, q ∈ fc1cDualStarSet (pFund u) Q ↔
      (0 ≤ fc1cDualGauge (pFund u) Q q ∧ fc1cDualGauge (pFund u) Q q ≤ 1)) ∧
    (∀ q ∈ fc1cDualStarSet (pFund u) Q,
      (q ∈ fc1cDualRimSet (pFund u) Q ↔ fc1cDualGauge (pFund u) Q q = 1) ∧
      |(q - pFund u).1| < 2 / 9 ∧ |(q - pFund u).2| < 2 / 9)) ∧
  (∀ q : ℝ × ℝ, ∃ u : Fin N₂, ∃ m : ℤ × ℤ,
    fc1tAddZ2 q (-m.1, -m.2) ∈ fc1cDualStarSet (pFund u) (QOf u)) ∧
  (∀ q : ℝ × ℝ, |q.1| ≤ 1 / 2 → |q.2| ≤ 1 / 2 →
    ∃ u : Fin N₂, ∃ m ∈ ([(-1 : ℤ), 0, 1] : List ℤ), ∃ n ∈ ([(-1 : ℤ), 0, 1] : List ℤ),
      fc1tAddZ2 q (-m, -n) ∈ fc1cDualStarSet (pFund u) (QOf u)) ∧
  (∀ (u₁ u₂ : Fin N₂) (m₁ m₂ : ℤ × ℤ), (u₁, m₁) ≠ (u₂, m₂) →
    Disjoint
      (interior ((fun q => fc1tAddZ2 q m₁) '' fc1cDualStarSet (pFund u₁) (QOf u₁)))
      (interior ((fun q => fc1tAddZ2 q m₂) '' fc1cDualStarSet (pFund u₂) (QOf u₂))) ∧
    ∀ q : ℝ × ℝ,
      fc1tAddZ2 q (-m₁.1, -m₁.2) ∈ fc1cDualStarSet (pFund u₁) (QOf u₁) →
      fc1tAddZ2 q (-m₂.1, -m₂.2) ∈ fc1cDualStarSet (pFund u₂) (QOf u₂) →
      ∃ i : Fin (usOf u₁).length,
        (usOf u₁)[i.val]'i.isLt = u₂ ∧
        m₂ = ((m₁.1 + (shOf u₁ i).1), (m₁.2 + (shOf u₁ i).2)) ∧
        fc1tAddZ2 q (-m₁.1, -m₁.2) ∈
          fc1cDualWallArc (pFund u₁) (QOf u₁) ⟨i.val, by simp [QOf]⟩)


def IsFC1CCupWitness (K' : ZHCombMan3) (σ'_side : Fin K'.n → ℤ)
    (N₂ : ℕ) (_tris₂ : List (CombTri N₂)) (vMap : Fin N₂ → Fin K'.n)
    (pFund : Fin N₂ → ℝ × ℝ)
    (us : List (Fin N₂)) (Q : List (ℝ × ℝ))
    (tChainOf : Fin N₂ → List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n))
    (wChainOf : Fin N₂ → List (Fin K'.n))
    (u : Fin N₂) (b : Bool)
    (Ψ_cup : R3 → (Fin K'.n → ℝ)) (cupTets : List Tet3) : Prop :=
  let D_u := fc1cDualStarSet (pFund u) Q
  let Cyl_u : Set R3 := {x : R3 | x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ (x 1, x 2) ∈ D_u}
  let C'₁ : Finset (Fin K'.n) := Finset.univ.image vMap
  let sgn : ℤ := if b then 1 else -1
  (∀ T ∈ cupTets, 0 < tetDet T) ∧
  (∀ i j : Fin cupTets.length, i ≠ j →
    Disjoint (interior (polyCellSet (tetCell (cupTets[i.val]'i.isLt))))
             (interior (polyCellSet (tetCell (cupTets[j.val]'j.isLt))))) ∧
  Cyl_u = {x : R3 | ∃ T ∈ cupTets, x ∈ polyCellSet (tetCell T)} ∧
  ContinuousOn Ψ_cup Cyl_u ∧
  Set.InjOn Ψ_cup Cyl_u ∧
  (∀ T ∈ cupTets, ∃ A : R3 →ᵃ[ℝ] (Fin K'.n → ℝ), Set.EqOn Ψ_cup A (polyCellSet (tetCell T))) ∧
  Ψ_cup '' Cyl_u = fc1cLocalHalfCupSet K' σ'_side vMap u b ∧
  Ψ_cup '' {x : R3 | x 0 = 1 ∧ (x 1, x 2) ∈ D_u} = fc1cLocalLidSet K' σ'_side vMap u b ∧
  (∀ i : Fin us.length, ∀ hiQ : i.val < Q.length, ∀ hjQ : (i.val + 1) % us.length < Q.length,
    ∀ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
      let q := α₀ • pFund u + α₁ • (Q[i.val]'hiQ) + α₂ • (Q[(i.val + 1) % us.length]'hjQ)
      q ∈ D_u →
      Ψ_cup (fc1cMkSlabPt 0 q) =
        α₀ • simpBarycenter K'.n {vMap u} +
        α₁ • simpBarycenter K'.n {vMap (us[i.val]'i.isLt)} +
        α₂ • simpBarycenter K'.n
          {vMap (us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))}) ∧
  (∀ i : Fin us.length, ∀ hlen : Q.length = us.length,
    let prev := (i.val + us.length - 1) % us.length
    let next := (i.val + 1) % us.length
    let v := us[i.val]'i.isLt
    let y_R := us[prev]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
    let y_L := us[next]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
    let A := Q[prev]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen.symm)
    let B := Q[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm)
    let C := Q[next]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen.symm)
    let c_R := (1 / 3 : ℝ) • pFund u + (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B
    let m_B := (1 / 2 : ℝ) • pFund u + (1 / 2 : ℝ) • B
    let c_L := (1 / 3 : ℝ) • pFund u + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
    let fullRim := fc1cEdgeRimSimps (vMap u) (vMap v) (tChainOf v) (wChainOf v)
    let m_cnt := (wChainOf v).length
    let rim_R := (fullRim.take (m_cnt + 1)).reverse
    let rim_L := fullRim.drop m_cnt
    ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Ψ_cup (fc1cMkSlabPt τ ((1 - s) • m_B + s • c_R)) =
        fc1cEvalWallHalf {vMap u, vMap v} {vMap u, vMap v, vMap y_R} rim_R τ s ∧
      Ψ_cup (fc1cMkSlabPt τ ((1 - s) • m_B + s • c_L)) =
        fc1cEvalWallHalf {vMap u, vMap v} {vMap u, vMap v, vMap y_L} rim_L τ s) ∧
  (∀ x ∈ Cyl_u,
    let z := Ψ_cup x
    (∀ j : Fin K'.n, z j ≤ z (vMap u)) ∧
    (x 0 = 0 ↔ ∀ w : Fin K'.n, w ∉ C'₁ → z w = 0) ∧
    (0 < x 0 → (∃ w : Fin K'.n, w ∉ C'₁ ∧ 0 < z w) ∧
      (∀ w : Fin K'.n, w ∉ C'₁ → 0 < z w → σ'_side w = sgn)) ∧
    (∀ u' : Fin N₂, u' ≠ u → z (vMap u') = z (vMap u) →
      ∀ hlen : Q.length = us.length,
      ∃ i : Fin us.length,
        us[i.val]'i.isLt = u' ∧
        (x 1, x 2) ∈ fc1cDualWallArc (pFund u) Q ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hlen.symm⟩))

noncomputable def fc1spCLeft (u : ℝ) : ℝ × ℝ :=
  if u ≤ -(2 / 3 : ℝ) then (-(3 * u + 3), -1)
  else if u ≤ (2 / 3 : ℝ) then (-1, (3 / 2 : ℝ) * u)
  else (3 * u - 3, 1)


noncomputable def fc1spCLeftInv (x y : ℝ) : ℝ :=
  if y = -1 ∧ -1 < x then -1 - x / 3
  else if x = -1 then (2 / 3 : ℝ) * y
  else 1 + x / 3


noncomputable def fc1spALeftDomSet : Set R3 :=
  {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 1 ∧ |q 2| ≤ 1 / 2 ∧ q 0 ≤ 0}


noncomputable def fc1spARightDomSet : Set R3 :=
  {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 1 ∧ |q 2| ≤ 1 / 2 ∧ 0 ≤ q 0}


noncomputable def fc1spALeftPsi (p : ℝ × ℝ) : R3 :=
  let c := fc1spCLeft p.1
  BraidClosure.mkR3 c.1 c.2 ((1 / 2 : ℝ) * p.2)


noncomputable def fc1spALeftPhi (q : R3) : ℝ × ℝ :=
  (fc1spCLeftInv (q 0) (q 1), 2 * q 2)


noncomputable def fc1spARightPsi (p : ℝ × ℝ) : R3 :=
  let c := fc1spCLeft p.1
  BraidClosure.mkR3 (-c.1) c.2 ((1 / 2 : ℝ) * p.2)


noncomputable def fc1spARightPhi (q : R3) : ℝ × ℝ :=
  (fc1spCLeftInv (-q 0) (q 1), 2 * q 2)


def FC1SPSquarePatchToolkit : Prop :=
  (∀ (a₁ b₁ a₂ b₂ : ℝ) (F : Finset (ℝ × ℝ)),
    a₁ < b₁ → a₂ < b₂ →
    let R := Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂
    (R \ (F : Set (ℝ × ℝ))).Nonempty ∧
    IsPreconnected (R \ (F : Set (ℝ × ℝ)))) ∧
  (∀ (N : ℕ) (f : Finset (Fin N)), f.card = 3 →
    (∀ g : (Fin N → ℝ) → ℝ,
      ContinuousOn g (zhSimplexCarrier N f) → ¬ Set.InjOn g (zhSimplexCarrier N f)) ∧
    (∀ g : (Fin N → ℝ) → ℝ × ℝ,
      ContinuousOn g (zhSimplexCarrier N f) →
      Set.MapsTo g (zhSimplexCarrier N f) {p : ℝ × ℝ | max (|p.1|) (|p.2|) = 1} →
      ¬ Set.InjOn g (zhSimplexCarrier N f))) ∧
  (∀ (N : ℕ) (tris_amb tris : List (Finset (Fin N)))
     (φ : (Fin N → ℝ) → ℝ × ℝ) (ψ : ℝ × ℝ → (Fin N → ℝ)),
    IsClosedCombSurf2 N tris_amb →
    tris.Nodup →
    (∀ f ∈ tris, f ∈ tris_amb) →
    (surf2BdryEdges N tris).Nonempty →
    ContinuousOn φ (surf2Carrier N tris) →
    ContinuousOn ψ (closedSquare2 1) →
    Set.MapsTo φ (surf2Carrier N tris) (closedSquare2 1) →
    Set.MapsTo ψ (closedSquare2 1) (surf2Carrier N tris) →
    (∀ w ∈ surf2Carrier N tris, ψ (φ w) = w) →
    (∀ p ∈ closedSquare2 1, φ (ψ p) = p) →
    IsFC1SContractiblePatch N tris ∧
    (∀ v ∈ surf2Verts N tris,
      let lkSub := (tris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      let lkSubV := Finset.univ.filter (fun u => ∃ s ∈ lkSub, u ∈ s)
      IsSimpleGraphConn lkSubV lkSub) ∧
    (∀ v ∈ Finset.biUnion (surf2BdryEdges N tris) id,
      ((surf2BdryEdges N tris).filter (fun e => v ∈ e)).card = 2) ∧
    (Finset.biUnion (surf2BdryEdges N tris) id).card = (surf2BdryEdges N tris).card) ∧
  (∀ (N : ℕ) (f_old : Finset (Fin N)), f_old.card = 3 →
    ∃ (φ_f : (Fin N → ℝ) → ℝ × ℝ) (ψ_f : ℝ × ℝ → (Fin N → ℝ)),
      ContinuousOn φ_f (zhSimplexCarrier N f_old) ∧
      ContinuousOn ψ_f (closedSquare2 1) ∧
      Set.MapsTo φ_f (zhSimplexCarrier N f_old) (closedSquare2 1) ∧
      Set.MapsTo ψ_f (closedSquare2 1) (zhSimplexCarrier N f_old) ∧
      (∀ w ∈ zhSimplexCarrier N f_old, ψ_f (φ_f w) = w) ∧
      (∀ p ∈ closedSquare2 1, φ_f (ψ_f p) = p)) ∧
  (ContinuousOn fc1spALeftPhi fc1spALeftDomSet ∧
   ContinuousOn fc1spALeftPsi (closedSquare2 1) ∧
   Set.MapsTo fc1spALeftPhi fc1spALeftDomSet (closedSquare2 1) ∧
   Set.MapsTo fc1spALeftPsi (closedSquare2 1) fc1spALeftDomSet ∧
   (∀ q ∈ fc1spALeftDomSet, fc1spALeftPsi (fc1spALeftPhi q) = q) ∧
   (∀ p ∈ closedSquare2 1, fc1spALeftPhi (fc1spALeftPsi p) = p) ∧
   ContinuousOn fc1spARightPhi fc1spARightDomSet ∧
   ContinuousOn fc1spARightPsi (closedSquare2 1) ∧
   Set.MapsTo fc1spARightPhi fc1spARightDomSet (closedSquare2 1) ∧
   Set.MapsTo fc1spARightPsi (closedSquare2 1) fc1spARightDomSet ∧
   (∀ q ∈ fc1spARightDomSet, fc1spARightPsi (fc1spARightPhi q) = q) ∧
   (∀ p ∈ closedSquare2 1, fc1spARightPhi (fc1spARightPsi p) = p))

open Classical in
noncomputable def fc1sbBdryVerts (K₁ : ZHCombMan3) : Finset (Fin K₁.n) :=
  Finset.univ.filter (fun v => ∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ v ∈ f)


open Classical in
noncomputable def fc1sbIntTets (K₁ : ZHCombMan3) :
    List (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) :=
  K₁.tets.filter (fun t => decide (Disjoint (zhTetFinset t) (fc1sbBdryVerts K₁)))


def fc1sbTetSlot {n : ℕ} (t : Fin n × Fin n × Fin n × Fin n) (r : Fin 4) : Fin n :=
  match r.val with
  | 0 => t.1
  | 1 => t.2.1
  | 2 => t.2.2.1
  | _ => t.2.2.2


noncomputable def fc1sbStdCorner (r : Fin 4) : R3 :=
  match r.val with
  | 0 => BraidClosure.mkR3 0 0 0
  | 1 => BraidClosure.mkR3 1 0 0
  | 2 => BraidClosure.mkR3 0 1 0
  | _ => BraidClosure.mkR3 0 0 1


noncomputable def fc1sbStdBary (u : R3) (r : Fin 4) : ℝ :=
  match r.val with
  | 0 => 1 - u 0 - u 1 - u 2
  | 1 => u 0
  | 2 => u 1
  | _ => u 2


noncomputable def fc1sbTetCoordProj {n : ℕ}
    (t : Fin n × Fin n × Fin n × Fin n) : (Fin n → ℝ) →ₗ[ℝ] R3 where
  toFun w := BraidClosure.mkR3 (w t.2.1) (w t.2.2.1) (w t.2.2.2)
  map_add' x y := by ext i; fin_cases i <;> simp [BraidClosure.mkR3, PiLp.add_apply]
  map_smul' c x := by
    ext i; fin_cases i <;> simp [BraidClosure.mkR3, PiLp.smul_apply, smul_eq_mul]


open Classical in
noncomputable def fc1sbBSlots (K₁ : ZHCombMan3)
    (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) : List (Fin 4) :=
  (List.finRange 4).filter (fun r => decide (fc1sbTetSlot t r ∈ fc1sbBdryVerts K₁))


noncomputable def fc1sbInIntFace (K₁ : ZHCombMan3)
    (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (u : R3) : Prop :=
  u ∈ stdTetSet3 ∧ ∀ r ∈ fc1sbBSlots K₁ t, fc1sbStdBary u r = 0


open Classical in
noncomputable def fc1sbCh2 (K₁ : ZHCombMan3) (M_grid : ℕ) (ℒ : List (Fin K₁.n → ℝ))
    (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) :
    Finset (ArrSign (zhRefTetPlanes M_grid ℒ t).length) :=
  let planes_t := zhRefTetPlanes M_grid ℒ t
  (arrRealizable planes_t 2).filter (fun τ₂ =>
    arrRank planes_t τ₂ = 2 ∧ fc1sbInIntFace K₁ t (arrBary planes_t 2 τ₂))


open Classical in
noncomputable def fc1sbFlags3 (K₁ : ZHCombMan3) (M_grid : ℕ) (ℒ : List (Fin K₁.n → ℝ))
    (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) :
    Finset (ArrSign (zhRefTetPlanes M_grid ℒ t).length ×
            ArrSign (zhRefTetPlanes M_grid ℒ t).length ×
            ArrSign (zhRefTetPlanes M_grid ℒ t).length) :=
  let planes_t := zhRefTetPlanes M_grid ℒ t
  Finset.univ.filter (fun fl =>
    fl.1 ∈ arrRealizable planes_t 2 ∧
    fl.2.1 ∈ arrRealizable planes_t 2 ∧
    fl.2.2 ∈ fc1sbCh2 K₁ M_grid ℒ t ∧
    arrRank planes_t fl.1 = 0 ∧
    arrRank planes_t fl.2.1 = 1 ∧
    arrSignLe fl.1 fl.2.1 ∧
    arrSignLe fl.2.1 fl.2.2)


open Classical in
noncomputable def fc1sbCh1 (K₁ : ZHCombMan3) (M_grid : ℕ) (ℒ : List (Fin K₁.n → ℝ))
    (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) :
    Finset (ArrSign (zhRefTetPlanes M_grid ℒ t).length) :=
  let planes_t := zhRefTetPlanes M_grid ℒ t
  (arrRealizable planes_t 2).filter (fun τ₁ =>
    arrRank planes_t τ₁ = 1 ∧ fc1sbInIntFace K₁ t (arrBary planes_t 2 τ₁))


open Classical in
noncomputable def fc1sbFlags2 (K₁ : ZHCombMan3) (M_grid : ℕ) (ℒ : List (Fin K₁.n → ℝ))
    (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) :
    Finset (ArrSign (zhRefTetPlanes M_grid ℒ t).length ×
            ArrSign (zhRefTetPlanes M_grid ℒ t).length) :=
  let planes_t := zhRefTetPlanes M_grid ℒ t
  Finset.univ.filter (fun fl =>
    fl.1 ∈ arrRealizable planes_t 2 ∧
    fl.2 ∈ fc1sbCh1 K₁ M_grid ℒ t ∧
    arrRank planes_t fl.1 = 0 ∧
    arrSignLe fl.1 fl.2)


open Classical in
noncomputable def fc1sbCandPts (K₁ : ZHCombMan3) (M_grid : ℕ) (ℒ : List (Fin K₁.n → ℝ)) :
    List (Fin K₁.n → ℝ) :=
  (((List.finRange K₁.n).filter (fun v => decide (v ∉ fc1sbBdryVerts K₁))).map
    (fun v => Pi.single v (1 : ℝ))) ++
  K₁.tets.flatMap (fun t =>
    let planes_t := zhRefTetPlanes M_grid ℒ t
    match fc1sbBSlots K₁ t with
    | [] =>
        let K_t := zhRefTetComb M_grid ℒ t
        (List.finRange K_t.n).map (fun u => zhStdTetEmbed K₁.n t (K_t.pos u))
    | [_] =>
        (fc1sbFlags3 K₁ M_grid ℒ t).toList.flatMap (fun fl =>
          [fl.1, fl.2.1, fl.2.2].map (fun τ =>
            zhStdTetEmbed K₁.n t (arrBary planes_t 2 τ)))
    | [_, _] =>
        (fc1sbFlags2 K₁ M_grid ℒ t).toList.flatMap (fun fl =>
          [fl.1, fl.2].map (fun τ =>
            zhStdTetEmbed K₁.n t (arrBary planes_t 2 τ)))
    | _ => [])


open Classical in
noncomputable def fc1sbActiveOmega (K₁ : ZHCombMan3) (M_grid : ℕ)
    (ℒ : List (Fin K₁.n → ℝ)) : Finset (ArrSign ℒ.length) :=
  ((fc1sbCandPts K₁ M_grid ℒ).map (zhRefGlobSign ℒ)).toFinset


noncomputable def fc1sbVertCard (K₁ : ZHCombMan3) (M_grid : ℕ)
    (ℒ : List (Fin K₁.n → ℝ)) : ℕ :=
  (fc1sbBdryVerts K₁).card + (fc1sbActiveOmega K₁ M_grid ℒ).card


open Classical in
noncomputable def fc1sbEmbBdry (K₁ : ZHCombMan3) (M_grid : ℕ) (ℒ : List (Fin K₁.n → ℝ))
    (b : Fin K₁.n) (hb : b ∈ fc1sbBdryVerts K₁) : Fin (fc1sbVertCard K₁ M_grid ℒ) :=
  Fin.castAdd (fc1sbActiveOmega K₁ M_grid ℒ).card ((fc1sbBdryVerts K₁).equivFin ⟨b, hb⟩)


open Classical in
noncomputable def fc1sbEmbOmega (K₁ : ZHCombMan3) (M_grid : ℕ) (ℒ : List (Fin K₁.n → ℝ))
    (ω : ArrSign ℒ.length) (hω : ω ∈ fc1sbActiveOmega K₁ M_grid ℒ) :
    Fin (fc1sbVertCard K₁ M_grid ℒ) :=
  Fin.natAdd (fc1sbBdryVerts K₁).card ((fc1sbActiveOmega K₁ M_grid ℒ).equivFin ⟨ω, hω⟩)


open Classical in
noncomputable def fc1sbOmegaPt (K₁ : ZHCombMan3) (M_grid : ℕ) (ℒ : List (Fin K₁.n → ℝ))
    (idx : Fin (fc1sbActiveOmega K₁ M_grid ℒ).card) : Fin K₁.n → ℝ :=
  let ω_sub := (fc1sbActiveOmega K₁ M_grid ℒ).equivFin.symm idx
  have hex : ∃ w ∈ fc1sbCandPts K₁ M_grid ℒ, zhRefGlobSign ℒ w = ω_sub.1 :=
    List.mem_map.mp (List.mem_toFinset.mp ω_sub.2)
  Classical.choose hex


open Classical in
noncomputable def fc1sbVertPt (K₁ : ZHCombMan3) (M_grid : ℕ) (ℒ : List (Fin K₁.n → ℝ)) :
    Fin (fc1sbVertCard K₁ M_grid ℒ) → (Fin K₁.n → ℝ) :=
  Fin.addCases
    (fun i => Pi.single (((fc1sbBdryVerts K₁).equivFin.symm i).1) (1 : ℝ))
    (fc1sbOmegaPt K₁ M_grid ℒ)


noncomputable def fc1sbIotaRef (K₁ : ZHCombMan3) (M_grid : ℕ) (ℒ : List (Fin K₁.n → ℝ)) :
    (Fin (fc1sbVertCard K₁ M_grid ℒ) → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ) where
  toFun z := ∑ v : Fin (fc1sbVertCard K₁ M_grid ℒ), z v • fc1sbVertPt K₁ M_grid ℒ v
  map_add' x y := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]


open Classical in
noncomputable def fc1sbMapOldVert (K₁ : ZHCombMan3) (M_grid : ℕ)
    (ℒ : List (Fin K₁.n → ℝ)) (v : Fin K₁.n) : Fin (fc1sbVertCard K₁ M_grid ℒ) :=
  if hv : v ∈ fc1sbBdryVerts K₁ then
    fc1sbEmbBdry K₁ M_grid ℒ v hv
  else
    have hmem : Pi.single v (1 : ℝ) ∈ fc1sbCandPts K₁ M_grid ℒ :=
      List.mem_append_left _
        (List.mem_map.mpr ⟨v, List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true hv⟩, rfl⟩)
    fc1sbEmbOmega K₁ M_grid ℒ (zhRefGlobSign ℒ (Pi.single v (1 : ℝ)))
      (List.mem_toFinset.mpr (List.mem_map.mpr ⟨Pi.single v (1 : ℝ), hmem, rfl⟩))


open Classical in
noncomputable def fc1sbOrientInStd {N : ℕ}
    (p₀ p₁ p₂ p₃ : R3) (q : Fin N × Fin N × Fin N × Fin N) :
    Fin N × Fin N × Fin N × Fin N :=
  if 0 < det3Vec (p₁ - p₀) (p₂ - p₀) (p₃ - p₀) then q else (q.1, q.2.2.1, q.2.1, q.2.2.2)


open Classical in
noncomputable def fc1sbEmbIntTet (K₁ : ZHCombMan3) (M_grid : ℕ) (ℒ : List (Fin K₁.n → ℝ))
    (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n)
    (ht : t ∈ K₁.tets) (h0 : fc1sbBSlots K₁ t = [])
    (u : Fin (zhRefTetComb M_grid ℒ t).n) : Fin (fc1sbVertCard K₁ M_grid ℒ) :=
  let w := zhStdTetEmbed K₁.n t ((zhRefTetComb M_grid ℒ t).pos u)
  have hw : w ∈ fc1sbCandPts K₁ M_grid ℒ := by
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, ?_⟩)
    simp only [h0]
    exact List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩
  fc1sbEmbOmega K₁ M_grid ℒ (zhRefGlobSign ℒ w)
    (List.mem_toFinset.mpr (List.mem_map.mpr ⟨w, hw, rfl⟩))


open Classical in
noncomputable def fc1sbEmitTet (K₁ : ZHCombMan3) (M_grid : ℕ) (ℒ : List (Fin K₁.n → ℝ))
    (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (ht : t ∈ K₁.tets) :
    List (Fin (fc1sbVertCard K₁ M_grid ℒ) × Fin (fc1sbVertCard K₁ M_grid ℒ) ×
          Fin (fc1sbVertCard K₁ M_grid ℒ) × Fin (fc1sbVertCard K₁ M_grid ℒ)) :=
  let planes_t := zhRefTetPlanes M_grid ℒ t
  match hB : fc1sbBSlots K₁ t with
  | [] =>
      (zhRefTetComb M_grid ℒ t).tets.map
        (zhRefMapTet4 (fc1sbEmbIntTet K₁ M_grid ℒ t ht hB))
  | [r₀] =>
      have hr₀ : fc1sbTetSlot t r₀ ∈ fc1sbBdryVerts K₁ := by
        have hm : r₀ ∈ fc1sbBSlots K₁ t := by rw [hB]; simp
        exact of_decide_eq_true (List.mem_filter.mp hm).2
      let b₀ := fc1sbEmbBdry K₁ M_grid ℒ (fc1sbTetSlot t r₀) hr₀
      (fc1sbFlags3 K₁ M_grid ℒ t).attach.toList.map (fun ⟨fl, hfl⟩ =>
        let u₀ := arrBary planes_t 2 fl.1
        let u₁ := arrBary planes_t 2 fl.2.1
        let u₂ := arrBary planes_t 2 fl.2.2
        let w₀ := zhStdTetEmbed K₁.n t u₀
        let w₁ := zhStdTetEmbed K₁.n t u₁
        let w₂ := zhStdTetEmbed K₁.n t u₂
        have hw_mem : ∀ w ∈ [w₀, w₁, w₂], w ∈ fc1sbCandPts K₁ M_grid ℒ := by
          intro w hw_in
          refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, ?_⟩)
          simp only [hB]
          exact List.mem_flatMap.mpr ⟨fl, Finset.mem_toList.mpr hfl, hw_in⟩
        let v₀ := fc1sbEmbOmega K₁ M_grid ℒ (zhRefGlobSign ℒ w₀)
          (List.mem_toFinset.mpr (List.mem_map.mpr ⟨w₀, hw_mem w₀ (by simp), rfl⟩))
        let v₁ := fc1sbEmbOmega K₁ M_grid ℒ (zhRefGlobSign ℒ w₁)
          (List.mem_toFinset.mpr (List.mem_map.mpr ⟨w₁, hw_mem w₁ (by simp), rfl⟩))
        let v₂ := fc1sbEmbOmega K₁ M_grid ℒ (zhRefGlobSign ℒ w₂)
          (List.mem_toFinset.mpr (List.mem_map.mpr ⟨w₂, hw_mem w₂ (by simp), rfl⟩))
        fc1sbOrientInStd (fc1sbStdCorner r₀) u₀ u₁ u₂ (b₀, v₀, v₁, v₂))
  | [r₀, r₁] =>
      have hr₀ : fc1sbTetSlot t r₀ ∈ fc1sbBdryVerts K₁ := by
        have hm : r₀ ∈ fc1sbBSlots K₁ t := by rw [hB]; simp
        exact of_decide_eq_true (List.mem_filter.mp hm).2
      have hr₁ : fc1sbTetSlot t r₁ ∈ fc1sbBdryVerts K₁ := by
        have hm : r₁ ∈ fc1sbBSlots K₁ t := by rw [hB]; simp
        exact of_decide_eq_true (List.mem_filter.mp hm).2
      let b₀ := fc1sbEmbBdry K₁ M_grid ℒ (fc1sbTetSlot t r₀) hr₀
      let b₁ := fc1sbEmbBdry K₁ M_grid ℒ (fc1sbTetSlot t r₁) hr₁
      (fc1sbFlags2 K₁ M_grid ℒ t).attach.toList.map (fun ⟨fl, hfl⟩ =>
        let u₀ := arrBary planes_t 2 fl.1
        let u₁ := arrBary planes_t 2 fl.2
        let w₀ := zhStdTetEmbed K₁.n t u₀
        let w₁ := zhStdTetEmbed K₁.n t u₁
        have hw_mem : ∀ w ∈ [w₀, w₁], w ∈ fc1sbCandPts K₁ M_grid ℒ := by
          intro w hw_in
          refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, ?_⟩)
          simp only [hB]
          exact List.mem_flatMap.mpr ⟨fl, Finset.mem_toList.mpr hfl, hw_in⟩
        let v₀ := fc1sbEmbOmega K₁ M_grid ℒ (zhRefGlobSign ℒ w₀)
          (List.mem_toFinset.mpr (List.mem_map.mpr ⟨w₀, hw_mem w₀ (by simp), rfl⟩))
        let v₁ := fc1sbEmbOmega K₁ M_grid ℒ (zhRefGlobSign ℒ w₁)
          (List.mem_toFinset.mpr (List.mem_map.mpr ⟨w₁, hw_mem w₁ (by simp), rfl⟩))
        fc1sbOrientInStd (fc1sbStdCorner r₀) (fc1sbStdCorner r₁) u₀ u₁ (b₀, b₁, v₀, v₁))
  | _ =>
      [zhRefMapTet4 (fc1sbMapOldVert K₁ M_grid ℒ) t]


noncomputable def fc1sbBuildCombMan (K₁ : ZHCombMan3) (M_grid : ℕ)
    (ℒ : List (Fin K₁.n → ℝ)) : ZHCombMan3 where
  n := fc1sbVertCard K₁ M_grid ℒ
  tets := K₁.tets.attach.flatMap (fun ⟨t, ht⟩ => fc1sbEmitTet K₁ M_grid ℒ t ht)


open Classical in
noncomputable def fc1sbFMinus (K₁ : ZHCombMan3) (f_minus₁ : Finset (Fin K₁.n))
    (M_grid : ℕ) (ℒ : List (Fin K₁.n → ℝ)) :
    Finset (Fin (fc1sbBuildCombMan K₁ M_grid ℒ).n) :=
  f_minus₁.image (fc1sbMapOldVert K₁ M_grid ℒ)

